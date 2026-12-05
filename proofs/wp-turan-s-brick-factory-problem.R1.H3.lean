import OMAReductions.R_wp_turan_s_brick_factory_problem_R1

-- Step H3 of reduction wp-turan-s-brick-factory-problem.R1 (reductions/wp-turan-s-brick-factory-problem.R1.lean)
-- Credit: @julianibarz

namespace OMA.H3Proof

section Topo
open OMA.S_wp_turan_s_brick_factory_problem Set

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
  exact ⟨Γ, fun t => congrArg Subtype.val (congrFun hΓ t)⟩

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
  exact ⟨Φ, fun s t => congrArg Subtype.val (congrFun hΦ (s, t))⟩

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

def X {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2)
    (i i' : Fin m) (j j' : Fin n) : ZMod 2 :=
  (if i < i' then (if j < j' then 1 else 0) else (if j' < j then 1 else 0)) +
  A i j i' + A i' j' i + B i j j' + B i' j' j

lemma X_symm {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2)
    {i i' : Fin m} {j j' : Fin n} (hi : i ≠ i') :
    X A B i' i j' j = X A B i i' j j' := by
  unfold X
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]
    ring
  · rw [if_pos hgt, if_neg (not_lt.mpr hgt.le)]
    ring

def wt {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2) : ℕ :=
  ((Finset.univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))).filter fun q =>
    q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1).card

lemma exists_AB_of_drawing {m n : ℕ} (D : Drawing (completeBipartiteGraph (Fin m) (Fin n))) :
    ∃ (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2),
      ∀ (i i' : Fin m) (j j' : Fin n), i < i' → j ≠ j' →
        X A B i i' j j' = 1 →
        (D.inner s(Sum.inl i, Sum.inr j) ∩ D.inner s(Sum.inl i', Sum.inr j')).Nonempty := by
  let G := completeBipartiteGraph (Fin m) (Fin n)
  let V := Fin m ⊕ Fin n
  let p : V → ℂ := fun v => toComplex (D.pos v)
  have hp_inj : Function.Injective p := toComplex_injective.comp D.pos_inj
  let dart_ij : Fin m → Fin n → G.Dart := fun i j =>
    ⟨(Sum.inl i, Sum.inr j), by simp [G, completeBipartiteGraph]⟩
  let γ : Fin m → Fin n → C(unitInterval, ℂ) := fun i j =>
    ⟨fun s => toComplex (D.arc (dart_ij i j) s),
      continuous_toComplex.comp (D.arc (dart_ij i j)).continuous⟩
  have hγ0 : ∀ i j, γ i j 0 = p (Sum.inl i) := fun i j => by
    change toComplex (D.arc (dart_ij i j) 0) = toComplex (D.pos (Sum.inl i))
    rw [(D.arc (dart_ij i j)).source]
  have hγ1 : ∀ i j, γ i j 1 = p (Sum.inr j) := fun i j => by
    change toComplex (D.arc (dart_ij i j) 1) = toComplex (D.pos (Sum.inr j))
    rw [(D.arc (dart_ij i j)).target]
  have havoid : ∀ (i : Fin m) (j : Fin n) (v : V), v ≠ Sum.inl i → v ≠ Sum.inr j →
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
  let L : ∀ (i : Fin m) (j : Fin n) (v : V), v ≠ Sum.inl i → v ≠ Sum.inr j → ℂ :=
    fun i j v hv1 hv2 =>
      logDelta ⟨fun s => γ i j s - p v, (γ i j).continuous.sub continuous_const⟩
        (havoid i j v hv1 hv2)
  have hex_N : ∀ (i : Fin m) (j : Fin n) (v : V) (h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j),
      ∃ k : ℤ, L i j v h.1 h.2 =
        θ (Sum.inr j) v - θ (Sum.inl i) v + (k : ℂ) * (2 * Real.pi * Complex.I) := by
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
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    exact ⟨k, hL.trans hk⟩
  let N : Fin m → Fin n → V → ℤ := fun i j v =>
    if h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j then (hex_N i j v h).choose else 0
  have hL_eq : ∀ (i : Fin m) (j : Fin n) (v : V) (hv1 : v ≠ Sum.inl i) (hv2 : v ≠ Sum.inr j),
      L i j v hv1 hv2 = θ (Sum.inr j) v - θ (Sum.inl i) v + (N i j v : ℂ) * (2 * Real.pi * Complex.I) := by
    intro i j v hv1 hv2
    have h : v ≠ Sum.inl i ∧ v ≠ Sum.inr j := ⟨hv1, hv2⟩
    simp only [N, dif_pos h]
    exact (hex_N i j v h).choose_spec
  -- Base odd antisymmetric d0: key (inl i) = i, key (inr j) = m + j
  let key : V → ℕ := fun v => match v with | Sum.inl i => i.val | Sum.inr j => m + j.val
  let d0 : V → V → ℤ := fun u v => if key u < key v then 1 else if key v < key u then -1 else 0
  let δ : V → V → ℤ := fun u v => (d u v - d0 u v) / 2
  have hd_split : ∀ {u v : V}, u ≠ v → d u v = d0 u v + 2 * δ u v := by
    intro u v huv
    have hodd := hd_odd huv
    have hkey : key u ≠ key v := by
      cases u <;> cases v <;> simp only [key] <;> intro h <;> apply huv
      · exact congrArg Sum.inl (Fin.ext h)
      · omega
      · omega
      · exact congrArg Sum.inr (Fin.ext (by omega))
    have hd0_odd : d0 u v = 1 ∨ d0 u v = -1 := by
      dsimp only [d0]
      rcases lt_or_gt_of_ne hkey with hlt | hgt
      · left; rw [if_pos hlt]
      · right; rw [if_neg (not_lt.mpr hgt.le), if_pos hgt]
    dsimp only [δ]
    omega
  -- Define A and B absorbing δ into N mod 2!
  let A : Fin m → Fin n → Fin m → ZMod 2 := fun i j i' =>
    ((N i j (Sum.inl i') + (if i < i' then δ (Sum.inl i') (Sum.inl i) else 0) : ℤ) : ZMod 2)
  let B : Fin m → Fin n → Fin n → ZMod 2 := fun i j j' =>
    ((N i j (Sum.inr j') + δ (Sum.inl i) (Sum.inr j') +
      (if j < j' then δ (Sum.inr j') (Sum.inr j) else 0) +
      (if j' < j then δ (Sum.inr j) (Sum.inr j') else 0) : ℤ) : ZMod 2)
  -- Wait: check symmetry of δ(inr j', inr j) and δ(inr j, inl i')!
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
  have hd0_antisymm : ∀ u v : V, d0 v u = -d0 u v := by
    intro u v
    dsimp only [d0]
    rcases lt_trichotomy (key u) (key v) with h | h | h
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_pos h]
    · rw [h, if_neg (lt_irrefl _), if_neg (lt_irrefl _)]; ring
    · rw [if_pos h, if_neg (not_lt.mpr h.le), if_pos h]; ring
  have hδ_antisymm : ∀ u v : V, δ v u = -δ u v := by
    intro u v
    by_cases huv : u = v
    · subst huv; simp [δ, d, d0]
    · have h1 := hd_split huv
      have h2 := hd_split (Ne.symm huv)
      have h3 := hd_antisymm u v
      have h4 := hd0_antisymm u v
      omega
  -- Wait: redefine B cleanly without double-counting δ(inr j', inr j)!
  let B' : Fin m → Fin n → Fin n → ZMod 2 := fun i j j' =>
    ((N i j (Sum.inr j') + δ (Sum.inl i) (Sum.inr j') +
      (if j < j' then δ (Sum.inr j') (Sum.inr j) else 0) : ℤ) : ZMod 2)
  refine ⟨A, B', ?_⟩
  intro i i' j j' hi hj hX1
  by_contra hnot
  have hsep : ∀ q : unitInterval × unitInterval, γ i j q.1 - γ i' j' q.2 ≠ 0 := by
    rintro ⟨s, t⟩ hsub
    have harc : D.arc (dart_ij i j) s = D.arc (dart_ij i' j') t :=
      toComplex_injective (sub_eq_zero.mp hsub)
    rcases unitInterval_cases s with rfl | rfl | hs
    · rw [(D.arc (dart_ij i j)).source] at harc
      have := havoid i' j' (Sum.inl i) (Sum.inl_injective.ne hi.ne) (by simp) t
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
        refine ⟨D.arc (dart_ij i j) s, ?_, ?_⟩
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
          exact ⟨dart_ij i j, rfl, s, hs, rfl⟩
        · simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq]
          exact ⟨dart_ij i' j', rfl, t, ht, harc.symm⟩
  let F : C(unitInterval × unitInterval, ℂ) :=
    ⟨fun q => γ i j q.1 - γ i' j' q.2,
      ((γ i j).continuous.comp continuous_fst).sub ((γ i' j').continuous.comp continuous_snd)⟩
  have hsq0 := logDelta_square F hsep
  have hside1 : logDelta ⟨fun s => F (s, 0), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (fun s => hsep (s, 0)) =
      L i j (Sum.inl i') (Sum.inl_injective.ne hi.ne.symm) (by simp) := by
    apply logDelta_congr
    intro s
    change γ i j s - γ i' j' 0 = γ i j s - p (Sum.inl i')
    rw [hγ0]
  have hside2 : logDelta ⟨fun t => F (1, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (fun t => hsep (1, t)) =
      L i' j' (Sum.inr j) (by simp) (Sum.inr_injective.ne hj) := by
    rw [← logDelta_neg]
    apply logDelta_congr
    intro t
    change -(γ i j 1 - γ i' j' t) = γ i' j' t - p (Sum.inr j)
    rw [hγ1]; ring
  have hside3 : logDelta ⟨fun s => F (s, 1), F.continuous.comp (continuous_id.prodMk continuous_const)⟩
      (fun s => hsep (s, 1)) =
      L i j (Sum.inr j') (by simp) (Sum.inr_injective.ne hj.symm) := by
    apply logDelta_congr
    intro s
    change γ i j s - γ i' j' 1 = γ i j s - p (Sum.inr j')
    rw [hγ1]
  have hside4 : logDelta ⟨fun t => F (0, t), F.continuous.comp (continuous_const.prodMk continuous_id)⟩
      (fun t => hsep (0, t)) =
      L i' j' (Sum.inl i) (Sum.inl_injective.ne hi.ne) (by simp) := by
    rw [← logDelta_neg]
    apply logDelta_congr
    intro t
    change -(γ i j 0 - γ i' j' t) = γ i' j' t - p (Sum.inl i)
    rw [hγ0]; ring
  rw [hside1, hside2, hside3, hside4] at hsq0
  rw [hL_eq i j (Sum.inl i') (Sum.inl_injective.ne hi.ne.symm) (by simp),
      hL_eq i' j' (Sum.inr j) (by simp) (Sum.inr_injective.ne hj),
      hL_eq i j (Sum.inr j') (by simp) (Sum.inr_injective.ne hj.symm),
      hL_eq i' j' (Sum.inl i) (Sum.inl_injective.ne hi.ne) (by simp)] at hsq0
  have hd1 := hd_eq (u := Sum.inr j) (v := Sum.inl i') (by simp)
  have hd2 := hd_eq (u := Sum.inl i') (v := Sum.inl i) (Sum.inl_injective.ne hi.ne.symm)
  have hd3 := hd_eq (u := Sum.inr j') (v := Sum.inr j) (Sum.inr_injective.ne hj.symm)
  have hd4 := hd_eq (u := Sum.inl i) (v := Sum.inr j') (by simp)
  have hcomb : ((d (Sum.inr j) (Sum.inl i') + d (Sum.inl i') (Sum.inl i) +
      d (Sum.inr j') (Sum.inr j) + d (Sum.inl i) (Sum.inr j') +
      2 * (N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i)) : ℤ) : ℂ) *
      (Real.pi * Complex.I) = 0 := by
    push_cast
    linear_combination hsq0 - hd1 - hd2 - hd3 - hd4
  have hint : d (Sum.inr j) (Sum.inl i') + d (Sum.inl i') (Sum.inl i) +
      d (Sum.inr j') (Sum.inr j) + d (Sum.inl i) (Sum.inr j') +
      2 * (N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i)) = 0 :=
    Int.cast_eq_zero.mp ((mul_eq_zero.mp hcomb).resolve_right hpiI_ne)
  rw [hd_split (u := Sum.inr j) (v := Sum.inl i') (by simp),
      hd_split (u := Sum.inl i') (v := Sum.inl i) (Sum.inl_injective.ne hi.ne.symm),
      hd_split (u := Sum.inr j') (v := Sum.inr j) (Sum.inr_injective.ne hj.symm),
      hd_split (u := Sum.inl i) (v := Sum.inr j') (by simp)] at hint
  have hd0_1 : d0 (Sum.inr j) (Sum.inl i') = -1 := by
    dsimp only [d0, key]; rw [if_neg (by omega), if_pos (by omega)]
  have hd0_2 : d0 (Sum.inl i') (Sum.inl i) = -1 := by
    dsimp only [d0, key]; rw [if_neg (by omega), if_pos (by omega)]
  have hd0_4 : d0 (Sum.inl i) (Sum.inr j') = 1 := by
    dsimp only [d0, key]; rw [if_pos (by omega)]
  have hδ_ji' : δ (Sum.inr j) (Sum.inl i') = -δ (Sum.inl i') (Sum.inr j) := hδ_antisymm _ _
  have hδ_jj' : δ (Sum.inr j) (Sum.inr j') = -δ (Sum.inr j') (Sum.inr j) := hδ_antisymm _ _
  -- Reduce mod 2!
  have hX0 : X A B' i i' j j' = 0 := by
    unfold X
    rw [if_pos hi]
    dsimp only [A, B']
    rw [if_pos hi, if_neg (not_lt.mpr hi.le)]
    rcases lt_or_gt_of_ne hj with hlt | hgt
    · have hd0_3 : d0 (Sum.inr j') (Sum.inr j) = -1 := by
        dsimp only [d0, key]; rw [if_neg (by omega), if_pos (by omega)]
      rw [if_pos hlt, if_pos hlt, if_neg (not_lt.mpr hlt.le)]
      have hdiv : (-1 : ℤ) + δ (Sum.inr j) (Sum.inl i') + δ (Sum.inl i') (Sum.inl i) +
          δ (Sum.inr j') (Sum.inr j) + δ (Sum.inl i) (Sum.inr j') +
          N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i) = 0 := by
        omega
      have hmod := congrArg (Int.cast (R := ZMod 2)) hdiv
      push_cast at hmod
      have hchar : ∀ z : ZMod 2, -z = z := fun z => by fin_cases z <;> rfl
      have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
        rw [sub_eq_add_neg, hchar]
      have hδ1 : ((δ (Sum.inr j) (Sum.inl i') : ℤ) : ZMod 2) =
          ((δ (Sum.inl i') (Sum.inr j) : ℤ) : ZMod 2) := by
        rw [hδ_ji']; push_cast; exact hchar _
      rw [hδ1] at hmod
      push_cast
      simp only [hchar, hsub, add_zero] at hmod ⊢
      linear_combination hmod
    · have hd0_3 : d0 (Sum.inr j') (Sum.inr j) = 1 := by
        dsimp only [d0, key]; rw [if_pos (by omega)]
      rw [if_neg (not_lt.mpr hgt.le), if_neg (not_lt.mpr hgt.le), if_pos hgt]
      have hdiv : δ (Sum.inr j) (Sum.inl i') + δ (Sum.inl i') (Sum.inl i) +
          δ (Sum.inr j') (Sum.inr j) + δ (Sum.inl i) (Sum.inr j') +
          N i j (Sum.inl i') + N i' j' (Sum.inr j) - N i j (Sum.inr j') - N i' j' (Sum.inl i) = 0 := by
        omega
      have hmod := congrArg (Int.cast (R := ZMod 2)) hdiv
      push_cast at hmod
      have hchar : ∀ z : ZMod 2, -z = z := fun z => by fin_cases z <;> rfl
      have hsub : ∀ a b : ZMod 2, a - b = a + b := fun a b => by
        rw [sub_eq_add_neg, hchar]
      have hδ1 : ((δ (Sum.inr j) (Sum.inl i') : ℤ) : ZMod 2) =
          ((δ (Sum.inl i') (Sum.inr j) : ℤ) : ZMod 2) := by
        rw [hδ_ji']; push_cast; exact hchar _
      have hδ2 : ((δ (Sum.inr j) (Sum.inr j') : ℤ) : ZMod 2) =
          ((δ (Sum.inr j') (Sum.inr j) : ℤ) : ZMod 2) := by
        rw [hδ_jj']; push_cast; exact hchar _
      rw [hδ1, ← hδ2] at hmod
      push_cast
      simp only [hsub, add_zero, zero_add] at hmod ⊢
      linear_combination hmod
  rw [hX0] at hX1
  exact zero_ne_one hX1

lemma exists_wt_le_crossings_div_two {m n : ℕ}
    (D : Drawing (completeBipartiteGraph (Fin m) (Fin n))) (hD : D.Good) :
    ∃ (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2),
      wt A B ≤ D.crossings.ncard / 2 := by
  obtain ⟨A, B, hAB⟩ := exists_AB_of_drawing D
  refine ⟨A, B, ?_⟩
  let S := (Finset.univ : Finset ((Fin m × Fin m) × (Fin n × Fin n))).filter fun q =>
    q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1
  have hpt : ∀ q ∈ S, ∃ p : P,
      p ∈ D.inner s(Sum.inl q.1.1, Sum.inr q.2.1) ∩ D.inner s(Sum.inl q.1.2, Sum.inr q.2.2) := by
    intro q hq
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    exact hAB q.1.1 q.1.2 q.2.1 q.2.2 hq.1 hq.2.1 hq.2.2
  let f : ((Fin m × Fin m) × (Fin n × Fin n)) × Bool →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) × P := fun qb =>
    if hq : qb.1 ∈ S then
      let p := (hpt qb.1 hq).choose
      let e1 : Sym2 (Fin m ⊕ Fin n) := s(Sum.inl qb.1.1.1, Sum.inr qb.1.2.1)
      let e2 : Sym2 (Fin m ⊕ Fin n) := s(Sum.inl qb.1.1.2, Sum.inr qb.1.2.2)
      if qb.2 then (e1, e2, p) else (e2, e1, p)
    else (s(Sum.inl qb.1.1.1, Sum.inr qb.1.2.1), s(Sum.inl qb.1.1.2, Sum.inr qb.1.2.2), 0)
  let T := S ×ˢ (Finset.univ : Finset Bool)
  have hmaps : MapsTo f (T : Set _) D.crossings := by
    rintro ⟨q, b⟩ hqb
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at hqb
    have hq_spec := hqb
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hq_spec
    have hp := (hpt q hqb).choose_spec
    have he1 : s(Sum.inl q.1.1, Sum.inr q.2.1) ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet := by
      simp [completeBipartiteGraph]
    have he2 : s(Sum.inl q.1.2, Sum.inr q.2.2) ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet := by
      simp [completeBipartiteGraph]
    have hne : s(Sum.inl q.1.1, Sum.inr q.2.1) ≠ s(Sum.inl q.1.2, Sum.inr q.2.2) := by
      intro h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hq_spec.1.ne (Sum.inl.inj h1)
      · exact Sum.inl_ne_inr h1
    dsimp only [f]
    rw [dif_pos hqb]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact ⟨he2, he1, hne.symm, hp.2, hp.1⟩
    · simp only [↓reduceIte]
      exact ⟨he1, he2, hne, hp.1, hp.2⟩
  have hinj : Set.InjOn f (T : Set _) := by
    rintro ⟨q1, b1⟩ h1 ⟨q2, b2⟩ h2 heq
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_univ, and_true] at h1 h2
    have h1s := h1
    have h2s := h2
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1s h2s
    dsimp only [f] at heq
    rw [dif_pos h1, dif_pos h2] at heq
    have extract : ∀ (i1 i2 : Fin m) (j1 j2 : Fin n),
        s(Sum.inl i1, Sum.inr j1) = s(Sum.inl i2, Sum.inr j2) → i1 = i2 ∧ j1 = j2 := by
      intro i1 i2 j1 j2 h
      rw [Sym2.eq_iff] at h
      rcases h with ⟨ha, hb⟩ | ⟨ha, _⟩
      · exact ⟨Sum.inl.inj ha, Sum.inr.inj hb⟩
      · exact absurd ha Sum.inl_ne_inr
    cases b1 <;> cases b2 <;> simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq] at heq
    · obtain ⟨hi2, hj2⟩ := extract _ _ _ _ heq.1
      obtain ⟨hi1, hj1⟩ := extract _ _ _ _ heq.2.1
      exact Prod.ext (Prod.ext (Prod.ext hi1 hi2) (Prod.ext hj1 hj2)) rfl
    · obtain ⟨hi1, _⟩ := extract _ _ _ _ heq.1
      obtain ⟨hi2, _⟩ := extract _ _ _ _ heq.2.1
      exfalso; have := h1s.1; have := h2s.1; omega
    · obtain ⟨hi1, _⟩ := extract _ _ _ _ heq.1
      obtain ⟨hi2, _⟩ := extract _ _ _ _ heq.2.1
      exfalso; have := h1s.1; have := h2s.1; omega
    · obtain ⟨hi1, hj1⟩ := extract _ _ _ _ heq.1
      obtain ⟨hi2, hj2⟩ := extract _ _ _ _ heq.2.1
      exact Prod.ext (Prod.ext (Prod.ext hi1 hi2) (Prod.ext hj1 hj2)) rfl
  have hcard : 2 * wt A B ≤ D.crossings.ncard := by
    have hT : T.card = 2 * wt A B := by
      simp [T, wt, S, Finset.card_product, mul_comm]
    calc 2 * wt A B = T.card := hT.symm
      _ = (T : Set (((Fin m × Fin m) × (Fin n × Fin n)) × Bool)).ncard := (Set.ncard_coe_finset T).symm
      _ = (f '' (T : Set _)).ncard := hinj.ncard_image.symm
      _ ≤ D.crossings.ncard := Set.ncard_le_ncard hmaps.image_subset hD
  omega

lemma exists_good_drawing_Kmn (m n : ℕ) :
    ∃ D : Drawing (completeBipartiteGraph (Fin m) (Fin n)), D.Good := by
  -- Use straight-line drawing on positive axes: inl i -> (i+1, 0), inr j -> (0, j+1).
  let pos : Fin m ⊕ Fin n → P := fun v =>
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
        exact congrArg Sum.inl (Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast h0)))
      | inr j2 =>
        have h0 : ((i1.val + 1 : ℕ) : ℝ) = 0 := congrArg (fun p : P => p.ofLp 0) h
        linarith [show (0 : ℝ) < ((i1.val + 1 : ℕ) : ℝ) by positivity]
    | inr j1 =>
      cases v2 with
      | inl i2 =>
        have h0 : (0 : ℝ) = ((i2.val + 1 : ℕ) : ℝ) := congrArg (fun p : P => p.ofLp 0) h
        linarith [show (0 : ℝ) < ((i2.val + 1 : ℕ) : ℝ) by positivity]
      | inr j2 =>
        have h1 : ((j1.val + 1 : ℕ) : ℝ) = ((j2.val + 1 : ℕ) : ℝ) :=
          congrArg (fun p : P => p.ofLp 1) h
        exact congrArg Sum.inr (Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast h1)))
  let D : Drawing (completeBipartiteGraph (Fin m) (Fin n)) := {
    pos := pos
    pos_inj := hpos_inj
    arc := fun d => {
      toFun := fun t => (1 - (t : ℝ)) • pos d.fst + (t : ℝ) • pos d.snd
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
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
      exact Subtype.ext (sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hne))
    arc_symm := fun d => by
      apply Path.ext; funext t
      change (1 - (t : ℝ)) • pos d.snd + (t : ℝ) • pos d.fst =
        (1 - (1 - (t : ℝ))) • pos d.fst + (1 - (t : ℝ)) • pos d.snd
      module
    arc_avoids := fun d t ⟨ht0, ht1⟩ ⟨v, hv⟩ => by
      rcases d with ⟨⟨u, w⟩, hadj⟩
      have h0 : ((1 - (t : ℝ)) • pos u + (t : ℝ) • pos w).ofLp 0 > 0 := by
        cases u <;> cases w <;> simp [completeBipartiteGraph] at hadj
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
          have : (0 : ℝ) < 1 - (t : ℝ) := by linarith
          positivity
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_zero]
          positivity
      have h1 : ((1 - (t : ℝ)) • pos u + (t : ℝ) • pos w).ofLp 1 > 0 := by
        cases u <;> cases w <;> simp [completeBipartiteGraph] at hadj
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          positivity
        · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, pos, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          have : (0 : ℝ) < 1 - (t : ℝ) := by linarith
          positivity
      cases v with
      | inl i =>
        have hv1 : (pos (Sum.inl i)).ofLp 1 = ((1 - (t : ℝ)) • pos u + (t : ℝ) • pos w).ofLp 1 :=
          congrArg (fun p : P => p.ofLp 1) hv
        simp only [pos, Matrix.cons_val_one, Matrix.cons_val_zero] at hv1
        linarith
      | inr j =>
        have hv0 : (pos (Sum.inr j)).ofLp 0 = ((1 - (t : ℝ)) • pos u + (t : ℝ) • pos w).ofLp 0 :=
          congrArg (fun p : P => p.ofLp 0) hv
        simp only [pos, Matrix.cons_val_zero] at hv0
        linarith
  }
  refine ⟨D, ?_⟩
  let proj : Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) × P →
      Sym2 (Fin m ⊕ Fin n) × Sym2 (Fin m ⊕ Fin n) := fun q => (q.1, q.2.1)
  have hinner_eq : ∀ (i : Fin m) (j : Fin n) (p : P),
      p ∈ D.inner s(Sum.inl i, Sum.inr j) →
        ∃ u : ℝ, 0 < u ∧ u < 1 ∧
          p.ofLp 0 = u * ((i.val + 1 : ℕ) : ℝ) ∧ p.ofLp 1 = (1 - u) * ((j.val + 1 : ℕ) : ℝ) := by
    intro i j p hp
    simp only [Drawing.inner, mem_iUnion, mem_image, mem_ofPred_eq] at hp
    rcases hp with ⟨d, hd, t, ⟨ht0, ht1⟩, rfl⟩
    have hedge : s(d.fst, d.snd) = s(Sum.inl i, Sum.inr j) := hd
    rw [Sym2.eq_iff] at hedge
    rcases hedge with ⟨hfst, hsnd⟩ | ⟨hfst, hsnd⟩
    · refine ⟨1 - (t : ℝ), by linarith, by linarith, ?_, ?_⟩ <;> simp [D, pos, hfst, hsnd]
    · refine ⟨(t : ℝ), ht0, ht1, ?_, ?_⟩ <;> simp [D, pos, hfst, hsnd]
  have hedge_form : ∀ e : Sym2 (Fin m ⊕ Fin n),
      e ∈ (completeBipartiteGraph (Fin m) (Fin n)).edgeSet →
        ∃ i : Fin m, ∃ j : Fin n, e = s(Sum.inl i, Sum.inr j) := by
    intro e he
    induction e using Sym2.ind with
    | _ u w =>
      cases u <;> cases w <;> simp [completeBipartiteGraph] at he
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, Sym2.eq_swap⟩
  have hproj_inj : Set.InjOn proj D.crossings := by
    rintro ⟨e1, e2, p1⟩ hp1 ⟨e1', e2', p2⟩ hp2 heq
    simp only [proj, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    obtain ⟨i1, j1, rfl⟩ := hedge_form e1 hp1.1
    obtain ⟨i2, j2, rfl⟩ := hedge_form e2 hp1.2.1
    obtain ⟨u1, hu10, hu11, hx1, hy1⟩ := hinner_eq i1 j1 p1 hp1.2.2.2.1
    obtain ⟨v1, hv10, hv11, hx2, hy2⟩ := hinner_eq i2 j2 p1 hp1.2.2.2.2
    obtain ⟨u2, hu20, hu21, hx1', hy1'⟩ := hinner_eq i1 j1 p2 hp2.2.2.2.1
    obtain ⟨v2, hv20, hv21, hx2', hy2'⟩ := hinner_eq i2 j2 p2 hp2.2.2.2.2
    have hne : i1 ≠ i2 ∧ j1 ≠ j2 := by
      constructor
      · intro hi; subst hi
        have hxi : ((i1.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hu : u1 = v1 := mul_right_cancel₀ hxi (hx1.symm.trans hx2)
        rw [hu] at hy1
        have hj : ((j1.val + 1 : ℕ) : ℝ) = ((j2.val + 1 : ℕ) : ℝ) :=
          mul_left_cancel₀ (by linarith : 1 - v1 ≠ 0) (hy1.symm.trans hy2)
        have : j1 = j2 := Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast hj))
        exact hp1.2.2.1 (by rw [this])
      · intro hj; subst hj
        have hyj : ((j1.val + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hu : 1 - u1 = 1 - v1 := mul_right_cancel₀ hyj (hy1.symm.trans hy2)
        have hu' : u1 = v1 := by linarith
        rw [hu'] at hx1
        have hi : ((i1.val + 1 : ℕ) : ℝ) = ((i2.val + 1 : ℕ) : ℝ) :=
          mul_left_cancel₀ (by linarith : v1 ≠ 0) (hx1.symm.trans hx2)
        have : i1 = i2 := Fin.ext (by exact_mod_cast Nat.succ.inj (by exact_mod_cast hi))
        exact hp1.2.2.1 (by rw [this])
    let x1 : ℝ := ((i1.val + 1 : ℕ) : ℝ)
    let x2 : ℝ := ((i2.val + 1 : ℕ) : ℝ)
    let y1 : ℝ := ((j1.val + 1 : ℕ) : ℝ)
    let y2 : ℝ := ((j2.val + 1 : ℕ) : ℝ)
    have hdet : x1 * y2 - x2 * y1 ≠ 0 := by
      intro h0
      have eq1 : u1 * x1 = v1 * x2 := hx1.symm.trans hx2
      have eq2 : (1 - u1) * y1 = (1 - v1) * y2 := hy1.symm.trans hy2
      have hmul : u1 * (x1 * y2 - x2 * y1) = x2 * (y2 - y1) := by
        linear_combination y2 * eq1 + x2 * eq2
      rw [h0, mul_zero] at hmul
      have hx2_ne : x2 ≠ 0 := by positivity
      have hy_eq : y2 - y1 = 0 := (mul_eq_zero.mp hmul.symm).resolve_left hx2_ne
      have : j1 = j2 := Fin.ext (by
        have : ((j2.val + 1 : ℕ) : ℝ) = ((j1.val + 1 : ℕ) : ℝ) := by linarith
        have : j2.val + 1 = j1.val + 1 := by exact_mod_cast this
        omega)
      exact hne.2 this
    have hu_eq : u1 = u2 := by
      have eq1x : u1 * x1 = v1 * x2 := hx1.symm.trans hx2
      have eq1y : (1 - u1) * y1 = (1 - v1) * y2 := hy1.symm.trans hy2
      have eq2x : u2 * x1 = v2 * x2 := hx1'.symm.trans hx2'
      have eq2y : (1 - u2) * y1 = (1 - v2) * y2 := hy1'.symm.trans hy2'
      have eq1 : u1 * (x1 * y2 - x2 * y1) = x2 * (y2 - y1) := by
        linear_combination y2 * eq1x + x2 * eq1y
      have eq2 : u2 * (x1 * y2 - x2 * y1) = x2 * (y2 - y1) := by
        linear_combination y2 * eq2x + x2 * eq2y
      exact mul_right_cancel₀ hdet (eq1.trans eq2.symm)
    have hp : p1 = p2 := by
      ext k; fin_cases k
      · change p1.ofLp 0 = p2.ofLp 0; rw [hx1, hx1', hu_eq]
      · change p1.ofLp 1 = p2.ofLp 1; rw [hy1, hy1', hu_eq]
    rw [hp]
  exact (Set.toFinite (proj '' D.crossings)).of_finite_image hproj_inj

lemma cr_ge_of_wt_ge {m n c : ℕ}
    (h : ∀ (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2), c ≤ wt A B) :
    c ≤ cr (completeBipartiteGraph (Fin m) (Fin n)) := by
  obtain ⟨D₀, hD₀⟩ := exists_good_drawing_Kmn m n
  have hne : {k | ∃ D : Drawing (completeBipartiteGraph (Fin m) (Fin n)),
      D.Good ∧ k = D.crossings.ncard / 2}.Nonempty := ⟨_, D₀, hD₀, rfl⟩
  obtain ⟨D, hD, hcr⟩ := Nat.sInf_mem hne
  change cr (completeBipartiteGraph (Fin m) (Fin n)) = D.crossings.ncard / 2 at hcr
  obtain ⟨A, B, hle⟩ := exists_wt_le_crossings_div_two D hD
  rw [hcr]
  exact le_trans (h A B) hle


end Topo

lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · left; rfl
  · right; rfl

lemma zmod2_two : (2 : ZMod 2) = 0 := rfl
lemma zmod2_four : (4 : ZMod 2) = 0 := rfl
lemma zmod2_nine : (9 : ZMod 2) = 1 := rfl
lemma zmod2_ten : (10 : ZMod 2) = 0 := rfl

def baseX {m n : ℕ} (i i' : Fin m) (j j' : Fin n) : ZMod 2 :=
  if i < i' then (if j < j' then 1 else 0) else (if j' < j then 1 else 0)

lemma baseX_swap_right {m n : ℕ} {i i' : Fin m} {j j' : Fin n} (hj : j ≠ j') :
    baseX i i' j j' + baseX i i' j' j = 1 := by
  unfold baseX
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · by_cases hi : i < i'
    · simp only [if_pos hi, if_pos hlt, if_neg (not_lt.mpr hlt.le), add_zero]
    · simp only [if_neg hi, if_neg (not_lt.mpr hlt.le), if_pos hlt, zero_add]
  · by_cases hi : i < i'
    · simp only [if_pos hi, if_neg (not_lt.mpr hgt.le), if_pos hgt, zero_add]
    · simp only [if_neg hi, if_pos hgt, if_neg (not_lt.mpr hgt.le), add_zero]

lemma baseX_K33 {m n : ℕ} {a0 a1 a2 : Fin m} {b0 b1 b2 : Fin n}
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2) :
    (baseX a0 a1 b0 b1 + baseX a0 a1 b1 b0 + baseX a0 a1 b0 b2 + baseX a0 a1 b2 b0 +
      baseX a0 a1 b1 b2 + baseX a0 a1 b2 b1) +
    (baseX a0 a2 b0 b1 + baseX a0 a2 b1 b0 + baseX a0 a2 b0 b2 + baseX a0 a2 b2 b0 +
      baseX a0 a2 b1 b2 + baseX a0 a2 b2 b1) +
    (baseX a1 a2 b0 b1 + baseX a1 a2 b1 b0 + baseX a1 a2 b0 b2 + baseX a1 a2 b2 b0 +
      baseX a1 a2 b1 b2 + baseX a1 a2 b2 b1) = 1 := by
  have h1 := baseX_swap_right (i := a0) (i' := a1) hb01
  have h2 := baseX_swap_right (i := a0) (i' := a1) hb02
  have h3 := baseX_swap_right (i := a0) (i' := a1) hb12
  have h4 := baseX_swap_right (i := a0) (i' := a2) hb01
  have h5 := baseX_swap_right (i := a0) (i' := a2) hb02
  have h6 := baseX_swap_right (i := a0) (i' := a2) hb12
  have h7 := baseX_swap_right (i := a1) (i' := a2) hb01
  have h8 := baseX_swap_right (i := a1) (i' := a2) hb02
  have h9 := baseX_swap_right (i := a1) (i' := a2) hb12
  linear_combination h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 + zmod2_nine

lemma K33_odd {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2)
    {a0 a1 a2 : Fin m} {b0 b1 b2 : Fin n}
    (hb01 : b0 ≠ b1) (hb02 : b0 ≠ b2) (hb12 : b1 ≠ b2) :
    (X A B a0 a1 b0 b1 + X A B a0 a1 b1 b0 + X A B a0 a1 b0 b2 + X A B a0 a1 b2 b0 +
      X A B a0 a1 b1 b2 + X A B a0 a1 b2 b1) +
    (X A B a0 a2 b0 b1 + X A B a0 a2 b1 b0 + X A B a0 a2 b0 b2 + X A B a0 a2 b2 b0 +
      X A B a0 a2 b1 b2 + X A B a0 a2 b2 b1) +
    (X A B a1 a2 b0 b1 + X A B a1 a2 b1 b0 + X A B a1 a2 b0 b2 + X A B a1 a2 b2 b0 +
      X A B a1 a2 b1 b2 + X A B a1 a2 b2 b1) = 1 := by
  have hb := baseX_K33 (a0 := a0) (a1 := a1) (a2 := a2) hb01 hb02 hb12
  unfold X
  change (baseX a0 a1 b0 b1 + A a0 b0 a1 + A a1 b1 a0 + B a0 b0 b1 + B a1 b1 b0 +
      (baseX a0 a1 b1 b0 + A a0 b1 a1 + A a1 b0 a0 + B a0 b1 b0 + B a1 b0 b1) +
      (baseX a0 a1 b0 b2 + A a0 b0 a1 + A a1 b2 a0 + B a0 b0 b2 + B a1 b2 b0) +
      (baseX a0 a1 b2 b0 + A a0 b2 a1 + A a1 b0 a0 + B a0 b2 b0 + B a1 b0 b2) +
      (baseX a0 a1 b1 b2 + A a0 b1 a1 + A a1 b2 a0 + B a0 b1 b2 + B a1 b2 b1) +
      (baseX a0 a1 b2 b1 + A a0 b2 a1 + A a1 b1 a0 + B a0 b2 b1 + B a1 b1 b2)) +
    (baseX a0 a2 b0 b1 + A a0 b0 a2 + A a2 b1 a0 + B a0 b0 b1 + B a2 b1 b0 +
      (baseX a0 a2 b1 b0 + A a0 b1 a2 + A a2 b0 a0 + B a0 b1 b0 + B a2 b0 b1) +
      (baseX a0 a2 b0 b2 + A a0 b0 a2 + A a2 b2 a0 + B a0 b0 b2 + B a2 b2 b0) +
      (baseX a0 a2 b2 b0 + A a0 b2 a2 + A a2 b0 a0 + B a0 b2 b0 + B a2 b0 b2) +
      (baseX a0 a2 b1 b2 + A a0 b1 a2 + A a2 b2 a0 + B a0 b1 b2 + B a2 b2 b1) +
      (baseX a0 a2 b2 b1 + A a0 b2 a2 + A a2 b1 a0 + B a0 b2 b1 + B a2 b1 b2)) +
    (baseX a1 a2 b0 b1 + A a1 b0 a2 + A a2 b1 a1 + B a1 b0 b1 + B a2 b1 b0 +
      (baseX a1 a2 b1 b0 + A a1 b1 a2 + A a2 b0 a1 + B a1 b1 b0 + B a2 b0 b1) +
      (baseX a1 a2 b0 b2 + A a1 b0 a2 + A a2 b2 a1 + B a1 b0 b2 + B a2 b2 b0) +
      (baseX a1 a2 b2 b0 + A a1 b2 a2 + A a2 b0 a1 + B a1 b2 b0 + B a2 b0 b2) +
      (baseX a1 a2 b1 b2 + A a1 b1 a2 + A a2 b2 a1 + B a1 b1 b2 + B a2 b2 b1) +
      (baseX a1 a2 b2 b1 + A a1 b2 a2 + A a2 b1 a1 + B a1 b2 b1 + B a2 b1 b2)) = 1
  calc _ = ((baseX a0 a1 b0 b1 + baseX a0 a1 b1 b0 + baseX a0 a1 b0 b2 + baseX a0 a1 b2 b0 +
            baseX a0 a1 b1 b2 + baseX a0 a1 b2 b1) +
           (baseX a0 a2 b0 b1 + baseX a0 a2 b1 b0 + baseX a0 a2 b0 b2 + baseX a0 a2 b2 b0 +
            baseX a0 a2 b1 b2 + baseX a0 a2 b2 b1) +
           (baseX a1 a2 b0 b1 + baseX a1 a2 b1 b0 + baseX a1 a2 b0 b2 + baseX a1 a2 b2 b0 +
            baseX a1 a2 b1 b2 + baseX a1 a2 b2 b1)) +
          2 * (A a0 b0 a1 + A a0 b1 a1 + A a0 b2 a1 + A a1 b0 a0 + A a1 b1 a0 + A a1 b2 a0 +
               A a0 b0 a2 + A a0 b1 a2 + A a0 b2 a2 + A a2 b0 a0 + A a2 b1 a0 + A a2 b2 a0 +
               A a1 b0 a2 + A a1 b1 a2 + A a1 b2 a2 + A a2 b0 a1 + A a2 b1 a1 + A a2 b2 a1 +
               B a0 b0 b1 + B a0 b1 b0 + B a0 b0 b2 + B a0 b2 b0 + B a0 b1 b2 + B a0 b2 b1 +
               B a1 b0 b1 + B a1 b1 b0 + B a1 b0 b2 + B a1 b2 b0 + B a1 b1 b2 + B a1 b2 b1 +
               B a2 b0 b1 + B a2 b1 b0 + B a2 b0 b2 + B a2 b2 b0 + B a2 b1 b2 + B a2 b2 b1) := by ring
    _ = 1 := by rw [hb, zmod2_two, zero_mul, add_zero]

lemma baseX_C4_sum {m n : ℕ} {a a' : Fin m} {b0 b1 b2 b3 : Fin n}
    (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3) (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) :
    baseX a a' b0 b2 + baseX a a' b0 b3 + baseX a a' b1 b2 + baseX a a' b1 b3 =
    (if b0 < b2 then 1 else 0) + (if b0 < b3 then 1 else 0) +
    (if b1 < b2 then 1 else 0) + (if b1 < b3 then 1 else 0) := by
  unfold baseX
  by_cases h : a < a'
  · rw [if_pos h, if_pos h, if_pos h, if_pos h]
  · rw [if_neg h, if_neg h, if_neg h, if_neg h]
    have sw : ∀ x y : Fin n, x ≠ y → (if y < x then (1 : ZMod 2) else 0) =
        1 + (if x < y then 1 else 0) := by
      intro x y hxy
      rcases lt_or_gt_of_ne hxy with hlt | hgt
      · rw [if_neg (not_lt.mpr hlt.le), if_pos hlt]; rfl
      · rw [if_pos hgt, if_neg (not_lt.mpr hgt.le)]; rfl
    rw [sw b0 b2 hb02, sw b0 b3 hb03, sw b1 b2 hb12, sw b1 b3 hb13]
    linear_combination zmod2_four

lemma C4_disjoint_even {m n : ℕ} (A : Fin m → Fin n → Fin m → ZMod 2)
    (B : Fin m → Fin n → Fin n → ZMod 2)
    {a0 a1 a2 a3 : Fin m} {b0 b1 b2 b3 : Fin n}
    (hb02 : b0 ≠ b2) (hb03 : b0 ≠ b3) (hb12 : b1 ≠ b2) (hb13 : b1 ≠ b3) :
    (X A B a0 a2 b0 b2 + X A B a0 a2 b0 b3 + X A B a0 a2 b1 b2 + X A B a0 a2 b1 b3) +
    (X A B a0 a3 b0 b2 + X A B a0 a3 b0 b3 + X A B a0 a3 b1 b2 + X A B a0 a3 b1 b3) +
    (X A B a1 a2 b0 b2 + X A B a1 a2 b0 b3 + X A B a1 a2 b1 b2 + X A B a1 a2 b1 b3) +
    (X A B a1 a3 b0 b2 + X A B a1 a3 b0 b3 + X A B a1 a3 b1 b2 + X A B a1 a3 b1 b3) = 0 := by
  have h1 := baseX_C4_sum (a := a0) (a' := a2) hb02 hb03 hb12 hb13
  have h2 := baseX_C4_sum (a := a0) (a' := a3) hb02 hb03 hb12 hb13
  have h3 := baseX_C4_sum (a := a1) (a' := a2) hb02 hb03 hb12 hb13
  have h4 := baseX_C4_sum (a := a1) (a' := a3) hb02 hb03 hb12 hb13
  unfold X
  change (baseX a0 a2 b0 b2 + A a0 b0 a2 + A a2 b2 a0 + B a0 b0 b2 + B a2 b2 b0 +
      (baseX a0 a2 b0 b3 + A a0 b0 a2 + A a2 b3 a0 + B a0 b0 b3 + B a2 b3 b0) +
      (baseX a0 a2 b1 b2 + A a0 b1 a2 + A a2 b2 a0 + B a0 b1 b2 + B a2 b2 b1) +
      (baseX a0 a2 b1 b3 + A a0 b1 a2 + A a2 b3 a0 + B a0 b1 b3 + B a2 b3 b1)) +
    (baseX a0 a3 b0 b2 + A a0 b0 a3 + A a3 b2 a0 + B a0 b0 b2 + B a3 b2 b0 +
      (baseX a0 a3 b0 b3 + A a0 b0 a3 + A a3 b3 a0 + B a0 b0 b3 + B a3 b3 b0) +
      (baseX a0 a3 b1 b2 + A a0 b1 a3 + A a3 b2 a0 + B a0 b1 b2 + B a3 b2 b1) +
      (baseX a0 a3 b1 b3 + A a0 b1 a3 + A a3 b3 a0 + B a0 b1 b3 + B a3 b3 b1)) +
    (baseX a1 a2 b0 b2 + A a1 b0 a2 + A a2 b2 a1 + B a1 b0 b2 + B a2 b2 b0 +
      (baseX a1 a2 b0 b3 + A a1 b0 a2 + A a2 b3 a1 + B a1 b0 b3 + B a2 b3 b0) +
      (baseX a1 a2 b1 b2 + A a1 b1 a2 + A a2 b2 a1 + B a1 b1 b2 + B a2 b2 b1) +
      (baseX a1 a2 b1 b3 + A a1 b1 a2 + A a2 b3 a1 + B a1 b1 b3 + B a2 b3 b1)) +
    (baseX a1 a3 b0 b2 + A a1 b0 a3 + A a3 b2 a1 + B a1 b0 b2 + B a3 b2 b0 +
      (baseX a1 a3 b0 b3 + A a1 b0 a3 + A a3 b3 a1 + B a1 b0 b3 + B a3 b3 b0) +
      (baseX a1 a3 b1 b2 + A a1 b1 a3 + A a3 b2 a1 + B a1 b1 b2 + B a3 b2 b1) +
      (baseX a1 a3 b1 b3 + A a1 b1 a3 + A a3 b3 a1 + B a1 b1 b3 + B a3 b3 b1)) = 0
  calc _ = ((baseX a0 a2 b0 b2 + baseX a0 a2 b0 b3 + baseX a0 a2 b1 b2 + baseX a0 a2 b1 b3) +
            (baseX a0 a3 b0 b2 + baseX a0 a3 b0 b3 + baseX a0 a3 b1 b2 + baseX a0 a3 b1 b3) +
            (baseX a1 a2 b0 b2 + baseX a1 a2 b0 b3 + baseX a1 a2 b1 b2 + baseX a1 a2 b1 b3) +
            (baseX a1 a3 b0 b2 + baseX a1 a3 b0 b3 + baseX a1 a3 b1 b2 + baseX a1 a3 b1 b3)) +
          2 * (A a0 b0 a2 + A a0 b1 a2 + A a2 b2 a0 + A a2 b3 a0 +
               A a0 b0 a3 + A a0 b1 a3 + A a3 b2 a0 + A a3 b3 a0 +
               A a1 b0 a2 + A a1 b1 a2 + A a2 b2 a1 + A a2 b3 a1 +
               A a1 b0 a3 + A a1 b1 a3 + A a3 b2 a1 + A a3 b3 a1 +
               B a0 b0 b2 + B a0 b0 b3 + B a0 b1 b2 + B a0 b1 b3 +
               B a1 b0 b2 + B a1 b0 b3 + B a1 b1 b2 + B a1 b1 b3 +
               B a2 b2 b0 + B a2 b3 b0 + B a2 b2 b1 + B a2 b3 b1 +
               B a3 b2 b0 + B a3 b3 b0 + B a3 b2 b1 + B a3 b3 b1) := by ring
    _ = 0 := by
      rw [h1, h2, h3, h4, zmod2_two, zero_mul, add_zero]
      calc _ = 4 * ((if b0 < b2 then (1 : ZMod 2) else 0) + (if b0 < b3 then 1 else 0) +
                    (if b1 < b2 then 1 else 0) + (if b1 < b3 then 1 else 0)) := by ring
        _ = 0 := by rw [zmod2_four, zero_mul]

/-- Pairwise crossing count between two right-side vertices `u, v` for `m = 5`. -/
def pairC {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) : ℕ :=
  ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p =>
    p.1 ≠ p.2 ∧ X A B p.1 p.2 u v = 1).card

lemma pairC_comm {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) : pairC A B u v = pairC A B v u := by
  unfold pairC
  refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1.symm, (X_symm A B hp.1).trans hp.2⟩
  · intro p1 _ p2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext h.2 h.1
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    refine ⟨(q.2, q.1), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hq.1.symm, (X_symm A B hq.1).trans hq.2⟩

lemma two_mul_wt_eq_sum_pairC {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2) :
    2 * wt A B = ∑ u : Fin n, ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v := by
  have hL : 2 * wt A B =
      ((Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))).filter fun q =>
        q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1).card := by
    let S_lt := (Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))).filter fun q =>
      q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1
    let S_gt := (Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))).filter fun q =>
      q.1.2 < q.1.1 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1
    have hunion : S_lt ∪ S_gt =
        (Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))).filter fun q =>
          q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1 := by
      ext q
      simp only [S_lt, S_gt, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
        · exact ⟨h1.ne, h2, h3⟩
        · exact ⟨h1.ne.symm, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · left; exact ⟨hlt, h2, h3⟩
        · right; exact ⟨hgt, h2, h3⟩
    have hdisj : Disjoint S_lt S_gt := by
      rw [Finset.disjoint_left]
      intro q h1 h2
      simp only [S_lt, S_gt, Finset.mem_filter] at h1 h2
      omega
    have hgt_eq : S_gt.card = S_lt.card := by
      refine Finset.card_bij (fun q _ => ((q.1.2, q.1.1), (q.2.2, q.2.1))) ?_ ?_ ?_
      · intro q hq
        simp only [S_gt, S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact ⟨hq.1, hq.2.1.symm, (X_symm A B hq.1.ne.symm).trans hq.2.2⟩
      · intro q1 _ q2 _ h
        simp only [Prod.mk.injEq] at h
        exact Prod.ext (Prod.ext h.1.2 h.1.1) (Prod.ext h.2.2 h.2.1)
      · intro q hq
        simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and] at hq
        refine ⟨((q.1.2, q.1.1), (q.2.2, q.2.1)), ?_, rfl⟩
        simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hq.1, hq.2.1.symm, (X_symm A B hq.1.ne).trans hq.2.2⟩
    rw [← hunion, Finset.card_union_of_disjoint hdisj, hgt_eq]
    change 2 * S_lt.card = S_lt.card + S_lt.card
    omega
  rw [hL]
  have hR : (∑ u : Fin n, ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v) =
      ∑ u : Fin n, ∑ v : Fin n, if u ≠ v then pairC A B u v else 0 := by
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : u = v <;> simp [h, ne_comm]
  rw [hR]
  simp only [pairC, Finset.card_filter]
  rw [show (Finset.univ : Finset ((Fin 5 × Fin 5) × (Fin n × Fin n))) =
      (Finset.univ : Finset (Fin 5 × Fin 5)) ×ˢ (Finset.univ : Finset (Fin n × Fin n)) from rfl]
  rw [Finset.sum_product_right]
  rw [show (Finset.univ : Finset (Fin n × Fin n)) =
      (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ : Finset (Fin n)) from rfl]
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ => ?_
  refine Finset.sum_congr rfl fun v _ => ?_
  by_cases huv : u ≠ v
  · rw [if_pos huv]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [huv]
  · rw [if_neg huv]
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [huv]

/-- Kleitman's parity theorem for `K_{5, n}`: `(pairC u v : ZMod 2) = f u + f v`. -/
lemma K5_pairC_parity {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2) :
    ∃ f : Fin n → ZMod 2, ∀ u v : Fin n, u ≠ v → (pairC A B u v : ZMod 2) = f u + f v := by
  let f : Fin n → ZMod 2 := fun u =>
    ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2), A p.1 u p.2
  refine ⟨f, fun u v _ => ?_⟩
  have hcast : (pairC A B u v : ZMod 2) =
      ∑ p ∈ (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2),
        X A B p.1 p.2 u v := by
    unfold pairC
    rw [Finset.card_filter, Nat.cast_sum]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hne : p.1 ≠ p.2
    · rw [if_pos hne]
      rcases zmod2_eq_zero_or_one (X A B p.1 p.2 u v) with h0 | h1
      · simp [hne, h0]
      · simp [hne, h1]
    · simp [hne]
  rw [hcast]
  let P5 := (Finset.univ : Finset (Fin 5 × Fin 5)).filter (fun p => p.1 ≠ p.2)
  have hsplit : ∑ p ∈ P5, X A B p.1 p.2 u v =
      (∑ p ∈ P5, baseX p.1 p.2 u v) +
      (∑ p ∈ P5, A p.1 u p.2) +
      (∑ p ∈ P5, A p.2 v p.1) +
      (∑ p ∈ P5, B p.1 u v) +
      (∑ p ∈ P5, B p.2 v u) := by
    simp only [X, baseX, Finset.sum_add_distrib]
  rw [hsplit]
  have hbase : ∑ p ∈ P5, baseX p.1 p.2 u v = 0 := by
    have hlt_gt : P5 = (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2) ∪
        (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.2 < p.1) := by
      ext p; simp only [P5, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ne_iff_lt_or_gt
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2)
        (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.2 < p.1) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
    rw [hlt_gt, Finset.sum_union hdisj]
    have hc1 : (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2).card = 10 := by
      have h := OMA.R_wp_turan_s_brick_factory_problem_R1.card_lt_pairs 0 5
      have heq : (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.1 < p.2).card =
          ((Finset.Ico 0 5 ×ˢ Finset.Ico 0 5).filter fun p => p.1 < p.2).card := by
        refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
        · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp [hp]
        · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq
          exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
        · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hq
          refine ⟨(⟨q.1, hq.1.1.2⟩, ⟨q.2, hq.1.2.2⟩), ?_, rfl⟩
          simp [hq.2]
      rw [heq, h]; rfl
    have hc2 : (Finset.univ.filter fun p : Fin 5 × Fin 5 => p.2 < p.1).card = 10 := by
      rw [← hc1]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp at hp ⊢; exact hp
      · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro q hq; simp at hq; exact ⟨(q.2, q.1), by simp [hq], rfl⟩
    have hs1 : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2), baseX p.1 p.2 u v =
        (10 : ZMod 2) * (if u < v then 1 else 0) := by
      have : ∀ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.1 < p.2),
          baseX p.1 p.2 u v = if u < v then 1 else 0 := by
        intro p hp; simp only [Finset.mem_filter] at hp; simp [baseX, hp.2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc1, nsmul_eq_mul]; rfl
    have hs2 : ∑ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.2 < p.1), baseX p.1 p.2 u v =
        (10 : ZMod 2) * (if v < u then 1 else 0) := by
      have : ∀ p ∈ Finset.univ.filter (fun p : Fin 5 × Fin 5 => p.2 < p.1),
          baseX p.1 p.2 u v = if v < u then 1 else 0 := by
        intro p hp; simp only [Finset.mem_filter] at hp
        simp [baseX, not_lt.mpr hp.2.le]
      rw [Finset.sum_congr rfl this, Finset.sum_const, hc2, nsmul_eq_mul]; rfl
    rw [hs1, hs2, zmod2_ten, zero_mul, zero_mul, add_zero]
  have hA2 : ∑ p ∈ P5, A p.2 v p.1 = f v := by
    dsimp only [f]
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [P5, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.symm
    · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro q hq; refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [P5, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢; exact hq.symm
    · intro _ _; rfl
  have hB1 : ∑ p ∈ P5, B p.1 u v = 0 := by
    have : ∑ p ∈ P5, B p.1 u v = ∑ i : Fin 5, ∑ j ∈ Finset.univ.filter (fun j : Fin 5 => i ≠ j), B i u v := by
      rw [Finset.sum_filter]
      rw [show (Finset.univ : Finset (Fin 5 × Fin 5)) = Finset.univ ×ˢ Finset.univ from rfl,
          Finset.sum_product]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_filter]
    rw [this]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hc : (Finset.univ.filter (fun j : Fin 5 => i ≠ j)).card = 4 := by
      have hcomp : Finset.univ.filter (fun j : Fin 5 => i ≠ j) = Finset.univ.erase i := by
        ext j; simp [ne_comm]
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hc, nsmul_eq_mul]
    rw [show (4 : ℕ) = (4 : ZMod 2) from rfl, zmod2_four, zero_mul]
  have hB2 : ∑ p ∈ P5, B p.2 v u = 0 := by
    have : ∑ p ∈ P5, B p.2 v u = ∑ j : Fin 5, ∑ i ∈ Finset.univ.filter (fun i : Fin 5 => i ≠ j), B j v u := by
      rw [Finset.sum_filter]
      rw [show (Finset.univ : Finset (Fin 5 × Fin 5)) = Finset.univ ×ˢ Finset.univ from rfl,
          Finset.sum_product_right]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_filter]
    rw [this]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hc : (Finset.univ.filter (fun i : Fin 5 => i ≠ j)).card = 4 := by
      have hcomp : Finset.univ.filter (fun i : Fin 5 => i ≠ j) = Finset.univ.erase j := by
        ext i; simp
      rw [hcomp, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
    rw [Finset.sum_const, hc, nsmul_eq_mul]
    rw [show (4 : ℕ) = (4 : ZMod 2) from rfl, zmod2_four, zero_mul]
  rw [hbase, hA2, hB1, hB2]
  change 0 + f u + f v + 0 + 0 = f u + f v
  ring

/-- Restriction of `(A, B)` by deleting one vertex on the right (`Fin (n+1) → Fin n`). -/
def dropRightA {m n : ℕ} (k : Fin (n + 1)) (A : Fin m → Fin (n + 1) → Fin m → ZMod 2) :
    Fin m → Fin n → Fin m → ZMod 2 :=
  fun i j i' => A i (k.succAbove j) i'

def dropRightB {m n : ℕ} (k : Fin (n + 1)) (B : Fin m → Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    Fin m → Fin n → Fin n → ZMod 2 :=
  fun i j j' => B i (k.succAbove j) (k.succAbove j')

lemma X_dropRight {m n : ℕ} (k : Fin (n + 1))
    (A : Fin m → Fin (n + 1) → Fin m → ZMod 2) (B : Fin m → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (i i' : Fin m) (j j' : Fin n) :
    X (dropRightA k A) (dropRightB k B) i i' j j' = X A B i i' (k.succAbove j) (k.succAbove j') := by
  unfold X dropRightA dropRightB
  have hlt1 : (j < j') ↔ (k.succAbove j < k.succAbove j') := Fin.succAbove_lt_succAbove_iff.symm
  have hlt2 : (j' < j) ↔ (k.succAbove j' < k.succAbove j) := Fin.succAbove_lt_succAbove_iff.symm
  simp only [hlt1, hlt2]

lemma sum_wt_dropRight {m n : ℕ} (hn : 2 ≤ n)
    (A : Fin m → Fin (n + 1) → Fin m → ZMod 2) (B : Fin m → Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    ∑ k : Fin (n + 1), wt (dropRightA k A) (dropRightB k B) = (n - 1) * wt A B := by
  have hterm : ∀ k : Fin (n + 1),
      wt (dropRightA k A) (dropRightB k B) =
      ((Finset.univ : Finset ((Fin m × Fin m) × (Fin (n + 1) × Fin (n + 1)))).filter fun q =>
        q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1 ∧
        q.2.1 ≠ k ∧ q.2.2 ≠ k).card := by
    intro k
    unfold wt
    refine Finset.card_bij (fun q _ => (q.1, (k.succAbove q.2.1, k.succAbove q.2.2))) ?_ ?_ ?_
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      refine ⟨hq.1, (Fin.succAbove_right_injective).ne hq.2.1, ?_,
        Fin.succAbove_ne k q.2.1, Fin.succAbove_ne k q.2.2⟩
      rw [← X_dropRight]; exact hq.2.2
    · intro q1 _ q2 _ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.1 (Prod.ext (Fin.succAbove_right_injective h.2.1) (Fin.succAbove_right_injective h.2.2))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      obtain ⟨j1, hj1⟩ := Fin.exists_succAbove_eq hq.2.2.2.1
      obtain ⟨j2, hj2⟩ := Fin.exists_succAbove_eq hq.2.2.2.2
      refine ⟨(q.1, (j1, j2)), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨hq.1, fun h => hq.2.1 (by rw [← hj1, ← hj2, h]), ?_⟩
        rw [X_dropRight, hj1, hj2]; exact hq.2.2.1
      · exact Prod.ext rfl (Prod.ext hj1 hj2)
  simp_rw [hterm, Finset.card_filter]
  rw [Finset.sum_comm]
  unfold wt
  rw [Finset.card_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases hq : q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1
  · rw [if_pos hq, mul_one]
    have : (∑ k : Fin (n + 1), if q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
        X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1 ∧ q.2.1 ≠ k ∧ q.2.2 ≠ k then 1 else 0) =
        (Finset.univ.filter fun k : Fin (n + 1) => k ≠ q.2.1 ∧ k ≠ q.2.2).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : k ≠ q.2.1 <;> by_cases h2 : k ≠ q.2.2 <;> simp [hq, h1, h2, ne_comm]
    rw [this]
    have hcomp : Finset.univ.filter (fun k : Fin (n + 1) => k ≠ q.2.1 ∧ k ≠ q.2.2) =
        (Finset.univ : Finset (Fin (n + 1))) \ {q.2.1, q.2.2} := by
      ext k; simp
    rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hq.2.1]
    omega
  · rw [if_neg hq, mul_zero]
    refine Finset.sum_eq_zero fun k _ => ?_
    have : ¬ (q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1 ∧
        q.2.1 ≠ k ∧ q.2.2 ≠ k) := fun h => hq ⟨h.1, h.2.1, h.2.2.1⟩
    rw [if_neg this]

lemma wt_double_count_right {m n L : ℕ} (hn : 2 ≤ n)
    (hL : ∀ (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2), L ≤ wt A B)
    (A : Fin m → Fin (n + 1) → Fin m → ZMod 2) (B : Fin m → Fin (n + 1) → Fin (n + 1) → ZMod 2) :
    (n + 1) * L ≤ (n - 1) * wt A B := by
  calc (n + 1) * L = ∑ _k : Fin (n + 1), L := by simp
    _ ≤ ∑ k : Fin (n + 1), wt (dropRightA k A) (dropRightB k B) :=
        Finset.sum_le_sum fun k _ => hL _ _
    _ = (n - 1) * wt A B := sum_wt_dropRight hn A B

lemma wt_comm {m n : ℕ}
    (A : Fin m → Fin n → Fin m → ZMod 2) (B : Fin m → Fin n → Fin n → ZMod 2) :
    wt A B = wt (fun j i j' => B i j j') (fun j i i' => A i j i') := by
  let A' : Fin n → Fin m → Fin n → ZMod 2 := fun j i j' => B i j j'
  let B' : Fin n → Fin m → Fin m → ZMod 2 := fun j i i' => A i j i'
  have hX : ∀ (i i' : Fin m) (j j' : Fin n), i ≠ i' → j ≠ j' →
      X A B i i' j j' = X A' B' j j' i i' := by
    intro i i' j j' hi hj
    unfold X A' B'
    rcases lt_or_gt_of_ne hi with hi1 | hi2 <;> rcases lt_or_gt_of_ne hj with hj1 | hj2
    · rw [if_pos hi1, if_pos hj1, if_pos hj1, if_pos hi1]; ring
    · rw [if_pos hi1, if_neg (not_lt.mpr hj2.le), if_neg (not_lt.mpr hj2.le), if_neg (not_lt.mpr hi1.le)]; ring
    · rw [if_neg (not_lt.mpr hi2.le), if_neg (not_lt.mpr hj1.le), if_pos hj1, if_neg (not_lt.mpr hi2.le)]; ring
    · rw [if_neg (not_lt.mpr hi2.le), if_pos hj2, if_neg (not_lt.mpr hj2.le), if_pos hi2]; ring
  change wt A B = wt A' B'
  unfold wt
  refine Finset.card_bij
    (fun q _ => if q.2.1 < q.2.2 then ((q.2.1, q.2.2), (q.1.1, q.1.2))
                else ((q.2.2, q.2.1), (q.1.2, q.1.1))) ?_ ?_ ?_
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases lt_or_gt_of_ne hq.2.1 with hlt | hgt
    · simp only [if_pos hlt, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, hq.1.ne, (hX _ _ _ _ hq.1.ne hlt.ne).symm.trans hq.2.2⟩
    · simp only [if_neg (not_lt.mpr hgt.le), Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hgt, hq.1.ne.symm, ?_⟩
      exact (X_symm A' B' hgt.ne.symm).trans ((hX _ _ _ _ hq.1.ne hgt.ne.symm).symm.trans hq.2.2)
  · intro q1 h1 q2 h2 heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    split_ifs at heq with c1 c2 c2
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Prod.ext heq.2.1 heq.2.2) (Prod.ext heq.1.1 heq.1.2)
    · simp only [Prod.mk.injEq] at heq
      exfalso; have := h1.1; have := h2.1; omega
    · simp only [Prod.mk.injEq] at heq
      exfalso; have := h1.1; have := h2.1; omega
    · simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Prod.ext heq.2.2 heq.2.1) (Prod.ext heq.1.2 heq.1.1)
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rcases lt_or_gt_of_ne hq.2.1 with hlt | hgt
    · refine ⟨((q.2.1, q.2.2), (q.1.1, q.1.2)), ?_, by simp [hq.1]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hlt, hq.1.ne, (hX _ _ _ _ hlt.ne hq.1.ne).trans hq.2.2⟩
    · refine ⟨((q.2.2, q.2.1), (q.1.2, q.1.1)), ?_, by simp [not_lt.mpr hq.1.le]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨hgt, hq.1.ne.symm, ?_⟩
      exact (hX _ _ _ _ hgt.ne hq.1.ne.symm).trans ((X_symm A' B' hq.1.ne).trans hq.2.2)

lemma wt_K33_ge_one
    (A : Fin 3 → Fin 3 → Fin 3 → ZMod 2) (B : Fin 3 → Fin 3 → Fin 3 → ZMod 2) :
    1 ≤ wt A B := by
  by_contra hlt
  have h0 : wt A B = 0 := by omega
  unfold wt at h0
  rw [Finset.card_eq_zero] at h0
  have hall : ∀ (i i' : Fin 3) (j j' : Fin 3), i < i' → j ≠ j' → X A B i i' j j' = 0 := by
    intro i i' j j' hi hj
    rcases zmod2_eq_zero_or_one (X A B i i' j j') with hz | h1
    · exact hz
    · exfalso
      have hmem : ((i, i'), (j, j')) ∈ (Finset.univ.filter fun q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
          q.1.1 < q.1.2 ∧ q.2.1 ≠ q.2.2 ∧ X A B q.1.1 q.1.2 q.2.1 q.2.2 = 1) := by
        simp [hi, hj, h1]
      rw [h0] at hmem; exact Finset.notMem_empty _ hmem
  have h01 : (0 : Fin 3) < 1 := by omega
  have h02 : (0 : Fin 3) < 2 := by omega
  have h12 : (1 : Fin 3) < 2 := by omega
  have hk := K33_odd A B (a0 := (0 : Fin 3)) (a1 := 1) (a2 := 2)
    (b0 := (0 : Fin 3)) (b1 := 1) (b2 := 2) h01.ne h02.ne h12.ne
  rw [hall 0 1 0 1 h01 h01.ne, hall 0 1 1 0 h01 h01.ne.symm,
      hall 0 1 0 2 h01 h02.ne, hall 0 1 2 0 h01 h02.ne.symm,
      hall 0 1 1 2 h01 h12.ne, hall 0 1 2 1 h01 h12.ne.symm,
      hall 0 2 0 1 h02 h01.ne, hall 0 2 1 0 h02 h01.ne.symm,
      hall 0 2 0 2 h02 h02.ne, hall 0 2 2 0 h02 h02.ne.symm,
      hall 0 2 1 2 h02 h12.ne, hall 0 2 2 1 h02 h12.ne.symm,
      hall 1 2 0 1 h12 h01.ne, hall 1 2 1 0 h12 h01.ne.symm,
      hall 1 2 0 2 h12 h02.ne, hall 1 2 2 0 h12 h02.ne.symm,
      hall 1 2 1 2 h12 h12.ne, hall 1 2 2 1 h12 h12.ne.symm] at hk
  norm_num at hk

lemma wt_K34_ge_two
    (A : Fin 3 → Fin 4 → Fin 3 → ZMod 2) (B : Fin 3 → Fin 4 → Fin 4 → ZMod 2) :
    2 ≤ wt A B := by
  have h := wt_double_count_right (m := 3) (n := 3) (L := 1) (by omega) wt_K33_ge_one A B
  omega

lemma wt_K35_ge_four
    (A : Fin 3 → Fin 5 → Fin 3 → ZMod 2) (B : Fin 3 → Fin 5 → Fin 5 → ZMod 2) :
    4 ≤ wt A B := by
  have h := wt_double_count_right (m := 3) (n := 4) (L := 2) (by omega) wt_K34_ge_two A B
  omega

lemma wt_K53_ge_four
    (A : Fin 5 → Fin 3 → Fin 5 → ZMod 2) (B : Fin 5 → Fin 3 → Fin 3 → ZMod 2) :
    4 ≤ wt A B := by
  rw [wt_comm]
  exact wt_K35_ge_four _ _


/-- The 10 edges of `K_5` as non-diagonal elements of `Sym2 (Fin 5)`. -/
def E5 : Finset (Sym2 (Fin 5)) :=
  Finset.univ.filter fun e => ¬ e.IsDiag

lemma card_E5 : E5.card = 10 := by
  have hbij : E5.card = ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2).card := by
    symm
    refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [E5, Sym2.mk_isDiag_iff, hp.ne]
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso; omega
    · intro e he
      simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and] at he
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mk_isDiag_iff] at he
        rcases lt_or_gt_of_ne he with hlt | hgt
        · exact ⟨(a, b), by simp [hlt], rfl⟩
        · exact ⟨(b, a), by simp [hgt], Sym2.eq_swap⟩
  rw [hbij]
  have h := OMA.R_wp_turan_s_brick_factory_problem_R1.card_lt_pairs 0 5
  have heq : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2).card =
      ((Finset.Ico 0 5 ×ˢ Finset.Ico 0 5).filter fun p => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.1.val, p.2.val)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [hp]
    · intro p1 _ p2 _ heq; simp only [Prod.mk.injEq] at heq
      exact Prod.ext (Fin.ext heq.1) (Fin.ext heq.2)
    · intro q hq; simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at hq
      refine ⟨(⟨q.1, hq.1.1.2⟩, ⟨q.2, hq.1.2.2⟩), ?_, rfl⟩
      simp [hq.2]
  rw [heq, h]; rfl

lemma mem_E5_pair {a b : Fin 5} (hab : a ≠ b) : s(a, b) ∈ E5 := by
  simp [E5, Sym2.mk_isDiag_iff, hab]

def supp5 (h : Sym2 (Fin 5) → ZMod 2) : Finset (Sym2 (Fin 5)) :=
  E5.filter fun e => h e = 1

lemma even_triSum_is_cut (h : Sym2 (Fin 5) → ZMod 2)
    (htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → h s(a, b) + h s(b, c) + h s(a, c) = 0) :
    ∃ c : Fin 5 → ZMod 2, ∀ a b : Fin 5, a ≠ b → h s(a, b) = c a + c b := by
  let c : Fin 5 → ZMod 2 := fun x => if x = 0 then 0 else h s(0, x)
  refine ⟨c, fun a b hab => ?_⟩
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := hab.symm
    simp [c, hb]
  · by_cases hb : b = 0
    · subst hb
      simp [c, ha, Sym2.eq_swap]
    · have ht := htri 0 a b (Ne.symm ha) (Ne.symm hb) hab
      simp only [c, if_neg ha, if_neg hb]
      linear_combination ht - zmod2_two * (h s(0, a) + h s(0, b))

lemma card_cut_E5 (c : Fin 5 → ZMod 2) :
    (E5.filter fun e => e.lift ⟨fun a b => c a + c b, fun a b => add_comm _ _⟩ = 1).card =
      (Finset.univ.filter fun x : Fin 5 => c x = 0).card *
      (Finset.univ.filter fun x : Fin 5 => c x = 1).card := by
  rw [← Finset.card_product]
  symm
  refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hne : p.1 ≠ p.2 := by intro h; rw [h, hp.2] at hp; exact one_ne_zero hp.1
    simp only [Finset.mem_filter, mem_E5_pair hne, true_and, Sym2.lift_mk]
    rw [hp.1, hp.2, zero_add]
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exfalso; rw [h1, hp2.2] at hp1; exact one_ne_zero hp1.1
  · intro e he
    simp only [Finset.mem_filter, E5] at he
    induction e using Sym2.ind with
    | _ a b =>
      simp only [Sym2.lift_mk] at he
      rcases zmod2_eq_zero_or_one (c a) with ha | ha <;>
        rcases zmod2_eq_zero_or_one (c b) with hb | hb
      · rw [ha, hb, zero_add] at he; exact absurd he.2 zero_ne_one
      · exact ⟨(a, b), by simp [ha, hb], rfl⟩
      · exact ⟨(b, a), by simp [ha, hb], Sym2.eq_swap⟩
      · rw [ha, hb] at he
        have : (1 : ZMod 2) + 1 = 0 := rfl
        rw [this] at he; exact absurd he.2 zero_ne_one

lemma cut_card_cases (c : Fin 5 → ZMod 2) :
    let S := E5.filter fun e => e.lift ⟨fun a b => c a + c b, fun a b => add_comm _ _⟩ = 1
    S.card = 0 ∨ (S.card = 4 ∧ ∃ v : Fin 5, ∀ a b : Fin 5, a ≠ b →
        (s(a, b) ∈ S ↔ a = v ∨ b = v)) ∨ S.card = 6 := by
  intro S
  have hcard := card_cut_E5 c
  let S0 := Finset.univ.filter fun x : Fin 5 => c x = 0
  let S1 := Finset.univ.filter fun x : Fin 5 => c x = 1
  have hsum : S0.card + S1.card = 5 := by
    have hunion : S0 ∪ S1 = Finset.univ := by
      ext x; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact zmod2_eq_zero_or_one (c x)
    have hdisj : Disjoint S0 S1 := by
      rw [Finset.disjoint_left]; intro x h0 h1
      simp only [S0, S1, Finset.mem_filter] at h0 h1
      rw [h0.2] at h1; exact zero_ne_one h1.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hS : S.card = S0.card * S1.card := hcard
  have hcases : (S0.card = 0 ∨ S0.card = 5) ∨ S0.card = 1 ∨ S1.card = 1 ∨
      (S0.card = 2 ∨ S0.card = 3) := by omega
  rcases hcases with (h0 | h5) | h1 | h1' | (h2 | h3)
  · left; rw [hS, h0, zero_mul]
  · left; rw [hS]; have h1z : S1.card = 0 := by omega
    rw [h1z, mul_zero]
  · right; left
    refine ⟨by rw [hS, h1]; omega, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1
    refine ⟨v, fun a b hab => ?_⟩
    have hv0 : c v = 0 := by
      have : v ∈ S0 := by rw [hv]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp this).2
    have hother : ∀ x : Fin 5, x ≠ v → c x = 1 := by
      intro x hxv
      rcases zmod2_eq_zero_or_one (c x) with hx0 | hx1
      · exfalso
        have : x ∈ S0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx0⟩
        rw [hv, Finset.mem_singleton] at this
        exact hxv this
      · exact hx1
    simp only [S, Finset.mem_filter, mem_E5_pair hab, true_and, Sym2.lift_mk]
    constructor
    · intro hsum1
      by_contra hnor
      push_neg at hnor
      rw [hother a hnor.1, hother b hnor.2] at hsum1
      exact zero_ne_one hsum1
    · rintro (rfl | rfl)
      · rw [hv0, hother b hab.symm, zero_add]
      · rw [hother a hab, hv0, add_zero]
  · right; left
    refine ⟨by rw [hS, h1']; omega, ?_⟩
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp h1'
    refine ⟨v, fun a b hab => ?_⟩
    have hv1 : c v = 1 := by
      have : v ∈ S1 := by rw [hv]; exact Finset.mem_singleton_self v
      exact (Finset.mem_filter.mp this).2
    have hother : ∀ x : Fin 5, x ≠ v → c x = 0 := by
      intro x hxv
      rcases zmod2_eq_zero_or_one (c x) with hx0 | hx1
      · exact hx0
      · exfalso
        have : x ∈ S1 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx1⟩
        rw [hv, Finset.mem_singleton] at this
        exact hxv this
    simp only [S, Finset.mem_filter, mem_E5_pair hab, true_and, Sym2.lift_mk]
    constructor
    · intro hsum1
      by_contra hnor
      push_neg at hnor
      rw [hother a hnor.1, hother b hnor.2, zero_add] at hsum1
      exact zero_ne_one hsum1
    · rintro (rfl | rfl)
      · rw [hv1, hother b hab.symm, add_zero]
      · rw [hother a hab, hv1, zero_add]
  · right; right; rw [hS, h2]; omega
  · right; right; rw [hS, h3]; omega

lemma even_triSum_supp_cases (h : Sym2 (Fin 5) → ZMod 2)
    (htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → h s(a, b) + h s(b, c) + h s(a, c) = 0) :
    (supp5 h).card = 0 ∨
    ((supp5 h).card = 4 ∧ ∃ v : Fin 5, ∀ a b : Fin 5, a ≠ b →
      (h s(a, b) = 1 ↔ a = v ∨ b = v)) ∨
    (supp5 h).card = 6 := by
  obtain ⟨c, hc⟩ := even_triSum_is_cut h htri
  have hEq : supp5 h = E5.filter fun e => e.lift ⟨fun a b => c a + c b, fun a b => add_comm _ _⟩ = 1 := by
    ext e
    simp only [supp5, Finset.mem_filter]
    constructor
    · rintro ⟨he, hh⟩
      refine ⟨he, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        simpa [Sym2.lift_mk, hc a b he] using hh
    · rintro ⟨he, hh⟩
      refine ⟨he, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        simpa [Sym2.lift_mk, hc a b he] using hh
  rw [hEq]
  have hcas := cut_card_cases c
  rcases hcas with h0 | ⟨h4, v, hv⟩ | h6
  · left; exact h0
  · right; left
    refine ⟨h4, v, fun a b hab => ?_⟩
    have := hv a b hab
    rw [← hEq] at this
    simpa [supp5, mem_E5_pair hab] using this
  · right; right; exact h6

lemma odd_triSum_card_ge_four (h : Sym2 (Fin 5) → ZMod 2)
    (htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c → h s(a, b) + h s(b, c) + h s(a, c) = 1) :
    4 ≤ (supp5 h).card ∧
    ((supp5 h).card = 4 → ∃ c : Fin 5 → ZMod 2, ∀ a b : Fin 5, a ≠ b →
      (h s(a, b) = 1 ↔ c a = c b)) := by
  let h' : Sym2 (Fin 5) → ZMod 2 := fun e => 1 + h e
  have htri' : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
      h' s(a, b) + h' s(b, c) + h' s(a, c) = 0 := by
    intro a b c hab hac hbc
    dsimp only [h']
    have ht := htri a b c hab hac hbc
    linear_combination ht + zmod2_four
  have hcomp : (supp5 h).card + (supp5 h').card = 10 := by
    have hunion : supp5 h ∪ supp5 h' = E5 := by
      ext e
      simp only [supp5, h', Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
      · intro he
        rcases zmod2_eq_zero_or_one (h e) with h0 | h1
        · right; exact ⟨he, by rw [h0, add_zero]⟩
        · left; exact ⟨he, h1⟩
    have hdisj : Disjoint (supp5 h) (supp5 h') := by
      rw [Finset.disjoint_left]; intro e h1 h2
      simp only [supp5, h', Finset.mem_filter] at h1 h2
      rw [h1.2] at h2
      have : (1 : ZMod 2) + 1 = 0 := rfl
      rw [this] at h2; exact zero_ne_one h2.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_E5]
  have hcas := even_triSum_supp_cases h' htri'
  constructor
  · rcases hcas with h0 | ⟨h4, _⟩ | h6 <;> omega
  · intro h4
    obtain ⟨c, hc⟩ := even_triSum_is_cut h' htri'
    refine ⟨c, fun a b hab => ?_⟩
    have h1 := hc a b hab
    dsimp only [h'] at h1
    rcases zmod2_eq_zero_or_one (c a) with ha | ha <;>
      rcases zmod2_eq_zero_or_one (c b) with hb | hb <;>
      rcases zmod2_eq_zero_or_one (h s(a, b)) with hh | hh <;>
      simp_all

lemma fin5_exhaust {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4) (x : Fin 5) :
    x = a0 ∨ x = a1 ∨ x = a2 ∨ x = a3 ∨ x = a4 := by
  have huniv : ({a0, a1, a2, a3, a4} : Finset (Fin 5)) = Finset.univ := by
    apply Finset.eq_univ_of_card
    repeat rw [Finset.card_insert_of_notMem]
    · simp
    all_goals simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34]
  have hx : x ∈ ({a0, a1, a2, a3, a4} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ x
  simpa using hx

lemma card_four_color_split {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    {h : Sym2 (Fin 5) → ZMod 2} {c : Fin 5 → ZMod 2}
    (hc : ∀ x y : Fin 5, x ≠ y → (h s(x, y) = 1 ↔ c x = c y))
    (hcard4 : (supp5 h).card = 4)
    (hc01 : c a0 = c a1) (hc02 : c a0 = c a2) :
    c a3 ≠ c a0 ∧ c a4 ≠ c a0 ∧ c a3 = c a4 := by
  have hno4 : ∀ z : Fin 5, z ≠ a0 → z ≠ a1 → z ≠ a2 → c z ≠ c a0 := by
    intro z hz0 hz1 hz2 hcz
    have h6 : ({s(a0, a1), s(a0, a2), s(a0, z), s(a1, a2), s(a1, z), s(a2, z)} : Finset (Sym2 (Fin 5))) ⊆
        supp5 h := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [supp5, Finset.mem_filter]
      · exact ⟨mem_E5_pair h01, (hc a0 a1 h01).mpr hc01⟩
      · exact ⟨mem_E5_pair h02, (hc a0 a2 h02).mpr hc02⟩
      · exact ⟨mem_E5_pair hz0.symm, (hc a0 z hz0.symm).mpr hcz.symm⟩
      · exact ⟨mem_E5_pair h12, (hc a1 a2 h12).mpr (hc01.symm.trans hc02)⟩
      · exact ⟨mem_E5_pair hz1.symm, (hc a1 z hz1.symm).mpr (hc01.symm.trans hcz.symm)⟩
      · exact ⟨mem_E5_pair hz2.symm, (hc a2 z hz2.symm).mpr (hc02.symm.trans hcz.symm)⟩
    have hc6 : ({s(a0, a1), s(a0, a2), s(a0, z), s(a1, a2), s(a1, z), s(a2, z)} : Finset (Sym2 (Fin 5))).card = 6 := by
      repeat rw [Finset.card_insert_of_notMem]
      · simp
      all_goals simp [Sym2.eq_iff, h01, h02, h12, hz0, hz1, hz2,
        h01.symm, h02.symm, h12.symm, hz0.symm, hz1.symm, hz2.symm]
    have := Finset.card_le_card h6
    omega
  have hc3 : c a3 ≠ c a0 := hno4 a3 h03.symm h13.symm h23.symm
  have hc4 : c a4 ≠ c a0 := hno4 a4 h04.symm h14.symm h24.symm
  have hc34 : c a3 = c a4 := by
    rcases zmod2_eq_zero_or_one (c a0) with h0c | h0c <;>
      rcases zmod2_eq_zero_or_one (c a3) with h3c | h3c <;>
      rcases zmod2_eq_zero_or_one (c a4) with h4c | h4c <;>
      simp_all
  exact ⟨hc3, hc4, hc34⟩

/-- Clean K2+K3 classification: given `c a0 = c a1 = c a2 ≠ c a3 = c a4`, for any `x ≠ y`,
`c x = c y ↔ s(x, y) ∈ {s(a0,a1), s(a0,a2), s(a1,a2), s(a3,a4)}`. -/
lemma color_eq_iff_K2K3 {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    {c : Fin 5 → ZMod 2}
    (hc01 : c a0 = c a1) (hc02 : c a0 = c a2)
    (hc3 : c a3 ≠ c a0) (hc4 : c a4 ≠ c a0) (hc34 : c a3 = c a4)
    {x y : Fin 5} (hxy : x ≠ y) :
    c x = c y ↔ s(x, y) = s(a0, a1) ∨ s(x, y) = s(a0, a2) ∨ s(x, y) = s(a1, a2) ∨ s(x, y) = s(a3, a4) := by
  have hx := fin5_exhaust h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 x
  have hy := fin5_exhaust h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 y
  constructor
  · intro heq
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl
    · exact absurd rfl hxy
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact absurd heq.symm hc3
    · exact absurd heq.symm hc4
    · exact Or.inl Sym2.eq_swap
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd (heq.symm.trans hc01.symm) hc3
    · exact absurd (heq.symm.trans hc01.symm) hc4
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr (Or.inl Sym2.eq_swap))
    · exact absurd rfl hxy
    · exact absurd (heq.symm.trans hc02.symm) hc3
    · exact absurd (heq.symm.trans hc02.symm) hc4
    · exact absurd heq hc3
    · exact absurd (heq.trans hc01.symm) hc3
    · exact absurd (heq.trans hc02.symm) hc3
    · exact absurd rfl hxy
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd heq hc4
    · exact absurd (heq.trans hc01.symm) hc4
    · exact absurd (heq.trans hc02.symm) hc4
    · exact Or.inr (Or.inr (Or.inr Sym2.eq_swap))
    · exact absurd rfl hxy
  · intro hor
    rcases hor with heq | heq | heq | heq <;> rw [Sym2.eq_iff] at heq <;>
      rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc01
    · exact hc01.symm
    · exact hc02
    · exact hc02.symm
    · exact hc01.symm.trans hc02
    · exact hc02.symm.trans hc01
    · exact hc34
    · exact hc34.symm

lemma K2K3_step_setup {e1 e2 : Sym2 (Fin 5)} (hne12 : e1 ≠ e2) (h0 : Sym2 (Fin 5) → ZMod 2)
    (hcard : (supp5 h0).card ≤ 2)
    (htri : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      (h0 s(x, y) + (if s(x, y) = e1 then 1 else 0) + (if s(x, y) = e2 then 1 else 0)) +
      (h0 s(y, z) + (if s(y, z) = e1 then 1 else 0) + (if s(y, z) = e2 then 1 else 0)) +
      (h0 s(x, z) + (if s(x, z) = e1 then 1 else 0) + (if s(x, z) = e2 then 1 else 0)) = 1) :
    let h : Sym2 (Fin 5) → ZMod 2 := fun e =>
      h0 e + (if e = e1 then 1 else 0) + (if e = e2 then 1 else 0)
    (supp5 h).card = 4 ∧ h0 e1 = 0 ∧ h0 e2 = 0 ∧
    ∃ c : Fin 5 → ZMod 2, ∀ x y : Fin 5, x ≠ y → (h s(x, y) = 1 ↔ c x = c y) := by
  intro h
  have hsub : supp5 h ⊆ supp5 h0 ∪ {e1, e2} := by
    intro e he
    simp only [supp5, h, Finset.mem_filter] at he
    simp only [Finset.mem_union, supp5, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : e = e1
    · right; left; exact h1
    · by_cases h2 : e = e2
      · right; right; exact h2
      · left; exact ⟨he.1, by simpa [h1, h2] using he.2⟩
  obtain ⟨hge4, h4imp⟩ := odd_triSum_card_ge_four h htri
  have hle4 : (supp5 h).card ≤ 4 := by
    calc (supp5 h).card ≤ (supp5 h0 ∪ {e1, e2}).card := Finset.card_le_card hsub
      _ ≤ (supp5 h0).card + ({e1, e2} : Finset _).card := Finset.card_union_le _ _
      _ ≤ 2 + 2 := Nat.add_le_add hcard Finset.card_le_two
      _ = 4 := rfl
  have heq4 : (supp5 h).card = 4 := by omega
  have hdisj1 : h0 e1 = 0 := by
    rcases zmod2_eq_zero_or_one (h0 e1) with hz | h1
    · exact hz
    · exfalso
      have hnot : e1 ∉ supp5 h := by
        simp only [supp5, h, Finset.mem_filter, if_neg hne12, h1, ↓reduceIte, add_zero]
        rintro ⟨_, hbad⟩; exact zero_ne_one hbad
      have hsub' : supp5 h ⊆ supp5 h0 ∪ {e2} := by
        intro e he; have hm := hsub he
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with hm0 | rfl | hm2
        · left; exact hm0
        · exact absurd he hnot
        · right; exact hm2
      have : (supp5 h).card ≤ 3 := by
        calc (supp5 h).card ≤ (supp5 h0 ∪ {e2}).card := Finset.card_le_card hsub'
          _ ≤ (supp5 h0).card + 1 := Finset.card_union_le _ _
          _ ≤ 3 := by omega
      omega
  have hdisj2 : h0 e2 = 0 := by
    rcases zmod2_eq_zero_or_one (h0 e2) with hz | h1
    · exact hz
    · exfalso
      have hnot : e2 ∉ supp5 h := by
        simp only [supp5, h, Finset.mem_filter, if_neg hne12.symm, h1, ↓reduceIte, add_zero]
        rintro ⟨_, hbad⟩; exact zero_ne_one hbad
      have hsub' : supp5 h ⊆ supp5 h0 ∪ {e1} := by
        intro e he; have hm := hsub he
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hm ⊢
        rcases hm with hm0 | hm1 | rfl
        · left; exact hm0
        · right; exact hm1
        · exact absurd he hnot
      have : (supp5 h).card ≤ 3 := by
        calc (supp5 h).card ≤ (supp5 h0 ∪ {e1}).card := Finset.card_le_card hsub'
          _ ≤ (supp5 h0).card + 1 := Finset.card_union_le _ _
          _ ≤ 3 := by omega
      omega
  exact ⟨heq4, hdisj1, hdisj2, h4imp heq4⟩

lemma K2K3_adjacent {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (h0 : Sym2 (Fin 5) → ZMod 2)
    (hcard : (supp5 h0).card ≤ 2)
    (htri : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      (h0 s(x, y) + (if s(x, y) = s(a0, a1) then 1 else 0) + (if s(x, y) = s(a0, a2) then 1 else 0)) +
      (h0 s(y, z) + (if s(y, z) = s(a0, a1) then 1 else 0) + (if s(y, z) = s(a0, a2) then 1 else 0)) +
      (h0 s(x, z) + (if s(x, z) = s(a0, a1) then 1 else 0) + (if s(x, z) = s(a0, a2) then 1 else 0)) = 1) :
    ∀ x y : Fin 5, x ≠ y →
      (h0 s(x, y) = 1 ↔ s(x, y) = s(a1, a2) ∨ s(x, y) = s(a3, a4)) := by
  have hne12 : s(a0, a1) ≠ s(a0, a2) := by
    intro eq; rw [Sym2.eq_iff] at eq; rcases eq with ⟨_, h⟩ | ⟨h, _⟩
    · exact h12 h
    · exact h02 h
  obtain ⟨heq4, hd1, hd2, c, hc⟩ := K2K3_step_setup hne12 h0 hcard htri
  have hc01 : c a0 = c a1 := (hc a0 a1 h01).mp (by simp [hd1, hne12])
  have hc02 : c a0 = c a2 := (hc a0 a2 h02).mp (by simp [hd2, hne12.symm])
  obtain ⟨hc3, hc4, hc34⟩ := card_four_color_split h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    hc heq4 hc01 hc02
  intro x y hxy
  have hiff := (hc x y hxy).trans (color_eq_iff_K2K3 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
    hc01 hc02 hc3 hc4 hc34 hxy)
  by_cases h1 : s(x, y) = s(a0, a1)
  · rw [h1, hd1]
    constructor
    · intro hbad; exact absurd hbad zero_ne_one
    · rintro (heq | heq) <;>
        exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
          h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
  · by_cases h2 : s(x, y) = s(a0, a2)
    · rw [h2, hd2]
      constructor
      · intro hbad; exact absurd hbad zero_ne_one
      · rintro (heq | heq) <;>
          exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
    · simpa [h1, h2] using hiff

lemma K2K3_disjoint {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (h0 : Sym2 (Fin 5) → ZMod 2)
    (hcard : (supp5 h0).card ≤ 2)
    (htri : ∀ x y z : Fin 5, x ≠ y → x ≠ z → y ≠ z →
      (h0 s(x, y) + (if s(x, y) = s(a1, a2) then 1 else 0) + (if s(x, y) = s(a3, a4) then 1 else 0)) +
      (h0 s(y, z) + (if s(y, z) = s(a1, a2) then 1 else 0) + (if s(y, z) = s(a3, a4) then 1 else 0)) +
      (h0 s(x, z) + (if s(x, z) = s(a1, a2) then 1 else 0) + (if s(x, z) = s(a3, a4) then 1 else 0)) = 1) :
    (∀ x y : Fin 5, x ≠ y → (h0 s(x, y) = 1 ↔ s(x, y) = s(a0, a1) ∨ s(x, y) = s(a0, a2))) ∨
    (∀ x y : Fin 5, x ≠ y → (h0 s(x, y) = 1 ↔ s(x, y) = s(a0, a3) ∨ s(x, y) = s(a0, a4))) := by
  have hne12 : s(a1, a2) ≠ s(a3, a4) := by
    intro eq; rw [Sym2.eq_iff] at eq; rcases eq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact h13 h1
    · exact h14 h1
  obtain ⟨heq4, hd1, hd2, c, hc⟩ := K2K3_step_setup hne12 h0 hcard htri
  have hc12 : c a1 = c a2 := (hc a1 a2 h12).mp (by simp [hd1, hne12])
  have hc34 : c a3 = c a4 := (hc a3 a4 h34).mp (by simp [hd2, hne12.symm])
  have h0case : c a0 = c a1 ∨ c a0 = c a3 := by
    by_contra hnot
    push Not at hnot
    have h13c : c a1 = c a3 := by
      rcases zmod2_eq_zero_or_one (c a0) with h0c | h0c <;>
        rcases zmod2_eq_zero_or_one (c a1) with h1c | h1c <;>
        rcases zmod2_eq_zero_or_one (c a3) with h3c | h3c <;>
        simp_all
    have h6 : ({s(a1, a2), s(a1, a3), s(a1, a4), s(a2, a3), s(a2, a4), s(a3, a4)} : Finset (Sym2 (Fin 5))) ⊆
        supp5 (fun e => h0 e + (if e = s(a1, a2) then 1 else 0) + (if e = s(a3, a4) then 1 else 0)) := by
      intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h12, (hc a1 a2 h12).mpr hc12⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h13, (hc a1 a3 h13).mpr h13c⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h14, (hc a1 a4 h14).mpr (h13c.trans hc34)⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h23, (hc a2 a3 h23).mpr (hc12.symm.trans h13c)⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h24, (hc a2 a4 h24).mpr (hc12.symm.trans (h13c.trans hc34))⟩
      · exact Finset.mem_filter.mpr ⟨mem_E5_pair h34, (hc a3 a4 h34).mpr hc34⟩
    have hc6 : ({s(a1, a2), s(a1, a3), s(a1, a4), s(a2, a3), s(a2, a4), s(a3, a4)} : Finset (Sym2 (Fin 5))).card = 6 := by
      repeat rw [Finset.card_insert_of_notMem]
      · simp
      all_goals simp [Sym2.eq_iff, h12, h13, h14, h23, h24, h34,
        h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
    have := Finset.card_le_card h6
    omega
  rcases h0case with h01c | h03c
  · left
    obtain ⟨hc3, hc4, _⟩ := card_four_color_split h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      hc heq4 h01c (h01c.trans hc12)
    intro x y hxy
    have hiff := (hc x y hxy).trans (color_eq_iff_K2K3 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
      h01c (h01c.trans hc12) hc3 hc4 hc34 hxy)
    by_cases h1 : s(x, y) = s(a1, a2)
    · rw [h1, hd1]
      constructor
      · intro hbad; exact absurd hbad zero_ne_one
      · rintro (heq | heq) <;>
          exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
    · by_cases h2 : s(x, y) = s(a3, a4)
      · rw [h2, hd2]
        constructor
        · intro hbad; exact absurd hbad zero_ne_one
        · rintro (heq | heq) <;>
            exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
              h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
      · simpa [h1, h2] using hiff
  · right
    obtain ⟨hc1, hc2, _⟩ := card_four_color_split h03 h04 h01 h02 h34 h13.symm h23.symm h14.symm h24.symm h12
      hc heq4 h03c (h03c.trans hc34)
    intro x y hxy
    have hiff := (hc x y hxy).trans (color_eq_iff_K2K3 h03 h04 h01 h02 h34 h13.symm h23.symm h14.symm h24.symm h12
      h03c (h03c.trans hc34) hc1 hc2 hc12 hxy)
    by_cases h1 : s(x, y) = s(a1, a2)
    · rw [h1, hd1]
      constructor
      · intro hbad; exact absurd hbad zero_ne_one
      · rintro (heq | heq) <;>
          exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
            h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
    · by_cases h2 : s(x, y) = s(a3, a4)
      · rw [h2, hd2]
        constructor
        · intro hbad; exact absurd hbad zero_ne_one
        · rintro (heq | heq) <;>
            exact absurd heq (by simp [Sym2.eq_iff, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34,
              h01.symm, h02.symm, h03.symm, h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm])
      · simpa [h1, h2] using hiff


lemma fin5_distinct_five (a0 a1 a2 : Fin 5) (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h12 : a1 ≠ a2) :
    ∃ a3 a4 : Fin 5,
      a0 ≠ a3 ∧ a0 ≠ a4 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
  let R : Finset (Fin 5) := Finset.univ \ {a0, a1, a2}
  have hRcard : R.card = 2 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h3 : ({a0, a1, a2} : Finset (Fin 5)).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02]), Finset.card_pair h12]
    rw [h3]
  obtain ⟨a3, a4, h34, hReq⟩ := Finset.card_eq_two.mp hRcard
  have ha3 : a3 ∈ R := by rw [hReq]; simp
  have ha4 : a4 ∈ R := by rw [hReq]; simp
  simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at ha3 ha4
  exact ⟨a3, a4, Ne.symm ha3.1, Ne.symm ha4.1, Ne.symm ha3.2.1, Ne.symm ha4.2.1,
    Ne.symm ha3.2.2, Ne.symm ha4.2.2, h34⟩

lemma fin5_distinct_four (a0 a1 a2 a3 : Fin 5)
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h23 : a2 ≠ a3) :
    ∃ a4 : Fin 5, a0 ≠ a4 ∧ a1 ≠ a4 ∧ a2 ≠ a4 ∧ a3 ≠ a4 := by
  let R : Finset (Fin 5) := Finset.univ \ {a0, a1, a2, a3}
  have hRcard : R.card = 1 := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have h4 : ({a0, a1, a2, a3} : Finset (Fin 5)).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
          Finset.card_insert_of_notMem (by simp [h12, h13]),
          Finset.card_pair h23]
    rw [h4]
  obtain ⟨a4, hReq⟩ := Finset.card_eq_one.mp hRcard
  have ha4 : a4 ∈ R := by rw [hReq]; simp
  simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at ha4
  exact ⟨a4, Ne.symm ha4.1, Ne.symm ha4.2.1, Ne.symm ha4.2.2.1, Ne.symm ha4.2.2.2⟩

/-- Every subgraph `S ⊆ E5` of `K_5` with at least 5 edges contains either a 3-star (claw)
or a `P_3` plus a disjoint edge. -/
lemma graph5_has_claw_or_P3_edge (S : Finset (Sym2 (Fin 5))) (hS : S ⊆ E5) (hcard : 5 ≤ S.card) :
    (∃ a0 a1 a2 a3 a4 : Fin 5,
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
      s(a0, a1) ∈ S ∧ s(a0, a2) ∈ S ∧ s(a0, a3) ∈ S) ∨
    (∃ a0 a1 a2 a3 a4 : Fin 5,
      a0 ≠ a1 ∧ a0 ≠ a2 ∧ a0 ≠ a3 ∧ a0 ≠ a4 ∧
      a1 ≠ a2 ∧ a1 ≠ a3 ∧ a1 ≠ a4 ∧ a2 ≠ a3 ∧ a2 ≠ a4 ∧ a3 ≠ a4 ∧
      s(a0, a1) ∈ S ∧ s(a1, a2) ∈ S ∧ s(a3, a4) ∈ S) := by
  let nbr : Fin 5 → Finset (Fin 5) := fun v => Finset.univ.filter fun w => w ≠ v ∧ s(v, w) ∈ S
  have hdeg_sum : ∑ v : Fin 5, (nbr v).card = 2 * S.card := by
    have hL : ∑ v : Fin 5, (nbr v).card =
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ S).card := by
      simp only [nbr, Finset.card_filter]
      rw [show (Finset.univ : Finset (Fin 5 × Fin 5)) = Finset.univ ×ˢ Finset.univ from rfl,
          Finset.sum_product]
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
      by_cases h : v = w <;> simp [h, ne_comm]
    rw [hL]
    have hlt : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2 ∧ s(p.1, p.2) ∈ S).card =
        S.card := by
      refine Finset.card_bij (fun p _ => s(p.1, p.2)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp; exact hp.2
      · intro p1 hp1 p2 hp2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Prod.ext h1 h2
        · exfalso; omega
      · intro e he
        have heE5 := hS he
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and] at heE5
        induction e using Sym2.ind with
        | _ a b =>
          rw [Sym2.mk_isDiag_iff] at heE5
          rcases lt_or_gt_of_ne heE5 with h1 | h2
          · exact ⟨(a, b), by simp [h1, he], rfl⟩
          · exact ⟨(b, a), by simp [h2, Sym2.eq_swap, he], Sym2.eq_swap⟩
    have hgt : ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.2 < p.1 ∧ s(p.1, p.2) ∈ S).card =
        S.card := by
      rw [← hlt]
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.1, by rw [Sym2.eq_swap]; exact hp.2⟩
      · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
      · intro q hq; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(q.2, q.1), by simp [hq.1, Sym2.eq_swap, hq.2], rfl⟩
    have hunion :
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ s(p.1, p.2) ∈ S) =
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2 ∧ s(p.1, p.2) ∈ S) ∪
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.2 < p.1 ∧ s(p.1, p.2) ∈ S) := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hne, hm⟩; rcases lt_or_gt_of_ne hne with h1 | h2
        · left; exact ⟨h1, hm⟩
        · right; exact ⟨h2, hm⟩
      · rintro (⟨h1, hm⟩ | ⟨h2, hm⟩)
        · exact ⟨h1.ne, hm⟩
        · exact ⟨h2.ne.symm, hm⟩
    have hdisj : Disjoint
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 < p.2 ∧ s(p.1, p.2) ∈ S)
        ((Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.2 < p.1 ∧ s(p.1, p.2) ∈ S) := by
      rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
    rw [hunion, Finset.card_union_of_disjoint hdisj, hlt, hgt]; omega
  by_cases h3 : ∃ a0 : Fin 5, 3 ≤ (nbr a0).card
  · left
    obtain ⟨a0, ha0⟩ := h3
    obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq ha0
    obtain ⟨a1, a2, a3, h12, h13, h23, hTeq⟩ := Finset.card_eq_three.mp hTcard
    have m1 : a1 ∈ nbr a0 := hTsub (by rw [hTeq]; simp)
    have m2 : a2 ∈ nbr a0 := hTsub (by rw [hTeq]; simp)
    have m3 : a3 ∈ nbr a0 := hTsub (by rw [hTeq]; simp)
    simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at m1 m2 m3
    obtain ⟨a4, h04, h14, h24, h34⟩ :=
      fin5_distinct_four a0 a1 a2 a3 m1.1.symm m2.1.symm m3.1.symm h12 h13 h23
    exact ⟨a0, a1, a2, a3, a4, m1.1.symm, m2.1.symm, m3.1.symm, h04,
      h12, h13, h14, h23, h24, h34, m1.2, m2.2, m3.2⟩
  · right
    push Not at h3
    have hall2 : ∀ v : Fin 5, (nbr v).card = 2 := by
      intro v
      have hle : ∀ w : Fin 5, (nbr w).card ≤ 2 := fun w => by have := h3 w; omega
      have hsum_le : ∑ w ∈ Finset.univ.erase v, (nbr w).card ≤ 8 := by
        calc ∑ w ∈ Finset.univ.erase v, (nbr w).card
            ≤ ∑ _w ∈ Finset.univ.erase v, 2 := Finset.sum_le_sum fun w _ => hle w
          _ = 8 := by simp
      have hadd := Finset.add_sum_erase Finset.univ (fun w : Fin 5 => (nbr w).card) (Finset.mem_univ v)
      have := hle v
      omega
    obtain ⟨a0, a2, h02, hnbr1⟩ := Finset.card_eq_two.mp (hall2 0)
    have m0 : a0 ∈ nbr 0 := by rw [hnbr1]; simp
    have m2 : a2 ∈ nbr 0 := by rw [hnbr1]; simp
    simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at m0 m2
    obtain ⟨a3, a4, h13, h14, h03, h04, h23, h24, h34⟩ :=
      fin5_distinct_five (0 : Fin 5) a0 a2 m0.1.symm m2.1.symm h02
    have h34_mem : s(a3, a4) ∈ S := by
      by_contra hnot
      have hsub3 : nbr a3 ⊆ {a0, a2} := by
        intro x hx
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hnot0 : x ≠ 0 := by
          intro hx0; subst hx0
          have : a3 ∈ nbr 0 := by
            simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h13.symm, by rw [Sym2.eq_swap]; exact hx.2⟩
          rw [hnbr1] at this; simp [h03.symm, h23.symm] at this
        have hnot4 : x ≠ a4 := by
          intro hx4; subst hx4; exact hnot hx.2
        have huniv : ({0, a0, a2, a3, a4} : Finset (Fin 5)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          repeat rw [Finset.card_insert_of_notMem]
          · simp
          all_goals simp [m0.1.symm, m2.1.symm, h13, h14, h02, h03, h04, h23, h24, h34]
        have hxmem : x ∈ ({0, a0, a2, a3, a4} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem ⊢
        rcases hxmem with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnot0
        · left; rfl
        · right; rfl
        · exact absurd rfl hx.1
        · exact absurd rfl hnot4
      have hsub4 : nbr a4 ⊆ {a0, a2} := by
        intro x hx
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at hx
        have hnot0 : x ≠ 0 := by
          intro hx0; subst hx0
          have : a4 ∈ nbr 0 := by
            simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨h14.symm, by rw [Sym2.eq_swap]; exact hx.2⟩
          rw [hnbr1] at this; simp [h04.symm, h24.symm] at this
        have hnot3 : x ≠ a3 := by
          intro hx3; subst hx3; exact hnot (by rw [Sym2.eq_swap]; exact hx.2)
        have huniv : ({0, a0, a2, a3, a4} : Finset (Fin 5)) = Finset.univ := by
          apply Finset.eq_univ_of_card
          repeat rw [Finset.card_insert_of_notMem]
          · simp
          all_goals simp [m0.1.symm, m2.1.symm, h13, h14, h02, h03, h04, h23, h24, h34]
        have hxmem : x ∈ ({0, a0, a2, a3, a4} : Finset (Fin 5)) := by rw [huniv]; exact Finset.mem_univ x
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem ⊢
        rcases hxmem with rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hnot0
        · left; rfl
        · right; rfl
        · exact absurd rfl hnot3
        · exact absurd rfl hx.1
      have heq3 : nbr a3 = {a0, a2} :=
        Finset.eq_of_subset_of_card_le hsub3 (by rw [hall2 a3, Finset.card_pair h02])
      have heq4 : nbr a4 = {a0, a2} :=
        Finset.eq_of_subset_of_card_le hsub4 (by rw [hall2 a4, Finset.card_pair h02])
      have h30 : s(a0, a3) ∈ S := by
        have : a0 ∈ nbr a3 := by rw [heq3]; simp
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at this
        rw [Sym2.eq_swap]; exact this.2
      have h40 : s(a0, a4) ∈ S := by
        have : a0 ∈ nbr a4 := by rw [heq4]; simp
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and] at this
        rw [Sym2.eq_swap]; exact this.2
      have hsub0 : ({0, a3, a4} : Finset (Fin 5)) ⊆ nbr a0 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [nbr, Finset.mem_filter, Finset.mem_univ, true_and]
        rcases hx with rfl | rfl | rfl
        · exact ⟨m0.1.symm, by rw [Sym2.eq_swap]; exact m0.2⟩
        · exact ⟨h03.symm, h30⟩
        · exact ⟨h04.symm, h40⟩
      have hc3 : ({0, a3, a4} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h13, h14]), Finset.card_pair h34]
      have := Finset.card_le_card hsub0
      have := hall2 a0
      omega
    exact ⟨a0, 0, a2, a3, a4, m0.1, h02, h03, h04, m2.1.symm, h13, h14, h23, h24, h34,
      by rw [Sym2.eq_swap]; exact m0.2, m2.2, h34_mem⟩


-- Part 5: edgeH, no_three_star, no_P3_plus_edge

def edgeH {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) : Sym2 (Fin 5) → ZMod 2 :=
  Sym2.lift ⟨fun a b => X A B a b u v + X A B b a u v, fun a b => add_comm _ _⟩

lemma edgeH_mk {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) (a b : Fin 5) :
    edgeH A B u v s(a, b) = X A B a b u v + X A B b a u v := rfl

lemma edgeH_comm {n : ℕ} (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    (u v : Fin n) {a b : Fin 5} (hab : a ≠ b) :
    edgeH A B u v s(a, b) = edgeH A B v u s(a, b) := by
  simp only [edgeH_mk]
  rw [← X_symm A B hab (j := u) (j' := v), ← X_symm A B hab.symm (j := u) (j' := v), add_comm]

lemma sym2_ne_left {α : Type*} {a b c d : α} (hac : a ≠ c) (had : a ≠ d) : s(a, b) ≠ s(c, d) := by
  intro h; rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact hac h1
  · exact had h1

lemma sym2_ne_right {α : Type*} {a b c d : α} (hbc : b ≠ c) (hbd : b ≠ d) : s(a, b) ≠ s(c, d) := by
  rw [Sym2.eq_swap]; exact sym2_ne_left hbc hbd

lemma card_supp5_edgeH_le_pairC {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2) (u v : Fin n) :
    (supp5 (edgeH A B u v)).card ≤ pairC A B u v := by
  let P := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ X A B p.1 p.2 u v = 1
  have hsub : supp5 (edgeH A B u v) ⊆ P.image fun p => s(p.1, p.2) := by
    intro e he
    simp only [supp5, E5, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at he
      rw [edgeH_mk] at he
      rw [Finset.mem_image]
      rcases zmod2_eq_zero_or_one (X A B a b u v) with h1 | h1
      · rcases zmod2_eq_zero_or_one (X A B b a u v) with h2 | h2
        · rw [h1, h2, add_zero] at he; exact absurd he.2 zero_ne_one
        · exact ⟨(b, a), by simp [P, Ne.symm he.1, h2], Sym2.eq_swap⟩
      · exact ⟨(a, b), by simp [P, he.1, h1], rfl⟩
  calc (supp5 (edgeH A B u v)).card
      ≤ (P.image fun p => s(p.1, p.2)).card := Finset.card_le_card hsub
    _ ≤ P.card := Finset.card_image_le
    _ = pairC A B u v := rfl

lemma pairC_eq_one_spec {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u v : Fin n} (h1 : pairC A B u v = 1) :
    ∃ e ∈ E5,
      (∀ a b : Fin 5, a ≠ b → edgeH A B u v s(a, b) = if s(a, b) = e then 1 else 0) ∧
      (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e → X A B a b u v = 0) := by
  let P := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ X A B p.1 p.2 u v = 1
  have hP1 : P.card = 1 := h1
  obtain ⟨⟨a0, b0⟩, hPeq⟩ := Finset.card_eq_one.mp hP1
  have hmem0 : (a0, b0) ∈ P := by rw [hPeq]; simp
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and] at hmem0
  have hzero : ∀ a b : Fin 5, a ≠ b → (a, b) ≠ (a0, b0) → X A B a b u v = 0 := by
    intro a b hab hne
    rcases zmod2_eq_zero_or_one (X A B a b u v) with hz | h1'
    · exact hz
    · exfalso
      have hm : (a, b) ∈ P := by simp [P, hab, h1']
      rw [hPeq, Finset.mem_singleton] at hm
      exact hne hm
  refine ⟨s(a0, b0), mem_E5_pair hmem0.1, ?_, ?_⟩
  · intro a b hab
    rw [edgeH_mk]
    by_cases he : s(a, b) = s(a0, b0)
    · rw [if_pos he]
      rw [Sym2.eq_iff] at he
      rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hba : X A B b a u v = 0 := hzero b a hab.symm (fun h => hab (Prod.mk.inj h).1.symm)
        rw [hmem0.2, hba, add_zero]
      · have hab0 : X A B a b u v = 0 := hzero a b hab (fun h => hab (Prod.mk.inj h).1)
        rw [hab0, hmem0.2, zero_add]
    · rw [if_neg he]
      have hne1 : (a, b) ≠ (a0, b0) := fun h => he (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
      have hne2 : (b, a) ≠ (a0, b0) := fun h => he (by
        rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2, Sym2.eq_swap])
      rw [hzero a b hab hne1, hzero b a hab.symm hne2, add_zero]
  · intro a b hab hne
    exact hzero a b hab (fun h => hne (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]))

lemma pairC_eq_two_of_supp5 {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u v : Fin n} (h2 : pairC A B u v = 2) {e1 e2 : Sym2 (Fin 5)}
    (he1 : e1 ∈ E5) (he2 : e2 ∈ E5) (hne12 : e1 ≠ e2)
    (hiff : ∀ a b : Fin 5, a ≠ b → (edgeH A B u v s(a, b) = 1 ↔ s(a, b) = e1 ∨ s(a, b) = e2)) :
    ∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e1 → s(a, b) ≠ e2 → X A B a b u v = 0 := by
  let P := (Finset.univ : Finset (Fin 5 × Fin 5)).filter fun p => p.1 ≠ p.2 ∧ X A B p.1 p.2 u v = 1
  have hsupp_eq : supp5 (edgeH A B u v) = {e1, e2} := by
    ext e
    simp only [supp5, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨he, hh⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at he
        exact (hiff a b he).mp hh
    · intro hor
      have heE5 : e ∈ E5 := by rcases hor with rfl | rfl <;> assumption
      refine ⟨heE5, ?_⟩
      induction e using Sym2.ind with
      | _ a b =>
        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at heE5
        exact (hiff a b heE5).mpr hor
  have hsub : {e1, e2} ⊆ P.image fun p => s(p.1, p.2) := by
    rw [← hsupp_eq]
    intro e he
    simp only [supp5, E5, Finset.mem_filter, Finset.mem_univ, true_and] at he
    induction e using Sym2.ind with
    | _ a b =>
      rw [Sym2.mk_isDiag_iff] at he
      rw [edgeH_mk] at he
      rw [Finset.mem_image]
      rcases zmod2_eq_zero_or_one (X A B a b u v) with h0 | h1'
      · rcases zmod2_eq_zero_or_one (X A B b a u v) with h0' | h1''
        · rw [h0, h0', add_zero] at he; exact absurd he.2 zero_ne_one
        · exact ⟨(b, a), by simp [P, Ne.symm he.1, h1''], Sym2.eq_swap⟩
      · exact ⟨(a, b), by simp [P, he.1, h1'], rfl⟩
  have himg_eq : P.image (fun p => s(p.1, p.2)) = {e1, e2} := by
    symm
    refine Finset.eq_of_subset_of_card_le hsub ?_
    calc (P.image fun p => s(p.1, p.2)).card ≤ P.card := Finset.card_image_le
      _ = 2 := h2
      _ = ({e1, e2} : Finset _).card := (Finset.card_pair hne12).symm
  intro a b hab hne1 hne2
  rcases zmod2_eq_zero_or_one (X A B a b u v) with hz | h1'
  · exact hz
  · exfalso
    have hm : s(a, b) ∈ P.image (fun p => s(p.1, p.2)) :=
      Finset.mem_image.mpr ⟨(a, b), by simp [P, hab, h1'], rfl⟩
    rw [himg_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h
    · exact hne1 h
    · exact hne2 h

lemma triSum_edgeH {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w)
    {a b c : Fin 5} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    (edgeH A B u v s(a, b) + edgeH A B u v s(b, c) + edgeH A B u v s(a, c)) +
    (edgeH A B u w s(a, b) + edgeH A B u w s(b, c) + edgeH A B u w s(a, c)) +
    (edgeH A B v w s(a, b) + edgeH A B v w s(b, c) + edgeH A B v w s(a, c)) = 1 := by
  have hk := K33_odd A B (a0 := a) (a1 := b) (a2 := c) (b0 := u) (b1 := v) (b2 := w) huv huw hvw
  simp only [edgeH_mk]
  rw [X_symm A B hab (j := v) (j' := u),
      X_symm A B hbc (j := v) (j' := u),
      X_symm A B hac (j := v) (j' := u),
      X_symm A B hab (j := w) (j' := u),
      X_symm A B hbc (j := w) (j' := u),
      X_symm A B hac (j := w) (j' := u),
      X_symm A B hab (j := w) (j' := v),
      X_symm A B hbc (j := w) (j' := v),
      X_symm A B hac (j := w) (j' := v)]
  linear_combination hk

/-- 3-Star impossibility lemma on `K_{5, 4}`: two `C4_disjoint_even` equations kill it in 5 lines. -/
lemma no_three_star {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u w1 w2 w3 : Fin n}
    (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu3 : u ≠ w3)
    (hw12 : w1 ≠ w2) (hw13 : w1 ≠ w3) (hw23 : w2 ≠ w3)
    {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (h1_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w1 s(x, y) = if s(x, y) = s(a0, a1) then 1 else 0)
    (h1_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a0, a1) → X A B x y u w1 = 0)
    (h2_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w2 s(x, y) = if s(x, y) = s(a0, a2) then 1 else 0)
    (h2_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a0, a2) → X A B x y u w2 = 0)
    (h3_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w3 s(x, y) = if s(x, y) = s(a0, a3) then 1 else 0)
    (h3_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a0, a3) → X A B x y u w3 = 0)
    (hc12 : pairC A B w1 w2 = 2) (hc13 : pairC A B w1 w3 = 2) (hc23 : pairC A B w2 w3 = 2) :
    False := by
  have hiff12 : ∀ x y : Fin 5, x ≠ y →
      (edgeH A B w1 w2 s(x, y) = 1 ↔ s(x, y) = s(a1, a2) ∨ s(x, y) = s(a3, a4)) := by
    apply K2K3_adjacent h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (edgeH A B w1 w2)
    · calc (supp5 (edgeH A B w1 w2)).card ≤ pairC A B w1 w2 := card_supp5_edgeH_le_pairC A B w1 w2
        _ = 2 := hc12
    · intro x y z hxy hxz hyz
      have ht := triSum_edgeH A B hu1 hu2 hw12 hxy hxz hyz
      rw [h1_e x y hxy, h1_e y z hyz, h1_e x z hxz,
          h2_e x y hxy, h2_e y z hyz, h2_e x z hxz] at ht
      linear_combination ht
  have hiff13 : ∀ x y : Fin 5, x ≠ y →
      (edgeH A B w1 w3 s(x, y) = 1 ↔ s(x, y) = s(a1, a3) ∨ s(x, y) = s(a2, a4)) := by
    apply K2K3_adjacent h01 h03 h02 h04 h13 h12 h14 h23.symm h34 h24 (edgeH A B w1 w3)
    · calc (supp5 (edgeH A B w1 w3)).card ≤ pairC A B w1 w3 := card_supp5_edgeH_le_pairC A B w1 w3
        _ = 2 := hc13
    · intro x y z hxy hxz hyz
      have ht := triSum_edgeH A B hu1 hu3 hw13 hxy hxz hyz
      rw [h1_e x y hxy, h1_e y z hyz, h1_e x z hxz,
          h3_e x y hxy, h3_e y z hyz, h3_e x z hxz] at ht
      linear_combination ht
  have hiff23 : ∀ x y : Fin 5, x ≠ y →
      (edgeH A B w2 w3 s(x, y) = 1 ↔ s(x, y) = s(a2, a3) ∨ s(x, y) = s(a1, a4)) := by
    apply K2K3_adjacent h02 h03 h01 h04 h23 h12.symm h24 h13.symm h34 h14 (edgeH A B w2 w3)
    · calc (supp5 (edgeH A B w2 w3)).card ≤ pairC A B w2 w3 := card_supp5_edgeH_le_pairC A B w2 w3
        _ = 2 := hc23
    · intro x y z hxy hxz hyz
      have ht := triSum_edgeH A B hu2 hu3 hw23 hxy hxz hyz
      rw [h2_e x y hxy, h2_e y z hyz, h2_e x z hxz,
          h3_e x y hxy, h3_e y z hyz, h3_e x z hxz] at ht
      linear_combination ht
  have hz12 := pairC_eq_two_of_supp5 A B hc12 (mem_E5_pair h12) (mem_E5_pair h34)
    (sym2_ne_left h13 h14) hiff12
  have hz13 := pairC_eq_two_of_supp5 A B hc13 (mem_E5_pair h13) (mem_E5_pair h24)
    (sym2_ne_left h12 h14) hiff13
  have hz23 := pairC_eq_two_of_supp5 A B hc23 (mem_E5_pair h23) (mem_E5_pair h14)
    (sym2_ne_left h12.symm h24) hiff23
  -- Equation 1: C4({a0, a4}, {u, w2}) disjoint C4({a1, a2}, {w1, w3})
  have eq1 := C4_disjoint_even A B (a0 := a0) (a1 := a4) (a2 := a1) (a3 := a2)
    (b0 := u) (b1 := w2) (b2 := w1) (b3 := w3) hu1 hu3 hw12.symm hw23
  have z1 : X A B a0 a1 u w3 = 0 := h3_z a0 a1 h01 (sym2_ne_right h01.symm h13)
  have z2 : X A B a0 a1 w2 w1 = 0 := by
    rw [X_symm A B h01.symm]
    exact hz12 a1 a0 h01.symm (sym2_ne_right h01 h02) (sym2_ne_left h13 h14)
  have z3 : X A B a0 a1 w2 w3 = 0 :=
    hz23 a0 a1 h01 (sym2_ne_left h02 h03) (sym2_ne_left h01 h04)
  have z4 : X A B a0 a2 u w1 = 0 := h1_z a0 a2 h02 (sym2_ne_right h02.symm h12.symm)
  have z5 : X A B a0 a2 u w3 = 0 := h3_z a0 a2 h02 (sym2_ne_right h02.symm h23)
  have z6 : X A B a0 a2 w2 w1 = 0 := by
    rw [X_symm A B h02.symm]
    exact hz12 a2 a0 h02.symm (sym2_ne_right h01 h02) (sym2_ne_left h23 h24)
  have z7 : X A B a0 a2 w2 w3 = 0 :=
    hz23 a0 a2 h02 (sym2_ne_left h02 h03) (sym2_ne_left h01 h04)
  have z8 : X A B a4 a1 u w1 = 0 := h1_z a4 a1 h14.symm (sym2_ne_left h04.symm h14.symm)
  have z9 : X A B a4 a1 u w3 = 0 := h3_z a4 a1 h14.symm (sym2_ne_left h04.symm h34.symm)
  have z10 : X A B a4 a1 w2 w1 = 0 := by
    rw [X_symm A B h14]
    exact hz12 a1 a4 h14 (sym2_ne_right h14.symm h24.symm) (sym2_ne_left h13 h14)
  have z11 : X A B a4 a2 u w1 = 0 := h1_z a4 a2 h24.symm (sym2_ne_left h04.symm h14.symm)
  have z12 : X A B a4 a2 u w3 = 0 := h3_z a4 a2 h24.symm (sym2_ne_left h04.symm h34.symm)
  have z13 : X A B a4 a2 w2 w1 = 0 := by
    rw [X_symm A B h24]
    exact hz12 a2 a4 h24 (sym2_ne_right h14.symm h24.symm) (sym2_ne_left h23 h24)
  have z14 : X A B a4 a2 w2 w3 = 0 :=
    hz23 a4 a2 h24.symm (sym2_ne_left h24.symm h34.symm) (sym2_ne_right h12.symm h24)
  rw [z1, z2, z3, z4, z5, z6, z7, z8, z9, z10, z11, z12, z13, z14] at eq1
  -- Equation 2: C4({a0, a4}, {u, w3}) disjoint C4({a1, a3}, {w1, w2})
  have eq2 := C4_disjoint_even A B (a0 := a0) (a1 := a4) (a2 := a1) (a3 := a3)
    (b0 := u) (b1 := w3) (b2 := w1) (b3 := w2) hu1 hu2 hw13.symm hw23.symm
  have y1 : X A B a0 a1 u w2 = 0 := h2_z a0 a1 h01 (sym2_ne_right h01.symm h12)
  have y2 : X A B a0 a1 w3 w1 = 0 := by
    rw [X_symm A B h01.symm]
    exact hz13 a1 a0 h01.symm (sym2_ne_right h01 h03) (sym2_ne_left h12 h14)
  have y3 : X A B a0 a1 w3 w2 = 0 := by
    rw [X_symm A B h01.symm]
    exact hz23 a1 a0 h01.symm (sym2_ne_left h12 h13) (sym2_ne_right h01 h04)
  have y4 : X A B a0 a3 u w1 = 0 := h1_z a0 a3 h03 (sym2_ne_right h03.symm h13.symm)
  have y5 : X A B a0 a3 u w2 = 0 := h2_z a0 a3 h03 (sym2_ne_right h03.symm h23.symm)
  have y6 : X A B a0 a3 w3 w1 = 0 := by
    rw [X_symm A B h03.symm]
    exact hz13 a3 a0 h03.symm (sym2_ne_right h01 h03) (sym2_ne_left h23.symm h34)
  have y7 : X A B a0 a3 w3 w2 = 0 := by
    rw [X_symm A B h03.symm]
    exact hz23 a3 a0 h03.symm (sym2_ne_right h02 h03) (sym2_ne_left h13.symm h34)
  have y8 : X A B a4 a1 u w1 = 0 := h1_z a4 a1 h14.symm (sym2_ne_left h04.symm h14.symm)
  have y9 : X A B a4 a1 u w2 = 0 := h2_z a4 a1 h14.symm (sym2_ne_left h04.symm h24.symm)
  have y10 : X A B a4 a1 w3 w1 = 0 := by
    rw [X_symm A B h14]
    exact hz13 a1 a4 h14 (sym2_ne_right h14.symm h34.symm) (sym2_ne_left h12 h14)
  have y11 : X A B a4 a3 u w1 = 0 := h1_z a4 a3 h34.symm (sym2_ne_left h04.symm h14.symm)
  have y12 : X A B a4 a3 u w2 = 0 := h2_z a4 a3 h34.symm (sym2_ne_left h04.symm h24.symm)
  have y13 : X A B a4 a3 w3 w1 = 0 := by
    rw [X_symm A B h34]
    exact hz13 a3 a4 h34 (sym2_ne_right h14.symm h34.symm) (sym2_ne_left h23.symm h34)
  have y14 : X A B a4 a3 w3 w2 = 0 := by
    rw [X_symm A B h34]
    exact hz23 a3 a4 h34 (sym2_ne_right h24.symm h34.symm) (sym2_ne_left h13.symm h34)
  rw [y1, y2, y3, y4, y5, y6, y7, y8, y9, y10, y11, y12, y13, y14] at eq2
  have hsym : X A B a4 a1 w3 w2 = X A B a1 a4 w2 w3 := X_symm A B h14
  rw [hsym] at eq2
  have hedge : X A B a1 a4 w2 w3 + X A B a4 a1 w2 w3 = 1 :=
    (hiff23 a1 a4 h14).mpr (Or.inr rfl)
  have hsum : (1 : ZMod 2) = 0 := by
    linear_combination eq1 + eq2 - hedge - zmod2_two * X A B a0 a1 u w1
  exact one_ne_zero hsum

/-- `P_3` + disjoint edge impossibility lemma on `K_{5, 4}`: two `C4_disjoint_even` equations kill it. -/
lemma no_P3_plus_edge {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u w1 w2 w4 : Fin n}
    (hu1 : u ≠ w1) (hu2 : u ≠ w2) (hu4 : u ≠ w4)
    (hw12 : w1 ≠ w2) (hw14 : w1 ≠ w4) (hw24 : w2 ≠ w4)
    {a0 a1 a2 a3 a4 : Fin 5}
    (h01 : a0 ≠ a1) (h02 : a0 ≠ a2) (h03 : a0 ≠ a3) (h04 : a0 ≠ a4)
    (h12 : a1 ≠ a2) (h13 : a1 ≠ a3) (h14 : a1 ≠ a4)
    (h23 : a2 ≠ a3) (h24 : a2 ≠ a4) (h34 : a3 ≠ a4)
    (h1_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w1 s(x, y) = if s(x, y) = s(a0, a1) then 1 else 0)
    (h1_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a0, a1) → X A B x y u w1 = 0)
    (h2_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w2 s(x, y) = if s(x, y) = s(a1, a2) then 1 else 0)
    (h2_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a1, a2) → X A B x y u w2 = 0)
    (h4_e : ∀ x y : Fin 5, x ≠ y → edgeH A B u w4 s(x, y) = if s(x, y) = s(a3, a4) then 1 else 0)
    (h4_z : ∀ x y : Fin 5, x ≠ y → s(x, y) ≠ s(a3, a4) → X A B x y u w4 = 0)
    (hc12 : pairC A B w1 w2 = 2) (hc14 : pairC A B w1 w4 = 2) (hc24 : pairC A B w2 w4 = 2) :
    False := by
  have hiff12 : ∀ x y : Fin 5, x ≠ y →
      (edgeH A B w1 w2 s(x, y) = 1 ↔ s(x, y) = s(a0, a2) ∨ s(x, y) = s(a3, a4)) := by
    apply K2K3_adjacent h01.symm h12 h13 h14 h02 h03 h04 h23 h24 h34 (edgeH A B w1 w2)
    · calc (supp5 (edgeH A B w1 w2)).card ≤ pairC A B w1 w2 := card_supp5_edgeH_le_pairC A B w1 w2
        _ = 2 := hc12
    · intro x y z hxy hxz hyz
      have ht := triSum_edgeH A B hu1 hu2 hw12 hxy hxz hyz
      rw [h1_e x y hxy, h1_e y z hyz, h1_e x z hxz,
          h2_e x y hxy, h2_e y z hyz, h2_e x z hxz] at ht
      have hsw : s(a1, a0) = s(a0, a1) := Sym2.eq_swap
      rw [hsw]
      linear_combination ht
  have hz12 := pairC_eq_two_of_supp5 A B hc12 (mem_E5_pair h02) (mem_E5_pair h34)
    (by simp [h03, h04]) hiff12
  -- For (w1, w4): missing vertex a2, so every crossed pair contains a2!
  have hdisj14 := K2K3_disjoint h02.symm h12.symm h23 h24 h01 h03 h04 h13 h14 h34 (edgeH A B w1 w4)
    (by calc (supp5 (edgeH A B w1 w4)).card ≤ pairC A B w1 w4 := card_supp5_edgeH_le_pairC A B w1 w4
          _ = 2 := hc14)
    (by intro x y z hxy hxz hyz
        have ht := triSum_edgeH A B hu1 hu4 hw14 hxy hxz hyz
        rw [h1_e x y hxy, h1_e y z hyz, h1_e x z hxz,
            h4_e x y hxy, h4_e y z hyz, h4_e x z hxz] at ht
        linear_combination ht)
  have hz14_no2 : ∀ x y : Fin 5, x ≠ y → x ≠ a2 → y ≠ a2 → X A B x y w1 w4 = 0 := by
    intro x y hxy hx2 hy2
    rcases hdisj14 with hA | hB
    · exact pairC_eq_two_of_supp5 A B hc14 (mem_E5_pair h02.symm) (mem_E5_pair h12.symm)
        (by simp [h01, h02.symm, h12.symm]) hA x y hxy
        (by simp [hx2, hy2]) (by simp [hx2, hy2])
    · exact pairC_eq_two_of_supp5 A B hc14 (mem_E5_pair h23) (mem_E5_pair h24)
        (by simp [h34, h24]) hB x y hxy
        (by simp [hx2, hy2]) (by simp [hx2, hy2])
  -- For (w2, w4): missing vertex a0 -> either {s(a0,a1), s(a0,a2)} or {s(a0,a3), s(a0,a4)}!
  have hdisj24 := K2K3_disjoint h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 (edgeH A B w2 w4)
    (by calc (supp5 (edgeH A B w2 w4)).card ≤ pairC A B w2 w4 := card_supp5_edgeH_le_pairC A B w2 w4
          _ = 2 := hc24)
    (by intro x y z hxy hxz hyz
        have ht := triSum_edgeH A B hu2 hu4 hw24 hxy hxz hyz
        rw [h2_e x y hxy, h2_e y z hyz, h2_e x z hxz,
            h4_e x y hxy, h4_e y z hyz, h4_e x z hxz] at ht
        linear_combination ht)
  -- Equation 1: C4({a0, a2}, {u, w2}) disjoint C4({a1, a4}, {w1, w4})
  have eq1 := C4_disjoint_even A B (a0 := a0) (a1 := a2) (a2 := a1) (a3 := a4)
    (b0 := u) (b1 := w2) (b2 := w1) (b3 := w4) hu1 hu4 hw12.symm hw24
  -- Equation 2: C4({a0, a3}, {u, w4}) disjoint C4({a1, a4}, {w1, w2})
  have eq2 := C4_disjoint_even A B (a0 := a0) (a1 := a3) (a2 := a1) (a3 := a4)
    (b0 := u) (b1 := w4) (b2 := w1) (b3 := w2) hu1 hu2 hw14.symm hw24.symm
  -- Common zeros in eq1:
  have p1 : X A B a0 a1 u w4 = 0 := h4_z a0 a1 h01 (by simp [h03, h04])
  have p2 : X A B a0 a1 w2 w1 = 0 := by
    rw [X_symm A B h01.symm]
    exact hz12 a1 a0 h01.symm (by simp [h12, h01.symm]) (by simp [h13, h14])
  have p3 : X A B a0 a4 u w1 = 0 := h1_z a0 a4 h04 (by simp [h01, h14.symm])
  have p4 : X A B a0 a4 u w4 = 0 := h4_z a0 a4 h04 (by simp [h03, h04])
  have p5 : X A B a0 a4 w2 w1 = 0 := by
    rw [X_symm A B h04.symm]
    exact hz12 a4 a0 h04.symm (by simp [h04.symm, h24.symm]) (by simp [h03, h04])
  have p6 : X A B a2 a1 u w1 = 0 := h1_z a2 a1 h12.symm (by simp [h02.symm, h12.symm])
  have p7 : X A B a2 a1 u w4 = 0 := h4_z a2 a1 h12.symm (by simp [h23, h24])
  have p8 : X A B a2 a1 w2 w1 = 0 := by
    rw [X_symm A B h12]
    exact hz12 a1 a2 h12 (by simp [h01.symm, h12]) (by simp [h13, h14])
  have p9 : X A B a2 a4 u w1 = 0 := h1_z a2 a4 h24 (by simp [h02.symm, h12.symm])
  have p10 : X A B a2 a4 u w4 = 0 := h4_z a2 a4 h24 (by simp [h23, h24])
  have p11 : X A B a2 a4 w2 w1 = 0 := by
    rw [X_symm A B h24.symm]
    exact hz12 a4 a2 h24.symm (sym2_ne_left h04.symm h24.symm) (sym2_ne_right h23 h24)
  rw [p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11] at eq1
  -- Common zeros in eq2:
  have q1 : X A B a0 a1 u w2 = 0 := h2_z a0 a1 h01 (sym2_ne_left h01 h02)
  have q2 : X A B a0 a1 w4 w1 = 0 := by rw [X_symm A B h01.symm]; exact hz14_no2 a1 a0 h01.symm h12 h02
  have q3 : X A B a0 a4 u w1 = 0 := p3
  have q4 : X A B a0 a4 u w2 = 0 := h2_z a0 a4 h04 (sym2_ne_left h01 h02)
  have q5 : X A B a0 a4 w4 w1 = 0 := by rw [X_symm A B h04.symm]; exact hz14_no2 a4 a0 h04.symm h24.symm h02
  have q6 : X A B a3 a1 u w1 = 0 := h1_z a3 a1 h13.symm (sym2_ne_left h03.symm h13.symm)
  have q7 : X A B a3 a1 u w2 = 0 := h2_z a3 a1 h13.symm (sym2_ne_left h13.symm h23.symm)
  have q8 : X A B a3 a1 w4 w1 = 0 := by rw [X_symm A B h13]; exact hz14_no2 a1 a3 h13 h12 h23.symm
  have q9 : X A B a3 a4 u w1 = 0 := h1_z a3 a4 h34 (sym2_ne_left h03.symm h13.symm)
  have q10 : X A B a3 a4 u w2 = 0 := h2_z a3 a4 h34 (sym2_ne_left h13.symm h23.symm)
  have q11 : X A B a3 a4 w4 w1 = 0 := by rw [X_symm A B h34.symm]; exact hz14_no2 a4 a3 h34.symm h24.symm h23.symm
  rw [q1, q2, q3, q4, q5, q6, q7, q8, q9, q10, q11] at eq2
  rcases hdisj24 with hA | hB
  · have hz24 := pairC_eq_two_of_supp5 A B hc24 (mem_E5_pair h01) (mem_E5_pair h02)
      (sym2_ne_right h01.symm h12) hA
    have r1 : X A B a0 a4 w2 w4 = 0 := hz24 a0 a4 h04 (sym2_ne_right h04.symm h14.symm) (sym2_ne_right h04.symm h24.symm)
    have r2 : X A B a2 a1 w2 w4 = 0 := hz24 a2 a1 h12.symm (sym2_ne_left h02.symm h12.symm) (sym2_ne_right h01.symm h12)
    have r3 : X A B a2 a4 w2 w4 = 0 := hz24 a2 a4 h24 (sym2_ne_left h02.symm h12.symm) (sym2_ne_right h04.symm h24.symm)
    have s1 : X A B a0 a4 w4 w2 = 0 := by
      rw [X_symm A B h04.symm]
      exact hz24 a4 a0 h04.symm (sym2_ne_left h04.symm h14.symm) (sym2_ne_left h04.symm h24.symm)
    have s2 : X A B a3 a1 w4 w2 = 0 := by
      rw [X_symm A B h13]
      exact hz24 a1 a3 h13 (sym2_ne_right h03.symm h13.symm) (sym2_ne_right h03.symm h23.symm)
    have s3 : X A B a3 a4 w4 w2 = 0 := by
      rw [X_symm A B h34.symm]
      exact hz24 a4 a3 h34.symm (sym2_ne_left h04.symm h14.symm) (sym2_ne_left h04.symm h24.symm)
    rw [r1, r2, r3] at eq1
    rw [s1, s2, s3] at eq2
    rw [← X_symm A B h01 (j := w4) (j' := w2)] at eq2
    have hedge : X A B a0 a1 w2 w4 + X A B a1 a0 w2 w4 = 1 := (hA a0 a1 h01).mpr (Or.inl rfl)
    have hsum : (1 : ZMod 2) = 0 := by
      linear_combination eq1 + eq2 - hedge - zmod2_two * X A B a0 a1 u w1
    exact one_ne_zero hsum
  · have hz24 := pairC_eq_two_of_supp5 A B hc24 (mem_E5_pair h03) (mem_E5_pair h04)
      (sym2_ne_right h03.symm h34) hB
    have r1 : X A B a0 a1 w2 w4 = 0 := hz24 a0 a1 h01 (sym2_ne_right h01.symm h13) (sym2_ne_right h01.symm h14)
    have r2 : X A B a2 a1 w2 w4 = 0 := hz24 a2 a1 h12.symm (sym2_ne_left h02.symm h23) (sym2_ne_left h02.symm h24)
    have r3 : X A B a2 a4 w2 w4 = 0 := hz24 a2 a4 h24 (sym2_ne_left h02.symm h23) (sym2_ne_left h02.symm h24)
    have s1 : X A B a0 a1 w4 w2 = 0 := by
      rw [X_symm A B h01.symm]
      exact hz24 a1 a0 h01.symm (sym2_ne_left h01.symm h13) (sym2_ne_left h01.symm h14)
    have s2 : X A B a3 a1 w4 w2 = 0 := by
      rw [X_symm A B h13]
      exact hz24 a1 a3 h13 (sym2_ne_left h01.symm h13) (sym2_ne_left h01.symm h14)
    have s3 : X A B a3 a4 w4 w2 = 0 := by
      rw [X_symm A B h34.symm]
      exact hz24 a4 a3 h34.symm (sym2_ne_left h04.symm h34.symm) (sym2_ne_right h03.symm h34)
    rw [r1, r2, r3] at eq1
    rw [s1, s2, s3] at eq2
    rw [← X_symm A B h04 (j := w4) (j' := w2)] at eq2
    have hedge : X A B a0 a4 w2 w4 + X A B a4 a0 w2 w4 = 1 := (hB a0 a4 h04).mpr (Or.inr rfl)
    have hsum : (1 : ZMod 2) = 0 := by
      linear_combination eq1 + eq2 - hedge - zmod2_two * X A B a0 a1 u w1
    exact one_ne_zero hsum

-- Part 6: The odd-n induction `wt_K5_odd`

lemma wt_dropRight_add_deg {n : ℕ}
    (A : Fin 5 → Fin (n + 1) → Fin 5 → ZMod 2) (B : Fin 5 → Fin (n + 1) → Fin (n + 1) → ZMod 2)
    (u : Fin (n + 1)) :
    wt A B = wt (dropRightA u A) (dropRightB u B) +
      ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v := by
  have h2 := two_mul_wt_eq_sum_pairC A B
  have h2' := two_mul_wt_eq_sum_pairC (dropRightA u A) (dropRightB u B)
  have hpair_drop : ∀ x y : Fin n,
      pairC (dropRightA u A) (dropRightB u B) x y = pairC A B (u.succAbove x) (u.succAbove y) := by
    intro x y; unfold pairC; congr 1; ext p; simp [X_dropRight]
  have hsum_drop :
      (∑ x : Fin n, ∑ y ∈ Finset.univ.filter (· ≠ x), pairC (dropRightA u A) (dropRightB u B) x y) =
      ∑ a ∈ Finset.univ.filter (· ≠ u), ∑ b ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ a), pairC A B a b := by
    simp_rw [hpair_drop]
    refine Finset.sum_bij (fun x _ => u.succAbove x) ?_ ?_ ?_ ?_
    · intro x _; simp [Fin.succAbove_ne]
    · intro x1 _ x2 _ h; exact Fin.succAbove_right_injective h
    · intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      obtain ⟨x, rfl⟩ := Fin.exists_succAbove_eq ha
      exact ⟨x, Finset.mem_univ x, rfl⟩
    · intro x _
      refine Finset.sum_bij (fun y _ => u.succAbove y) ?_ ?_ ?_ ?_
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        exact ⟨Fin.succAbove_ne u y, Fin.succAbove_right_injective.ne hy⟩
      · intro y1 _ y2 _ h; exact Fin.succAbove_right_injective h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hb.1
        refine ⟨y, ?_, hy⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro hxy; exact hb.2 (by rw [← hy, hxy])
      · intro _ _; rfl
  have hsplit_all :
      (∑ a : Fin (n + 1), ∑ b ∈ Finset.univ.filter (· ≠ a), pairC A B a b) =
      (∑ b ∈ Finset.univ.filter (· ≠ u), pairC A B u b) +
      ∑ a ∈ Finset.univ.filter (· ≠ u),
        (pairC A B a u + ∑ b ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ a), pairC A B a b) := by
    rw [← Finset.add_sum_erase Finset.univ
      (fun a => ∑ b ∈ Finset.univ.filter (· ≠ a), pairC A B a b) (Finset.mem_univ u)]
    have her : (Finset.univ : Finset (Fin (n + 1))).erase u = Finset.univ.filter (· ≠ u) := by
      ext a; simp
    rw [her]
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have hfa : Finset.univ.filter (· ≠ a) = insert u ((Finset.univ.filter (· ≠ u)).filter (· ≠ a)) := by
      ext b; by_cases hb : b = u
      · subst hb; simp [ha.symm]
      · simp [hb]
    rw [hfa, Finset.sum_insert (by simp)]
  have hsym_sum :
      (∑ a ∈ Finset.univ.filter (· ≠ u), pairC A B a u) =
      ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v :=
    Finset.sum_congr rfl fun a _ => pairC_comm A B a u
  rw [Finset.sum_add_distrib, hsym_sum] at hsplit_all
  rw [← hsum_drop, ← h2'] at hsplit_all
  omega

lemma pairC_triple_ge_four {n : ℕ}
    (A : Fin 5 → Fin n → Fin 5 → ZMod 2) (B : Fin 5 → Fin n → Fin n → ZMod 2)
    {u v w : Fin n} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    4 ≤ pairC A B u v + pairC A B u w + pairC A B v w := by
  -- Sort {u, v, w} into an order-preserving embedding φ : Fin 3 → Fin n!
  have hsort : ∃ φ : Fin 3 → Fin n, StrictMono φ ∧
      ({φ 0, φ 1, φ 2} : Finset (Fin n)) = {u, v, w} := by
    let S : Finset (Fin n) := {u, v, w}
    have hcard : S.card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw]
    let e := S.orderIsoOfFin hcard
    refine ⟨fun i => (e i).val, fun i j hij => e.strictMono hij, ?_⟩
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · simpa only [S, Finset.mem_insert, Finset.mem_singleton] using (e 0).property
      · simpa only [S, Finset.mem_insert, Finset.mem_singleton] using (e 1).property
      · simpa only [S, Finset.mem_insert, Finset.mem_singleton] using (e 2).property
    · intro hx
      have hxS : x ∈ S := by simpa [S] using hx
      let k : Fin 3 := e.symm ⟨x, hxS⟩
      have hk : (e k).val = x := congrArg Subtype.val (e.apply_symm_apply ⟨x, hxS⟩)
      have hk3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
      rcases hk3 with h0 | h1 | h2
      · left; rw [← h0]; exact hk.symm
      · right; left; rw [← h1]; exact hk.symm
      · right; right; rw [← h2]; exact hk.symm
  obtain ⟨φ, hφ_mono, hφ_set⟩ := hsort
  let A3 : Fin 5 → Fin 3 → Fin 5 → ZMod 2 := fun i j i' => A i (φ j) i'
  let B3 : Fin 5 → Fin 3 → Fin 3 → ZMod 2 := fun i j j' => B i (φ j) (φ j')
  have hX3 : ∀ i i' j j', X A3 B3 i i' j j' = X A B i i' (φ j) (φ j') := by
    intro i i' j j'; unfold X A3 B3
    have h1 : (j < j') ↔ (φ j < φ j') := hφ_mono.lt_iff_lt.symm
    have h2 : (j' < j) ↔ (φ j' < φ j) := hφ_mono.lt_iff_lt.symm
    simp only [h1, h2]
  have hpair3 : ∀ j j' : Fin 3, pairC A3 B3 j j' = pairC A B (φ j) (φ j') := by
    intro j j'; unfold pairC; congr 1; ext p; simp [hX3]
  have h4 := wt_K53_ge_four A3 B3
  have h2wt := two_mul_wt_eq_sum_pairC A3 B3
  have hfin3 : (∑ x : Fin 3, ∑ y ∈ Finset.univ.filter (· ≠ x), pairC A3 B3 x y) =
      2 * (pairC A3 B3 0 1 + pairC A3 B3 0 2 + pairC A3 B3 1 2) := by
    rw [Fin.sum_univ_three]
    have f0 : (Finset.univ.filter (· ≠ (0 : Fin 3))) = {1, 2} := by ext x; fin_cases x <;> simp
    have f1 : (Finset.univ.filter (· ≠ (1 : Fin 3))) = {0, 2} := by ext x; fin_cases x <;> simp
    have f2 : (Finset.univ.filter (· ≠ (2 : Fin 3))) = {0, 1} := by ext x; fin_cases x <;> simp
    rw [f0, f1, f2, Finset.sum_pair (by omega : (1 : Fin 3) ≠ 2),
        Finset.sum_pair (by omega : (0 : Fin 3) ≠ 2),
        Finset.sum_pair (by omega : (0 : Fin 3) ≠ 1)]
    rw [pairC_comm A3 B3 1 0, pairC_comm A3 B3 2 0, pairC_comm A3 B3 2 1]
    omega
  have hge : 4 ≤ pairC A B (φ 0) (φ 1) + pairC A B (φ 0) (φ 2) + pairC A B (φ 1) (φ 2) := by
    rw [← hpair3 0 1, ← hpair3 0 2, ← hpair3 1 2]; omega
  -- Show the unordered triple {φ 0, φ 1, φ 2} = {u, v, w} gives the same sum!
  have hsum_eq :
      pairC A B (φ 0) (φ 1) + pairC A B (φ 0) (φ 2) + pairC A B (φ 1) (φ 2) =
      pairC A B u v + pairC A B u w + pairC A B v w := by
    have hm0 : φ 0 ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hφ_set]; simp
    have hm1 : φ 1 ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hφ_set]; simp
    have hm2 : φ 2 ∈ ({u, v, w} : Finset (Fin n)) := by rw [← hφ_set]; simp
    have h01 : φ 0 ≠ φ 1 := (hφ_mono (by omega : (0 : Fin 3) < 1)).ne
    have h02 : φ 0 ≠ φ 2 := (hφ_mono (by omega : (0 : Fin 3) < 2)).ne
    have h12 : φ 1 ≠ φ 2 := (hφ_mono (by omega : (1 : Fin 3) < 2)).ne
    have hc1 := pairC_comm A B v u
    have hc2 := pairC_comm A B w u
    have hc3 := pairC_comm A B w v
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm0 hm1 hm2
    rcases hm0 with h0 | h0 | h0 <;> rcases hm1 with h1 | h1 | h1 <;> rcases hm2 with h2 | h2 | h2
    all_goals first
      | (exfalso; exact h01 (h0.trans h1.symm))
      | (exfalso; exact h02 (h0.trans h2.symm))
      | (exfalso; exact h12 (h1.trans h2.symm))
      | (rw [h0, h1, h2]; try omega)
  omega

/-- Delete two distinct right vertices `u ≠ v` from `Fin (n + 2)` and relate `wt`. -/
lemma wt_dropTwo {n : ℕ}
    (A : Fin 5 → Fin (n + 2) → Fin 5 → ZMod 2) (B : Fin 5 → Fin (n + 2) → Fin (n + 2) → ZMod 2)
    {u v : Fin (n + 2)} (huv : u ≠ v) :
    ∃ (A' : Fin 5 → Fin n → Fin 5 → ZMod 2) (B' : Fin 5 → Fin n → Fin n → ZMod 2),
      wt A B = wt A' B' + pairC A B u v +
        ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), (pairC A B u w + pairC A B v w) := by
  obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq huv.symm
  let A1 := dropRightA u A
  let B1 := dropRightB u B
  let A2 := dropRightA v' A1
  let B2 := dropRightB v' B1
  refine ⟨A2, B2, ?_⟩
  have h1 := wt_dropRight_add_deg A B u
  have h2 := wt_dropRight_add_deg A1 B1 v'
  have hdeg1 :
      (∑ x ∈ Finset.univ.filter (· ≠ u), pairC A B u x) =
      pairC A B u v + ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), pairC A B u w := by
    have hset : Finset.univ.filter (· ≠ u) =
        insert v ((Finset.univ.filter (· ≠ u)).filter (· ≠ v)) := by
      ext x; by_cases hx : x = v
      · subst hx; simp [huv.symm]
      · simp [hx]
    conv_lhs => rw [hset]
    rw [Finset.sum_insert (by simp)]
  have hdeg2 :
      (∑ y ∈ Finset.univ.filter (· ≠ v'), pairC A1 B1 v' y) =
      ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), pairC A B v w := by
    refine Finset.sum_bij (fun y _ => u.succAbove y) ?_ ?_ ?_ ?_
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨Fin.succAbove_ne u y, fun h => hy ?_⟩
      exact Fin.succAbove_right_injective (h.trans hv'.symm)
    · intro y1 _ y2 _ h; exact Fin.succAbove_right_injective h
    · intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      obtain ⟨y, hy⟩ := Fin.exists_succAbove_eq hw.1
      refine ⟨y, ?_, hy⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro h; exact hw.2 (by rw [← hy, h, hv'])
    · intro y _
      unfold pairC A1 B1
      congr 1; ext p; simp [X_dropRight, hv']
  rw [Finset.sum_add_distrib, h1, hdeg1]
  change wt A1 B1 + (pairC A B u v + ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), pairC A B u w) = _
  rw [h2, hdeg2]
  dsimp only [A2, B2]
  ring

/-- Parity of `wt A B` for `m = 5` and odd `n`: `2 ∣ wt A B`. -/
lemma even_wt_K5_odd {k : ℕ}
    (A : Fin 5 → Fin (2 * k + 1) → Fin 5 → ZMod 2)
    (B : Fin 5 → Fin (2 * k + 1) → Fin (2 * k + 1) → ZMod 2) :
    2 ∣ wt A B := by
  obtain ⟨f, hf⟩ := K5_pairC_parity A B
  have hwt_lt : wt A B =
      ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
        pairC A B p.1 p.2 := by
    have h2 := two_mul_wt_eq_sum_pairC A B
    have hsum : (∑ u : Fin (2 * k + 1), ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v) =
        2 * ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
          pairC A B p.1 p.2 := by
      have h1 : (∑ u : Fin (2 * k + 1), ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v) =
          ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 ≠ p.2),
            pairC A B p.1 p.2 := by
        rw [Finset.sum_filter]
        rw [show (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))) = Finset.univ ×ˢ Finset.univ from rfl,
            Finset.sum_product]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ => by by_cases h : u = v <;> simp [h, ne_comm]
      rw [h1]
      have hunion :
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.1 ≠ p.2) =
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.1 < p.2) ∪
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.2 < p.1) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ne_iff_lt_or_gt
      have hdisj : Disjoint
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.1 < p.2)
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p => p.2 < p.1) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp at h1 h2; omega
      have hgt :
          (∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.2 < p.1),
            pairC A B p.1 p.2) =
          ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
            pairC A B p.1 p.2 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp; simp at hp ⊢; exact hp
        · intro p1 _ p2 _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
        · intro q hq; simp at hq; exact ⟨(q.2, q.1), by simp [hq], rfl⟩
        · intro p _; exact pairC_comm A B p.1 p.2
      rw [hunion, Finset.sum_union hdisj, hgt]; omega
    omega
  have hmod : (wt A B : ZMod 2) = 0 := by
    rw [hwt_lt, Nat.cast_sum]
    have hcongr :
        (∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
          (pairC A B p.1 p.2 : ZMod 2)) =
        ∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
          (f p.1 + f p.2) :=
      Finset.sum_congr rfl fun p hp => hf p.1 p.2 (Finset.mem_filter.mp hp).2.ne
    rw [hcongr]
    let B0 := Finset.univ.filter fun u : Fin (2 * k + 1) => f u = 0
    let B1 := Finset.univ.filter fun u : Fin (2 * k + 1) => f u = 1
    have hsum_eq :
        (∑ p ∈ (Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter (fun p => p.1 < p.2),
          (f p.1 + f p.2)) = ((B0.card * B1.card : ℕ) : ZMod 2) := by
      have hcard : B0.card * B1.card =
          ((Finset.univ : Finset (Fin (2 * k + 1) × Fin (2 * k + 1))).filter fun p =>
            p.1 < p.2 ∧ f p.1 + f p.2 = 1).card := by
        rw [← Finset.card_product]
        refine Finset.card_bij
          (fun p _ => if p.1 < p.2 then (p.1, p.2) else (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [B0, B1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hne : p.1 ≠ p.2 := by intro h; rw [h, hp.2] at hp; exact one_ne_zero hp.1
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · simp [if_pos hlt, hlt, hp.1, hp.2]
          · simp [if_neg (not_lt.mpr hgt.le), hgt, hp.1, hp.2]
        · intro p1 hp1 p2 hp2 heq
          simp only [B0, B1, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          split_ifs at heq with c1 c2 c2
          · simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.1 heq.2
          · simp only [Prod.mk.injEq] at heq; exfalso; rw [heq.1, hp2.2] at hp1; exact one_ne_zero hp1.1
          · simp only [Prod.mk.injEq] at heq; exfalso; rw [heq.1, hp2.1] at hp1; exact zero_ne_one hp1.2
          · simp only [Prod.mk.injEq] at heq; exact Prod.ext heq.2 heq.1
        · intro q hq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
          rcases zmod2_eq_zero_or_one (f q.1) with h1 | h1 <;>
            rcases zmod2_eq_zero_or_one (f q.2) with h2 | h2
          · rw [h1, h2, add_zero] at hq; exact absurd hq.2 zero_ne_one
          · exact ⟨(q.1, q.2), by simp [B0, B1, h1, h2], by simp [hq.1]⟩
          · exact ⟨(q.2, q.1), by simp [B0, B1, h1, h2], by simp [not_lt.mpr hq.1.le]⟩
          · rw [h1, h2] at hq
            have : (1 : ZMod 2) + 1 = 0 := rfl
            rw [this] at hq; exact absurd hq.2 zero_ne_one
      rw [hcard, Finset.card_filter, Nat.cast_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun p _ => ?_
      by_cases hlt : p.1 < p.2
      · rw [if_pos hlt]
        rcases zmod2_eq_zero_or_one (f p.1 + f p.2) with h0 | h1
        · simp [hlt, h0]
        · simp [hlt, h1]
      · simp [hlt]
    rw [hsum_eq]
    have hsum_card : B0.card + B1.card = 2 * k + 1 := by
      have hunion : B0 ∪ B1 = Finset.univ := by
        ext u; simp only [B0, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact zmod2_eq_zero_or_one (f u)
      have hdisj : Disjoint B0 B1 := by
        rw [Finset.disjoint_left]; intro u h0 h1
        simp only [B0, B1, Finset.mem_filter] at h0 h1
        rw [h0.2] at h1; exact zero_ne_one h1.2
      rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hdvd : 2 ∣ B0.card * B1.card := by
      rcases Nat.even_or_odd B0.card with ⟨r, hr⟩ | ⟨r, hr⟩
      · exact ⟨r * B1.card, by rw [hr]; ring⟩
      · have : ∃ s, B1.card = 2 * s := ⟨k - r, by omega⟩
        rcases this with ⟨s, hs⟩
        exact ⟨B0.card * s, by rw [hs]; ring⟩
    exact (ZMod.natCast_eq_zero_iff _ 2).mpr hdvd
  exact (ZMod.natCast_eq_zero_iff _ 2).mp hmod

/-- Main inductive theorem: for every `k ≥ 1`, `4 * k * k ≤ wt A B` on `K_{5, 2*k+1}`. -/
lemma wt_K5_odd : ∀ k : ℕ, 1 ≤ k →
    ∀ (A : Fin 5 → Fin (2 * k + 1) → Fin 5 → ZMod 2)
      (B : Fin 5 → Fin (2 * k + 1) → Fin (2 * k + 1) → ZMod 2),
      4 * k * k ≤ wt A B := by
  intro k hk
  induction k with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; intro A B; exact wt_K53_ge_four A B
    · have hm1 : 1 ≤ m := by omega
      have hih := ih hm1
      -- Step 1: even bound on Fin (2 * m + 2)
      have heven : ∀ (A' : Fin 5 → Fin (2 * m + 2) → Fin 5 → ZMod 2)
          (B' : Fin 5 → Fin (2 * m + 2) → Fin (2 * m + 2) → ZMod 2),
          4 * (m + 1) * m ≤ wt A' B' := by
        intro A' B'
        have hd := wt_double_count_right (m := 5) (n := 2 * m + 1) (L := 4 * m * m)
          (by omega) hih A' B'
        have hmul : (2 * m) * (4 * (m + 1) * m) ≤ (2 * m) * wt A' B' := by
          have : (2 * m + 1 - 1) = 2 * m := by omega
          rw [this] at hd
          nlinarith
        exact Nat.le_of_mul_le_mul_left hmul (by omega)
      -- Step 2: odd step on Fin (2 * (m + 1) + 1) = Fin (2 * m + 3)
      set K := m + 1 with hK_def
      intro A B
      have hK2 : 2 ≤ K := by omega
      have hK_sq : 4 ≤ 4 * K * K := by nlinarith
      -- Double count from 2*K to 2*K+1 gives wt A B >= 4*K*K - 2
      have hd := wt_double_count_right (m := 5) (n := 2 * m + 2) (L := 4 * K * m)
        (by omega) heven A B
      by_contra hlt
      have hge2 : 4 * K * K - 2 ≤ wt A B := by
        have hsub : 2 * m + 2 - 1 = 2 * m + 1 := by omega
        rw [hsub] at hd
        by_contra hlt2
        have hle3 : wt A B + 3 ≤ 4 * K * K := by omega
        have h1 : (2 * m + 1) * (wt A B + 3) ≤ (2 * m + 1) * (4 * K * K) :=
          Nat.mul_le_mul_left _ hle3
        have h2 : (2 * m + 2 + 1) * (4 * K * m) + 3 * (2 * m + 1) + 1 =
            (2 * m + 1) * (4 * K * K) + 2 * m := by
          rw [hK_def]; ring
        have h3 : (2 * m + 1) * (wt A B + 3) = (2 * m + 1) * wt A B + 3 * (2 * m + 1) := by ring
        omega
      have hev_wt : 2 ∣ wt A B := even_wt_K5_odd A B
      have hwt_eq : wt A B = 4 * K * K - 2 := by
        rcases hev_wt with ⟨q, hq⟩
        have h2K : 2 ∣ 4 * K * K := ⟨2 * K * K, by ring⟩
        rcases h2K with ⟨p, hp⟩
        omega
      -- Subcase A: no antipodal pair (pairC u v = 0)
      have hpos : ∀ u v : Fin (2 * K + 1), u ≠ v → 1 ≤ pairC A B u v := by
        intro u v huv
        by_contra h0'
        have h0 : pairC A B u v = 0 := by omega
        obtain ⟨A2, B2, hdrop2⟩ := wt_dropTwo (n := 2 * m + 1) A B huv
        have hih2 : 4 * m * m ≤ wt A2 B2 := hih A2 B2
        have htrip : ∀ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v),
            4 ≤ pairC A B u w + pairC A B v w := by
          intro w hw
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
          have h4 := pairC_triple_ge_four A B huv hw.1.symm hw.2.symm
          omega
        have hcard_rem : ((Finset.univ.filter (· ≠ u)).filter (· ≠ v)).card = 2 * m + 1 := by
          have hcomp : (Finset.univ.filter (· ≠ u)).filter (· ≠ v) =
              (Finset.univ : Finset (Fin (2 * K + 1))) \ {u, v} := by ext w; simp
          rw [hcomp, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
              Finset.card_pair huv]
          omega
        have hsum4 : 4 * (2 * m + 1) ≤
            ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), (pairC A B u w + pairC A B v w) := by
          calc 4 * (2 * m + 1)
              = ∑ _w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v), 4 := by
                rw [Finset.sum_const, hcard_rem, smul_eq_mul, mul_comm]
            _ ≤ _ := Finset.sum_le_sum htrip
        have h4K : 4 * K * K ≤ wt A B := by
          calc 4 * K * K = 4 * m * m + 4 * (2 * m + 1) := by rw [hK_def]; ring
            _ ≤ wt A2 B2 + ∑ w ∈ (Finset.univ.filter (· ≠ u)).filter (· ≠ v),
                (pairC A B u w + pairC A B v w) := Nat.add_le_add hih2 hsum4
            _ = wt A B := by
              rw [hdrop2, h0, add_zero]
              congr 1
        omega
      -- Degree of each vertex u: deg u <= 4 * K - 2
      let deg : Fin (2 * K + 1) → ℕ := fun u => ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v
      have hdeg_le : ∀ u : Fin (2 * K + 1), deg u ≤ 4 * K - 2 := by
        intro u
        have hdu := wt_dropRight_add_deg A B u
        have hdrop_ge : 4 * K * m ≤ wt (dropRightA u A) (dropRightB u B) := heven _ _
        have hdiff : 4 * K * K = 4 * K * m + 4 * K := by rw [hK_def]; ring
        have hsub_eq : 4 * K * K - 2 = 4 * K * m + (4 * K - 2) := by omega
        change ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v ≤ 4 * K - 2
        omega
      have hsum_deg : ∑ u : Fin (2 * K + 1), deg u = 8 * K * K - 4 := by
        have h2 := two_mul_wt_eq_sum_pairC A B
        have h8 : 8 * K * K = 2 * (4 * K * K) := by ring
        have h2sub : 2 * (4 * K * K - 2) = 8 * K * K - 4 := by omega
        change ∑ u : Fin (2 * K + 1), ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v = _
        omega
      have hsum_slack : ∑ u : Fin (2 * K + 1), (4 * K - 2 - deg u) = 2 := by
        have hadd : ∑ u : Fin (2 * K + 1), (4 * K - 2 - deg u) + ∑ u : Fin (2 * K + 1), deg u =
            ∑ _u : Fin (2 * K + 1), (4 * K - 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun u _ => Nat.sub_add_cancel (hdeg_le u)
        have hconst : ∑ _u : Fin (2 * K + 1), (4 * K - 2) = (2 * K + 1) * (4 * K - 2) := by
          simp
        rw [hconst, hsum_deg] at hadd
        have hprod : (2 * K + 1) * (4 * K - 2) = 8 * K * K - 2 := by
          zify [show 2 ≤ 4 * K by omega, show 2 ≤ 8 * K * K by nlinarith]
          ring
        have h84 : 4 ≤ 8 * K * K := by nlinarith
        omega
      -- Parity coloring f with B0.card even and B1.card odd!
      obtain ⟨f0, hf0⟩ := K5_pairC_parity A B
      have hex_f : ∃ f : Fin (2 * K + 1) → ZMod 2,
          (∀ u v, u ≠ v → (pairC A B u v : ZMod 2) = f u + f v) ∧
          Even (Finset.univ.filter fun u : Fin (2 * K + 1) => f u = 0).card := by
        let S0 := Finset.univ.filter fun u : Fin (2 * K + 1) => f0 u = 0
        let S1 := Finset.univ.filter fun u : Fin (2 * K + 1) => f0 u = 1
        have hsum_c : S0.card + S1.card = 2 * K + 1 := by
          have hunion : S0 ∪ S1 = Finset.univ := by
            ext u; simp only [S0, S1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
            exact zmod2_eq_zero_or_one (f0 u)
          have hdisj : Disjoint S0 S1 := by
            rw [Finset.disjoint_left]; intro u h0 h1
            simp only [S0, S1, Finset.mem_filter] at h0 h1
            rw [h0.2] at h1; exact zero_ne_one h1.2
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        rcases Nat.even_or_odd S0.card with hev | hodd
        · exact ⟨f0, hf0, hev⟩
        · refine ⟨fun u => 1 + f0 u, fun u v huv => ?_, ?_⟩
          · rw [hf0 u v huv]
            have h11 : (1 : ZMod 2) + f0 u + (1 + f0 v) = f0 u + f0 v + 2 := by ring
            rw [h11, zmod2_two, add_zero]
          · have hEq : (Finset.univ.filter fun u : Fin (2 * K + 1) => 1 + f0 u = 0) = S1 := by
              ext u; simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
              rcases zmod2_eq_zero_or_one (f0 u) with h0 | h1
              · rw [h0, add_zero]; constructor
                · intro h; exact absurd h one_ne_zero
                · intro h; exact absurd h zero_ne_one
              · rw [h1]; constructor <;> intro _ <;> rfl
            rw [hEq]
            rcases hodd with ⟨r, hr⟩
            exact ⟨K - r, by omega⟩
      obtain ⟨f, hf, hB0_even⟩ := hex_f
      let B0 := Finset.univ.filter fun u : Fin (2 * K + 1) => f u = 0
      let B1 := Finset.univ.filter fun u : Fin (2 * K + 1) => f u = 1
      have hB_sum : B0.card + B1.card = 2 * K + 1 := by
        have hunion : B0 ∪ B1 = Finset.univ := by
          ext u; simp only [B0, B1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          exact zmod2_eq_zero_or_one (f u)
        have hdisj : Disjoint B0 B1 := by
          rw [Finset.disjoint_left]; intro u h0 h1
          simp only [B0, B1, Finset.mem_filter] at h0 h1
          rw [h0.2] at h1; exact zero_ne_one h1.2
        rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
      -- Same-part pairs have pairC >= 2!
      have hsame_ge2 : ∀ u v : Fin (2 * K + 1), u ≠ v → f u = f v → 2 ≤ pairC A B u v := by
        intro u v huv hfeq
        have h1 := hpos u v huv
        have hmod : (pairC A B u v : ZMod 2) = 0 := by
          rw [hf u v huv, hfeq]; exact zmod2_add_self _
        have hdvd : 2 ∣ pairC A B u v := (ZMod.natCast_eq_zero_iff _ 2).mp hmod
        rcases hdvd with ⟨q, hq⟩; omega
      -- Every u in B0 has odd deg u, hence 1 <= 4*K - 2 - deg u!
      have hB0_slack : ∀ u ∈ B0, 1 ≤ 4 * K - 2 - deg u := by
        intro u hu
        have hfu : f u = 0 := (Finset.mem_filter.mp hu).2
        have hdeg_mod : (deg u : ZMod 2) = 1 := by
          dsimp only [deg]
          rw [Nat.cast_sum]
          have hcongr : ∑ v ∈ Finset.univ.filter (· ≠ u), (pairC A B u v : ZMod 2) =
              ∑ v ∈ Finset.univ.filter (· ≠ u), f v :=
            Finset.sum_congr rfl fun v hv => by
              rw [hf u v (Finset.mem_filter.mp hv).2.symm, hfu, zero_add]
          rw [hcongr]
          have hfilt : ∑ v ∈ Finset.univ.filter (· ≠ u), f v = (B1.card : ZMod 2) := by
            have hsub : B1 ⊆ Finset.univ.filter (· ≠ u) := by
              intro v hv; simp only [B1, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
              intro hvu; subst hvu; rw [hfu] at hv; exact zero_ne_one hv
            rw [← Finset.sum_subset hsub]
            · have : ∀ v ∈ B1, f v = 1 := fun v hv => (Finset.mem_filter.mp hv).2
              rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_one]
            · intro v _ hv1
              rcases zmod2_eq_zero_or_one (f v) with h0 | h1
              · exact h0
              · exfalso; exact hv1 (Finset.mem_filter.mpr ⟨Finset.mem_univ v, h1⟩)
          rw [hfilt]
          rcases hB0_even with ⟨r, hr⟩
          change B0.card = r + r at hr
          have hB1_odd : B1.card = 2 * (K - r) + 1 := by omega
          rw [hB1_odd]; push_cast; linear_combination zmod2_two * ((K - r : ℕ) : ZMod 2)
        have hodd_deg : ¬ (2 ∣ deg u) := by
          intro hdvd
          have : (deg u : ZMod 2) = 0 := (ZMod.natCast_eq_zero_iff _ 2).mpr hdvd
          rw [hdeg_mod] at this; exact one_ne_zero this
        have hle := hdeg_le u
        omega
      have hB0_le2 : B0.card ≤ 2 := by
        calc B0.card = ∑ _u ∈ B0, 1 := by simp
          _ ≤ ∑ u ∈ B0, (4 * K - 2 - deg u) := Finset.sum_le_sum hB0_slack
          _ ≤ ∑ u : Fin (2 * K + 1), (4 * K - 2 - deg u) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
          _ = 2 := hsum_slack
      rcases hB0_even with ⟨r, hr⟩
      change B0.card = r + r at hr
      have hr_cases : B0.card = 0 ∨ B0.card = 2 := by omega
      rcases hr_cases with hB0_0 | hB0_2
      · -- Case B0.card = 0: all pairs >= 2!
        have hall1 : ∀ u : Fin (2 * K + 1), f u = 1 := by
          intro u
          rcases zmod2_eq_zero_or_one (f u) with h0 | h1
          · exfalso
            have hm : u ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ u, h0⟩
            rw [Finset.card_eq_zero.mp hB0_0] at hm; exact Finset.notMem_empty _ hm
          · exact h1
        have hdeg_ge : ∀ u : Fin (2 * K + 1), 4 * K ≤ deg u := by
          intro u
          have hc : (Finset.univ.filter (· ≠ u)).card = 2 * K := by
            have : Finset.univ.filter (· ≠ u) = Finset.univ.erase u := by ext v; simp
            rw [this, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Fintype.card_fin]
            omega
          calc 4 * K = ∑ _v ∈ Finset.univ.filter (· ≠ u), 2 := by
                rw [Finset.sum_const, hc, smul_eq_mul]; omega
            _ ≤ ∑ v ∈ Finset.univ.filter (· ≠ u), pairC A B u v :=
                Finset.sum_le_sum fun v hv => hsame_ge2 u v (Finset.mem_filter.mp hv).2.symm (by rw [hall1 u, hall1 v])
        have h0' := hdeg_ge ⟨0, by omega⟩
        have h1' := hdeg_le ⟨0, by omega⟩
        omega
      · -- Case B0.card = 2: B0 = {u1, u2}, B1.card = 2*K - 1!
        obtain ⟨u1, u2, hu12, hB0_eq⟩ := Finset.card_eq_two.mp hB0_2
        have hu1_B0 : u1 ∈ B0 := by rw [hB0_eq]; simp
        have hu2_B0 : u2 ∈ B0 := by rw [hB0_eq]; simp
        have hfu1 : f u1 = 0 := (Finset.mem_filter.mp hu1_B0).2
        have hfu2 : f u2 = 0 := (Finset.mem_filter.mp hu2_B0).2
        -- Zero slack on B1 and slack=1 on u1, u2!
        have hslack_u12 : (4 * K - 2 - deg u1) + (4 * K - 2 - deg u2) = 2 := by
          have hge : 2 ≤ (4 * K - 2 - deg u1) + (4 * K - 2 - deg u2) := by
            have := hB0_slack u1 hu1_B0; have := hB0_slack u2 hu2_B0; omega
          have hle : (4 * K - 2 - deg u1) + (4 * K - 2 - deg u2) ≤ 2 := by
            calc (4 * K - 2 - deg u1) + (4 * K - 2 - deg u2)
                = ∑ u ∈ B0, (4 * K - 2 - deg u) := by rw [hB0_eq, Finset.sum_pair hu12]
              _ ≤ ∑ u : Fin (2 * K + 1), (4 * K - 2 - deg u) :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
              _ = 2 := hsum_slack
          omega
        have hdeg_u1 : deg u1 = 4 * K - 3 := by
          have := hB0_slack u1 hu1_B0; have := hB0_slack u2 hu2_B0; have := hdeg_le u1; omega
        have hdeg_B1 : ∀ w ∈ B1, deg w = 4 * K - 2 := by
          intro w hw
          have hdisj : Disjoint B0 B1 := by
            rw [Finset.disjoint_left]; intro u h0 h1
            simp only [B0, B1, Finset.mem_filter] at h0 h1
            rw [h0.2] at h1; exact zero_ne_one h1.2
          have hw_not_B0 : w ∉ B0 := Finset.disjoint_right.mp hdisj hw
          have hsub : insert w B0 ⊆ Finset.univ := Finset.subset_univ _
          have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg (f := fun u => 4 * K - 2 - deg u)
            hsub fun _ _ _ => Nat.zero_le _
          rw [Finset.sum_insert hw_not_B0, hB0_eq, Finset.sum_pair hu12, hsum_slack] at hsum_le
          have := hdeg_le w
          omega
        -- Zero slack forces pairC u1 w = 1, pairC u2 w = 1, pairC w w' = 2 for all w, w' in B1!
        have hB1_ne : ∀ w ∈ B1, w ≠ u1 ∧ w ≠ u2 := by
          intro w hw
          have hfw : f w = 1 := (Finset.mem_filter.mp hw).2
          exact ⟨fun h => by rw [h, hfu1] at hfw; exact zero_ne_one hfw,
                 fun h => by rw [h, hfu2] at hfw; exact zero_ne_one hfw⟩
        have hB1_exact : ∀ w ∈ B1, pairC A B u1 w = 1 ∧ pairC A B u2 w = 1 ∧
            ∀ w' ∈ B1, w' ≠ w → pairC A B w w' = 2 := by
          intro w hw
          have hfw : f w = 1 := (Finset.mem_filter.mp hw).2
          obtain ⟨hwu1, hwu2⟩ := hB1_ne w hw
          have hpart : Finset.univ.filter (· ≠ w) = insert u1 (insert u2 (B1.erase w)) := by
            ext x
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Finset.mem_erase, B1]
            constructor
            · intro hxw
              rcases zmod2_eq_zero_or_one (f x) with h0 | h1
              · have hxB0 : x ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩
                rw [hB0_eq, Finset.mem_insert, Finset.mem_singleton] at hxB0
                rcases hxB0 with rfl | rfl
                · left; rfl
                · right; left; rfl
              · right; right; exact ⟨hxw, h1⟩
            · rintro (rfl | rfl | ⟨hxw, _⟩)
              · exact hwu1.symm
              · exact hwu2.symm
              · exact hxw
          have hdeg_split : deg w = pairC A B w u1 + pairC A B w u2 +
              ∑ w' ∈ B1.erase w, pairC A B w w' := by
            dsimp only [deg]
            rw [hpart, Finset.sum_insert (by simp [hu12, B1, hfu1]),
                Finset.sum_insert (by simp [B1, hfu2])]
            omega
          have h1 : 1 ≤ pairC A B w u1 := hpos w u1 hwu1
          have h2 : 1 ≤ pairC A B w u2 := hpos w u2 hwu2
          have hge2 : ∀ w' ∈ B1.erase w, 2 ≤ pairC A B w w' := by
            intro w' hw'
            simp only [Finset.mem_erase] at hw'
            exact hsame_ge2 w w' hw'.1.symm (hfw.trans (Finset.mem_filter.mp hw'.2).2.symm)
          have hcard_er : (B1.erase w).card = 2 * K - 2 := by
            rw [Finset.card_erase_of_mem hw]; omega
          have hsum_ge : 2 * (2 * K - 2) ≤ ∑ w' ∈ B1.erase w, pairC A B w w' := by
            calc 2 * (2 * K - 2) = ∑ _w' ∈ B1.erase w, 2 := by
                  rw [Finset.sum_const, hcard_er, smul_eq_mul, mul_comm]
              _ ≤ ∑ w' ∈ B1.erase w, pairC A B w w' := Finset.sum_le_sum hge2
          have hdw := hdeg_B1 w hw
          have hu1_eq : pairC A B u1 w = 1 := by rw [pairC_comm]; omega
          have hu2_eq : pairC A B u2 w = 1 := by rw [pairC_comm]; omega
          have hsum_eq : ∑ w' ∈ B1.erase w, pairC A B w w' = 2 * (2 * K - 2) := by omega
          refine ⟨hu1_eq, hu2_eq, fun w' hw' hne => ?_⟩
          have hw'_mem : w' ∈ B1.erase w := Finset.mem_erase.mpr ⟨hne, hw'⟩
          have hle2 : pairC A B w w' ≤ 2 := by
            by_contra hgt2
            have h3 : 3 ≤ pairC A B w w' := by omega
            have hrest : 2 * (2 * K - 3) ≤ ∑ x ∈ (B1.erase w).erase w', pairC A B w x := by
              have hcer : ((B1.erase w).erase w').card = 2 * K - 3 := by
                rw [Finset.card_erase_of_mem hw'_mem, hcard_er]; omega
              calc 2 * (2 * K - 3) = ∑ _x ∈ (B1.erase w).erase w', 2 := by
                    rw [Finset.sum_const, hcer, smul_eq_mul, mul_comm]
                _ ≤ _ := Finset.sum_le_sum fun x hx => hge2 x (Finset.mem_of_mem_erase hx)
            have hadd := Finset.add_sum_erase (B1.erase w) (fun x => pairC A B w x) hw'_mem
            omega
          have := hge2 w' hw'_mem
          omega
        -- Also compute pairC u1 u2 = 2 * K - 2
        have hpu12 : pairC A B u1 u2 = 2 * K - 2 := by
          have hpart : Finset.univ.filter (· ≠ u1) = insert u2 B1 := by
            ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, B1]
            constructor
            · intro hxu1
              rcases zmod2_eq_zero_or_one (f x) with h0 | h1
              · have hxB0 : x ∈ B0 := Finset.mem_filter.mpr ⟨Finset.mem_univ x, h0⟩
                rw [hB0_eq, Finset.mem_insert, Finset.mem_singleton] at hxB0
                rcases hxB0 with rfl | rfl
                · exact absurd rfl hxu1
                · left; rfl
              · right; exact h1
            · rintro (rfl | h1)
              · exact hu12.symm
              · intro h; rw [h, hfu1] at h1; exact zero_ne_one h1
          have hsum1 : ∑ w ∈ B1, pairC A B u1 w = B1.card := by
            calc ∑ w ∈ B1, pairC A B u1 w = ∑ _w ∈ B1, 1 :=
                  Finset.sum_congr rfl fun w hw => (hB1_exact w hw).1
              _ = B1.card := by simp
          have hdu1 : deg u1 = pairC A B u1 u2 + B1.card := by
            dsimp only [deg]
            rw [hpart, Finset.sum_insert (by simp [B1, hfu2]), hsum1]
          omega
        -- Extract unique crossed edges e1(w) for (u1, w) and e2(w) for (u2, w)!
        have hex1 : ∀ w : Fin (2 * K + 1), w ∈ B1 → ∃ e ∈ E5,
            (∀ a b : Fin 5, a ≠ b → edgeH A B u1 w s(a, b) = if s(a, b) = e then 1 else 0) ∧
            (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e → X A B a b u1 w = 0) :=
          fun w hw => pairC_eq_one_spec A B (hB1_exact w hw).1
        have hex2 : ∀ w : Fin (2 * K + 1), w ∈ B1 → ∃ e ∈ E5,
            (∀ a b : Fin 5, a ≠ b → edgeH A B u2 w s(a, b) = if s(a, b) = e then 1 else 0) ∧
            (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e → X A B a b u2 w = 0) :=
          fun w hw => pairC_eq_one_spec A B (hB1_exact w hw).2.1
        let e1 : Fin (2 * K + 1) → Sym2 (Fin 5) := fun w =>
          if hw : w ∈ B1 then (hex1 w hw).choose else s(0, 1)
        let e2 : Fin (2 * K + 1) → Sym2 (Fin 5) := fun w =>
          if hw : w ∈ B1 then (hex2 w hw).choose else s(0, 1)
        have he1_spec : ∀ w (hw : w ∈ B1), e1 w ∈ E5 ∧
            (∀ a b : Fin 5, a ≠ b → edgeH A B u1 w s(a, b) = if s(a, b) = e1 w then 1 else 0) ∧
            (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e1 w → X A B a b u1 w = 0) := by
          intro w hw; simp only [e1, dif_pos hw]; exact (hex1 w hw).choose_spec
        have he2_spec : ∀ w (hw : w ∈ B1), e2 w ∈ E5 ∧
            (∀ a b : Fin 5, a ≠ b → edgeH A B u2 w s(a, b) = if s(a, b) = e2 w then 1 else 0) ∧
            (∀ a b : Fin 5, a ≠ b → s(a, b) ≠ e2 w → X A B a b u2 w = 0) := by
          intro w hw; simp only [e2, dif_pos hw]; exact (hex2 w hw).choose_spec
        -- e1 is injective on B1!
        have he1_inj : Set.InjOn e1 (B1 : Set _) := by
          intro w1 hw1 w2 hw2 heq
          by_contra hne
          have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
              edgeH A B w1 w2 s(a, b) + edgeH A B w1 w2 s(b, c) + edgeH A B w1 w2 s(a, c) = 1 := by
            intro a b c hab hac hbc
            have ht := triSum_edgeH A B (hB1_ne w1 hw1).1.symm (hB1_ne w2 hw2).1.symm hne hab hac hbc
            rw [(he1_spec w1 hw1).2.1 a b hab, (he1_spec w1 hw1).2.1 b c hbc, (he1_spec w1 hw1).2.1 a c hac,
                (he1_spec w2 hw2).2.1 a b hab, (he1_spec w2 hw2).2.1 b c hbc, (he1_spec w2 hw2).2.1 a c hac,
                heq] at ht
            linear_combination ht - zmod2_two *
              ((if s(a, b) = e1 w2 then 1 else 0) + (if s(b, c) = e1 w2 then 1 else 0) +
               (if s(a, c) = e1 w2 then 1 else 0))
          have hge4 := (odd_triSum_card_ge_four (edgeH A B w1 w2) htri).1
          have hle2 : (supp5 (edgeH A B w1 w2)).card ≤ 2 := by
            calc (supp5 (edgeH A B w1 w2)).card ≤ pairC A B w1 w2 := card_supp5_edgeH_le_pairC A B w1 w2
              _ = 2 := (hB1_exact w1 hw1).2.2 w2 hw2 (Ne.symm hne)
          omega
        -- Helper to kill a 3-star in B1.image e1!
        have hkill_claw : ∀ a0 a1 a2 a3 a4 : Fin 5,
            a0 ≠ a1 → a0 ≠ a2 → a0 ≠ a3 → a0 ≠ a4 →
            a1 ≠ a2 → a1 ≠ a3 → a1 ≠ a4 → a2 ≠ a3 → a2 ≠ a4 → a3 ≠ a4 →
            s(a0, a1) ∈ B1.image e1 → s(a0, a2) ∈ B1.image e1 → s(a0, a3) ∈ B1.image e1 → False := by
          intro a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 m1 m2 m3
          rw [Finset.mem_image] at m1 m2 m3
          obtain ⟨w1, hw1, he1⟩ := m1
          obtain ⟨w2, hw2, he2⟩ := m2
          obtain ⟨w3, hw3, he3⟩ := m3
          have hw12 : w1 ≠ w2 := fun h => by
            subst h; rw [he1] at he2; simp [Sym2.eq_iff, h12, h02] at he2
          have hw13 : w1 ≠ w3 := fun h => by
            subst h; rw [he1] at he3; simp [Sym2.eq_iff, h13, h03] at he3
          have hw23 : w2 ≠ w3 := fun h => by
            subst h; rw [he2] at he3; simp [Sym2.eq_iff, h23, h03] at he3
          have s1 := he1_spec w1 hw1; rw [he1] at s1
          have s2 := he1_spec w2 hw2; rw [he2] at s2
          have s3 := he1_spec w3 hw3; rw [he3] at s3
          exact no_three_star A B (hB1_ne w1 hw1).1.symm (hB1_ne w2 hw2).1.symm (hB1_ne w3 hw3).1.symm
            hw12 hw13 hw23 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
            s1.2.1 s1.2.2 s2.2.1 s2.2.2 s3.2.1 s3.2.2
            ((hB1_exact w1 hw1).2.2 w2 hw2 hw12.symm)
            ((hB1_exact w1 hw1).2.2 w3 hw3 hw13.symm)
            ((hB1_exact w2 hw2).2.2 w3 hw3 hw23.symm)
        -- Split K >= 3 vs K = 2!
        by_cases hK3 : 3 ≤ K
        · have himg_card : 5 ≤ (B1.image e1).card := by
            rw [Finset.card_image_of_injOn he1_inj]; omega
          have himg_sub : B1.image e1 ⊆ E5 := by
            intro e he; rw [Finset.mem_image] at he; obtain ⟨w, hw, rfl⟩ := he; exact (he1_spec w hw).1
          rcases graph5_has_claw_or_P3_edge (B1.image e1) himg_sub himg_card with hclaw | hp3
          · obtain ⟨a0, a1, a2, a3, a4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, m1, m2, m3⟩ := hclaw
            exact hkill_claw a0 a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34 m1 m2 m3
          · obtain ⟨a0, a1, a2, a3, a4, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, m1, m2, m3⟩ := hp3
            rw [Finset.mem_image] at m1 m2 m3
            obtain ⟨w1, hw1, he1⟩ := m1
            obtain ⟨w2, hw2, he2⟩ := m2
            obtain ⟨w4, hw4, he4⟩ := m3
            have hw12 : w1 ≠ w2 := fun h => by
              subst h; rw [he1] at he2; simp [Sym2.eq_iff, h01, h02] at he2
            have hw14 : w1 ≠ w4 := fun h => by
              subst h; rw [he1] at he4; simp [Sym2.eq_iff, h03, h04] at he4
            have hw24 : w2 ≠ w4 := fun h => by
              subst h; rw [he2] at he4; simp [Sym2.eq_iff, h13, h14] at he4
            have s1 := he1_spec w1 hw1; rw [he1] at s1
            have s2 := he1_spec w2 hw2; rw [he2] at s2
            have s4 := he1_spec w4 hw4; rw [he4] at s4
            exact no_P3_plus_edge A B (hB1_ne w1 hw1).1.symm (hB1_ne w2 hw2).1.symm (hB1_ne w4 hw4).1.symm
              hw12 hw14 hw24 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
              s1.2.1 s1.2.2 s2.2.1 s2.2.2 s4.2.1 s4.2.2
              ((hB1_exact w1 hw1).2.2 w2 hw2 hw12.symm)
              ((hB1_exact w1 hw1).2.2 w4 hw4 hw14.symm)
              ((hB1_exact w2 hw2).2.2 w4 hw4 hw24.symm)
        · -- K = 2: B1.card = 3, pairC u1 u2 = 2 -> all three e1(w) share a vertex v (3-star)!
          have hK_eq2 : K = 2 := by omega
          have hB1_3 : B1.card = 3 := by omega
          have hpu12_2 : pairC A B u1 u2 = 2 := by omega
          -- First: e1 w ≠ e2 w for all w in B1!
          have he1_ne_e2 : ∀ w ∈ B1, e1 w ≠ e2 w := by
            intro w hw heq
            have htri : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
                edgeH A B u1 u2 s(a, b) + edgeH A B u1 u2 s(b, c) + edgeH A B u1 u2 s(a, c) = 1 := by
              intro a b c hab hac hbc
              have ht := triSum_edgeH A B hu12 (hB1_ne w hw).1.symm (hB1_ne w hw).2.symm hab hac hbc
              rw [(he1_spec w hw).2.1 a b hab, (he1_spec w hw).2.1 b c hbc, (he1_spec w hw).2.1 a c hac,
                  (he2_spec w hw).2.1 a b hab, (he2_spec w hw).2.1 b c hbc, (he2_spec w hw).2.1 a c hac,
                  heq] at ht
              linear_combination ht - zmod2_two *
                ((if s(a, b) = e2 w then 1 else 0) + (if s(b, c) = e2 w then 1 else 0) +
                 (if s(a, c) = e2 w then 1 else 0))
            have hge4 := (odd_triSum_card_ge_four (edgeH A B u1 u2) htri).1
            have hle2 : (supp5 (edgeH A B u1 u2)).card ≤ 2 := by
              calc (supp5 (edgeH A B u1 u2)).card ≤ pairC A B u1 u2 := card_supp5_edgeH_le_pairC A B u1 u2
                _ = 2 := hpu12_2
            omega
          -- For any w, w' in B1, either {e1 w, e2 w} = {e1 w', e2 w'} or their union is a 4-star at some v!
          have hpair_cut : ∀ w ∈ B1, ∀ w' ∈ B1,
              ({e1 w, e2 w} : Finset (Sym2 (Fin 5))) = {e1 w', e2 w'} ∨
              ∃ v : Fin 5, ∀ x y : Fin 5, x ≠ y →
                (s(x, y) ∈ ({e1 w, e2 w, e1 w', e2 w'} : Finset (Sym2 (Fin 5))) ↔ x = v ∨ y = v) := by
            intro w hw w' hw'
            let h : Sym2 (Fin 5) → ZMod 2 := fun e =>
              (if e = e1 w then 1 else 0) + (if e = e2 w then 1 else 0) +
              (if e = e1 w' then 1 else 0) + (if e = e2 w' then 1 else 0)
            have htri0 : ∀ a b c : Fin 5, a ≠ b → a ≠ c → b ≠ c →
                h s(a, b) + h s(b, c) + h s(a, c) = 0 := by
              intro a b c hab hac hbc
              have ht1 := triSum_edgeH A B hu12 (hB1_ne w hw).1.symm (hB1_ne w hw).2.symm hab hac hbc
              have ht2 := triSum_edgeH A B hu12 (hB1_ne w' hw').1.symm (hB1_ne w' hw').2.symm hab hac hbc
              rw [(he1_spec w hw).2.1 a b hab, (he1_spec w hw).2.1 b c hbc, (he1_spec w hw).2.1 a c hac,
                  (he2_spec w hw).2.1 a b hab, (he2_spec w hw).2.1 b c hbc, (he2_spec w hw).2.1 a c hac] at ht1
              rw [(he1_spec w' hw').2.1 a b hab, (he1_spec w' hw').2.1 b c hbc, (he1_spec w' hw').2.1 a c hac,
                  (he2_spec w' hw').2.1 a b hab, (he2_spec w' hw').2.1 b c hbc, (he2_spec w' hw').2.1 a c hac] at ht2
              dsimp only [h]
              linear_combination ht1 + ht2 - zmod2_two *
                (edgeH A B u1 u2 s(a, b) + edgeH A B u1 u2 s(b, c) + edgeH A B u1 u2 s(a, c)) + zmod2_two
            have hsub4 : supp5 h ⊆ {e1 w, e2 w, e1 w', e2 w'} := by
              intro e he
              simp only [supp5, h, Finset.mem_filter] at he
              simp only [Finset.mem_insert, Finset.mem_singleton]
              by_contra hnot
              push Not at hnot
              rcases hnot with ⟨h1, h2, h3, h4⟩
              simp [h1, h2, h3, h4] at he
            have hle4 : (supp5 h).card ≤ 4 := by
              calc (supp5 h).card ≤ ({e1 w, e2 w, e1 w', e2 w'} : Finset _).card := Finset.card_le_card hsub4
                _ ≤ 4 := by
                  calc ({e1 w, e2 w, e1 w', e2 w'} : Finset _).card
                      ≤ ({e2 w, e1 w', e2 w'} : Finset _).card + 1 := Finset.card_insert_le _ _
                    _ ≤ (({e1 w', e2 w'} : Finset _).card + 1) + 1 := by linarith [Finset.card_insert_le (e2 w) {e1 w', e2 w'}]
                    _ ≤ (2 + 1) + 1 := by linarith [Finset.card_le_two (a := e1 w') (b := e2 w')]
                    _ = 4 := rfl
            rcases even_triSum_supp_cases h htri0 with h0 | ⟨h4, v, hv⟩ | h6
            · left
              have hhe0 : ∀ e ∈ E5, h e = 0 := by
                intro e he
                rcases zmod2_eq_zero_or_one (h e) with hz | h1
                · exact hz
                · exfalso
                  have hm : e ∈ supp5 h := Finset.mem_filter.mpr ⟨he, h1⟩
                  rw [Finset.card_eq_zero.mp h0] at hm; exact Finset.notMem_empty _ hm
              ext e
              simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro (rfl | rfl)
                · have hz := hhe0 (e1 w) (he1_spec w hw).1
                  dsimp only [h] at hz
                  rw [if_pos rfl, if_neg (he1_ne_e2 w hw)] at hz
                  by_contra hnot; push Not at hnot
                  rw [if_neg hnot.1, if_neg hnot.2] at hz; norm_num at hz
                · have hz := hhe0 (e2 w) (he2_spec w hw).1
                  dsimp only [h] at hz
                  rw [if_neg (he1_ne_e2 w hw).symm, if_pos rfl] at hz
                  by_contra hnot; push Not at hnot
                  rw [if_neg hnot.1, if_neg hnot.2] at hz; norm_num at hz
              · rintro (rfl | rfl)
                · have hz := hhe0 (e1 w') (he1_spec w' hw').1
                  dsimp only [h] at hz
                  rw [if_pos rfl, if_neg (he1_ne_e2 w' hw')] at hz
                  by_contra hnot; push Not at hnot
                  rw [if_neg hnot.1, if_neg hnot.2] at hz; norm_num at hz
                · have hz := hhe0 (e2 w') (he2_spec w' hw').1
                  dsimp only [h] at hz
                  rw [if_neg (he1_ne_e2 w' hw').symm, if_pos rfl] at hz
                  by_contra hnot; push Not at hnot
                  rw [if_neg hnot.1, if_neg hnot.2] at hz; norm_num at hz
            · right
              have heq_set : supp5 h = {e1 w, e2 w, e1 w', e2 w'} :=
                Finset.eq_of_subset_of_card_le hsub4 (by
                  calc ({e1 w, e2 w, e1 w', e2 w'} : Finset _).card ≤ 4 := by
                        calc ({e1 w, e2 w, e1 w', e2 w'} : Finset _).card
                            ≤ ({e2 w, e1 w', e2 w'} : Finset _).card + 1 := Finset.card_insert_le _ _
                          _ ≤ (({e1 w', e2 w'} : Finset _).card + 1) + 1 := by linarith [Finset.card_insert_le (e2 w) {e1 w', e2 w'}]
                          _ ≤ (2 + 1) + 1 := by linarith [Finset.card_le_two (a := e1 w') (b := e2 w')]
                          _ = 4 := rfl
                    _ = (supp5 h).card := h4.symm)
              refine ⟨v, fun x y hxy => ?_⟩
              rw [← heq_set]
              simpa [supp5, mem_E5_pair hxy] using hv x y hxy
            · omega
          -- Now obtain the 3 distinct vertices w1, w2, w3 of B1!
          obtain ⟨w1, w2, w3, hw12, hw13, hw23, hB1_eq⟩ := Finset.card_eq_three.mp hB1_3
          have hw1 : w1 ∈ B1 := by rw [hB1_eq]; simp
          have hw2 : w2 ∈ B1 := by rw [hB1_eq]; simp
          have hw3 : w3 ∈ B1 := by rw [hB1_eq]; simp
          -- Since e1 w1, e1 w2, e1 w3 are 3 distinct edges, at least one of w2, w3 has {e1, e2} != {e1 w1, e2 w1}!
          have hne_pair : ({e1 w1, e2 w1} : Finset (Sym2 (Fin 5))) ≠ {e1 w2, e2 w2} ∨
              ({e1 w1, e2 w1} : Finset (Sym2 (Fin 5))) ≠ {e1 w3, e2 w3} := by
            by_contra hboth
            push Not at hboth
            have h2m : e1 w2 ∈ ({e1 w1, e2 w1} : Finset _) := by rw [hboth.1]; simp
            have h3m : e1 w3 ∈ ({e1 w1, e2 w1} : Finset _) := by rw [hboth.2]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at h2m h3m
            have h12 : e1 w1 ≠ e1 w2 := fun h => hw12 (he1_inj hw1 hw2 h)
            have h13 : e1 w1 ≠ e1 w3 := fun h => hw13 (he1_inj hw1 hw3 h)
            have h23 : e1 w2 ≠ e1 w3 := fun h => hw23 (he1_inj hw2 hw3 h)
            rcases h2m with h2a | h2b <;> rcases h3m with h3a | h3b
            · exact h12 h2a.symm
            · exact h12 h2a.symm
            · exact h13 h3a.symm
            · exact h23 (h2b.trans h3b.symm)
          -- Extract common vertex v shared by all three e1 w1, e1 w2, e1 w3!
          have hex_v : ∃ v : Fin 5, v ∈ e1 w1 ∧ v ∈ e1 w2 ∧ v ∈ e1 w3 := by
            have hstep : ∀ wa ∈ B1, ∀ wb ∈ B1,
                ({e1 w1, e2 w1} : Finset (Sym2 (Fin 5))) ≠ {e1 wa, e2 wa} →
                ∃ v : Fin 5, v ∈ e1 w1 ∧ v ∈ e1 wa ∧ v ∈ e1 wb := by
              intro wa hwa wb hwb hneq_a
              rcases hpair_cut w1 hw1 wa hwa with hEq | ⟨v, hv⟩
              · exact absurd hEq hneq_a
              · have hv_mem : ∀ e ∈ ({e1 w1, e2 w1, e1 wa, e2 wa} : Finset (Sym2 (Fin 5))),
                    e ∈ E5 → v ∈ e := by
                  intro e hm heE5
                  induction e using Sym2.ind with
                  | _ x y =>
                    simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at heE5
                    rcases (hv x y heE5).mp hm with rfl | rfl <;> simp
                have hv1 : v ∈ e1 w1 := hv_mem (e1 w1) (by simp) (he1_spec w1 hw1).1
                have hv1' : v ∈ e2 w1 := hv_mem (e2 w1) (by simp) (he2_spec w1 hw1).1
                have hva : v ∈ e1 wa := hv_mem (e1 wa) (by simp) (he1_spec wa hwa).1
                have hvb : v ∈ e1 wb := by
                  rcases hpair_cut w1 hw1 wb hwb with hEqb | ⟨v', hv'⟩
                  · have hm : e1 wb ∈ ({e1 w1, e2 w1} : Finset _) := by rw [hEqb]; simp
                    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
                    rcases hm with h | h
                    · rw [h]; exact hv1
                    · rw [h]; exact hv1'
                  · have hv'_mem : ∀ e ∈ ({e1 w1, e2 w1, e1 wb, e2 wb} : Finset (Sym2 (Fin 5))),
                        e ∈ E5 → v' ∈ e := by
                      intro e hm heE5
                      induction e using Sym2.ind with
                      | _ x y =>
                        simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at heE5
                        rcases (hv' x y heE5).mp hm with rfl | rfl <;> simp
                    have hv'1 : v' ∈ e1 w1 := hv'_mem (e1 w1) (by simp) (he1_spec w1 hw1).1
                    have hv'1' : v' ∈ e2 w1 := hv'_mem (e2 w1) (by simp) (he2_spec w1 hw1).1
                    have hv'b : v' ∈ e1 wb := hv'_mem (e1 wb) (by simp) (he1_spec wb hwb).1
                    -- Since e1 w1 ≠ e2 w1 and both contain v and v', we must have v' = v!
                    have hvv' : v' = v := by
                      by_contra hne_v
                      have h1eq : e1 w1 = s(v, v') := by
                        have := (he1_spec w1 hw1).1
                        revert hv1 hv'1 this
                        induction e1 w1 using Sym2.ind with
                        | _ x y =>
                          intro h1 h2 _; simp only [Sym2.mem_iff] at h1 h2
                          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                          · exact absurd rfl hne_v
                          · rfl
                          · exact Sym2.eq_swap
                          · exact absurd rfl hne_v
                      have h2eq : e2 w1 = s(v, v') := by
                        have := (he2_spec w1 hw1).1
                        revert hv1' hv'1' this
                        induction e2 w1 using Sym2.ind with
                        | _ x y =>
                          intro h1 h2 _; simp only [Sym2.mem_iff] at h1 h2
                          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
                          · exact absurd rfl hne_v
                          · rfl
                          · exact Sym2.eq_swap
                          · exact absurd rfl hne_v
                      exact he1_ne_e2 w1 hw1 (h1eq.trans h2eq.symm)
                    rw [← hvv']; exact hv'b
                exact ⟨v, hv1, hva, hvb⟩
            rcases hne_pair with h2ne | h3ne
            · exact hstep w2 hw2 w3 hw3 h2ne
            · obtain ⟨v, h1, h3, h2⟩ := hstep w3 hw3 w2 hw2 h3ne
              exact ⟨v, h1, h2, h3⟩
          obtain ⟨v, hv1, hv2, hv3⟩ := hex_v
          have hdecomp : ∀ w ∈ B1, v ∈ e1 w → ∃ a : Fin 5, v ≠ a ∧ e1 w = s(v, a) := by
            intro w hw hvw
            have heE5 := (he1_spec w hw).1
            revert hvw heE5
            induction e1 w using Sym2.ind with
            | _ x y =>
              intro hvw heE5
              simp only [E5, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff] at heE5
              simp only [Sym2.mem_iff] at hvw
              rcases hvw with rfl | rfl
              · exact ⟨y, heE5, rfl⟩
              · exact ⟨x, Ne.symm heE5, Sym2.eq_swap⟩
          obtain ⟨a1, h01, he1_1⟩ := hdecomp w1 hw1 hv1
          obtain ⟨a2, h02, he1_2⟩ := hdecomp w2 hw2 hv2
          obtain ⟨a3, h03, he1_3⟩ := hdecomp w3 hw3 hv3
          have h12 : a1 ≠ a2 := fun h => hw12 (he1_inj hw1 hw2 (by rw [he1_1, he1_2, h]))
          have h13 : a1 ≠ a3 := fun h => hw13 (he1_inj hw1 hw3 (by rw [he1_1, he1_3, h]))
          have h23 : a2 ≠ a3 := fun h => hw23 (he1_inj hw2 hw3 (by rw [he1_2, he1_3, h]))
          obtain ⟨a4, h04, h14, h24, h34⟩ := fin5_distinct_four v a1 a2 a3 h01 h02 h03 h12 h13 h23
          exact hkill_claw v a1 a2 a3 a4 h01 h02 h03 h04 h12 h13 h14 h23 h24 h34
            (Finset.mem_image.mpr ⟨w1, hw1, he1_1⟩)
            (Finset.mem_image.mpr ⟨w2, hw2, he1_2⟩)
            (Finset.mem_image.mpr ⟨w3, hw3, he1_3⟩)

end OMA.H3Proof

theorem OMA.solution : OMA.R_wp_turan_s_brick_factory_problem_R1.H3 := by
  intro n hodd h5
  rcases hodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hdiv1 : (2 * k + 1) / 2 = k := by omega
  have hdiv2 : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hdiv1, hdiv2]
  exact OMA.H3Proof.cr_ge_of_wt_ge (OMA.H3Proof.wt_K5_odd k hk)
