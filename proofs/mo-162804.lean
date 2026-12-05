import OMAStatements.S_mo_162804

namespace Mo162804

private abbrev R4 := AddMonoidAlgebra (ZMod 4) ℤ
private abbrev R2 := AddMonoidAlgebra (ZMod 2) ℤ

private noncomputable def X (n : ℤ) : R4 := AddMonoidAlgebra.single n 1

private lemma X_zero : X 0 = 1 := rfl

private lemma X_add (m n : ℤ) : X (m + n) = X m * X n := by
  rw [X, X, X, AddMonoidAlgebra.single_mul_single, mul_one]

private lemma X_neg_mul (n : ℤ) : X (-n) * X n = 1 := by
  rw [← X_add, neg_add_cancel, X_zero]

private lemma X_mul_neg (n : ℤ) : X n * X (-n) = 1 := by
  rw [← X_add, add_neg_cancel, X_zero]

private structure G where
  f : R4
  n : ℤ

private lemma G.ext {x y : G} (hf : x.f = y.f) (hn : x.n = y.n) : x = y := by
  cases x; cases y; cases hf; cases hn; rfl

private noncomputable instance : Group G where
  mul x y := ⟨x.f + X x.n * y.f, x.n + y.n⟩
  one := ⟨0, 0⟩
  inv x := ⟨-(X (-x.n) * x.f), -x.n⟩
  mul_assoc x y z := by
    apply G.ext
    · change x.f + X x.n * y.f + X (x.n + y.n) * z.f = x.f + X x.n * (y.f + X y.n * z.f)
      rw [X_add]; ring
    · change (x.n + y.n) + z.n = x.n + (y.n + z.n)
      rw [add_assoc]
  one_mul x := by
    apply G.ext
    · change 0 + X 0 * x.f = x.f
      rw [X_zero, one_mul, zero_add]
    · change 0 + x.n = x.n
      rw [zero_add]
  mul_one x := by
    apply G.ext
    · change x.f + X x.n * 0 = x.f
      rw [mul_zero, add_zero]
    · change x.n + 0 = x.n
      rw [add_zero]
  inv_mul_cancel x := by
    apply G.ext
    · change -(X (-x.n) * x.f) + X (-x.n) * x.f = 0
      rw [neg_add_cancel]
    · change -x.n + x.n = 0
      rw [neg_add_cancel]

@[simp] private lemma mul_f (x y : G) : (x * y).f = x.f + X x.n * y.f := rfl
@[simp] private lemma mul_n (x y : G) : (x * y).n = x.n + y.n := rfl
@[simp] private lemma one_f : (1 : G).f = 0 := rfl
@[simp] private lemma one_n : (1 : G).n = 0 := rfl
@[simp] private lemma inv_f (x : G) : x⁻¹.f = -(X (-x.n) * x.f) := rfl
@[simp] private lemma inv_n (x : G) : x⁻¹.n = -x.n := rfl

private def ι (f : R4) : G := ⟨f, 0⟩
private noncomputable def a : G := ι 1
private noncomputable def t : G := ⟨0, 1⟩

@[simp] private lemma ι_f (f : R4) : (ι f).f = f := rfl
@[simp] private lemma ι_n (f : R4) : (ι f).n = 0 := rfl

private lemma ι_zero : ι 0 = 1 := rfl

private lemma ι_add (f g : R4) : ι (f + g) = ι f * ι g := by
  apply G.ext <;> simp [X_zero]

private lemma ι_nsmul (m : ℕ) (f : R4) : ι (m • f) = (ι f) ^ m := by
  induction m with
  | zero => simp [ι_zero]
  | succ m ih => rw [add_nsmul, one_nsmul, ι_add, ih, pow_succ]

private lemma pow_n (g : G) (k : ℕ) : (g ^ k).n = k * g.n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, mul_n, ih]
    push_cast
    ring

private lemma zpow_n (g : G) (k : ℤ) : (g ^ k).n = k * g.n := by
  cases k with
  | ofNat m => simpa using pow_n g m
  | negSucc m =>
    rw [zpow_negSucc, inv_n, pow_n, Int.negSucc_eq]
    push_cast
    ring

private lemma t_pow (k : ℕ) : t ^ k = ⟨0, k⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, ih]
    apply G.ext <;> simp [t]

private lemma t_zpow (k : ℤ) : t ^ k = ⟨0, k⟩ := by
  cases k with
  | ofNat m => simpa using t_pow m
  | negSucc m =>
    rw [zpow_negSucc, t_pow]
    apply G.ext
    · simp
    · simp only [inv_n, Int.negSucc_eq]; push_cast; ring

private lemma conj_ι (h : G) (f : R4) : h * ι f * h⁻¹ = ι (X h.n * f) := by
  apply G.ext
  · simp only [mul_f, mul_n, ι_f, ι_n, inv_f, add_zero, ← mul_assoc, mul_neg, X_mul_neg, one_mul]
    ring
  · simp

private lemma single_eq_nsmul_X (k : ℤ) (c : ZMod 4) :
    AddMonoidAlgebra.single k c = c.val • X k := by
  have h : ∀ n : ℕ, AddMonoidAlgebra.single k (n : ZMod 4) = n • X k := by
    intro n
    induction n with
    | zero => simp [AddMonoidAlgebra.single_zero]
    | succ n ih =>
      rw [Nat.cast_succ, AddMonoidAlgebra.single_add, ih, add_nsmul, one_nsmul, X]
  simpa [ZMod.natCast_zmod_val] using h c.val

private lemma fg_G : Group.FG G := by
  classical
  refine ⟨{a, t}, ?_⟩
  rw [eq_top_iff]
  intro g _
  simp only [Finset.coe_insert, Finset.coe_singleton]
  have ha : a ∈ Subgroup.closure ({a, t} : Set G) :=
    Subgroup.subset_closure (by simp)
  have ht : t ∈ Subgroup.closure ({a, t} : Set G) :=
    Subgroup.subset_closure (by simp)
  have hι : ∀ f : R4, ι f ∈ Subgroup.closure ({a, t} : Set G) := by
    intro f
    refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
    · rw [ι_zero]; exact one_mem _
    · intro f₁ f₂ h₁ h₂; rw [ι_add]; exact mul_mem h₁ h₂
    · intro k c
      rw [single_eq_nsmul_X, ι_nsmul]
      apply pow_mem
      have hXk : ι (X k) = t ^ k * a * (t ^ k)⁻¹ := by
        change ι (X k) = t ^ k * ι 1 * (t ^ k)⁻¹
        rw [conj_ι, t_zpow, mul_one]
      rw [hXk]
      exact mul_mem (mul_mem (zpow_mem ht k) ha) (inv_mem (zpow_mem ht k))
  have hg : g = ι g.f * t ^ g.n := by
    apply G.ext <;> simp [t_zpow]
  rw [hg]
  exact mul_mem (hι g.f) (zpow_mem ht g.n)

private lemma four_smul_R4 (f : R4) : (4 : ℕ) • f = 0 := by
  rw [show (4 : ℕ) • f = f + f + f + f by abel]
  ext k
  have h4 : ∀ z : ZMod 4, z + z + z + z = 0 := by decide
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_zero,
    Finsupp.add_apply, Finsupp.zero_apply]
  exact h4 (f.coeff k)

private lemma pow_four_eq_one_iff (g : G) : g ^ 4 = 1 ↔ g.n = 0 := by
  constructor
  · intro h
    have hn : (g ^ 4).n = 0 := by rw [h]; rfl
    rw [pow_n] at hn
    omega
  · intro hn
    have hg : g = ι g.f := by apply G.ext <;> simp [hn]
    rw [hg, ← ι_nsmul, four_smul_R4, ι_zero]

private lemma aut_n_eq_zero (φ : MulAut G) (g : G) : (φ g).n = 0 ↔ g.n = 0 := by
  rw [← pow_four_eq_one_iff, ← pow_four_eq_one_iff, ← map_pow, MulEquiv.map_eq_one_iff]

private noncomputable def ε (φ : MulAut G) : ℤ := (φ t).n

private lemma aut_n (φ : MulAut G) (g : G) : (φ g).n = ε φ * g.n := by
  have hg : g = ι g.f * t ^ g.n := by apply G.ext <;> simp [t_zpow]
  conv_lhs => rw [hg]
  rw [map_mul, map_zpow, mul_n, zpow_n]
  have h0 : (φ (ι g.f)).n = 0 := (aut_n_eq_zero φ (ι g.f)).2 rfl
  rw [h0, zero_add, mul_comm]
  rfl

private lemma ε_one : ε 1 = 1 := rfl

private lemma ε_mul (φ₁ φ₂ : MulAut G) : ε (φ₁ * φ₂) = ε φ₁ * ε φ₂ := by
  show (φ₁ (φ₂ t)).n = ε φ₁ * (φ₂ t).n
  exact aut_n φ₁ (φ₂ t)

private lemma ε_eq_one_or_neg_one (φ : MulAut G) : ε φ = 1 ∨ ε φ = -1 := by
  have h : ε φ * ε φ⁻¹ = 1 := by
    rw [← ε_mul, mul_inv_cancel, ε_one]
  rcases Int.mul_eq_one_iff_eq_one_or_neg_one.mp h with ⟨h1, _⟩ | ⟨h1, _⟩
  · exact Or.inl h1
  · exact Or.inr h1

private noncomputable def refl (e : ℤ) : R4 →+* R4 :=
  AddMonoidAlgebra.mapDomainRingHom (ZMod 4) (AddMonoidHom.mulLeft e)

private lemma refl_single (e : ℤ) (k : ℤ) (c : ZMod 4) :
    refl e (AddMonoidAlgebra.single k c) = AddMonoidAlgebra.single (e * k) c := by
  rw [refl, AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomain_single]
  rfl

private lemma refl_one (x : R4) : refl 1 x = x := by
  have h : AddMonoidHom.mulLeft (1 : ℤ) = AddMonoidHom.id ℤ := by
    ext; simp
  simp [refl, h]

private lemma refl_neg_one_invol (x : R4) : refl (-1) (refl (-1) x) = x := by
  have h : (AddMonoidHom.mulLeft (-1 : ℤ)).comp (AddMonoidHom.mulLeft (-1 : ℤ)) =
      AddMonoidHom.id ℤ := by
    ext; simp
  have hcomp := AddMonoidAlgebra.mapDomainRingHom_comp (R := ZMod 4)
    (AddMonoidHom.mulLeft (-1 : ℤ)) (AddMonoidHom.mulLeft (-1 : ℤ))
  rw [h, AddMonoidAlgebra.mapDomainRingHom_id] at hcomp
  exact RingHom.congr_fun hcomp.symm x

private noncomputable def u (φ : MulAut G) : R4 := (φ a).f

private lemma aut_ι (φ : MulAut G) (f : R4) : φ (ι f) = ι (refl (ε φ) f * u φ) := by
  refine AddMonoidAlgebra.induction_linear f ?_ ?_ ?_
  · rw [ι_zero, map_one, map_zero, zero_mul, ι_zero]
  · intro f₁ f₂ h₁ h₂
    rw [ι_add, map_mul, h₁, h₂, ← ι_add, map_add, add_mul]
  · intro k c
    rw [single_eq_nsmul_X, ι_nsmul, map_pow, map_nsmul, smul_mul_assoc, ι_nsmul]
    congr 1
    have hXk : ι (X k) = t ^ k * a * (t ^ k)⁻¹ := by
      change ι (X k) = t ^ k * ι 1 * (t ^ k)⁻¹
      rw [conj_ι, t_zpow, mul_one]
    have hφa : φ a = ι (u φ) := by
      apply G.ext
      · rfl
      · exact (aut_n_eq_zero φ a).2 rfl
    rw [hXk, map_mul, map_mul, map_inv, map_zpow, hφa, conj_ι, zpow_n]
    have hrefl : refl (ε φ) (X k) = X (k * (φ t).n) := by
      rw [X, refl_single, mul_comm]; rfl
    rw [hrefl]

private lemma u_one : u 1 = 1 := rfl

private lemma u_mul (φ₁ φ₂ : MulAut G) : u (φ₁ * φ₂) = refl (ε φ₁) (u φ₂) * u φ₁ := by
  have hφ₂a : φ₂ a = ι (u φ₂) := by
    apply G.ext
    · rfl
    · exact (aut_n_eq_zero φ₂ a).2 rfl
  show (φ₁ (φ₂ a)).f = refl (ε φ₁) (u φ₂) * u φ₁
  rw [hφ₂a, aut_ι]
  rfl

private lemma u_isUnit (φ : MulAut G) : IsUnit (u φ) :=
  isUnit_iff_exists_inv.mpr ⟨refl (ε φ) (u φ⁻¹), by
    rw [mul_comm, ← u_mul, mul_inv_cancel, u_one]⟩

private lemma R2_unit_eq_single {p : R2} (hp : IsUnit p) :
    ∃ m : ℤ, p = AddMonoidAlgebra.single m 1 := by
  obtain ⟨q, hpq⟩ := hp.exists_right_inv
  have h1ne0 : (1 : R2) ≠ 0 := by
    intro h
    have h0 : ((1 : R2).coeff 0) = ((0 : R2).coeff 0) := congrArg (fun x => x.coeff 0) h
    rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, AddMonoidAlgebra.coeff_zero,
      Finsupp.single_eq_same, Finsupp.zero_apply] at h0
    exact one_ne_zero h0
  have hp0 : p ≠ 0 := by intro h; rw [h, zero_mul] at hpq; exact h1ne0 hpq.symm
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hpq; exact h1ne0 hpq.symm
  have hps : p.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hp0
    ext k
    have hk : k ∉ p.coeff.support := by simp [h]
    simpa [Finsupp.mem_support_iff] using hk
  have hqs : q.coeff.support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    apply hq0
    ext k
    have hk : k ∉ q.coeff.support := by simp [h]
    simpa [Finsupp.mem_support_iff] using hk
  let m₁ := p.coeff.support.min' hps
  let M₁ := p.coeff.support.max' hps
  let m₂ := q.coeff.support.min' hqs
  let M₂ := q.coeff.support.max' hqs
  have hcoeff_min : (p * q).coeff (m₁ + m₂) = p.coeff m₁ * q.coeff m₂ := by
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    rw [Finset.sum_eq_single m₁]
    · rw [Finset.sum_eq_single m₂]
      · simp
      · intro b hb hne
        have hle : m₂ ≤ b := Finset.min'_le _ b hb
        have hne' : m₁ + b ≠ m₁ + m₂ := by omega
        simp [hne']
      · intro hnot; exact absurd (Finset.min'_mem _ hqs) hnot
    · intro a ha hne
      apply Finset.sum_eq_zero
      intro b hb
      have h1 : m₁ ≤ a := Finset.min'_le _ a ha
      have h2 : m₂ ≤ b := Finset.min'_le _ b hb
      have hne' : a + b ≠ m₁ + m₂ := by omega
      simp [hne']
    · intro hnot; exact absurd (Finset.min'_mem _ hps) hnot
  have hcoeff_max : (p * q).coeff (M₁ + M₂) = p.coeff M₁ * q.coeff M₂ := by
    rw [AddMonoidAlgebra.coeff_mul]
    simp only [Finsupp.sum]
    rw [Finset.sum_eq_single M₁]
    · rw [Finset.sum_eq_single M₂]
      · simp
      · intro b hb hne
        have hle : b ≤ M₂ := Finset.le_max' _ b hb
        have hne' : M₁ + b ≠ M₁ + M₂ := by omega
        simp [hne']
      · intro hnot; exact absurd (Finset.max'_mem _ hqs) hnot
    · intro a ha hne
      apply Finset.sum_eq_zero
      intro b hb
      have h1 : a ≤ M₁ := Finset.le_max' _ a ha
      have h2 : b ≤ M₂ := Finset.le_max' _ b hb
      have hne' : a + b ≠ M₁ + M₂ := by omega
      simp [hne']
    · intro hnot; exact absurd (Finset.max'_mem _ hps) hnot
  have hm_ne : (p * q).coeff (m₁ + m₂) ≠ 0 := by
    rw [hcoeff_min]
    have h1 : p.coeff m₁ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hps)
    have h2 : q.coeff m₂ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hqs)
    exact mul_ne_zero h1 h2
  have hM_ne : (p * q).coeff (M₁ + M₂) ≠ 0 := by
    rw [hcoeff_max]
    have h1 : p.coeff M₁ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hps)
    have h2 : q.coeff M₂ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem _ hqs)
    exact mul_ne_zero h1 h2
  have hm0 : m₁ + m₂ = 0 := by
    by_contra hne
    apply hm_ne
    rw [hpq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [Ne.symm hne]
  have hM0 : M₁ + M₂ = 0 := by
    by_contra hne
    apply hM_ne
    rw [hpq, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    simp [Ne.symm hne]
  have h1le : m₁ ≤ M₁ := Finset.min'_le _ _ (Finset.max'_mem _ hps)
  have h2le : m₂ ≤ M₂ := Finset.min'_le _ _ (Finset.max'_mem _ hqs)
  have hmM : m₁ = M₁ := by omega
  refine ⟨m₁, ?_⟩
  ext k
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  by_cases hk : m₁ = k
  · subst hk
    simp only [↓reduceIte]
    have hne : p.coeff m₁ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hps)
    have h2 : ∀ z : ZMod 2, z ≠ 0 → z = 1 := by decide
    exact h2 _ hne
  · simp only [hk, ↓reduceIte]
    by_contra hne
    have hmem : k ∈ p.coeff.support := Finsupp.mem_support_iff.mpr hne
    have hlo : m₁ ≤ k := Finset.min'_le _ k hmem
    have hhi : k ≤ M₁ := Finset.le_max' _ k hmem
    omega

private noncomputable def N (x : R4) : R4 := x * refl (-1) x

private lemma N_one : N 1 = 1 := by simp [N]

private lemma N_mul (x y : R4) : N (x * y) = N x * N y := by
  simp only [N, map_mul]
  ring

private lemma N_refl (e : ℤ) (he : e = 1 ∨ e = -1) (x : R4) : N (refl e x) = N x := by
  rcases he with rfl | rfl
  · simp [refl_one]
  · simp only [N, refl_neg_one_invol]
    ring

private def cast42 : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private noncomputable def π : R4 →+* R2 := AddMonoidAlgebra.mapRingHom ℤ cast42

private lemma π_N_eq_one {x : R4} (hx : IsUnit x) : π (N x) = 1 := by
  obtain ⟨m, hm⟩ := R2_unit_eq_single (hx.map π)
  have hcomm : π (refl (-1) x) =
      AddMonoidAlgebra.mapDomainRingHom (ZMod 2) (AddMonoidHom.mulLeft (-1 : ℤ)) (π x) := by
    have h := AddMonoidAlgebra.mapRingHom_comp_mapDomainRingHom cast42
      (AddMonoidHom.mulLeft (-1 : ℤ))
    exact RingHom.congr_fun h x
  rw [N, map_mul, hcomm, hm, AddMonoidAlgebra.mapDomainRingHom_apply,
    AddMonoidAlgebra.mapDomain_single, AddMonoidAlgebra.single_mul_single]
  change AddMonoidAlgebra.single (m + (-1) * m) (1 * 1) = 1
  rw [neg_one_mul, add_neg_cancel, mul_one]
  rfl

private lemma zmod4_mul_eq_zero_of_cast42 {x y : ZMod 4}
    (hx : cast42 x = 0) (hy : cast42 y = 0) : x * y = 0 := by
  revert x y hx hy
  decide

private lemma mul_eq_zero_of_π_eq_zero {a b : R4} (ha : π a = 0) (hb : π b = 0) : a * b = 0 := by
  ext k
  rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
  simp only [Finsupp.sum]
  apply Finset.sum_eq_zero
  intro i _
  apply Finset.sum_eq_zero
  intro j _
  split_ifs
  · have hai : cast42 (a.coeff i) = 0 := by
      have := congrArg (fun x : R2 => x.coeff i) ha
      simpa [π] using this
    have hbj : cast42 (b.coeff j) = 0 := by
      have := congrArg (fun x : R2 => x.coeff j) hb
      simpa [π] using this
    exact zmod4_mul_eq_zero_of_cast42 hai hbj
  · rfl

private noncomputable def Ψ (φ : MulAut G) : R4 := N (u φ) - 1

private lemma Ψ_one : Ψ 1 = 0 := by simp [Ψ, u_one, N_one]

private lemma Ψ_mul (φ₁ φ₂ : MulAut G) : Ψ (φ₁ * φ₂) = Ψ φ₁ + Ψ φ₂ := by
  have hN : N (u (φ₁ * φ₂)) = N (u φ₁) * N (u φ₂) := by
    rw [u_mul, N_mul, N_refl (ε φ₁) (ε_eq_one_or_neg_one φ₁), mul_comm]
  have hπ₁ : π (N (u φ₁) - 1) = 0 := by
    rw [map_sub, map_one, π_N_eq_one (u_isUnit φ₁), sub_self]
  have hπ₂ : π (N (u φ₂) - 1) = 0 := by
    rw [map_sub, map_one, π_N_eq_one (u_isUnit φ₂), sub_self]
  have hprod : (N (u φ₁) - 1) * (N (u φ₂) - 1) = 0 :=
    mul_eq_zero_of_π_eq_zero hπ₁ hπ₂
  have hid : N (u φ₁) * N (u φ₂) - 1 =
      (N (u φ₁) - 1) + (N (u φ₂) - 1) + (N (u φ₁) - 1) * (N (u φ₂) - 1) := by ring
  simp only [Ψ, hN, hid, hprod, add_zero]

private lemma Ψ_inv (φ : MulAut G) : Ψ φ⁻¹ = -Ψ φ := by
  have h : Ψ φ + Ψ φ⁻¹ = 0 := by rw [← Ψ_mul, mul_inv_cancel, Ψ_one]
  exact eq_neg_of_add_eq_zero_right h

private noncomputable def uk (k : ℕ) : R4 := 1 + AddMonoidAlgebra.single (k + 1 : ℤ) 2

private lemma uk_mul_uk (k : ℕ) : uk k * uk k = 1 := by
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  have h2a : (2 : ZMod 4) + 2 = 0 := by decide
  let s : R4 := AddMonoidAlgebra.single (k + 1 : ℤ) 2
  have hsq : s * s = 0 := by
    change AddMonoidAlgebra.single (k + 1 : ℤ) (2 : ZMod 4) *
      AddMonoidAlgebra.single (k + 1 : ℤ) 2 = 0
    rw [AddMonoidAlgebra.single_mul_single, h22, AddMonoidAlgebra.single_zero]
  have hdbl : s + s = 0 := by
    change AddMonoidAlgebra.single (k + 1 : ℤ) (2 : ZMod 4) +
      AddMonoidAlgebra.single (k + 1 : ℤ) 2 = 0
    rw [← AddMonoidAlgebra.single_add, h2a, AddMonoidAlgebra.single_zero]
  change (1 + s) * (1 + s) = 1
  calc (1 + s) * (1 + s) = 1 + (s + s) + s * s := by ring
    _ = 1 := by rw [hdbl, hsq, add_zero, add_zero]

private noncomputable def φk (k : ℕ) : MulAut G where
  toFun g := ⟨g.f * uk k, g.n⟩
  invFun g := ⟨g.f * uk k, g.n⟩
  left_inv g := by
    apply G.ext
    · simp only [mul_assoc, uk_mul_uk, mul_one]
    · rfl
  right_inv g := by
    apply G.ext
    · simp only [mul_assoc, uk_mul_uk, mul_one]
    · rfl
  map_mul' x y := by
    apply G.ext
    · simp only [mul_f]; ring
    · rfl

private lemma Ψ_φk_apply (k : ℕ) : (Ψ (φk k)).coeff (k + 1 : ℤ) = 2 := by
  let s₁ : R4 := AddMonoidAlgebra.single (k + 1 : ℤ) 2
  let s₂ : R4 := AddMonoidAlgebra.single (-(k + 1 : ℤ)) 2
  have hu : u (φk k) = 1 + s₁ := by
    change (1 : R4) * uk k = 1 + s₁
    rw [one_mul]; rfl
  have h22 : (2 : ZMod 4) * 2 = 0 := by decide
  have href : refl (-1) (1 + s₁) = 1 + s₂ := by
    rw [map_add, map_one]
    congr 1
    change refl (-1) (AddMonoidAlgebra.single (k + 1 : ℤ) 2) =
      AddMonoidAlgebra.single (-(k + 1 : ℤ)) 2
    rw [refl_single, neg_one_mul]
  have hmul : s₁ * s₂ = 0 := by
    change AddMonoidAlgebra.single (k + 1 : ℤ) (2 : ZMod 4) *
      AddMonoidAlgebra.single (-(k + 1 : ℤ)) 2 = 0
    rw [AddMonoidAlgebra.single_mul_single, h22, AddMonoidAlgebra.single_zero]
  have hΨ : Ψ (φk k) = s₁ + s₂ := by
    rw [Ψ, hu, N, href]
    calc (1 + s₁) * (1 + s₂) - 1 = s₁ + s₂ + s₁ * s₂ := by ring
      _ = s₁ + s₂ := by rw [hmul, add_zero]
  rw [hΨ]
  have hne : (k + 1 : ℤ) ≠ -(k + 1 : ℤ) := by omega
  change (AddMonoidAlgebra.single (k + 1 : ℤ) (2 : ZMod 4) +
      AddMonoidAlgebra.single (-(k + 1 : ℤ)) 2).coeff (k + 1 : ℤ) = 2
  rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
    AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
    add_zero]

private lemma not_fg_aut : ¬ Group.FG (MulAut G) := by
  rintro ⟨S, hS⟩
  let B : Finset ℤ := S.biUnion fun φ => (Ψ φ).coeff.support
  have hcl : ∀ φ ∈ Subgroup.closure (S : Set (MulAut G)),
      ∀ j ∉ B, (Ψ φ).coeff j = 0 := by
    intro φ hφ
    refine Subgroup.closure_induction
      (p := fun φ _ => ∀ j ∉ B, (Ψ φ).coeff j = 0) ?_ ?_ ?_ ?_ hφ
    · intro x hx j hj
      by_contra hne
      apply hj
      exact Finset.mem_biUnion.mpr ⟨x, hx, Finsupp.mem_support_iff.mpr hne⟩
    · intro j _
      simp [Ψ_one]
    · intro x y _ _ hx hy j hj
      rw [Ψ_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hx j hj, hy j hj, add_zero]
    · intro x _ hx j hj
      rw [Ψ_inv, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, hx j hj, neg_zero]
  let k : ℕ := B.sup Int.natAbs
  have hk_not_mem : (k + 1 : ℤ) ∉ B := by
    intro hmem
    have hle : (k + 1 : ℤ).natAbs ≤ k := Finset.le_sup (f := Int.natAbs) hmem
    have hnat : (k + 1 : ℤ).natAbs = k + 1 := by omega
    omega
  have hmem : φk k ∈ Subgroup.closure (S : Set (MulAut G)) := by
    rw [hS]; trivial
  have hzero : (Ψ (φk k)).coeff (k + 1 : ℤ) = 0 := hcl (φk k) hmem (k + 1 : ℤ) hk_not_mem
  rw [Ψ_φk_apply] at hzero
  exact absurd hzero (by decide)

end Mo162804

theorem OMA.solution : type_of% @OMA.S_mo_162804.main :=
  ⟨Mo162804.G, inferInstance, Mo162804.fg_G, Mo162804.not_fg_aut⟩
