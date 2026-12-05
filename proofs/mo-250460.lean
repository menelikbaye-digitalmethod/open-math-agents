import OMAStatements.S_mo_250460

open OMA.S_mo_250460
open scoped commutatorElement

private lemma pow_natCard_eq_one {A : Type*} [Group A] [Finite A] (a : A) :
    a ^ Nat.card A = 1 := by
  let _ : Fintype A := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]
  exact pow_card_eq_one

private lemma card_eq_ker_mul_of_surjective {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    (f : A →* B) (hf : Function.Surjective f) :
    Nat.card A = Nat.card f.ker * Nat.card B := by
  have h1 : Nat.card A = Nat.card (A ⧸ f.ker) * Nat.card f.ker :=
    Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
  have h2 : Nat.card (A ⧸ f.ker) = Nat.card B :=
    Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf).toEquiv
  rw [h1, h2, mul_comm]

private lemma map_commutator_of_surjective {A B : Type} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) :
    (commutator A).map f = commutator B := by
  have htop : Subgroup.map f ⊤ = ⊤ := by
    rw [eq_top_iff]
    intro b _
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨a, trivial, rfl⟩
  rw [commutator_def, commutator_def, Subgroup.map_commutator, htop]

private lemma commutatorElement_mul_center {A : Type} [Group A] {x₁ x₂ k₁ k₂ : A}
    (hk₁ : k₁ ∈ Subgroup.center A) (hk₂ : k₂ ∈ Subgroup.center A) :
    ⁅x₁ * k₁, x₂ * k₂⁆ = ⁅x₁, x₂⁆ := by
  rw [Subgroup.mem_center_iff] at hk₁ hk₂
  simp only [commutatorElement_def, mul_inv_rev]
  have h1 : x₁ * k₁ * (x₂ * k₂) = x₁ * x₂ * k₁ * k₂ := by
    calc x₁ * k₁ * (x₂ * k₂) = x₁ * (k₁ * x₂) * k₂ := by group
      _ = x₁ * (x₂ * k₁) * k₂ := by rw [← hk₁ x₂]
      _ = x₁ * x₂ * k₁ * k₂ := by group
  have h2 : k₁⁻¹ * x₁⁻¹ * (k₂⁻¹ * x₂⁻¹) = k₂⁻¹ * k₁⁻¹ * x₁⁻¹ * x₂⁻¹ := by
    have hk₁i : ∀ g, g * k₁⁻¹ = k₁⁻¹ * g := fun g =>
      (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.mem_center_iff.mpr hk₁))) g
    have hk₂i : ∀ g, g * k₂⁻¹ = k₂⁻¹ * g := fun g =>
      (Subgroup.mem_center_iff.mp (Subgroup.inv_mem _ (Subgroup.mem_center_iff.mpr hk₂))) g
    calc k₁⁻¹ * x₁⁻¹ * (k₂⁻¹ * x₂⁻¹) = k₁⁻¹ * (x₁⁻¹ * k₂⁻¹) * x₂⁻¹ := by group
      _ = k₁⁻¹ * (k₂⁻¹ * x₁⁻¹) * x₂⁻¹ := by rw [hk₂i x₁⁻¹]
      _ = (k₁⁻¹ * k₂⁻¹) * x₁⁻¹ * x₂⁻¹ := by group
      _ = (k₂⁻¹ * k₁⁻¹) * x₁⁻¹ * x₂⁻¹ := by rw [hk₂i k₁⁻¹]
      _ = k₂⁻¹ * k₁⁻¹ * x₁⁻¹ * x₂⁻¹ := by group
  calc x₁ * k₁ * (x₂ * k₂) * (k₁⁻¹ * x₁⁻¹) * (k₂⁻¹ * x₂⁻¹)
      = (x₁ * k₁ * (x₂ * k₂)) * (k₁⁻¹ * x₁⁻¹ * (k₂⁻¹ * x₂⁻¹)) := by group
    _ = (x₁ * x₂ * k₁ * k₂) * (k₂⁻¹ * k₁⁻¹ * x₁⁻¹ * x₂⁻¹) := by rw [h1, h2]
    _ = x₁ * x₂ * x₁⁻¹ * x₂⁻¹ := by group

theorem OMA.solution : type_of% @OMA.S_mo_250460.main := by
  intro G _ _ E₁ _ _ π₁ E₂ _ _ π₂ hcov₁ hcov₂ hcop
  rcases hcov₁ with ⟨⟨hsurj₁, hcen₁, hcomm₁⟩, hmax₁⟩
  rcases hcov₂ with ⟨⟨hsurj₂, hcen₂, hcomm₂⟩, hmax₂⟩
  have hcardE : Nat.card E₁ = Nat.card E₂ :=
    le_antisymm (hmax₂ E₁ π₁ ⟨hsurj₁, hcen₁, hcomm₁⟩) (hmax₁ E₂ π₂ ⟨hsurj₂, hcen₂, hcomm₂⟩)
  have hcardG_pos : 0 < Nat.card G := Nat.card_pos
  have hcardK_eq : Nat.card π₁.ker = Nat.card π₂.ker := by
    have h1 := card_eq_ker_mul_of_surjective π₁ hsurj₁
    have h2 := card_eq_ker_mul_of_surjective π₂ hsurj₂
    rw [hcardE, h2] at h1
    exact Nat.eq_of_mul_eq_mul_right hcardG_pos h1.symm
  -- Fiber product P = {(x₁, x₂) ∈ E₁ × E₂ | π₁ x₁ = π₂ x₂}
  let P : Subgroup (E₁ × E₂) :=
    { carrier := { x | π₁ x.1 = π₂ x.2 }
      one_mem' := by change π₁ 1 = π₂ 1; simp
      mul_mem' := fun {a b} ha hb => by
        change π₁ (a.1 * b.1) = π₂ (a.2 * b.2)
        rw [map_mul, map_mul, ha, hb]
      inv_mem' := fun {a} ha => by
        change π₁ a.1⁻¹ = π₂ a.2⁻¹
        rw [map_inv, map_inv, ha] }
  let p₁ : ↥P →* E₁ := (MonoidHom.fst E₁ E₂).comp P.subtype
  let p₂ : ↥P →* E₂ := (MonoidHom.snd E₁ E₂).comp P.subtype
  let π : ↥P →* G := π₁.comp p₁
  have hπ_eq : ∀ x : ↥P, π x = π₂ (p₂ x) := fun x => x.2
  have hp₁_surj : Function.Surjective p₁ := by
    intro x₁
    obtain ⟨x₂, hx₂⟩ := hsurj₂ (π₁ x₁)
    exact ⟨⟨(x₁, x₂), hx₂.symm⟩, rfl⟩
  have hp₂_surj : Function.Surjective p₂ := by
    intro x₂
    obtain ⟨x₁, hx₁⟩ := hsurj₁ (π₂ x₂)
    exact ⟨⟨(x₁, x₂), hx₁⟩, rfl⟩
  have hπ_surj : Function.Surjective π := hsurj₁.comp hp₁_surj
  -- Kernel K = π.ker ≤ Z(P)
  let K : Subgroup ↥P := π.ker
  have hK_cen : K ≤ Subgroup.center ↥P := by
    intro k hk
    rw [Subgroup.mem_center_iff]
    intro y
    have hk₁ : p₁ k ∈ Subgroup.center E₁ := hcen₁ hk
    have hk₂ : p₂ k ∈ Subgroup.center E₂ := hcen₂ (by
      change π₂ (p₂ k) = 1
      rw [← hπ_eq k]
      exact hk)
    apply Subtype.ext
    apply Prod.ext
    · exact Subgroup.mem_center_iff.mp hk₁ (p₁ y)
    · exact Subgroup.mem_center_iff.mp hk₂ (p₂ y)
  -- |K| = |ker π₁| * |ker π₂|
  have hcardK : Nat.card K = Nat.card π₁.ker * Nat.card π₂.ker := by
    let e : ↥K ≃ ↥π₁.ker × ↥π₂.ker :=
      { toFun := fun k =>
          (⟨p₁ k.1, k.2⟩, ⟨p₂ k.1, by change π₂ (p₂ k.1) = 1; rw [← hπ_eq]; exact k.2⟩)
        invFun := fun ab =>
          ⟨⟨(ab.1.1, ab.2.1), by change π₁ ab.1.1 = π₂ ab.2.1; rw [ab.1.2, ab.2.2]⟩, ab.1.2⟩
        left_inv := fun k => by ext <;> rfl
        right_inv := fun ab => by ext <;> rfl }
    rw [Nat.card_congr e, Nat.card_prod]
  -- A = K ⊓ [P, P] surjects onto ker π₁ and ker π₂
  let A : Subgroup ↥P := K ⊓ commutator ↥P
  have hA_surj₁ : ∀ a : ↥π₁.ker, ∃ x : ↥A, p₁ x.1 = a.1 := by
    intro a
    have ha_comm : a.1 ∈ (commutator ↥P).map p₁ := by
      rw [map_commutator_of_surjective p₁ hp₁_surj]
      exact hcomm₁ a.2
    rcases ha_comm with ⟨y, hy, hya⟩
    have hyK : y ∈ K := by
      change π₁ (p₁ y) = 1
      rw [hya]
      exact a.2
    exact ⟨⟨y, hyK, hy⟩, hya⟩
  have hA_surj₂ : ∀ b : ↥π₂.ker, ∃ x : ↥A, p₂ x.1 = b.1 := by
    intro b
    have hb_comm : b.1 ∈ (commutator ↥P).map p₂ := by
      rw [map_commutator_of_surjective p₂ hp₂_surj]
      exact hcomm₂ b.2
    rcases hb_comm with ⟨y, hy, hyb⟩
    have hyK : y ∈ K := by
      change π y = 1
      rw [hπ_eq y, hyb]
      exact b.2
    exact ⟨⟨y, hyK, hy⟩, hyb⟩
  -- Abelianization Q = P / [P, P]
  let q : ↥P →* ↥P ⧸ commutator ↥P := QuotientGroup.mk' (commutator ↥P)
  have hQ_comm : ∀ x y : ↥P ⧸ commutator ↥P, x * y = y * x := by
    intro x y
    induction x using QuotientGroup.induction_on with
    | H a =>
      induction y using QuotientGroup.induction_on with
      | H b =>
        change q a * q b = q b * q a
        rw [← map_mul, ← map_mul, QuotientGroup.mk'_apply, QuotientGroup.mk'_apply,
          QuotientGroup.eq]
        have hmem : (a * b)⁻¹ * (b * a) ∈ commutator ↥P := by
          have : (a * b)⁻¹ * (b * a) = ⁅b⁻¹, a⁻¹⁆ := by
            simp [commutatorElement_def, mul_assoc]
          rw [this]
          exact Subgroup.commutator_mem_commutator trivial trivial
        exact hmem
  let K_ab : Subgroup (↥P ⧸ commutator ↥P) := K.map q
  -- |K_ab| divides |K| = m * m, hence is coprime to d = |G / [G, G]|
  let d : ℕ := Nat.card (G ⧸ commutator G)
  let N : ℕ := Nat.card K_ab
  have hN_dvd : N ∣ Nat.card K := by
    let fK : ↥K →* ↥K_ab :=
      { toFun := fun k => ⟨q k.1, Subgroup.mem_map_of_mem q k.2⟩
        map_one' := by ext; simp
        map_mul' := fun x y => by ext; simp }
    have hfK_surj : Function.Surjective fK := by
      rintro ⟨z, k, hk, rfl⟩
      exact ⟨⟨k, hk⟩, rfl⟩
    have hcard := card_eq_ker_mul_of_surjective fK hfK_surj
    exact ⟨Nat.card fK.ker, by rw [mul_comm]; exact hcard⟩
  have hNd_cop : Nat.Coprime N d := by
    have hm2 : Nat.Coprime (Nat.card π₁.ker * Nat.card π₂.ker) d := by
      rw [← hcardK_eq]
      exact hcop.mul_left hcop
    rw [← hcardK] at hm2
    exact hm2.coprime_dvd_left hN_dvd
  -- Induced homomorphism φ : P / [P, P] →* G / [G, G] with ker φ = K_ab
  have hcomm_le : commutator ↥P ≤ (commutator G).comap π := by
    rw [← Subgroup.map_le_iff_le_comap, map_commutator_of_surjective π hπ_surj]
  let φ : (↥P ⧸ commutator ↥P) →* (G ⧸ commutator G) :=
    QuotientGroup.map (commutator ↥P) (commutator G) π hcomm_le
  have hker_φ : φ.ker = K_ab := by
    ext z
    induction z using QuotientGroup.induction_on with
    | H x =>
      change φ (q x) = 1 ↔ q x ∈ K_ab
      have hφx : φ (q x) = QuotientGroup.mk' (commutator G) (π x) := rfl
      rw [hφx, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      constructor
      · intro hx
        have hx' : π x ∈ (commutator ↥P).map π := by
          rw [map_commutator_of_surjective π hπ_surj]
          exact hx
        rcases hx' with ⟨c, hc, hcx⟩
        refine ⟨x * c⁻¹, ?_, ?_⟩
        · change π (x * c⁻¹) = 1
          rw [map_mul, map_inv, hcx, mul_inv_cancel]
        · rw [map_mul, map_inv]
          have hqc : q c = 1 := (QuotientGroup.eq_one_iff c).mpr hc
          rw [hqc, inv_one, mul_one]
      · rintro ⟨k, hk, hkx⟩
        have hqeq : q (x * k⁻¹) = 1 := by
          rw [map_mul, map_inv, hkx, mul_inv_cancel]
        have hxkc : x * k⁻¹ ∈ commutator ↥P := (QuotientGroup.eq_one_iff _).mp hqeq
        have hπxk : π (x * k⁻¹) ∈ commutator G := hcomm_le hxkc
        have hk1 : π k = 1 := hk
        simpa [map_mul, map_inv, hk1] using hπxk
  -- For every y in Q, y ^ d ∈ K_ab, hence (y ^ N) ^ d = 1
  have hpow_d_mem : ∀ y : ↥P ⧸ commutator ↥P, y ^ d ∈ K_ab := by
    intro y
    rw [← hker_φ, MonoidHom.mem_ker, map_pow]
    exact pow_natCard_eq_one (φ y)
  have hpow_Nd : ∀ y : ↥P ⧸ commutator ↥P, (y ^ N) ^ d = 1 := by
    intro y
    rw [← pow_mul, mul_comm, pow_mul]
    have hmem : y ^ d ∈ K_ab := hpow_d_mem y
    have h1 : (⟨y ^ d, hmem⟩ : ↥K_ab) ^ N = 1 := pow_natCard_eq_one (⟨y ^ d, hmem⟩ : ↥K_ab)
    exact congrArg Subtype.val h1
  -- Complement H_ab = { y ^ N | y ∈ Q } of K_ab in Q
  have hpowN_mul : ∀ x y : ↥P ⧸ commutator ↥P, (x * y) ^ N = x ^ N * y ^ N := by
    intro x y
    exact Commute.mul_pow (hQ_comm x y) N
  let powN : (↥P ⧸ commutator ↥P) →* (↥P ⧸ commutator ↥P) :=
    { toFun := fun y => y ^ N
      map_one' := one_pow N
      map_mul' := hpowN_mul }
  let H_ab : Subgroup (↥P ⧸ commutator ↥P) := powN.range
  have hHab_disj : H_ab ⊓ K_ab = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨⟨y, rfl⟩, hzK⟩
    rw [Subgroup.mem_bot]
    have hd1 : (y ^ N) ^ d = 1 := hpow_Nd y
    have hN1 : (y ^ N) ^ N = 1 := by
      have h1 : (⟨y ^ N, hzK⟩ : ↥K_ab) ^ N = 1 := pow_natCard_eq_one (⟨y ^ N, hzK⟩ : ↥K_ab)
      exact congrArg Subtype.val h1
    have hordN : orderOf (y ^ N) ∣ N := orderOf_dvd_of_pow_eq_one hN1
    have hordd : orderOf (y ^ N) ∣ d := orderOf_dvd_of_pow_eq_one hd1
    have hord1 : orderOf (y ^ N) ∣ 1 := by
      rw [← hNd_cop.gcd_eq_one]
      exact Nat.dvd_gcd hordN hordd
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp hord1)
  have hHab_mul : ∀ y : ↥P ⧸ commutator ↥P, ∃ h ∈ H_ab, ∃ k ∈ K_ab, y = h * k := by
    intro y
    have hbez : (1 : ℤ) = (N : ℤ) * Nat.gcdA N d + (d : ℤ) * Nat.gcdB N d := by
      have h := Nat.gcd_eq_gcd_ab N d
      rw [hNd_cop.gcd_eq_one] at h
      exact h
    refine ⟨(y ^ (Nat.gcdA N d)) ^ N, ⟨y ^ (Nat.gcdA N d), rfl⟩,
      (y ^ d) ^ (Nat.gcdB N d), Subgroup.zpow_mem K_ab (hpow_d_mem y) _, ?_⟩
    calc y = y ^ (1 : ℤ) := (zpow_one y).symm
      _ = y ^ ((N : ℤ) * Nat.gcdA N d + (d : ℤ) * Nat.gcdB N d) := by rw [← hbez]
      _ = y ^ ((N : ℤ) * Nat.gcdA N d) * y ^ ((d : ℤ) * Nat.gcdB N d) := zpow_add y _ _
      _ = (y ^ (Nat.gcdA N d)) ^ (N : ℤ) * (y ^ (d : ℤ)) ^ (Nat.gcdB N d) := by
          rw [mul_comm (N : ℤ), zpow_mul, zpow_mul]
      _ = (y ^ (Nat.gcdA N d)) ^ N * (y ^ d) ^ (Nat.gcdB N d) := by
          rw [zpow_natCast, zpow_natCast]
  -- Pull H_ab back to H ≤ P
  let H : Subgroup ↥P := H_ab.comap q
  have hcomm_le_H : commutator ↥P ≤ H := by
    intro x hx
    change q x ∈ H_ab
    have hqx : q x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
    rw [hqx]
    exact H_ab.one_mem
  have hHK_eq_top : ∀ x : ↥P, ∃ h ∈ H, ∃ k ∈ K, x = h * k := by
    intro x
    obtain ⟨qh, hqh, qk, hqk, hqeq⟩ := hHab_mul (q x)
    rcases hqk with ⟨k, hk, rfl⟩
    refine ⟨x * k⁻¹, ?_, k, hk, by group⟩
    change q (x * k⁻¹) ∈ H_ab
    rw [map_mul, map_inv, hqeq, mul_inv_cancel_right]
    exact hqh
  have hHK_inter : H ⊓ K = A := by
    apply le_antisymm
    · rintro x ⟨hxH, hxK⟩
      refine ⟨hxK, ?_⟩
      have hqx : q x ∈ H_ab ⊓ K_ab := ⟨hxH, Subgroup.mem_map_of_mem q hxK⟩
      rw [hHab_disj, Subgroup.mem_bot] at hqx
      exact (QuotientGroup.eq_one_iff x).mp hqx
    · intro x ⟨hxK, hxC⟩
      exact ⟨hcomm_le_H hxC, hxK⟩
  -- Show (H, π|_H) is a stem extension of G
  let πH : ↥H →* G := π.comp H.subtype
  have hπH_surj : Function.Surjective πH := by
    intro g
    obtain ⟨x, rfl⟩ := hπ_surj g
    obtain ⟨h, hh, k, hk, rfl⟩ := hHK_eq_top x
    refine ⟨⟨h, hh⟩, ?_⟩
    have hk1 : π k = 1 := hk
    change π h = π (h * k)
    rw [map_mul, hk1, mul_one]
  have hπH_ker : ∀ h : ↥H, h ∈ πH.ker ↔ h.1 ∈ A := by
    intro h
    change π h.1 = 1 ↔ h.1 ∈ A
    rw [← hHK_inter]
    exact ⟨fun hk => ⟨h.2, hk⟩, fun ⟨_, hk⟩ => hk⟩
  have hπH_cen : πH.ker ≤ Subgroup.center ↥H := by
    intro h hh
    rw [Subgroup.mem_center_iff]
    intro y
    have hhK : h.1 ∈ K := ((hπH_ker h).mp hh).1
    apply Subtype.ext
    exact Subgroup.mem_center_iff.mp (hK_cen hhK) y.1
  have hcomm_P_eq_H : commutator ↥P ≤ (commutator ↥H).map H.subtype := by
    rw [Subgroup.map_subtype_commutator, commutator_def, Subgroup.commutator_le]
    intro x _ y _
    obtain ⟨h₁, hh₁, k₁, hk₁, rfl⟩ := hHK_eq_top x
    obtain ⟨h₂, hh₂, k₂, hk₂, rfl⟩ := hHK_eq_top y
    rw [commutatorElement_mul_center (hK_cen hk₁) (hK_cen hk₂)]
    exact Subgroup.commutator_mem_commutator hh₁ hh₂
  have hπH_comm : πH.ker ≤ commutator ↥H := by
    intro h hh
    have hhC : h.1 ∈ commutator ↥P := ((hπH_ker h).mp hh).2
    have hmem : h.1 ∈ (commutator ↥H).map H.subtype := hcomm_P_eq_H hhC
    rcases hmem with ⟨h', hh', heq⟩
    have : h' = h := Subtype.ext heq
    rwa [← this]
  have hH_stem : IsStemExtension πH := ⟨hπH_surj, hπH_cen, hπH_comm⟩
  -- Compare cardinalities: |A| = |ker π₁| = |ker π₂|, so |H| = |E₁| = |E₂|
  have hcard_πH_ker : Nat.card πH.ker = Nat.card A := by
    let e : ↥πH.ker ≃ ↥A :=
      { toFun := fun h => ⟨h.1.1, (hπH_ker h.1).mp h.2⟩
        invFun := fun a => ⟨⟨a.1, hcomm_le_H a.2.2⟩, (hπH_ker ⟨a.1, hcomm_le_H a.2.2⟩).mpr a.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }
    exact Nat.card_congr e
  have hcardH_le : Nat.card ↥H ≤ Nat.card E₁ := hmax₁ ↥H πH hH_stem
  have hcardA_le : Nat.card A ≤ Nat.card π₁.ker := by
    have hH := card_eq_ker_mul_of_surjective πH hπH_surj
    have h1 := card_eq_ker_mul_of_surjective π₁ hsurj₁
    rw [hcard_πH_ker] at hH
    rw [hH, h1] at hcardH_le
    exact Nat.le_of_mul_le_mul_right hcardH_le hcardG_pos
  let p₁A : ↥A → ↥π₁.ker := fun a => ⟨p₁ a.1, a.2.1⟩
  have hp₁A_surj : Function.Surjective p₁A := by
    intro a
    obtain ⟨x, hx⟩ := hA_surj₁ a
    exact ⟨x, Subtype.ext hx⟩
  let _ : Fintype ↥A := Fintype.ofFinite ↥A
  let _ : Fintype ↥π₁.ker := Fintype.ofFinite ↥π₁.ker
  let _ : Fintype ↥π₂.ker := Fintype.ofFinite ↥π₂.ker
  let _ : Fintype ↥H := Fintype.ofFinite ↥H
  let _ : Fintype E₁ := Fintype.ofFinite E₁
  let _ : Fintype E₂ := Fintype.ofFinite E₂
  have hcardA_ge : Nat.card π₁.ker ≤ Nat.card A := by
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_surjective p₁A hp₁A_surj
  have hcardA_eq₁ : Nat.card A = Nat.card π₁.ker := le_antisymm hcardA_le hcardA_ge
  have hcardA_eq₂ : Nat.card A = Nat.card π₂.ker := hcardA_eq₁.trans hcardK_eq
  let p₂A : ↥A → ↥π₂.ker := fun a =>
    ⟨p₂ a.1, by change π₂ (p₂ a.1) = 1; rw [← hπ_eq]; exact a.2.1⟩
  have hp₂A_surj : Function.Surjective p₂A := by
    intro b
    obtain ⟨x, hx⟩ := hA_surj₂ b
    exact ⟨x, Subtype.ext hx⟩
  have hp₁A_bij : Function.Bijective p₁A :=
    (Fintype.bijective_iff_surjective_and_card p₁A).mpr
      ⟨hp₁A_surj, by simpa only [Nat.card_eq_fintype_card] using hcardA_eq₁⟩
  have hp₂A_bij : Function.Bijective p₂A :=
    (Fintype.bijective_iff_surjective_and_card p₂A).mpr
      ⟨hp₂A_surj, by simpa only [Nat.card_eq_fintype_card] using hcardA_eq₂⟩
  -- Both p₁|_H : H →* E₁ and p₂|_H : H →* E₂ are injective between finite groups of equal order
  let f₁ : ↥H →* E₁ := p₁.comp H.subtype
  let f₂ : ↥H →* E₂ := p₂.comp H.subtype
  have hf₁_inj : Function.Injective f₁ := by
    rw [injective_iff_map_eq_one]
    intro h hh
    have hhK : h.1 ∈ K := by
      change π₁ (p₁ h.1) = 1
      change p₁ h.1 = 1 at hh
      rw [hh, map_one]
    have hhA : h.1 ∈ A := by
      rw [← hHK_inter]
      exact ⟨h.2, hhK⟩
    have heq : p₁A ⟨h.1, hhA⟩ = p₁A 1 := by
      apply Subtype.ext
      exact hh
    have h1 : (⟨h.1, hhA⟩ : ↥A) = 1 := hp₁A_bij.1 heq
    exact Subtype.ext (congrArg (fun x : ↥A => x.1) h1)
  have hf₂_inj : Function.Injective f₂ := by
    rw [injective_iff_map_eq_one]
    intro h hh
    have hhK : h.1 ∈ K := by
      change π h.1 = 1
      rw [hπ_eq]
      change p₂ h.1 = 1 at hh
      rw [hh, map_one]
    have hhA : h.1 ∈ A := by
      rw [← hHK_inter]
      exact ⟨h.2, hhK⟩
    have heq : p₂A ⟨h.1, hhA⟩ = p₂A 1 := by
      apply Subtype.ext
      exact hh
    have h1 : (⟨h.1, hhA⟩ : ↥A) = 1 := hp₂A_bij.1 heq
    exact Subtype.ext (congrArg (fun x : ↥A => x.1) h1)
  have hcardH_eq₁ : Nat.card ↥H = Nat.card E₁ := by
    rw [card_eq_ker_mul_of_surjective πH hπH_surj, hcard_πH_ker, hcardA_eq₁,
      ← card_eq_ker_mul_of_surjective π₁ hsurj₁]
  have hcardH_eq₂ : Nat.card ↥H = Nat.card E₂ := hcardH_eq₁.trans hcardE
  have hf₁_bij : Function.Bijective f₁ :=
    (Fintype.bijective_iff_injective_and_card f₁).mpr
      ⟨hf₁_inj, by simpa only [Nat.card_eq_fintype_card] using hcardH_eq₁⟩
  have hf₂_bij : Function.Bijective f₂ :=
    (Fintype.bijective_iff_injective_and_card f₂).mpr
      ⟨hf₂_inj, by simpa only [Nat.card_eq_fintype_card] using hcardH_eq₂⟩
  exact ⟨(MulEquiv.ofBijective f₁ hf₁_bij).symm.trans (MulEquiv.ofBijective f₂ hf₂_bij)⟩
