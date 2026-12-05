import OMAStatements.S_mo_387329

namespace OMA.P_mo_387329

open OMA.S_mo_387329

private abbrev S23 := Matrix.SpecialLinearGroup (Fin 2) (ZMod 3)

private def negOne : S23 := ⟨!![2, 0; 0, 2], by decide⟩
private def aS : S23 := ⟨!![1, 1; 0, 1], by decide⟩
private def bS : S23 := ⟨!![1, 0; 1, 1], by decide⟩

private lemma sq_eq_one_iff (M : S23) : M ^ 2 = 1 ↔ M = 1 ∨ M = negOne := by
  revert M; decide

private lemma mem_center_iff_S23 (M : S23) :
    (∀ N : S23, M * N = N * M) ↔ M = 1 ∨ M = negOne := by
  revert M; decide

private lemma card_S23 : Fintype.card S23 = 24 := by decide

private lemma card_sq_eq_one : Fintype.card { M : S23 // M ^ 2 = 1 } = 2 := by decide

private lemma pow_four_mul {M N : S23} (hM : M ^ 4 = 1) (hN : N ^ 4 = 1) :
    (M * N) ^ 4 = 1 := by
  revert M N hM hN; decide

private lemma pow_four_inv {M : S23} (hM : M ^ 4 = 1) : M⁻¹ ^ 4 = 1 := by
  revert M hM; decide

private def ASub : Subgroup S23 where
  carrier := { M : S23 | M ^ 4 = 1 }
  one_mem' := by decide
  mul_mem' := pow_four_mul
  inv_mem' := pow_four_inv

private instance : DecidablePred (· ∈ ASub) := fun M =>
  inferInstanceAs (Decidable (M ^ 4 = 1))

private lemma card_ASub : Fintype.card ASub = 8 := by decide

private lemma aS_cube : aS ^ 3 = 1 := by decide
private lemma bS_cube : bS ^ 3 = 1 := by decide

private lemma negOne_mul_comm (M : S23) : negOne * M = M * negOne := by
  revert M; decide

private lemma negOne_sq : negOne ^ 2 = 1 := by decide

private lemma s23_decomp (M : S23) :
    M ^ 3 = 1 ∨ M ^ 3 = negOne ∨ M = 1 ∨ M = negOne ∨
    M = aS * bS ∨ M = negOne * (aS * bS) ∨ M = bS * aS ∨ M = negOne * (bS * aS) ∨
    M = aS * bS * (bS * aS) ∨ M = negOne * (aS * bS * (bS * aS)) := by
  revert M; decide

private lemma aSub_sq_mem (M : ASub) : M.1 ^ 2 = 1 ∨ M.1 ^ 2 = negOne := by
  have h : M.1 ^ 4 = 1 := M.2
  have h2 : (M.1 ^ 2) ^ 2 = 1 := by
    calc (M.1 ^ 2) ^ 2 = M.1 ^ 4 := by group
      _ = 1 := h
  exact (sq_eq_one_iff (M.1 ^ 2)).mp h2

private lemma negOne_mem_ASub : negOne ∈ ASub := by
  change negOne ^ 4 = 1
  decide

private def ZSub : Subgroup S23 := Subgroup.zpowers negOne

private lemma ZSub_normal : ZSub.Normal := by
  constructor
  intro n hn g
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn
  have hpow : g * negOne ^ k * g⁻¹ = (g * negOne * g⁻¹) ^ k :=
    map_zpow (MulAut.conj g) negOne k
  have hc : g * negOne * g⁻¹ = negOne := by
    rw [← negOne_mul_comm g, mul_inv_cancel_right]
  rw [hpow, hc]
  exact Subgroup.zpow_mem ZSub (Subgroup.mem_zpowers negOne) k

private lemma mem_ZSub_iff (M : S23) : M ∈ ZSub ↔ M = 1 ∨ M = negOne := by
  constructor
  · rintro ⟨k, rfl⟩
    obtain ⟨m, rfl | rfl⟩ : ∃ m : ℤ, k = 2 * m ∨ k = 2 * m + 1 := by
      rcases Int.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · exact ⟨m, Or.inl (by omega)⟩
      · exact ⟨m, Or.inr hm⟩
    · left
      dsimp only
      rw [zpow_mul, zpow_two, ← pow_two, negOne_sq, one_zpow]
    · right
      dsimp only
      rw [zpow_add, zpow_mul, zpow_two, ← pow_two, negOne_sq, one_zpow, one_mul, zpow_one]
  · rintro (rfl | rfl)
    · exact ZSub.one_mem
    · exact Subgroup.mem_zpowers negOne

private lemma mem_center_ASub_iff (m : ASub) :
    m ∈ Subgroup.center ASub ↔ m.1 = 1 ∨ m.1 = negOne := by
  constructor
  · intro hm
    have hi : aS * bS ∈ ASub := by change (aS * bS) ^ 4 = 1; decide
    have hj : bS * aS ∈ ASub := by change (bS * aS) ^ 4 = 1; decide
    have h1 := congrArg Subtype.val (Subgroup.mem_center_iff.mp hm ⟨aS * bS, hi⟩)
    have h2 := congrArg Subtype.val (Subgroup.mem_center_iff.mp hm ⟨bS * aS, hj⟩)
    have hcheck : ∀ x : S23, x ^ 4 = 1 →
        (aS * bS) * x = x * (aS * bS) → (bS * aS) * x = x * (bS * aS) →
        x = 1 ∨ x = negOne := by
      decide
    exact hcheck m.1 m.2 h1 h2
  · rintro (hm | hm)
    · rw [Subgroup.mem_center_iff]
      intro y
      ext1
      change y.1 * m.1 = m.1 * y.1
      rw [hm, one_mul, mul_one]
    · rw [Subgroup.mem_center_iff]
      intro y
      ext1
      change y.1 * m.1 = m.1 * y.1
      rw [hm, negOne_mul_comm]

private noncomputable def G_ex : Type := S23 ⧸ ZSub

private noncomputable instance : Group G_ex :=
  @QuotientGroup.Quotient.group S23 _ ZSub ZSub_normal

private instance : TopologicalSpace G_ex := ⊥
private instance : DiscreteTopology G_ex := ⟨rfl⟩
private instance : IsTopologicalGroup G_ex where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private instance : Finite G_ex := Quotient.finite _
private instance : CompactSpace G_ex := Finite.compactSpace
private instance : T2Space G_ex := inferInstance
private instance : TotallyDisconnectedSpace G_ex := inferInstance

private instance : TopologicalSpace ASub := ⊥
private instance : DiscreteTopology ASub := ⟨rfl⟩
private instance : IsTopologicalGroup ASub where
  continuous_mul := continuous_of_discreteTopology
  continuous_inv := continuous_of_discreteTopology

private instance : MulDistribMulAction G_ex ASub where
  smul _ a := a
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_one _ := rfl
  smul_mul _ _ _ := rfl

private instance : ContinuousSMul G_ex ASub := ⟨continuous_of_discreteTopology⟩

private lemma smul_triv (g : G_ex) (a : ASub) : g • a = a := rfl

private noncomputable def mkG : S23 →* G_ex :=
  @QuotientGroup.mk' S23 _ ZSub ZSub_normal

private lemma mkG_eq_iff (x y : S23) : mkG x = mkG y ↔ x⁻¹ * y ∈ ZSub :=
  QuotientGroup.eq

private lemma mkG_eq_one_iff (x : S23) : mkG x = 1 ↔ x ∈ ZSub := by
  rw [← map_one mkG, mkG_eq_iff, mul_one, Subgroup.inv_mem_iff]

private lemma aS_not_mem_ZSub : aS ∉ ZSub := by
  rw [mem_ZSub_iff]
  decide

private lemma aS_sq_not_mem_ZSub : aS ^ 2 ∉ ZSub := by
  rw [mem_ZSub_iff]
  decide

private lemma mkG_aS_ne_one : mkG aS ≠ 1 := by
  intro h
  rw [← map_one mkG, mkG_eq_iff, mul_one, Subgroup.inv_mem_iff] at h
  exact aS_not_mem_ZSub h

private lemma mkG_aS_sq_ne_one : mkG (aS ^ 2) ≠ 1 := by
  intro h
  rw [← map_one mkG, mkG_eq_iff, mul_one, Subgroup.inv_mem_iff] at h
  exact aS_sq_not_mem_ZSub h

private lemma mkG_aS_ne_sq : mkG aS ≠ mkG (aS ^ 2) := by
  intro h
  rw [mkG_eq_iff, ← zpow_neg_one, ← zpow_natCast, ← zpow_add] at h
  have : (-1 + ((2 : ℕ) : ℤ)) = 1 := by norm_num
  rw [this, zpow_one] at h
  exact aS_not_mem_ZSub h

private noncomputable def G1Sub : Subgroup G_ex := Subgroup.map mkG ASub
private noncomputable def G2Sub : Subgroup G_ex := Subgroup.zpowers (mkG aS)

private lemma G1Sub_mem_iff (g : G_ex) : g ∈ G1Sub ↔ ∃ m : ASub, mkG m.1 = g := by
  simp [G1Sub, Subgroup.mem_map]

private lemma aS_inter_ASub (m : ASub) (k : ℤ) (h : m.1⁻¹ * aS ^ k ∈ ZSub) : m.1 ∈ ZSub := by
  have hk_mod : ∃ r : Fin 3, aS ^ k = aS ^ (r : ℕ) := by
    have ha3 : aS ^ 3 = 1 := aS_cube
    have hpow : aS ^ k = aS ^ (k % 3) := by
      have hk := Int.emod_add_mul_ediv k 3
      have h3 : aS ^ (3 : ℤ) = 1 := ha3
      conv_lhs => rw [← hk, zpow_add, zpow_mul, h3, one_zpow, mul_one]
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
    have hlt : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
    refine ⟨⟨(k % 3).toNat, by omega⟩, ?_⟩
    rw [hpow, ← zpow_natCast, Int.toNat_of_nonneg h0]
  rcases hk_mod with ⟨r, hr⟩
  rw [hr] at h
  rw [mem_ZSub_iff] at h ⊢
  clear hr k
  revert m r h
  decide

private lemma G1_cap_G2 (g : G_ex) (hg1 : g ∈ G1Sub) (hg2 : g ∈ G2Sub) : g = 1 := by
  rcases (G1Sub_mem_iff g).mp hg1 with ⟨m, rfl⟩
  rcases Subgroup.mem_zpowers_iff.mp hg2 with ⟨k, hk⟩
  have heq : mkG m.1 = mkG (aS ^ k) := by
    rw [← hk, map_zpow]
  rw [mkG_eq_iff] at heq
  have hmZ := aS_inter_ASub m k heq
  rw [← map_one mkG, mkG_eq_iff, mul_one, Subgroup.inv_mem_iff]
  exact hmZ

private lemma card_G_ex : Nat.card G_ex = 12 := by
  have hZ : Nat.card ZSub = 2 := by
    let e : ZSub ≃ Bool :=
      { toFun := fun z => decide (z.1 = negOne)
        invFun := fun b => if b then ⟨negOne, Subgroup.mem_zpowers negOne⟩ else ⟨1, ZSub.one_mem⟩
        left_inv := by
          rintro ⟨z, hz⟩
          rcases (mem_ZSub_iff z).mp hz with rfl | rfl
          · simp [show (1 : S23) ≠ negOne by decide]
          · simp
        right_inv := by
          rintro (_ | _)
          · simp [show (1 : S23) ≠ negOne by decide]
          · simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hS : Nat.card S23 = 24 := by rw [Nat.card_eq_fintype_card, card_S23]
  have hmul := Subgroup.card_mul_index ZSub
  have hidx : ZSub.index = Nat.card G_ex := rfl
  rw [hZ, hS, hidx] at hmul
  omega

private lemma card_G1Sub : Nat.card G1Sub = 4 := by
  have hA : Nat.card ASub = 8 := by rw [Nat.card_eq_fintype_card, card_ASub]
  have hZ_A : Nat.card (ZSub.comap ASub.subtype) = 2 := by
    let e : ZSub.comap ASub.subtype ≃ Bool :=
      { toFun := fun z => decide (z.1.1 = negOne)
        invFun := fun b =>
          if b then ⟨⟨negOne, negOne_mem_ASub⟩, Subgroup.mem_zpowers negOne⟩
          else ⟨1, ZSub.one_mem⟩
        left_inv := by
          rintro ⟨⟨z, hzA⟩, hz⟩
          rcases (mem_ZSub_iff z).mp hz with rfl | rfl
          · ext; simp [show (1 : S23) ≠ negOne by decide]
          · simp
        right_inv := by
          rintro (_ | _)
          · simp [show (1 : S23) ≠ negOne by decide]
          · simp }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]
  let φ : ASub →* G_ex := mkG.comp ASub.subtype
  have h_range : φ.range = G1Sub := by
    ext g
    simp [φ, G1Sub, Subgroup.mem_map]
  have h_iso := QuotientGroup.quotientKerEquivRange φ
  have h_card := Nat.card_congr h_iso.toEquiv
  rw [h_range] at h_card
  have h_ker_eq : φ.ker = ZSub.comap ASub.subtype := by
    ext m
    change mkG m.1 = 1 ↔ m.1 ∈ ZSub
    exact mkG_eq_one_iff m.1
  have h_quot := Subgroup.card_mul_index φ.ker
  have h_idx : φ.ker.index = Nat.card (ASub ⧸ φ.ker) := rfl
  rw [h_idx, h_card, h_ker_eq, hA, hZ_A] at h_quot
  omega

private lemma orderOf_mkG_aS : orderOf (mkG aS) = 3 := by
  rw [orderOf_eq_iff (by norm_num)]
  refine ⟨by rw [← map_pow, aS_cube, map_one], fun m hm0 hm3 => ?_⟩
  interval_cases m
  · simpa using mkG_aS_ne_one
  · rw [← map_pow]; exact mkG_aS_sq_ne_one

private lemma card_G2Sub : Nat.card G2Sub = 3 := by
  rw [G2Sub, Nat.card_zpowers, orderOf_mkG_aS]

private lemma G1Sub_index : G1Sub.index = 3 := by
  have h := Subgroup.card_mul_index G1Sub
  rw [card_G1Sub, card_G_ex] at h
  omega

private lemma G2Sub_index : G2Sub.index = 4 := by
  have h := Subgroup.card_mul_index G2Sub
  rw [card_G2Sub, card_G_ex] at h
  omega

private noncomputable def sec0 (g : G_ex) : S23 := by
  classical
  exact if g = 1 then 1
  else if g = mkG aS then aS
  else if g = mkG (aS ^ 2) then aS ^ 2
  else if h : ∃ m : ASub, mkG m.1 = g then (Classical.choose h).1
  else Quotient.out g

private lemma mkG_sec0 (g : G_ex) : mkG (sec0 g) = g := by
  classical
  unfold sec0
  split_ifs with h1 h2 h3 h4
  · rw [map_one, h1]
  · rw [h2]
  · rw [h3]
  · exact Classical.choose_spec h4
  · exact Quotient.out_eq g

private lemma sec0_G1 (g : G_ex) (hg : g ∈ G1Sub) : sec0 g ∈ ASub := by
  classical
  unfold sec0
  split_ifs with h1 h2 h3 h4
  · exact ASub.one_mem
  · exfalso
    have hg2 : g ∈ G2Sub := by rw [h2]; exact Subgroup.mem_zpowers (mkG aS)
    exact mkG_aS_ne_one (h2 ▸ G1_cap_G2 g hg hg2)
  · exfalso
    have hg2 : g ∈ G2Sub := by
      rw [h3]
      exact ⟨(2 : ℤ), by change mkG aS ^ (2 : ℕ) = mkG (aS ^ 2); rw [← map_pow]⟩
    exact mkG_aS_sq_ne_one (h3 ▸ G1_cap_G2 g hg hg2)
  · exact (Classical.choose h4).2
  · exfalso
    exact h4 ((G1Sub_mem_iff g).mp hg)

private lemma sec0_G2_mul (g h : G_ex) (hg : g ∈ G2Sub) (hh : h ∈ G2Sub) :
    sec0 (g * h) = sec0 g * sec0 h := by
  have hmem : ∀ x ∈ G2Sub, x = 1 ∨ x = mkG aS ∨ x = mkG (aS ^ 2) := by
    intro x hx
    rcases Subgroup.mem_zpowers_iff.mp hx with ⟨k, rfl⟩
    have ha3 : mkG aS ^ 3 = 1 := by rw [← map_pow, aS_cube, map_one]
    have hpow : mkG aS ^ k = mkG aS ^ (k % 3) := by
      have hk := Int.emod_add_mul_ediv k 3
      have h3 : mkG aS ^ (3 : ℤ) = 1 := ha3
      conv_lhs => rw [← hk, zpow_add, zpow_mul, h3, one_zpow, mul_one]
    rw [hpow]
    have h0 : 0 ≤ k % 3 := Int.emod_nonneg k (by norm_num)
    have hlt : k % 3 < 3 := Int.emod_lt_of_pos k (by norm_num)
    interval_cases (k % 3)
    · left; simp
    · right; left; simp
    · right; right; simp [map_pow]
  have h1 : sec0 1 = 1 := by classical simp [sec0]
  have h2 : sec0 (mkG aS) = aS := by
    classical
    unfold sec0
    rw [if_neg mkG_aS_ne_one, if_pos rfl]
  have h3 : sec0 (mkG (aS ^ 2)) = aS ^ 2 := by
    classical
    unfold sec0
    rw [if_neg mkG_aS_sq_ne_one, if_neg mkG_aS_ne_sq.symm, if_pos rfl]
  have ha3 : aS ^ 3 = 1 := aS_cube
  have hmk3 : mkG aS * mkG (aS ^ 2) = 1 := by
    rw [← map_mul, show aS * aS ^ 2 = aS ^ 3 by group, aS_cube, map_one]
  have hmk3' : mkG (aS ^ 2) * mkG aS = 1 := by
    rw [← map_mul, show aS ^ 2 * aS = aS ^ 3 by group, aS_cube, map_one]
  have hmk22 : mkG (aS ^ 2) * mkG (aS ^ 2) = mkG aS := by
    rw [← map_mul]
    have h_eq : aS ^ 2 * aS ^ 2 = aS ^ 3 * aS := by group
    rw [h_eq, aS_cube, one_mul]
  rcases hmem g hg with rfl | rfl | rfl <;> rcases hmem h hh with rfl | rfl | rfl
  · simp [h1]
  · simp [h1, h2]
  · simp [h1]
  · simp [h1, h2]
  · rw [h2, ← map_mul, ← pow_two, h3]
  · rw [hmk3, h1, h2, h3]
    have : aS * aS ^ 2 = aS ^ 3 := by group
    rw [this, ha3]
  · simp [h1]
  · rw [hmk3', h1, h2, h3]
    have : aS ^ 2 * aS = aS ^ 3 := by group
    rw [this, ha3]
  · rw [hmk22, h2, h3]
    have : aS ^ 2 * aS ^ 2 = aS ^ 3 * aS := by group
    rw [this, ha3, one_mul]

private noncomputable def c0_val (g h : G_ex) : Subgroup.center ASub :=
  have hZ : sec0 g * sec0 h * (sec0 (g * h))⁻¹ ∈ ZSub := by
    rw [← mkG_eq_one_iff]
    simp only [map_mul, map_inv, mkG_sec0, mul_inv_cancel]
  have h_mem : sec0 g * sec0 h * (sec0 (g * h))⁻¹ ∈ ASub := by
    rcases (mem_ZSub_iff _).mp hZ with heq | heq
    · rw [heq]; exact ASub.one_mem
    · rw [heq]; exact negOne_mem_ASub
  ⟨⟨sec0 g * sec0 h * (sec0 (g * h))⁻¹, h_mem⟩, by
    rw [mem_center_ASub_iff]
    exact (mem_ZSub_iff _).mp hZ⟩

private noncomputable def c0 : Cocycle2 G_ex ASub :=
  ⟨⟨fun p => c0_val p.1 p.2, continuous_of_discreteTopology⟩, by
    intro g₁ g₂ g₃
    rw [smul_triv]
    ext1
    change (sec0 g₂ * sec0 g₃ * (sec0 (g₂ * g₃))⁻¹) *
        (sec0 g₁ * sec0 (g₂ * g₃) * (sec0 (g₁ * (g₂ * g₃)))⁻¹) =
        (sec0 (g₁ * g₂) * sec0 g₃ * (sec0 (g₁ * g₂ * g₃))⁻¹) *
        (sec0 g₁ * sec0 g₂ * (sec0 (g₁ * g₂))⁻¹)
    have hz23 : sec0 g₂ * sec0 g₃ * (sec0 (g₂ * g₃))⁻¹ ∈ ZSub := by
      rw [← mkG_eq_one_iff]
      simp only [map_mul, map_inv, mkG_sec0, mul_inv_cancel]
    have hz12 : sec0 g₁ * sec0 g₂ * (sec0 (g₁ * g₂))⁻¹ ∈ ZSub := by
      rw [← mkG_eq_one_iff]
      simp only [map_mul, map_inv, mkG_sec0, mul_inv_cancel]
    have hc23 : ∀ x : S23, (sec0 g₂ * sec0 g₃ * (sec0 (g₂ * g₃))⁻¹) * x =
        x * (sec0 g₂ * sec0 g₃ * (sec0 (g₂ * g₃))⁻¹) := by
      rcases (mem_ZSub_iff _).mp hz23 with h | h <;> rw [h]
      · intro x; simp
      · exact negOne_mul_comm
    have hc12 : ∀ x : S23, (sec0 g₁ * sec0 g₂ * (sec0 (g₁ * g₂))⁻¹) * x =
        x * (sec0 g₁ * sec0 g₂ * (sec0 (g₁ * g₂))⁻¹) := by
      rcases (mem_ZSub_iff _).mp hz12 with h | h <;> rw [h]
      · intro x; simp
      · exact negOne_mul_comm
    calc (sec0 g₂ * sec0 g₃ * (sec0 (g₂ * g₃))⁻¹) *
            (sec0 g₁ * sec0 (g₂ * g₃) * (sec0 (g₁ * (g₂ * g₃)))⁻¹)
        = (sec0 g₂ * sec0 g₃ * (sec0 (g₂ * g₃))⁻¹) * sec0 g₁ * sec0 (g₂ * g₃) *
            (sec0 (g₁ * (g₂ * g₃)))⁻¹ := by simp only [mul_assoc]
      _ = sec0 g₁ * (sec0 g₂ * sec0 g₃ * (sec0 (g₂ * g₃))⁻¹) * sec0 (g₂ * g₃) *
            (sec0 (g₁ * (g₂ * g₃)))⁻¹ := by rw [hc23 (sec0 g₁)]
      _ = sec0 g₁ * sec0 g₂ * sec0 g₃ * ((sec0 (g₂ * g₃))⁻¹ * sec0 (g₂ * g₃)) *
            (sec0 (g₁ * (g₂ * g₃)))⁻¹ := by simp only [mul_assoc]
      _ = sec0 g₁ * sec0 g₂ * sec0 g₃ * (sec0 (g₁ * (g₂ * g₃)))⁻¹ := by
          rw [inv_mul_cancel, mul_one]
      _ = sec0 g₁ * sec0 g₂ * sec0 g₃ * (sec0 (g₁ * g₂ * g₃))⁻¹ := by rw [mul_assoc g₁ g₂ g₃]
      _ = (sec0 g₁ * sec0 g₂ * (sec0 (g₁ * g₂))⁻¹) * sec0 (g₁ * g₂) * sec0 g₃ *
            (sec0 (g₁ * g₂ * g₃))⁻¹ := by
          simp only [mul_assoc]
          rw [inv_mul_cancel_left]
      _ = sec0 (g₁ * g₂) * sec0 g₃ * (sec0 (g₁ * g₂ * g₃))⁻¹ *
            (sec0 g₁ * sec0 g₂ * (sec0 (g₁ * g₂))⁻¹) := by
          rw [← hc12 (sec0 (g₁ * g₂) * sec0 g₃ * (sec0 (g₁ * g₂ * g₃))⁻¹)]
          simp only [mul_assoc]⟩

private lemma hom_G_ex_to_quot_triv (f : G_ex →* ASub ⧸ Subgroup.center ASub) :
    ∀ g : G_ex, f g = 1 := by
  have hy2 : ∀ y : ASub ⧸ Subgroup.center ASub, y ^ 2 = 1 := by
    intro y
    refine QuotientGroup.induction_on y fun m => ?_
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff, mem_center_ASub_iff]
    exact aSub_sq_mem m
  have ha_triv : f (mkG aS) = 1 := by
    have h2 : f (mkG aS) ^ 2 = 1 := hy2 _
    have h3 : f (mkG aS) ^ 3 = 1 := by
      rw [← map_pow, ← map_pow, aS_cube, map_one, map_one]
    calc f (mkG aS) = f (mkG aS) ^ 3 * (f (mkG aS) ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, h2, inv_one, mul_one]
  have hb_triv : f (mkG bS) = 1 := by
    have h2 : f (mkG bS) ^ 2 = 1 := hy2 _
    have h3 : f (mkG bS) ^ 3 = 1 := by
      rw [← map_pow, ← map_pow, bS_cube, map_one, map_one]
    calc f (mkG bS) = f (mkG bS) ^ 3 * (f (mkG bS) ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3, h2, inv_one, mul_one]
  have hneg : mkG negOne = 1 :=
    (mkG_eq_one_iff negOne).mpr ((mem_ZSub_iff negOne).mpr (Or.inr rfl))
  intro g
  refine QuotientGroup.induction_on g fun M => ?_
  change f (mkG M) = 1
  rcases s23_decomp M with h3 | h3 | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h2 : f (mkG M) ^ 2 = 1 := hy2 _
    have h3' : f (mkG M) ^ 3 = 1 := by rw [← map_pow, ← map_pow, h3, map_one, map_one]
    calc f (mkG M) = f (mkG M) ^ 3 * (f (mkG M) ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3', h2, inv_one, mul_one]
  · have h2 : f (mkG M) ^ 2 = 1 := hy2 _
    have h3' : f (mkG M) ^ 3 = 1 := by rw [← map_pow, ← map_pow, h3, hneg, map_one]
    calc f (mkG M) = f (mkG M) ^ 3 * (f (mkG M) ^ 2)⁻¹ := by group
      _ = 1 := by rw [h3', h2, inv_one, mul_one]
  all_goals simp only [map_mul, ha_triv, hb_triv, hneg, map_one, mul_one]

private noncomputable def ξ0 : H2Cont G_ex ASub :=
  Quotient.mk (coboundarySetoid G_ex ASub) c0

private lemma neutral_G1 : IsNeutral G1Sub ASub (res G_ex ASub G1Sub ξ0) := by
  let c1 : Cocycle2 G1Sub ASub :=
    ⟨⟨fun p => c0.1 (p.1.1, p.2.1),
        c0.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩,
      fun g₁ g₂ g₃ => c0.2 g₁.1 g₂.1 g₃.1⟩
  let s1 : C(G1Sub, ASub) :=
    ⟨fun g => ⟨sec0 g.1, sec0_G1 g.1 g.2⟩, continuous_of_discreteTopology⟩
  let f1 : C(G1Sub, ASub ⧸ Subgroup.center ASub) :=
    ⟨fun g => QuotientGroup.mk (s1 g), continuous_of_discreteTopology⟩
  refine ⟨c1, f1, s1, rfl, fun _ => rfl, fun g h => ?_⟩
  ext1
  rfl

private lemma neutral_G2 : IsNeutral G2Sub ASub (res G_ex ASub G2Sub ξ0) := by
  let c2 : Cocycle2 G2Sub ASub :=
    ⟨⟨fun p => c0.1 (p.1.1, p.2.1),
        c0.1.continuous.comp ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩,
      fun g₁ g₂ g₃ => c0.2 g₁.1 g₂.1 g₃.1⟩
  let s2 : C(G2Sub, ASub) := ⟨fun _ => 1, continuous_const⟩
  let f2 : C(G2Sub, ASub ⧸ Subgroup.center ASub) := ⟨fun _ => 1, continuous_const⟩
  refine ⟨c2, f2, s2, rfl, fun _ => by simp [s2, f2], fun g h => ?_⟩
  ext1
  change sec0 g.1 * sec0 h.1 * (sec0 (g.1 * h.1))⁻¹ =
      (1 : ASub).1 * ((g.1 : G_ex) • (1 : ASub)).1 * ((1 : ASub)⁻¹).1
  rw [smul_triv, sec0_G2_mul g.1 h.1 g.2 h.2, mul_inv_cancel]
  simp

private lemma not_neutral_G_ex : ¬ IsNeutral G_ex ASub ξ0 := by
  rintro ⟨c, f, s, hc_eq, hsf, hcs⟩
  have hf_mul : ∀ g h : G_ex, f (g * h) = f g * f h := by
    intro g h
    have hc_mem : (c.1 (g, h) : ASub) ∈ Subgroup.center ASub := (c.1 (g, h)).2
    have hq1 : (QuotientGroup.mk (c.1 (g, h) : ASub) : ASub ⧸ Subgroup.center ASub) = 1 := by
      rw [QuotientGroup.eq_one_iff]
      exact hc_mem
    have hcs' := hcs g h
    rw [smul_triv] at hcs'
    have hq2 := congrArg (QuotientGroup.mk (s := Subgroup.center ASub)) hcs'
    rw [hq1, QuotientGroup.mk_mul, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
      hsf g, hsf h, hsf (g * h)] at hq2
    calc f (g * h) = 1 * f (g * h) := (one_mul _).symm
      _ = f g * f h * (f (g * h))⁻¹ * f (g * h) := by rw [← hq2]
      _ = f g * f h := by rw [mul_assoc, inv_mul_cancel, mul_one]
  have hf_one : f 1 = 1 :=
    mul_left_cancel (a := f 1) (by rw [← hf_mul 1 1, one_mul, mul_one])
  let fHom : G_ex →* ASub ⧸ Subgroup.center ASub :=
    { toFun := f
      map_one' := hf_one
      map_mul' := hf_mul }
  have hs_center : ∀ g : G_ex, s g ∈ Subgroup.center ASub := by
    intro g
    rw [← QuotientGroup.eq_one_iff, hsf g]
    exact hom_G_ex_to_quot_triv fHom g
  obtain ⟨b, hb⟩ := Quotient.exact hc_eq.symm
  let u : G_ex → S23 := fun g => (b g : ASub).1 * (s g).1
  have hu_Z : ∀ g : G_ex, u g ∈ ZSub := by
    intro g
    have hbZ : (b g : ASub).1 ∈ ZSub :=
      (mem_ZSub_iff _).mpr ((mem_center_ASub_iff _).mp (b g).2)
    have hsZ : (s g).1 ∈ ZSub :=
      (mem_ZSub_iff _).mpr ((mem_center_ASub_iff _).mp (hs_center g))
    exact ZSub.mul_mem hbZ hsZ
  have hu_comm : ∀ (g : G_ex) (x : S23), u g * x = x * u g := by
    intro g x
    rcases (mem_ZSub_iff (u g)).mp (hu_Z g) with h | h <;> rw [h]
    · simp
    · exact negOne_mul_comm x
  have hc_rel : ∀ g h : G_ex,
      sec0 g * sec0 h * (sec0 (g * h))⁻¹ = u g * u h * (u (g * h))⁻¹ := by
    intro g h
    have hbgh := hb g h
    rw [smul_triv] at hbgh
    have hcs_gh := hcs g h
    rw [smul_triv] at hcs_gh
    have h_eq : (c0.1 (g, h) : ASub) =
        ((b g : ASub) * (b h : ASub) * (b (g * h) : ASub)⁻¹) *
        (s g * s h * (s (g * h))⁻¹) := by
      calc (c0.1 (g, h) : ASub)
          = ((c0.1 (g, h) : ASub) * (c.1 (g, h) : ASub)⁻¹) * (c.1 (g, h) : ASub) := by
            rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = ((b g : ASub) * (b h : ASub) * (b (g * h) : ASub)⁻¹) *
            (s g * s h * (s (g * h))⁻¹) := by rw [hbgh, hcs_gh]
    have h_val := congrArg (fun a : ASub => a.1) h_eq
    change sec0 g * sec0 h * (sec0 (g * h))⁻¹ =
        ((b g : ASub).1 * (b h : ASub).1 * ((b (g * h) : ASub).1)⁻¹) *
        ((s g).1 * (s h).1 * ((s (g * h)).1)⁻¹) at h_val
    have hc_b : ∀ x y : G_ex, ∀ z : S23, (b x : ASub).1 * z = z * (b x : ASub).1 := by
      intro x _ z
      rcases (mem_center_ASub_iff _).mp (b x).2 with hbx | hbx <;> rw [hbx]
      · simp
      · exact negOne_mul_comm z
    have hc_s : ∀ x : G_ex, ∀ z : S23, (s x).1 * z = z * (s x).1 := by
      intro x z
      rcases (mem_center_ASub_iff _).mp (hs_center x) with hsx | hsx <;> rw [hsx]
      · simp
      · exact negOne_mul_comm z
    have hc_b_inv : ∀ x : G_ex, ∀ z : S23, ((b x : ASub).1)⁻¹ * z = z * ((b x : ASub).1)⁻¹ := by
      intro x z
      have hz := (mem_ZSub_iff _).mpr ((mem_center_ASub_iff _).mp (b x).2)
      rcases (mem_ZSub_iff _).mp (ZSub.inv_mem hz) with hbx | hbx <;> rw [hbx]
      · simp
      · exact negOne_mul_comm z
    rw [h_val]
    simp only [u, mul_inv_rev]
    calc (b g : ASub).1 * (b h : ASub).1 * ((b (g * h) : ASub).1)⁻¹ *
          ((s g).1 * (s h).1 * ((s (g * h)).1)⁻¹)
        = (b g : ASub).1 * ((b h : ASub).1 * ((b (g * h) : ASub).1)⁻¹ * (s g).1) *
          (s h).1 * ((s (g * h)).1)⁻¹ := by simp only [mul_assoc]
      _ = (b g : ASub).1 * ((s g).1 * ((b h : ASub).1 * ((b (g * h) : ASub).1)⁻¹)) *
          (s h).1 * ((s (g * h)).1)⁻¹ := by rw [← hc_s g _]
      _ = (b g : ASub).1 * (s g).1 * ((b h : ASub).1 * (((b (g * h) : ASub).1)⁻¹ * (s h).1)) *
          ((s (g * h)).1)⁻¹ := by simp only [mul_assoc]
      _ = (b g : ASub).1 * (s g).1 * ((b h : ASub).1 * ((s h).1 * ((b (g * h) : ASub).1)⁻¹)) *
          ((s (g * h)).1)⁻¹ := by rw [hc_b_inv (g * h) _]
      _ = (b g : ASub).1 * (s g).1 * ((b h : ASub).1 * (s h).1) *
          (((b (g * h) : ASub).1)⁻¹ * ((s (g * h)).1)⁻¹) := by simp only [mul_assoc]
      _ = (b g : ASub).1 * (s g).1 * ((b h : ASub).1 * (s h).1) *
          (((s (g * h)).1)⁻¹ * ((b (g * h) : ASub).1)⁻¹) := by rw [hc_b_inv (g * h) _]
  let φFun : G_ex → S23 := fun g => (u g)⁻¹ * sec0 g
  have hφ_mul : ∀ g h : G_ex, φFun (g * h) = φFun g * φFun h := by
    intro g h
    have h1 := hc_rel g h
    have h2 : sec0 g * sec0 h = u g * u h * (u (g * h))⁻¹ * sec0 (g * h) := by
      calc sec0 g * sec0 h
          = (sec0 g * sec0 h * (sec0 (g * h))⁻¹) * sec0 (g * h) := by
            rw [mul_assoc, inv_mul_cancel, mul_one]
        _ = u g * u h * (u (g * h))⁻¹ * sec0 (g * h) := by rw [h1]
    have h3 : (u (g * h))⁻¹ * sec0 (g * h) = (u g)⁻¹ * (u h)⁻¹ * (sec0 g * sec0 h) := by
      have hcancel : (u g)⁻¹ * (u h)⁻¹ * (u g * u h) = 1 := by
        rw [hu_comm g (u h)]
        group
      calc (u (g * h))⁻¹ * sec0 (g * h)
          = ((u g)⁻¹ * (u h)⁻¹ * (u g * u h)) * ((u (g * h))⁻¹ * sec0 (g * h)) := by
            rw [hcancel, one_mul]
        _ = (u g)⁻¹ * (u h)⁻¹ * (u g * u h * (u (g * h))⁻¹ * sec0 (g * h)) := by
            simp only [mul_assoc]
        _ = (u g)⁻¹ * (u h)⁻¹ * (sec0 g * sec0 h) := by rw [h2]
    have huc : (u h)⁻¹ * sec0 g = sec0 g * (u h)⁻¹ := by
      have hzh : (u h)⁻¹ ∈ ZSub := ZSub.inv_mem (hu_Z h)
      rcases (mem_ZSub_iff _).mp hzh with hh | hh <;> rw [hh]
      · simp
      · exact negOne_mul_comm (sec0 g)
    calc φFun (g * h) = (u (g * h))⁻¹ * sec0 (g * h) := rfl
      _ = (u g)⁻¹ * ((u h)⁻¹ * sec0 g) * sec0 h := by rw [h3]; simp only [mul_assoc]
      _ = (u g)⁻¹ * (sec0 g * (u h)⁻¹) * sec0 h := by rw [huc]
      _ = φFun g * φFun h := by simp only [φFun, mul_assoc]
  have hφ_one : φFun 1 = 1 :=
    mul_left_cancel (a := φFun 1) (by rw [← hφ_mul 1 1, one_mul, mul_one])
  let φ : G_ex →* S23 :=
    { toFun := φFun
      map_one' := hφ_one
      map_mul' := hφ_mul }
  have hmk_φ : ∀ g : G_ex, mkG (φ g) = g := by
    intro g
    change mkG ((u g)⁻¹ * sec0 g) = g
    have hu1 : mkG (u g) = 1 := (mkG_eq_one_iff (u g)).mpr (hu_Z g)
    rw [map_mul, map_inv, hu1, inv_one, one_mul, mkG_sec0]
  have hφ_inj : Function.Injective φ := by
    intro g₁ g₂ h
    have := congrArg mkG h
    rwa [hmk_φ g₁, hmk_φ g₂] at this
  have hG1_sq : ∀ g : G1Sub, (g.1 : G_ex) ^ 2 = 1 := by
    intro g
    rcases (G1Sub_mem_iff g.1).mp g.2 with ⟨m, hm⟩
    rw [← hm, ← map_pow, mkG_eq_one_iff, mem_ZSub_iff]
    exact aSub_sq_mem m
  let ι : G1Sub → { M : S23 // M ^ 2 = 1 } := fun g =>
    ⟨φ g.1, by rw [← map_pow, hG1_sq g, map_one]⟩
  have hι_inj : Function.Injective ι := by
    intro g₁ g₂ h
    exact Subtype.ext (hφ_inj (congrArg Subtype.val h))
  have hle := Nat.card_le_card_of_injective ι hι_inj
  have hcard_sq : Nat.card { M : S23 // M ^ 2 = 1 } = 2 := by
    rw [Nat.card_eq_fintype_card, card_sq_eq_one]
  rw [card_G1Sub, hcard_sq] at hle
  omega

end OMA.P_mo_387329

theorem OMA.solution : type_of% @OMA.S_mo_387329.main := by
  refine ⟨OMA.P_mo_387329.G_ex, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    OMA.P_mo_387329.ASub, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance,
    OMA.P_mo_387329.G1Sub, OMA.P_mo_387329.G2Sub, OMA.P_mo_387329.ξ0,
    isOpen_discrete _, isOpen_discrete _, ?_, ?_, ?_,
    OMA.P_mo_387329.neutral_G1, OMA.P_mo_387329.neutral_G2, OMA.P_mo_387329.not_neutral_G_ex⟩
  · rw [OMA.P_mo_387329.G1Sub_index]; norm_num
  · rw [OMA.P_mo_387329.G2Sub_index]; norm_num
  · rw [OMA.P_mo_387329.G1Sub_index, OMA.P_mo_387329.G2Sub_index]; norm_num