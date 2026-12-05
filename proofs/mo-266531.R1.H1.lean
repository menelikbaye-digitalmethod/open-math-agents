import OMAReductions.R_mo_266531_R1

-- Step mo-266531.R1.H1: hypothesis H1 of reduction mo-266531.R1
-- Credit: @dicksonsam
-- H1 := ∀ (m : ℕ) (H : Subgroup (alternatingGroup (Fin m))), Group.IsSolvable H →
--   ¬ IsMulCommutative H → Nat.card H ≤ 3 ^ m

namespace OMA.Proof_mo_266531_R1_H1

open scoped Pointwise commutatorElement

/-! ### Part 1: Elementary arithmetic bounds for affine group orders -/

private lemma two_mul_add_two_le_two_pow : ∀ d : ℕ, 4 ≤ d → 2 * d + 2 ≤ 2 ^ d := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have h1 := ih hk
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
      omega
    · have hk3 : k = 3 := by omega
      subst hk3
      norm_num

private lemma two_pow_sq_add_le_three_pow : ∀ d : ℕ, 4 ≤ d → 2 ^ (d ^ 2 + d) ≤ 3 ^ (2 ^ d - 1) := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 4 ≤ k
    · have h1 := ih hk
      have h2 := two_mul_add_two_le_two_pow k hk
      have hpow_pos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have hexp1 : (k + 1) ^ 2 + (k + 1) = (k ^ 2 + k) + (2 * k + 2) := by ring
      have hexp2 : 2 ^ (k + 1) - 1 = (2 ^ k - 1) + 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      rw [hexp1, hexp2, pow_add 2 (k ^ 2 + k), pow_add 3 (2 ^ k - 1)]
      have hstep : 2 ^ (2 * k + 2) ≤ 3 ^ (2 ^ k) :=
        (Nat.pow_le_pow_right (by omega) h2).trans (Nat.pow_le_pow_left (by omega) _)
      exact Nat.mul_le_mul h1 hstep
    · have hk3 : k = 3 := by omega
      subst hk3
      norm_num

private lemma sq_le_three_pow_pred : ∀ p : ℕ, 3 ≤ p → p ^ 2 ≤ 3 ^ (p - 1) := by
  intro p hp
  induction p with
  | zero => omega
  | succ k ih =>
    by_cases hk : 3 ≤ k
    · have h1 := ih hk
      have hexp : k + 1 - 1 = (k - 1) + 1 := by omega
      rw [hexp, pow_succ]
      have h2 : (k + 1) ^ 2 ≤ k ^ 2 * 3 := by nlinarith
      exact h2.trans (Nat.mul_le_mul_right 3 h1)
    · have hk2 : k = 2 := by omega
      subst hk2
      norm_num

private lemma succ_le_pow_of_three_le {p : ℕ} (hp : 3 ≤ p) : ∀ d : ℕ, d + 1 ≤ p ^ d := by
  intro d
  induction d with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h1 : (k + 1) * 3 ≤ p ^ k * p := Nat.mul_le_mul ih hp
    omega

private lemma tri_mul_pred_le_pow_pred {p : ℕ} (hp : 3 ≤ p) :
    ∀ d : ℕ, 1 ≤ d → (p - 1) * (d * (d + 1) / 2) ≤ p ^ d - 1 := by
  intro d hd
  induction d with
  | zero => omega
  | succ k ih =>
    by_cases hk : 1 ≤ k
    · have h1 := ih hk
      have htri : (k + 1) * (k + 1 + 1) / 2 = k * (k + 1) / 2 + (k + 1) := by
        have hadd : (k + 1) * (k + 1 + 1) = k * (k + 1) + 2 * (k + 1) := by ring
        rw [hadd, Nat.add_mul_div_left _ _ (by omega)]
      have hpow_pos : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have hpow_step : p ^ (k + 1) - 1 = (p ^ k - 1) + (p - 1) * p ^ k := by
        have hmul : (p - 1) * p ^ k + p ^ k = p ^ (k + 1) := by
          calc
            (p - 1) * p ^ k + p ^ k = (p - 1 + 1) * p ^ k := by ring
            _ = p * p ^ k := by rw [Nat.sub_add_cancel (by omega)]
            _ = p ^ (k + 1) := by rw [pow_succ']
        omega
      rw [htri, mul_add, hpow_step]
      have hstep : (p - 1) * (k + 1) ≤ (p - 1) * p ^ k :=
        Nat.mul_le_mul_left _ (succ_le_pow_of_three_le hp k)
      exact Nat.add_le_add h1 hstep
    · have hk0 : k = 0 := by omega
      subst hk0
      simp

private lemma pow_sq_add_le_three_pow_of_three_le {p d : ℕ} (hp : 3 ≤ p) (hd : 1 ≤ d) :
    p ^ (d ^ 2 + d) ≤ 3 ^ (p ^ d - 1) := by
  have heven : d ^ 2 + d = 2 * (d * (d + 1) / 2) := by
    have hdvd : 2 ∣ d * (d + 1) := by
      rcases Nat.even_or_odd d with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨m * (m + m + 1), by ring⟩
      · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
    have hmul : d ^ 2 + d = d * (d + 1) := by ring
    rw [hmul, Nat.mul_div_cancel' hdvd]
  rw [heven, pow_mul]
  calc
    (p ^ 2) ^ (d * (d + 1) / 2) ≤ (3 ^ (p - 1)) ^ (d * (d + 1) / 2) :=
      Nat.pow_le_pow_left (sq_le_three_pow_pred p hp) _
    _ = 3 ^ ((p - 1) * (d * (d + 1) / 2)) := (pow_mul 3 _ _).symm
    _ ≤ 3 ^ (p ^ d - 1) := Nat.pow_le_pow_right (by omega) (tri_mul_pred_le_pow_pred hp d hd)

/-! ### Part 2: Minimal nontrivial normal subgroup of a finite solvable group -/

private lemma exists_min_normal {G : Type*} [Group G] [Finite G] [Nontrivial G] :
    ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧
      ∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → M = N := by
  classical
  have hex : ∃ k : ℕ, ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ Nat.card N = k :=
    ⟨Nat.card (⊤ : Subgroup G), ⊤, inferInstance, top_ne_bot, rfl⟩
  let k₀ := Nat.find hex
  obtain ⟨N, hNn, hNne, hNk⟩ := Nat.find_spec hex
  refine ⟨N, hNn, hNne, fun M hMn hMN hMne => ?_⟩
  have hge : k₀ ≤ Nat.card M := Nat.find_min' hex ⟨M, hMn, hMne, rfl⟩
  have hle : Nat.card M ≤ Nat.card N :=
    Nat.card_le_card_of_injective (Subgroup.inclusion hMN) (Subgroup.inclusion_injective hMN)
  have hcard : Nat.card M = Nat.card N := le_antisymm hle (hNk.symm ▸ hge)
  exact Subgroup.eq_of_le_of_card_ge hMN hcard.ge

private lemma min_normal_comm_and_prime_pow {G : Type*} [Group G] [Finite G] [Nontrivial G]
    [Group.IsSolvable G] {N : Subgroup G} (hNn : N.Normal) (hNne : N ≠ ⊥)
    (hmin : ∀ M : Subgroup G, M.Normal → M ≤ N → M ≠ ⊥ → M = N) :
    (∀ x y : N, x * y = y * x) ∧
      ∃ p : ℕ, p.Prime ∧ ∀ x : N, x ^ p = 1 := by
  have : N.Normal := hNn
  have hcomm_lt : ⁅N, N⁆ < N := Group.IsSolvable.commutator_lt_of_ne_bot hNne
  have hcomm_bot : ⁅N, N⁆ = ⊥ := by
    by_contra hne
    exact hcomm_lt.ne (hmin ⁅N, N⁆ inferInstance hcomm_lt.le hne)
  have hcomm : ∀ x y : N, x * y = y * x := by
    intro x y
    have hmem : ⁅x.1, y.1⁆ ∈ (⁅N, N⁆ : Subgroup G) :=
      Subgroup.commutator_mem_commutator x.2 y.2
    rw [hcomm_bot, Subgroup.mem_bot] at hmem
    apply Subtype.ext
    exact commutatorElement_eq_one_iff_mul_comm.mp hmem
  refine ⟨hcomm, ?_⟩
  have hN_nontriv : Nontrivial N := (Subgroup.nontrivial_iff_ne_bot N).mpr hNne
  have hcard_gt : 1 < Nat.card N := Finite.one_lt_card
  let p := (Nat.card N).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have : Fact p.Prime := ⟨hp⟩
  have hpdvd : p ∣ Nat.card N := Nat.minFac_dvd _
  have : Fintype N := Fintype.ofFinite N
  have hpdvd' : p ∣ Fintype.card N := by rwa [← Nat.card_eq_fintype_card]
  obtain ⟨g₀, hg₀⟩ := exists_prime_orderOf_dvd_card p hpdvd'
  let M : Subgroup G := {
    carrier := {x : G | x ∈ N ∧ x ^ p = 1}
    one_mem' := ⟨N.one_mem, one_pow p⟩
    mul_mem' := by
      rintro a b ⟨haN, hap⟩ ⟨hbN, hbp⟩
      refine ⟨N.mul_mem haN hbN, ?_⟩
      have hcom_ab : Commute a b := congrArg Subtype.val (hcomm ⟨a, haN⟩ ⟨b, hbN⟩)
      rw [hcom_ab.mul_pow, hap, hbp, mul_one]
    inv_mem' := by
      rintro a ⟨haN, hap⟩
      exact ⟨N.inv_mem haN, by rw [inv_pow, hap, inv_one]⟩
  }
  have hMn : M.Normal := {
    conj_mem := by
      rintro x ⟨hxN, hxp⟩ g
      refine ⟨hNn.conj_mem x hxN g, ?_⟩
      rw [conj_pow, hxp, mul_one, mul_inv_cancel]
  }
  have hMN : M ≤ N := fun _ hx => hx.1
  have hMne : M ≠ ⊥ := by
    intro hbot
    have hg₀M : g₀.1 ∈ M := ⟨g₀.2, by
      have h1 : g₀ ^ p = 1 := by rw [← hg₀, pow_orderOf_eq_one]
      exact_mod_cast congrArg Subtype.val h1⟩
    rw [hbot, Subgroup.mem_bot] at hg₀M
    have hg₀1 : g₀ = 1 := Subtype.ext hg₀M
    rw [hg₀1, orderOf_one] at hg₀
    exact hp.ne_one hg₀.symm
  have hMeq : M = N := hmin M hMn hMN hMne
  refine ⟨p, hp, fun x => ?_⟩
  have hxM : x.1 ∈ M := hMeq.symm ▸ x.2
  exact Subtype.ext hxM.2

/-! ### Part 3: Primitive solvable permutation group bound -/

private lemma card_aut_group_le {p : ℕ} [hpFact : Fact p.Prime] {V : Type*}
    [AddCommGroup V] [Module (ZMod p) V] [Fintype V]
    {K : Type*} [Finite K]
    (act : K → (V →+ V))
    (hact_inj : Function.Injective act)
    (hact_bi : ∀ k, Function.Injective (act k))
    (hV5 : 5 ≤ Fintype.card V) :
    Fintype.card V * Nat.card K ≤ 3 ^ (Fintype.card V - 1) := by
  classical
  have hp : p.Prime := hpFact.out
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let d : ℕ := Module.finrank (ZMod p) V
  let b : Module.Basis (Fin d) (ZMod p) V := Module.finBasis (ZMod p) V
  have hcard_pow : Fintype.card V = p ^ d := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := V), ZMod.card]
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd0' : d = 0 := by omega
    rw [hd0', pow_zero] at hcard_pow
    omega
  let lin (k : K) : V →ₗ[ZMod p] V := {
    toFun := act k
    map_add' := (act k).map_add
    map_smul' := fun c x => ZMod.map_smul (act k) c x
  }
  have hlin_basis_inj : Function.Injective (fun k : K => fun i : Fin d => act k (b i)) := by
    intro k₁ k₂ hfun
    have hlin : lin k₁ = lin k₂ := b.ext (fun i => congrFun hfun i)
    apply hact_inj
    ext x
    exact congrArg (fun f : V →ₗ[ZMod p] V => f x) hlin
  by_cases h23 : p = 2 ∧ d = 3
  · rcases h23 with ⟨hp2, hd3⟩
    have hm8 : Fintype.card V = 8 := by rw [hcard_pow, hp2, hd3]; norm_num
    let emb (k : K) : Fin d ↪ {x : V // x ≠ 0} := {
      toFun := fun i => ⟨act k (b i), by
        intro h0
        have hb0 : b i = 0 := hact_bi k (h0.trans (act k).map_zero.symm)
        exact b.linearIndependent.ne_zero i hb0⟩
      inj' := fun i j hij => b.linearIndependent.injective (hact_bi k (congrArg Subtype.val hij))
    }
    have hemb_inj : Function.Injective emb := by
      intro k₁ k₂ heq
      apply hlin_basis_inj
      ext i
      exact congrArg (fun e : Fin d ↪ {x : V // x ≠ 0} => (e i).1) heq
    have hK_le : Nat.card K ≤ Fintype.card (Fin d ↪ {x : V // x ≠ 0}) := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.card_le_card_of_injective emb hemb_inj
    have hnz_card : Fintype.card {x : V // x ≠ 0} = 7 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, hm8]
    rw [Fintype.card_embedding_eq, Fintype.card_fin, hnz_card, hd3] at hK_le
    rw [hm8]
    calc
      8 * Nat.card K ≤ 8 * Nat.descFactorial 7 3 := Nat.mul_le_mul_left 8 hK_le
      _ ≤ 3 ^ (8 - 1) := by decide
  · have hK_le : Nat.card K ≤ (Fintype.card V) ^ d := by
      have h1 := Nat.card_le_card_of_injective _ hlin_basis_inj
      have h2 : Nat.card (Fin d → V) = (Fintype.card V) ^ d := by
        rw [Nat.card_fun, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_fin]
      exact h2 ▸ h1
    have harith : p ^ (d ^ 2 + d) ≤ 3 ^ (p ^ d - 1) := by
      rcases Nat.lt_or_ge p 3 with hp2 | hp3
      · have hp_eq : p = 2 := by have := hp.two_le; omega
        have hd4 : 4 ≤ d := by
          by_contra hdlt
          have hcases : d = 1 ∨ d = 2 ∨ d = 3 := by omega
          rcases hcases with hd1 | hd2 | hd3
          · rw [hp_eq, hd1] at hcard_pow; norm_num at hcard_pow; omega
          · rw [hp_eq, hd2] at hcard_pow; norm_num at hcard_pow; omega
          · exact h23 ⟨hp_eq, hd3⟩
        rw [hp_eq]
        exact two_pow_sq_add_le_three_pow d hd4
      · exact pow_sq_add_le_three_pow_of_three_le hp3 hd_pos
    rw [hcard_pow]
    calc
      p ^ d * Nat.card K ≤ p ^ d * (p ^ d) ^ d := by
        rw [← hcard_pow]; exact Nat.mul_le_mul_left _ hK_le
      _ = p ^ (d ^ 2 + d) := by rw [← pow_mul, ← pow_add, add_comm, sq]
      _ ≤ 3 ^ (p ^ d - 1) := harith

private lemma primitive_solvable_card_le {α : Type} [Fintype α] [DecidableEq α]
    (H : Subgroup (Equiv.Perm α)) [Group.IsSolvable H]
    [MulAction.IsPreprimitive H α] (hm5 : 5 ≤ Fintype.card α) :
    Nat.card H ≤ 3 ^ (Fintype.card α - 1) := by
  classical
  by_cases hHbot : H = ⊥
  · have h1 : Nat.card H = 1 := by
      rw [hHbot]
      exact Nat.card_unique
    rw [h1]
    exact Nat.one_le_pow _ _ (by omega)
  have : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hHbot
  obtain ⟨N, hNn, hNne, hmin⟩ := exists_min_normal (G := H)
  have : N.Normal := hNn
  obtain ⟨hNcomm, p, hp, hNpow⟩ := min_normal_comm_and_prime_pow hNn hNne hmin
  have : Fact p.Prime := ⟨hp⟩
  have hneα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨x₀⟩ := hneα
  -- N acts transitively on α because H is preprimitive and N is nontrivial normal
  have hNtrans : MulAction.IsPretransitive N α := by
    have hblk : MulAction.IsBlock H (MulAction.orbit N x₀) :=
      MulAction.IsBlock.orbit_of_normal x₀
    rcases MulAction.IsPreprimitive.isTrivialBlock_of_isBlock hblk with hsub | huniv
    · exfalso
      apply hNne
      rw [Subgroup.eq_bot_iff_forall]
      intro g hg
      apply Subtype.ext
      ext y
      obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq H x₀ y
      have hconj : k⁻¹ * g * k ∈ N := by
        have := hNn.conj_mem g hg k⁻¹
        simpa [inv_inv] using this
      have hfix : (⟨k⁻¹ * g * k, hconj⟩ : N) • x₀ = x₀ := by
        apply hsub
        · exact ⟨⟨k⁻¹ * g * k, hconj⟩, rfl⟩
        · exact MulAction.mem_orbit_self x₀
      change g.1 (k.1 x₀) = k.1 x₀
      have hfix' : k.1⁻¹ (g.1 (k.1 x₀)) = x₀ := hfix
      simpa using congrArg k.1 hfix'
    · refine ⟨fun y z => ?_⟩
      have hy : y ∈ MulAction.orbit N x₀ := huniv.symm ▸ Set.mem_univ y
      have hz : z ∈ MulAction.orbit N x₀ := huniv.symm ▸ Set.mem_univ z
      obtain ⟨n₁, rfl⟩ := hy
      obtain ⟨n₂, rfl⟩ := hz
      exact ⟨n₂ * n₁⁻¹, by simp [mul_smul]⟩
  -- The orbit map N → α is a bijection (regular action of abelian transitive N)
  have hreg_bij : Function.Bijective (fun n : N => n.1 • x₀) := by
    constructor
    · intro n₁ n₂ heq
      dsimp only at heq
      have hstab : (n₂⁻¹ * n₁).1 • x₀ = x₀ := by
        change n₂.1⁻¹ • (n₁.1 • x₀) = x₀
        rw [heq, inv_smul_smul]
      have htriv : n₂⁻¹ * n₁ = 1 := by
        apply Subtype.ext
        apply Subtype.ext
        ext y
        obtain ⟨k, rfl⟩ := MulAction.exists_smul_eq N x₀ y
        have hc := hNcomm (n₂⁻¹ * n₁) k
        change (n₂⁻¹ * n₁).1 • (k.1 • x₀) = k.1 • x₀
        have : (n₂⁻¹ * n₁).1 • (k.1 • x₀) = k.1 • ((n₂⁻¹ * n₁).1 • x₀) := by
          rw [← mul_smul, ← mul_smul]
          exact congrArg (fun u : N => u.1 • x₀) hc
        rw [this, hstab]
      exact (inv_mul_eq_one.mp htriv).symm
    · intro y
      obtain ⟨n, rfl⟩ := MulAction.exists_smul_eq N x₀ y
      exact ⟨n, rfl⟩
  have hcardN_eq : Nat.card N = Fintype.card α := by
    rw [← Nat.card_eq_fintype_card]
    exact Nat.card_congr (Equiv.ofBijective _ hreg_bij)
  -- Orbit-stabilizer: Nat.card H = Fintype.card α * Nat.card (stabilizer H x₀)
  let H₀ := MulAction.stabilizer H x₀
  have horb_stab : Nat.card H = Fintype.card α * Nat.card H₀ := by
    have h1 := MulAction.card_orbit_mul_card_stabilizer_eq_card_group H x₀
    have huniv : MulAction.orbit H x₀ = Set.univ := MulAction.orbit_eq_univ H x₀
    have h2 : Nat.card (MulAction.orbit H x₀) = Fintype.card α := by
      rw [huniv, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card]
    rw [← h2, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    simpa [H₀, Nat.card_eq_fintype_card] using h1.symm
  -- Put CommGroup on N and ZMod p vector space structure on Additive N
  let hCommN : CommGroup N := { (inferInstance : Group N) with mul_comm := hNcomm }
  let hAddCommN : AddCommGroup (Additive N) := @Additive.addCommGroup N hCommN
  let hModN : Module (ZMod p) (Additive N) :=
    @AddCommGroup.zmodModule p (Additive N) hAddCommN fun x => by
      change Additive.ofMul ((Additive.toMul x) ^ p) = Additive.ofMul (1 : N)
      rw [hNpow]
  -- Conjugation action of H₀ on Additive N as additive homomorphisms
  let conjMul (h : H₀) (n : N) : N := ⟨h.1 * n.1 * h.1⁻¹, hNn.conj_mem n.1 n.2 h.1⟩
  let conjAdd (h : H₀) : Additive N →+ Additive N := {
    toFun := fun x => Additive.ofMul (conjMul h (Additive.toMul x))
    map_zero' := by
      change Additive.ofMul (conjMul h 1) = Additive.ofMul 1
      apply congrArg Additive.ofMul
      apply Subtype.ext
      change h.1 * 1 * h.1⁻¹ = 1
      simp
    map_add' := fun x y => by
      change Additive.ofMul (conjMul h (Additive.toMul x * Additive.toMul y)) =
        Additive.ofMul (conjMul h (Additive.toMul x) * conjMul h (Additive.toMul y))
      apply congrArg Additive.ofMul
      apply Subtype.ext
      change h.1 * (Additive.toMul x * Additive.toMul y).1 * h.1⁻¹ =
        (h.1 * (Additive.toMul x).1 * h.1⁻¹) * (h.1 * (Additive.toMul y).1 * h.1⁻¹)
      simp only [Subgroup.coe_mul]
      group
  }
  have hconj_inj : Function.Injective conjAdd := by
    intro h₁ h₂ heq
    apply Subtype.ext
    apply Subtype.ext
    ext y
    obtain ⟨n, rfl⟩ := hreg_bij.2 y
    have hne : conjMul h₁ n = conjMul h₂ n :=
      congrArg (fun f => Additive.toMul (f (Additive.ofMul n))) heq
    have hne' : h₁.1 * n.1 * h₁.1⁻¹ = h₂.1 * n.1 * h₂.1⁻¹ := congrArg Subtype.val hne
    have hs₁ : h₁.1 • x₀ = x₀ := h₁.2
    have hs₂ : h₂.1 • x₀ = x₀ := h₂.2
    calc
      h₁.1 • (n.1 • x₀) = (h₁.1 * n.1 * h₁.1⁻¹) • (h₁.1 • x₀) := by simp [mul_smul]
      _ = (h₂.1 * n.1 * h₂.1⁻¹) • (h₂.1 • x₀) := by rw [hne', hs₁, hs₂]
      _ = h₂.1 • (n.1 • x₀) := by simp [mul_smul]
  have hconj_bi : ∀ h : H₀, Function.Injective (conjAdd h) := by
    intro h x y hxy
    have hmul : conjMul h (Additive.toMul x) = conjMul h (Additive.toMul y) :=
      congrArg Additive.toMul hxy
    have hval : h.1 * (Additive.toMul x).1 * h.1⁻¹ = h.1 * (Additive.toMul y).1 * h.1⁻¹ :=
      congrArg Subtype.val hmul
    have hval' : (Additive.toMul x).1 = (Additive.toMul y).1 :=
      mul_right_cancel (mul_left_cancel hval)
    exact Additive.toMul.injective (Subtype.ext hval')
  have hcardV_eq : Fintype.card (Additive N) = Fintype.card α := by
    rw [← Nat.card_eq_fintype_card]
    exact hcardN_eq
  rw [horb_stab, ← hcardV_eq]
  exact @card_aut_group_le p ⟨hp⟩ (Additive N) hAddCommN hModN _ H₀ _
    conjAdd hconj_inj hconj_bi (hcardV_eq.symm ▸ hm5)

/-! ### Part 4: Main induction over all finite solvable permutation groups -/

private theorem solvable_perm_card_le :
    ∀ m : ℕ, ∀ {α : Type} [Fintype α] [DecidableEq α],
      Fintype.card α = m →
      ∀ (H : Subgroup (Equiv.Perm α)), Group.IsSolvable H →
        Nat.card H ≤ 3 ^ (m - 1) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro α _ _ hcard H hsolv
    classical
    -- Base cases: m ≤ 4 follow directly from |Perm α| = m! ≤ 3^(m - 1)
    by_cases hm4 : m ≤ 4
    · have hle_perm : Nat.card H ≤ m.factorial := by
        have h1 : Nat.card H ≤ Nat.card (Equiv.Perm α) :=
          Nat.card_le_card_of_injective H.subtype H.subtype_injective
        rw [Nat.card_eq_fintype_card (α := Equiv.Perm α), Fintype.card_perm, hcard] at h1
        exact h1
      have hfac : m.factorial ≤ 3 ^ (m - 1) := by
        interval_cases m <;> decide
      exact hle_perm.trans hfac
    have hm5 : 5 ≤ m := by omega
    have hneα : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    by_cases htrans : MulAction.IsPretransitive H α
    · by_cases hprim : MulAction.IsPreprimitive H α
      · rw [← hcard]
        exact primitive_solvable_card_le H (hcard.symm ▸ hm5)
      · -- Transitive and imprimitive: find a nontrivial block B
        have hexB : ∃ B : Set α, MulAction.IsBlock H B ∧ ¬ MulAction.IsTrivialBlock B := by
          by_contra hall
          push Not at hall
          exact hprim ⟨fun {B} hB => hall B hB⟩
        obtain ⟨B, hB, hBnt⟩ := hexB
        have hB_not_sub : ¬ B.Subsingleton := fun hs => hBnt (Or.inl hs)
        have hB_ne_univ : B ≠ Set.univ := fun hu => hBnt (Or.inr hu)
        have hB_nontriv : B.Nontrivial := by
          rw [Set.Subsingleton] at hB_not_sub
          push Not at hB_not_sub
          exact hB_not_sub
        have hB_ne : B.Nonempty := hB_nontriv.nonempty
        let ℬ := MulAction.orbit H B
        have hmul_eq : B.ncard * ℬ.ncard = m := by
          have := hB.ncard_block_mul_ncard_orbit_eq hB_ne
          rwa [Nat.card_eq_fintype_card, hcard] at this
        have hb_ge2 : 2 ≤ B.ncard := by
          have h1 : 1 < B.ncard := (Set.one_lt_ncard (Set.toFinite B)).mpr hB_nontriv
          omega
        have hb_lt : B.ncard < m := by
          have hlt : B.ncard < (Set.univ : Set α).ncard :=
            Set.ncard_lt_ncard (lt_top_iff_ne_top.mpr hB_ne_univ) (Set.toFinite _)
          rwa [Set.ncard_univ, Nat.card_eq_fintype_card, hcard] at hlt
        have hk_ge2 : 2 ≤ ℬ.ncard := by
          by_contra hklt
          have hk01 : ℬ.ncard = 0 ∨ ℬ.ncard = 1 := by omega
          rcases hk01 with h0 | h1
          · rw [h0, mul_zero] at hmul_eq; omega
          · rw [h1, mul_one] at hmul_eq; omega
        have hk_lt : ℬ.ncard < m := by nlinarith
        -- Action of H on the orbit of blocks ℬ
        let _ : MulAction H ℬ := {
          smul := fun g C => ⟨g • C.1, by
            obtain ⟨h, hC⟩ := C.2
            exact ⟨g * h, by dsimp only at hC ⊢; rw [← hC, mul_smul]⟩⟩
          one_smul := fun C => Subtype.ext (one_smul H C.1)
          mul_smul := fun g₁ g₂ C => Subtype.ext (mul_smul g₁ g₂ C.1)
        }
        let ψ : H →* Equiv.Perm ℬ := MulAction.toPermHom H ℬ
        have hsolv_range : Group.IsSolvable ψ.range :=
          Group.isSolvable_of_surjective ψ.rangeRestrict_surjective
        have hcardℬ : Fintype.card ℬ = ℬ.ncard := by
          rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
        have hrange_le : Nat.card ψ.range ≤ 3 ^ (ℬ.ncard - 1) :=
          ih ℬ.ncard hk_lt hcardℬ ψ.range hsolv_range
        -- Kernel K fixes every block C ∈ ℬ setwise
        let K : Subgroup H := ψ.ker
        have hK_pres : ∀ (g : K) (C : ℬ), ∀ x : α, x ∈ C.1 ↔ g.1 • x ∈ C.1 := by
          intro g C x
          have hgC : g.1 • C.1 = C.1 :=
            congrArg (fun e : Equiv.Perm ℬ => (e C).1) g.2
          constructor
          · intro hx
            rw [← hgC]
            exact Set.smul_mem_smul_set hx
          · intro hgx
            rw [← hgC] at hgx
            rcases Set.mem_smul_set.mp hgx with ⟨y, hy, hyx⟩
            have : y = x := Equiv.injective g.1.1 hyx
            exact this ▸ hy
        let res (C : ℬ) : K →* Equiv.Perm C.1 := {
          toFun := fun g => Equiv.Perm.subtypePerm g.1.1 (fun x => (hK_pres g C x).symm)
          map_one' := by ext ⟨x, hx⟩; rfl
          map_mul' := fun g₁ g₂ => by ext ⟨x, hx⟩; rfl
        }
        let ρ : K →* ((C : ℬ) → (res C).range) :=
          MonoidHom.pi (fun C => (res C).rangeRestrict)
        have hρ_inj : Function.Injective ρ := by
          intro g₁ g₂ heq
          apply Subtype.ext
          apply Subtype.ext
          ext x
          obtain ⟨y, hy⟩ := hB_ne
          obtain ⟨h, hhy⟩ := MulAction.exists_smul_eq H y x
          let C : ℬ := ⟨h • B, ⟨h, rfl⟩⟩
          have hxC : x ∈ C.1 := hhy ▸ Set.smul_mem_smul_set hy
          have hC := congrFun heq C
          exact congrArg (fun u : (res C).range => (u.1 ⟨x, hxC⟩).1) hC
        have hK_le_prod : Nat.card K ≤ ∏ C : ℬ, Nat.card (res C).range := by
          have h1 := Nat.card_le_card_of_injective ρ hρ_inj
          rw [Nat.card_pi] at h1
          exact h1
        have hC_bound : ∀ C : ℬ, Nat.card (res C).range ≤ 3 ^ (B.ncard - 1) := by
          intro C
          obtain ⟨h, hCeq⟩ := C.2
          dsimp only at hCeq
          have hcardC : Fintype.card C.1 = B.ncard := by
            rw [← Nat.card_eq_fintype_card, ← hCeq]
            have e : B ≃ ↑(h • B) := {
              toFun := fun x => ⟨h • x.1, Set.smul_mem_smul_set x.2⟩
              invFun := fun y => ⟨h⁻¹ • y.1, by
                rcases Set.mem_smul_set.mp y.2 with ⟨x, hx, hxy⟩
                rw [← hxy, inv_smul_smul]; exact hx⟩
              left_inv := fun x => Subtype.ext (inv_smul_smul h x.1)
              right_inv := fun y => Subtype.ext (smul_inv_smul h y.1)
            }
            rw [← Nat.card_coe_set_eq]
            exact (Nat.card_congr e).symm
          have hsolvC : Group.IsSolvable (res C).range :=
            Group.isSolvable_of_surjective (res C).rangeRestrict_surjective
          exact ih B.ncard hb_lt hcardC (res C).range hsolvC
        have hK_le : Nat.card K ≤ 3 ^ (m - ℬ.ncard) := by
          calc
            Nat.card K ≤ ∏ C : ℬ, Nat.card (res C).range := hK_le_prod
            _ ≤ ∏ _C : ℬ, 3 ^ (B.ncard - 1) := Finset.prod_le_prod' (fun C _ => hC_bound C)
            _ = (3 ^ (B.ncard - 1)) ^ ℬ.ncard := by
              rw [Finset.prod_const, Finset.card_univ, hcardℬ]
            _ = 3 ^ ((B.ncard - 1) * ℬ.ncard) := (pow_mul 3 _ _).symm
            _ = 3 ^ (m - ℬ.ncard) := by
              congr 1
              rw [Nat.sub_mul, one_mul, hmul_eq]
        have hcardH : Nat.card H = Nat.card ψ.range * Nat.card K := by
          have h1 : Nat.card H = Nat.card (H ⧸ K) * Nat.card K :=
            Subgroup.card_eq_card_quotient_mul_card_subgroup K
          have h2 : Nat.card (H ⧸ K) = Nat.card ψ.range :=
            Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
          rw [h1, h2]
        rw [hcardH]
        calc
          Nat.card ψ.range * Nat.card K ≤ 3 ^ (ℬ.ncard - 1) * 3 ^ (m - ℬ.ncard) :=
            Nat.mul_le_mul hrange_le hK_le
          _ = 3 ^ ((ℬ.ncard - 1) + (m - ℬ.ncard)) := (pow_add 3 _ _).symm
          _ = 3 ^ (m - 1) := by congr 1; omega
    · -- Intransitive case: split α into one orbit S and its complement Sc
      obtain ⟨x₀⟩ := hneα
      let S : Set α := MulAction.orbit H x₀
      let Sc : Set α := Sᶜ
      have hS_ne_univ : S ≠ Set.univ := by
        intro huniv
        apply htrans
        refine ⟨fun y z => ?_⟩
        obtain ⟨g₁, rfl⟩ : y ∈ S := huniv.symm ▸ Set.mem_univ y
        obtain ⟨g₂, rfl⟩ : z ∈ S := huniv.symm ▸ Set.mem_univ z
        exact ⟨g₂ * g₁⁻¹, by simp [mul_smul]⟩
      have hSc_ne : Sc.Nonempty := Set.nonempty_compl.mpr hS_ne_univ
      have hS_inv : ∀ (g : H) (x : α), x ∈ S ↔ g • x ∈ S := by
        intro g x
        constructor
        · rintro ⟨h, rfl⟩; exact ⟨g * h, (mul_smul g h x₀).symm⟩
        · rintro ⟨h, hh⟩
          dsimp only at hh
          exact ⟨g⁻¹ * h, by dsimp only; rw [mul_smul, hh, inv_smul_smul]⟩
      have hSc_inv : ∀ (g : H) (x : α), x ∈ Sc ↔ g • x ∈ Sc := fun g x =>
        not_congr (hS_inv g x)
      let res₁ : H →* Equiv.Perm S := {
        toFun := fun g => Equiv.Perm.subtypePerm g.1 (fun x => (hS_inv g x).symm)
        map_one' := by ext ⟨x, hx⟩; rfl
        map_mul' := fun g₁ g₂ => by ext ⟨x, hx⟩; rfl
      }
      let res₂ : H →* Equiv.Perm Sc := {
        toFun := fun g => Equiv.Perm.subtypePerm g.1 (fun x => (hSc_inv g x).symm)
        map_one' := by ext ⟨x, hx⟩; rfl
        map_mul' := fun g₁ g₂ => by ext ⟨x, hx⟩; rfl
      }
      let φ : H →* res₁.range × res₂.range :=
        MonoidHom.prod res₁.rangeRestrict res₂.rangeRestrict
      have hφ_inj : Function.Injective φ := by
        intro g₁ g₂ heq
        apply Subtype.ext
        ext x
        by_cases hx : x ∈ S
        · exact congrArg (fun p : res₁.range × res₂.range => (p.1.1 ⟨x, hx⟩).1) heq
        · exact congrArg (fun p : res₁.range × res₂.range => (p.2.1 ⟨x, hx⟩).1) heq
      have hcard_add : Fintype.card S + Fintype.card Sc = m := by
        have h1 : Fintype.card {x : α // x ∉ S} = Fintype.card α - Fintype.card {x : α // x ∈ S} :=
          Fintype.card_subtype_compl (fun x : α => x ∈ S)
        have h2 : Fintype.card {x : α // x ∈ S} ≤ Fintype.card α := Fintype.card_subtype_le _
        change Fintype.card {x : α // x ∈ S} + Fintype.card {x : α // x ∉ S} = m
        omega
      have ha_pos : 1 ≤ Fintype.card S :=
        Fintype.card_pos_iff.mpr ⟨⟨x₀, MulAction.mem_orbit_self x₀⟩⟩
      have hb_pos : 1 ≤ Fintype.card Sc := by
        obtain ⟨y, hy⟩ := hSc_ne
        exact Fintype.card_pos_iff.mpr ⟨⟨y, hy⟩⟩
      have ha_lt : Fintype.card S < m := by omega
      have hb_lt : Fintype.card Sc < m := by omega
      have hsolv₁ : Group.IsSolvable res₁.range :=
        Group.isSolvable_of_surjective res₁.rangeRestrict_surjective
      have hsolv₂ : Group.IsSolvable res₂.range :=
        Group.isSolvable_of_surjective res₂.rangeRestrict_surjective
      have h1 := ih (Fintype.card S) ha_lt rfl res₁.range hsolv₁
      have h2 := ih (Fintype.card Sc) hb_lt rfl res₂.range hsolv₂
      have hle_prod : Nat.card H ≤ Nat.card res₁.range * Nat.card res₂.range := by
        have := Nat.card_le_card_of_injective φ hφ_inj
        rwa [Nat.card_prod] at this
      calc
        Nat.card H ≤ Nat.card res₁.range * Nat.card res₂.range := hle_prod
        _ ≤ 3 ^ (Fintype.card S - 1) * 3 ^ (Fintype.card Sc - 1) := Nat.mul_le_mul h1 h2
        _ = 3 ^ ((Fintype.card S - 1) + (Fintype.card Sc - 1)) := (pow_add 3 _ _).symm
        _ ≤ 3 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)

end OMA.Proof_mo_266531_R1_H1

theorem OMA.solution : OMA.R_mo_266531_R1.H1 := by
  intro m H hsolv _
  let H' : Subgroup (Equiv.Perm (Fin m)) := H.map (alternatingGroup (Fin m)).subtype
  have hsurj : Function.Surjective ((alternatingGroup (Fin m)).subtype.subgroupMap H) := by
    rintro ⟨y, ⟨x, hx, rfl⟩⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  have hsolv' : Group.IsSolvable H' := Group.isSolvable_of_surjective hsurj
  have hcard : Nat.card H = Nat.card H' :=
    Nat.card_congr (Equiv.ofBijective ((alternatingGroup (Fin m)).subtype.subgroupMap H) ⟨
      fun a b hab => Subtype.ext (Subtype.ext (congrArg (fun x : H' => x.1) hab)), hsurj⟩)
  have hbound := OMA.Proof_mo_266531_R1_H1.solvable_perm_card_le m
    (Fintype.card_fin m) H' hsolv'
  exact hcard.le.trans (hbound.trans (Nat.pow_le_pow_right (by omega) (Nat.sub_le m 1)))
