import OMAReductions.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H4_R1
import Mathlib

/-!
A finite nontrivial solvable group whose order has prime factors in {2, 3, 5}
admits a nontrivial normal elementary abelian q-subgroup N for some q in {2, 3, 5}.
When q is 2 or 5, a self-centralizing element x of order nine acts fixed-point-freely
on N by conjugation. When q is 3, the commutator endomorphism n ↦ x n x⁻¹ n⁻¹ on N
has kernel ⟨x³⟩ of order 3 and cube zero, forcing |N| ∈ {3, 9, 27}; since no proper
divisor of 3, 9, or 27 is congruent to |N| modulo 5, every Sylow 5-subgroup centralizes
N and hence 25 divides |C_G(x³)|.
-/

namespace OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H4_R1_H2_R1

open Subgroup ConjugacyClassSizes

section Helpers

private lemma exists_normal_abelian_prime_exp
    {G : Type*} [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G]
    (hs : ∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) :
    ∃ (q : ℕ) (N : Subgroup G), (q = 2 ∨ q = 3 ∨ q = 5) ∧
      N.Normal ∧ N ≠ ⊥ ∧ IsMulCommutative N ∧ ∀ n ∈ N, n ^ q = 1 := by
  classical
  have hsol : ∃ n : ℕ, derivedSeries G n = ⊥ := Group.IsSolvable.solvable
  let n := Nat.find hsol
  have hn_bot : derivedSeries G n = ⊥ := Nat.find_spec hsol
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos h0
    rw [hn0, derivedSeries_zero] at hn_bot
    exact top_ne_bot hn_bot
  let A : Subgroup G := derivedSeries G (n - 1)
  have hA_ne : A ≠ ⊥ := Nat.find_min hsol (Nat.sub_lt hn_pos Nat.one_pos)
  have hA_norm : A.Normal := derivedSeries_normal G (n - 1)
  have hA_comm_bot : ⁅A, A⁆ = ⊥ := by
    have hsucc : derivedSeries G ((n - 1) + 1) = ⁅A, A⁆ := derivedSeries_succ G (n - 1)
    rw [Nat.sub_add_cancel hn_pos] at hsucc
    exact hsucc.symm.trans hn_bot
  have hA_abel : IsMulCommutative A := by
    refine ⟨⟨fun a b => ?_⟩⟩
    apply Subtype.ext
    have hmem : a.1 * b.1 * a.1⁻¹ * b.1⁻¹ ∈ ⁅A, A⁆ :=
      Subgroup.commutator_mem_commutator a.2 b.2
    rw [hA_comm_bot, Subgroup.mem_bot] at hmem
    calc
      a.1 * b.1 = (a.1 * b.1 * a.1⁻¹ * b.1⁻¹) * (b.1 * a.1) := by group
      _ = b.1 * a.1 := by rw [hmem, one_mul]
  have hA_card_gt : 1 < Nat.card A := by
    have hpos : 0 < Nat.card A := Nat.card_pos
    have hne1 : Nat.card A ≠ 1 := by
      intro h1
      exact hA_ne ((Subgroup.card_eq_one).mp h1)
    omega
  obtain ⟨q, hq_prime, hq_dvd_A⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hA_card_gt)
  have hq_dvd_G : q ∣ Nat.card G := hq_dvd_A.trans A.card_subgroup_dvd_card
  have hq_mem : q = 2 ∨ q = 3 ∨ q = 5 := by
    rcases hs with ⟨a, b, c, hcard⟩
    rw [hcard] at hq_dvd_G
    rcases hq_prime.dvd_mul.mp hq_dvd_G with h23 | h5
    · rcases hq_prime.dvd_mul.mp h23 with h2 | h3
      · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_two).mp
          (hq_prime.dvd_of_dvd_pow h2))
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_three).mp
          (hq_prime.dvd_of_dvd_pow h3)))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq_prime Nat.prime_five).mp
        (hq_prime.dvd_of_dvd_pow h5)))
  have hA_mul : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (hA_abel.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  let N : Subgroup G :=
    { carrier := {g | g ∈ A ∧ g ^ q = 1}
      one_mem' := ⟨A.one_mem, one_pow q⟩
      mul_mem' := fun {a b} ha hb =>
        ⟨A.mul_mem ha.1 hb.1, by
          have hcomm : Commute a b := hA_mul a ha.1 b hb.1
          rw [hcomm.mul_pow q, ha.2, hb.2, one_mul]⟩
      inv_mem' := fun {a} ha =>
        ⟨A.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hN_norm : N.Normal := by
    refine ⟨fun a ha g => ?_⟩
    refine ⟨hA_norm.conj_mem a ha.1 g, ?_⟩
    rw [conj_pow, ha.2, mul_one, mul_inv_cancel]
  have hN_ne : N ≠ ⊥ := by
    have : Fact q.Prime := ⟨hq_prime⟩
    rw [Nat.card_eq_fintype_card] at hq_dvd_A
    obtain ⟨a, ha_ord⟩ := exists_prime_orderOf_dvd_card q hq_dvd_A
    intro hbot
    have ha_mem : a.1 ∈ N := ⟨a.2, by
      have hpow : a ^ q = 1 := ha_ord ▸ pow_orderOf_eq_one a
      exact congrArg Subtype.val hpow⟩
    rw [hbot, Subgroup.mem_bot] at ha_mem
    have ha1 : a = 1 := Subtype.ext ha_mem
    rw [ha1, orderOf_one] at ha_ord
    exact hq_prime.ne_one ha_ord.symm
  have hN_abel : IsMulCommutative N :=
    ⟨⟨fun a b => Subtype.ext (hA_mul a.1 a.2.1 b.1 b.2.1)⟩⟩
  exact ⟨q, N, hq_mem, hN_norm, hN_ne, hN_abel, fun n hn => hn.2⟩

private lemma fixed_point_free_of_coprime_prime
    {G : Type*} [Group G] [Fintype G]
    {x : G} (hc : Nat.card (centralizer ({x} : Set G)) = 9)
    {q : ℕ} (hq : q = 2 ∨ q = 5)
    {N : Subgroup G} (hexp : ∀ n ∈ N, n ^ q = 1) :
    ∀ n ∈ N, x * n * x⁻¹ = n → n = 1 := by
  intro n hn hconj
  have hcomm : n * x = x * n := by
    calc
      n * x = (x * n * x⁻¹) * x := by rw [hconj]
      _ = x * n := by group
  have hmem : n ∈ centralizer ({x} : Set G) :=
    mem_centralizer_singleton_iff.mpr hcomm
  have hdvd9 : orderOf n ∣ 9 := by
    have h := orderOf_dvd_natCard (⟨n, hmem⟩ : centralizer ({x} : Set G))
    rwa [Subgroup.orderOf_mk, hc] at h
  have hdvdq : orderOf n ∣ q := orderOf_dvd_iff_pow_eq_one.mpr (hexp n hn)
  have hcop : Nat.Coprime q 9 := by
    rcases hq with rfl | rfl <;> decide
  have hdvd1 : orderOf n ∣ 1 := hcop ▸ Nat.dvd_gcd hdvdq hdvd9
  exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hdvd1)

private lemma centralizer_eq_zpowers_of_order_nine
    {G : Type*} [Group G] [Fintype G]
    {x : G} (hx : orderOf x = 9) (hc : Nat.card (centralizer ({x} : Set G)) = 9) :
    centralizer ({x} : Set G) = Subgroup.zpowers x := by
  have hle : Subgroup.zpowers x ≤ centralizer ({x} : Set G) := by
    rw [Subgroup.zpowers_le, mem_centralizer_singleton_iff]
  have hcard : Nat.card (centralizer ({x} : Set G)) ≤ Nat.card (Subgroup.zpowers x) := by
    rw [hc, Nat.card_zpowers, hx]
  exact (Subgroup.eq_of_le_of_card_ge hle hcard).symm

private lemma isPGroup_of_prime_exp
    {G : Type*} [Group G] [Finite G] {p : ℕ}
    {N : Subgroup G} (hexp : ∀ n ∈ N, n ^ p = 1) :
    IsPGroup p N := by
  intro n
  exact ⟨1, Subtype.ext (by simpa using hexp n.1 n.2)⟩

private lemma card_comap_le_mul_card_ker
    {N : Type*} [Group N] [Finite N] (φ : N →* N) (K : Subgroup N) :
    Nat.card (K.comap φ) ≤ Nat.card K * Nat.card φ.ker := by
  let ψ : K.comap φ →* K :=
    { toFun := fun a => ⟨φ a.1, a.2⟩
      map_one' := Subtype.ext (map_one φ)
      map_mul' := fun a b => Subtype.ext (map_mul φ a.1 b.1) }
  have hmul : Nat.card ψ.ker * Nat.card ψ.range = Nat.card (K.comap φ) := by
    have hidx := ψ.ker.card_mul_index
    rw [Subgroup.index_eq_card] at hidx
    have heq : Nat.card (K.comap φ ⧸ ψ.ker) = Nat.card ψ.range :=
      Nat.card_congr (QuotientGroup.quotientKerEquivRange ψ).toEquiv
    rw [heq] at hidx
    exact hidx
  have hrange : Nat.card ψ.range ≤ Nat.card K :=
    Subgroup.card_le_card_group ψ.range
  have hker : Nat.card ψ.ker ≤ Nat.card φ.ker := by
    let f : ψ.ker → φ.ker := fun a =>
      ⟨a.1.1, by
        have ha : ψ a.1 = 1 := a.2
        exact congrArg Subtype.val ha⟩
    have hinj : Function.Injective f := by
      intro a b hab
      have hval : (f a).1 = (f b).1 := congrArg Subtype.val hab
      exact Subtype.ext (Subtype.ext hval)
    exact Nat.card_le_card_of_injective f hinj
  calc
    Nat.card (K.comap φ) = Nat.card ψ.ker * Nat.card ψ.range := hmul.symm
    _ ≤ Nat.card φ.ker * Nat.card K := Nat.mul_le_mul hker hrange
    _ = Nat.card K * Nat.card φ.ker := Nat.mul_comm _ _

private lemma three_subgroup_structure
    {G : Type*} [Group G] [Fintype G]
    (h32400 : 32400 ∣ Nat.card G)
    {x : G} (hx : orderOf x = 9) (hc : Nat.card (centralizer ({x} : Set G)) = 9)
    {N : Subgroup G} (hN_norm : N.Normal) (hN_ne : N ≠ ⊥) (hN_abel : IsMulCommutative N)
    (hexp : ∀ n ∈ N, n ^ 3 = 1) :
    (Nat.card N = 3 ∨ Nat.card N = 9 ∨ Nat.card N = 27) ∧
      x ^ 3 ∈ N ∧ 25 ∣ Nat.card (centralizer ({x ^ 3} : Set G)) := by
  classical
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hCeq : centralizer ({x} : Set G) = Subgroup.zpowers x :=
    centralizer_eq_zpowers_of_order_nine hx hc
  have hN_pg : IsPGroup 3 N := isPGroup_of_prime_exp hexp
  have hX_pg : IsPGroup 3 (Subgroup.zpowers x) := by
    apply IsPGroup.of_card (n := 2)
    rw [Nat.card_zpowers, hx]
    norm_num
  obtain ⟨S, hXS⟩ := hX_pg.exists_le_sylow
  have hNS : N ≤ S := by
    obtain ⟨S', hNS'⟩ := hN_pg.exists_le_sylow
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G S' S
    intro n hn
    have hconj : g⁻¹ * n * g ∈ N := by
      simpa using hN_norm.conj_mem n hn g⁻¹
    have hmem : g⁻¹ * n * g ∈ S' := hNS' hconj
    exact ⟨g⁻¹ * n * g, hmem, by simp [MulAut.conj_apply]; group⟩
  have hxS : x ∈ S := hXS (Subgroup.mem_zpowers x)
  have hN_fixed : ∃ z ∈ N, z ≠ 1 ∧ z ∈ centralizer ({x} : Set G) := by
    let : MulAction S N :=
      { smul := fun s n => ⟨s.1 * n.1 * s.1⁻¹, hN_norm.conj_mem n.1 n.2 s.1⟩
        one_smul := fun n => Subtype.ext (by
          change (1 : G) * n.1 * (1 : G)⁻¹ = n.1
          group)
        mul_smul := fun s t n => Subtype.ext (by
          change (s.1 * t.1) * n.1 * (s.1 * t.1)⁻¹ = s.1 * (t.1 * n.1 * t.1⁻¹) * s.1⁻¹
          group) }
    have hmod := S.isPGroup'.card_modEq_card_fixedPoints N
    obtain ⟨k, hk⟩ := hN_pg.exists_card_eq
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, pow_zero] at hk
      exact hN_ne ((Subgroup.card_eq_one).mp hk)
    have h3_dvd_N : 3 ∣ Nat.card N := by
      rw [hk]
      exact dvd_pow_self 3 (Nat.ne_of_gt hk_pos)
    have h3_dvd_fix : 3 ∣ Nat.card (MulAction.fixedPoints S N) :=
      (Nat.dvd_iff_mod_eq_zero).mpr (by
        have h1 : Nat.card (MulAction.fixedPoints S N) % 3 = Nat.card N % 3 := hmod.symm
        rw [h1]
        exact Nat.mod_eq_zero_of_dvd h3_dvd_N)
    have h1_fix : (1 : N) ∈ MulAction.fixedPoints S N := by
      intro s
      apply Subtype.ext
      change s.1 * 1 * s.1⁻¹ = 1
      group
    have hfix_pos : 0 < Nat.card (MulAction.fixedPoints S N) :=
      Nat.card_pos_iff.mpr ⟨⟨⟨1, h1_fix⟩⟩, inferInstance⟩
    have hfix_ge : 3 ≤ Nat.card (MulAction.fixedPoints S N) :=
      Nat.le_of_dvd hfix_pos h3_dvd_fix
    have hfix_nontriv : Nontrivial (MulAction.fixedPoints S N) :=
      Finite.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨⟨z, hz_fix⟩, hz_ne⟩ := exists_ne (⟨1, h1_fix⟩ : MulAction.fixedPoints S N)
    refine ⟨z.1, z.2, ?_, ?_⟩
    · intro hz1
      exact hz_ne (Subtype.ext (Subtype.ext hz1))
    · rw [mem_centralizer_singleton_iff]
      have hxs : (⟨x, hxS⟩ : S) • z = z := hz_fix ⟨x, hxS⟩
      have hconj : x * z.1 * x⁻¹ = z.1 := congrArg Subtype.val hxs
      calc
        z.1 * x = (x * z.1 * x⁻¹) * x := by rw [hconj]
        _ = x * z.1 := by group
  have hx3_mem : x ^ 3 ∈ N := by
    obtain ⟨z, hzN, hzne, hzC⟩ := hN_fixed
    rw [hCeq, Subgroup.mem_zpowers_iff] at hzC
    rcases hzC with ⟨m, rfl⟩
    have hzpow : (x ^ m) ^ 3 = 1 := hexp _ hzN
    rw [← zpow_natCast, ← zpow_mul] at hzpow
    have hdvd : (9 : ℤ) ∣ m * 3 := by
      have h := orderOf_dvd_iff_zpow_eq_one.mpr hzpow
      rwa [hx] at h
    have h3m : (3 : ℤ) ∣ m := by omega
    rcases h3m with ⟨t, rfl⟩
    have ht_mod : (x ^ (3 * t)) = (x ^ 3) ^ (t % 3) := by
      have hx9 : (x ^ 3) ^ (3 : ℤ) = 1 := by
        rw [← zpow_natCast, ← zpow_mul]
        norm_num
        exact hx ▸ pow_orderOf_eq_one x
      conv_lhs => rw [show (3 * t : ℤ) = 3 * (3 * (t / 3) + t % 3) by omega]
      rw [mul_add, zpow_add, mul_left_comm, zpow_mul, zpow_mul]
      have hx9' : (x ^ (3 : ℤ)) ^ (3 : ℤ) = 1 := by simpa using hx9
      rw [hx9', one_zpow, one_mul, zpow_mul, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast]
    have hrem : t % 3 = 0 ∨ t % 3 = 1 ∨ t % 3 = 2 := by omega
    rcases hrem with hr | hr | hr
    · rw [ht_mod, hr, zpow_zero] at hzne
      exact (hzne rfl).elim
    · rw [ht_mod, hr, zpow_one] at hzN
      exact hzN
    · rw [ht_mod, hr] at hzN
      have hinv : ((x ^ 3) ^ (2 : ℤ)) ^ 2 = x ^ 3 := by
        have hx9 : x ^ 9 = 1 := hx ▸ pow_orderOf_eq_one x
        calc
          ((x ^ 3) ^ (2 : ℤ)) ^ 2 = x ^ 12 := by
            rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
            group
          _ = x ^ 9 * x ^ 3 := by group
          _ = x ^ 3 := by rw [hx9, one_mul]
      rw [← hinv]
      exact N.pow_mem hzN 2
  have hN_mul : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a := fun a ha b hb =>
    congrArg Subtype.val (hN_abel.is_comm.comm ⟨a, ha⟩ ⟨b, hb⟩)
  let c : N →* N :=
    { toFun := fun n => ⟨x * n.1 * x⁻¹, hN_norm.conj_mem n.1 n.2 x⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hc3 : ∀ n : N, c (c (c n)) = n := by
    intro n
    apply Subtype.ext
    change x * (x * (x * n.1 * x⁻¹) * x⁻¹) * x⁻¹ = n.1
    have hcomm : x ^ 3 * n.1 = n.1 * x ^ 3 := hN_mul (x ^ 3) hx3_mem n.1 n.2
    have hstep : x * (x * (x * n.1 * x⁻¹) * x⁻¹) * x⁻¹ = (x ^ 3 * n.1) * (x ^ 3)⁻¹ := by
      simp only [pow_succ, pow_zero, one_mul]
      group
    rw [hstep, hcomm]
    group
  let φ : N →* N :=
    { toFun := fun n => c n * n⁻¹
      map_one' := by simp
      map_mul' := fun a b => by
        rw [map_mul, mul_inv_rev]
        have : IsMulCommutative N := hN_abel
        ac_rfl }
  have hφ_ker : Nat.card φ.ker = 3 := by
    have hker_eq : φ.ker = (Subgroup.zpowers (x ^ 3)).subgroupOf N := by
      ext ⟨n, hn⟩
      simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
      constructor
      · intro hφn
        have hcn : c ⟨n, hn⟩ = ⟨n, hn⟩ := mul_inv_eq_one.mp hφn
        have hconj : x * n * x⁻¹ = n := congrArg Subtype.val hcn
        have hmemC : n ∈ centralizer ({x} : Set G) := by
          rw [mem_centralizer_singleton_iff]
          calc
            n * x = (x * n * x⁻¹) * x := by rw [hconj]
            _ = x * n := by group
        rw [hCeq, Subgroup.mem_zpowers_iff] at hmemC
        rcases hmemC with ⟨m, rfl⟩
        have hpow : (x ^ m) ^ 3 = 1 := hexp _ hn
        rw [← zpow_natCast, ← zpow_mul] at hpow
        have hdvd : (9 : ℤ) ∣ m * 3 := by
          have h := orderOf_dvd_iff_zpow_eq_one.mpr hpow
          rwa [hx] at h
        have h3m : (3 : ℤ) ∣ m := by omega
        rcases h3m with ⟨t, rfl⟩
        exact ⟨t, by dsimp only; rw [← zpow_natCast, ← zpow_mul]; norm_cast⟩
      · rintro ⟨t, ht⟩
        apply mul_inv_eq_one.mpr
        apply Subtype.ext
        change x * n * x⁻¹ = n
        dsimp only at ht
        rw [← ht, ← zpow_natCast, ← zpow_mul]
        group
    rw [hker_eq]
    have hle : Subgroup.zpowers (x ^ 3) ≤ N := Subgroup.zpowers_le.mpr hx3_mem
    have hcard_eq : Nat.card ((Subgroup.zpowers (x ^ 3)).subgroupOf N) =
        Nat.card (Subgroup.zpowers (x ^ 3)) := by
      refine Nat.card_congr
        { toFun := fun a => ⟨a.1.1, a.2⟩
          invFun := fun a => ⟨⟨a.1, hle a.2⟩, a.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcard_eq, Nat.card_zpowers, orderOf_pow_of_dvd (by decide : 3 ≠ 0)
      (hx ▸ (by decide : 3 ∣ 9)), hx]
  have hφ3 : ∀ n : N, φ (φ (φ n)) = 1 := by
    intro n
    have : IsMulCommutative N := hN_abel
    have hexpN : ∀ a : N, a ^ 3 = 1 := fun a => Subtype.ext (hexp a.1 a.2)
    have h2 : φ (φ n) = c (c n) * (c n)⁻¹ * (c n)⁻¹ * n := by
      change c (c n * n⁻¹) * (c n * n⁻¹)⁻¹ = _
      rw [map_mul, map_inv, mul_inv_rev, inv_inv]
      ac_rfl
    have h3 : φ (φ (φ n)) = c (c (c n)) * (c (c n))⁻¹ ^ 3 * (c n) ^ 3 * n⁻¹ := by
      change c (φ (φ n)) * (φ (φ n))⁻¹ = _
      rw [h2, map_mul, map_mul, map_mul, map_inv, mul_inv_rev, mul_inv_rev, mul_inv_rev, inv_inv]
      rw [show (c (c n))⁻¹ ^ 3 = (c (c n))⁻¹ * (c (c n))⁻¹ * (c (c n))⁻¹ by
            simp only [pow_succ, pow_zero, one_mul],
          show (c n) ^ 3 = c n * c n * c n by
            simp only [pow_succ, pow_zero, one_mul]]
      ac_rfl
    rw [h3, hc3, hexpN, hexpN, mul_one, mul_one, mul_inv_cancel]
  have hN_le27 : Nat.card N ≤ 27 := by
    let K1 : Subgroup N := φ.ker
    let K2 : Subgroup N := K1.comap φ
    let K3 : Subgroup N := K2.comap φ
    have hK3_top : K3 = ⊤ := by
      ext n
      simp only [Subgroup.mem_top, iff_true]
      change φ (φ (φ n)) = 1
      exact hφ3 n
    have hK2 : Nat.card K2 ≤ 9 := by
      calc
        Nat.card K2 ≤ Nat.card K1 * Nat.card φ.ker := card_comap_le_mul_card_ker φ K1
        _ = 3 * 3 := by rw [hφ_ker]
        _ = 9 := by norm_num
    have hK3 : Nat.card K3 ≤ 27 := by
      calc
        Nat.card K3 ≤ Nat.card K2 * Nat.card φ.ker := card_comap_le_mul_card_ker φ K2
        _ ≤ 9 * 3 := by rw [hφ_ker]; exact Nat.mul_le_mul_right 3 hK2
        _ = 27 := by norm_num
    rwa [hK3_top, Subgroup.card_top] at hK3
  have hN_card : Nat.card N = 3 ∨ Nat.card N = 9 ∨ Nat.card N = 27 := by
    obtain ⟨k, hk⟩ := hN_pg.exists_card_eq
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
      rw [hk0, pow_zero] at hk
      exact hN_ne ((Subgroup.card_eq_one).mp hk)
    have hk_le : k ≤ 3 := by
      rw [hk] at hN_le27
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 3)).mp hN_le27
    rw [hk]
    interval_cases k <;> simp
  have h25_dvd : 25 ∣ Nat.card (centralizer ({x ^ 3} : Set G)) := by
    have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
    obtain ⟨S5⟩ := (inferInstance : Nonempty (Sylow 5 G))
    have hS5_le : (S5 : Subgroup G) ≤ centralizer ({x ^ 3} : Set G) := by
      let ψ : S5 →* MulAut N :=
        { toFun := fun s =>
            { toFun := fun n => ⟨s.1 * n.1 * s.1⁻¹, hN_norm.conj_mem n.1 n.2 s.1⟩
              invFun := fun n => ⟨s.1⁻¹ * n.1 * s.1, by
                simpa using hN_norm.conj_mem n.1 n.2 s.1⁻¹⟩
              left_inv := fun n => Subtype.ext (by group)
              right_inv := fun n => Subtype.ext (by group)
              map_mul' := fun a b => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
          map_one' := by ext n; change (1 : G) * n.1 * (1 : G)⁻¹ = n.1; group
          map_mul' := fun s t => by
            ext n
            change (s.1 * t.1) * n.1 * (s.1 * t.1)⁻¹ = s.1 * (t.1 * n.1 * t.1⁻¹) * s.1⁻¹
            group }
      have hψ_triv : ∀ s : S5, ψ s = 1 := by
        by_contra hne
        push Not at hne
        obtain ⟨s, hs⟩ := hne
        have hrange_pg : IsPGroup 5 ψ.range := by
          intro ⟨y, s', hs'⟩
          obtain ⟨k, hk⟩ := S5.isPGroup' s'
          refine ⟨k, Subtype.ext ?_⟩
          change y ^ (5 ^ k) = 1
          rw [← hs', ← map_pow, hk, map_one]
        have hrange_ne : ψ.range ≠ ⊥ := by
          intro hbot
          have hmem : ψ s ∈ ψ.range := ⟨s, rfl⟩
          rw [hbot, Subgroup.mem_bot] at hmem
          exact hs hmem
        obtain ⟨k, hk⟩ := hrange_pg.exists_card_eq
        have hk_pos : 0 < k := by
          by_contra h0
          have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
          rw [hk0, pow_zero] at hk
          exact hrange_ne ((Subgroup.card_eq_one).mp hk)
        have h5_dvd : 5 ∣ Nat.card ψ.range := by
          rw [hk]; exact dvd_pow_self 5 (Nat.ne_of_gt hk_pos)
        rw [Nat.card_eq_fintype_card] at h5_dvd
        obtain ⟨σ, hσ_ord⟩ := exists_prime_orderOf_dvd_card 5 h5_dvd
        let P5 : Subgroup (MulAut N) := Subgroup.zpowers σ.1
        have hP5_pg : IsPGroup 5 P5 := by
          apply IsPGroup.of_card (n := 1)
          rw [Nat.card_zpowers, ← Subgroup.orderOf_mk σ.1 σ.2, hσ_ord, pow_one]
        let : MulAction P5 N :=
          { smul := fun f n => f.1 n
            one_smul := fun n => rfl
            mul_smul := fun f g n => rfl }
        have hmod := hP5_pg.card_modEq_card_fixedPoints N
        let F : Subgroup N :=
          { carrier := MulAction.fixedPoints P5 N
            one_mem' := fun f => map_one f.1
            mul_mem' := fun {a b} ha hb f => by
              change f.1 (a * b) = a * b
              have hfa : f.1 a = a := ha f
              have hfb : f.1 b = b := hb f
              rw [map_mul, hfa, hfb]
            inv_mem' := fun {a} ha f => by
              change f.1 a⁻¹ = a⁻¹
              have hfa : f.1 a = a := ha f
              rw [map_inv, hfa] }
        have hF_dvd : Nat.card F ∣ Nat.card N := F.card_subgroup_dvd_card
        have hF_mod : Nat.card F % 5 = Nat.card N % 5 := hmod.symm
        have hF_eq : Nat.card F = Nat.card N := by
          rcases hN_card with h3 | h9 | h27
          · rw [h3] at hF_dvd hF_mod ⊢
            obtain ⟨j, hj, hFj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
              (show Nat.card F ∣ 3 ^ 1 from hF_dvd)
            rw [hFj] at hF_mod ⊢
            interval_cases j <;> simp_all
          · rw [h9] at hF_dvd hF_mod ⊢
            obtain ⟨j, hj, hFj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
              (show Nat.card F ∣ 3 ^ 2 from hF_dvd)
            rw [hFj] at hF_mod ⊢
            interval_cases j <;> simp_all
          · rw [h27] at hF_dvd hF_mod ⊢
            obtain ⟨j, hj, hFj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
              (show Nat.card F ∣ 3 ^ 3 from hF_dvd)
            rw [hFj] at hF_mod ⊢
            interval_cases j <;> simp_all
        have hF_top : F = ⊤ :=
          Subgroup.eq_top_of_card_eq F hF_eq
        have hσ_eq1 : σ.1 = 1 := by
          ext n
          have hnF : n ∈ F := hF_top ▸ Subgroup.mem_top n
          exact congrArg Subtype.val (hnF ⟨σ.1, Subgroup.mem_zpowers σ.1⟩)
        have hσ1 : σ = 1 := Subtype.ext hσ_eq1
        rw [hσ1, orderOf_one] at hσ_ord
        omega
      intro y hy
      rw [mem_centralizer_singleton_iff]
      have h1 : ψ ⟨y, hy⟩ = 1 := hψ_triv ⟨y, hy⟩
      have hconj : y * x ^ 3 * y⁻¹ = x ^ 3 :=
        congrArg (fun f : MulAut N => (f ⟨x ^ 3, hx3_mem⟩).1) h1
      calc
        y * x ^ 3 = (y * x ^ 3 * y⁻¹) * y := by group
        _ = x ^ 3 * y := by rw [hconj]
    have h25_G : 5 ^ 2 ∣ Nat.card G := (by decide : 25 ∣ 32400).trans h32400
    have h25_S5 : 25 ∣ Nat.card S5 := by
      rw [S5.card_eq_multiplicity]
      have hle : 2 ≤ (Nat.card G).factorization 5 :=
        (Nat.prime_five.pow_dvd_iff_le_factorization (Nat.ne_of_gt Nat.card_pos)).mp h25_G
      exact Nat.pow_dvd_pow 5 hle
    exact h25_S5.trans (Subgroup.card_dvd_of_le hS5_le)
  exact ⟨hN_card, hx3_mem, h25_dvd⟩

end Helpers

/-- A self-centralizing element of order nine when G has a nontrivial normal
    elementary abelian 3-subgroup of order 3, 9, or 27 containing x^3 and
    25 divides the centralizer order of x^3. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
    HasDistinctConjClassSizes G →
    (∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 32400 ∣ Nat.card G →
    ∀ x : G, orderOf x = 9 → Nat.card (centralizer ({x} : Set G)) = 9 →
    ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → IsMulCommutative N →
    (∀ n ∈ N, n ^ 3 = 1) →
    (Nat.card N = 3 ∨ Nat.card N = 9 ∨ Nat.card N = 27) →
    x ^ 3 ∈ N →
    25 ∣ Nat.card (centralizer ({x ^ 3} : Set G)) →
    False

/-- A self-centralizing element of order nine when G has a nontrivial normal
    elementary abelian 2- or 5-subgroup on which x acts fixed-point-freely. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] [Fintype G] [Group.IsSolvable G] [Nontrivial G],
    HasDistinctConjClassSizes G →
    (∀ (K : Type) [Group K] [Fintype K] [Group.IsSolvable K] [Nontrivial K],
      Nat.card K < Nat.card G → HasDistinctConjClassSizes K →
      Nonempty (K ≃* Equiv.Perm (Fin 3))) →
    (∃ a b c : ℕ, Nat.card G = 2 ^ a * 3 ^ b * 5 ^ c) → 32400 ∣ Nat.card G →
    ∀ x : G, orderOf x = 9 → Nat.card (centralizer ({x} : Set G)) = 9 →
    ∀ (q : ℕ) (N : Subgroup G), (q = 2 ∨ q = 5) →
    N.Normal → N ≠ ⊥ → IsMulCommutative N →
    (∀ n ∈ N, n ^ q = 1) →
    (∀ n ∈ N, x * n * x⁻¹ = n → n = 1) →
    False

theorem main : H1 → H2 →
    OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H4_R1.H2 := by
  intro h1 h2 G _ _ _ _ h ih hs h32400 x hx hc
  obtain ⟨q, N, hq, hN_norm, hN_ne, hN_abel, hexp⟩ := exists_normal_abelian_prime_exp hs
  rcases hq with rfl | rfl | rfl
  · exact h2 G h ih hs h32400 x hx hc 2 N (Or.inl rfl) hN_norm hN_ne hN_abel hexp
      (fixed_point_free_of_coprime_prime hc (Or.inl rfl) hexp)
  · obtain ⟨hN_card, hx3_mem, h25_dvd⟩ :=
      three_subgroup_structure h32400 hx hc hN_norm hN_ne hN_abel hexp
    exact h1 G h ih hs h32400 x hx hc N hN_norm hN_ne hN_abel hexp hN_card hx3_mem h25_dvd
  · exact h2 G h ih hs h32400 x hx hc 5 N (Or.inr rfl) hN_norm hN_ne hN_abel hexp
      (fixed_point_free_of_coprime_prime hc (Or.inr rfl) hexp)

end OMA.R_ConjugacyClassSizes_conjClassSizes_iff_sym_three_solvable_R2_H4_R1_H2_R1
