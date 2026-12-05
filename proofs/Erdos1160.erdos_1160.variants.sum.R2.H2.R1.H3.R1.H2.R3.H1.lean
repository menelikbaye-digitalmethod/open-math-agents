import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R3
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.PGroup
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.FinGroupCharZero
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RepresentationTheory.Equiv
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.Solvable
import Mathlib.GroupTheory.Subgroup.Simple

/-!
The Burnside character-theory obstruction is adapted from @DPS0340,
LeftToSolve pull request #86808, commit 4fc6053efbf1d84955b027840d3bee5d73195534.
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0.
https://github.com/lefttosolve2/open-math-agents/pull/86808
-/
-- Credit: @alexbesp18

noncomputable section

open scoped MonoidAlgebra
open Module Representation

namespace OMA.BurnsidePaQb

/-!
Section 1: In a finite nonabelian simple group whose order has at most two distinct prime
divisors, there exists a non-identity element whose conjugacy class has prime-power size `p^r`
with `r ≥ 1`.
-/

lemma finite_sylow (S : Type*) [Group S] [Finite S] (p : ℕ) [Fact p.Prime] :
    Finite (Sylow p S) :=
  Finite.of_injective (fun P : Sylow p S => (P.toSubgroup : Set S))
    (fun _ _ h => Sylow.ext (SetLike.coe_injective h))

lemma not_card_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (p k : ℕ) (hp : p.Prime)
    (hcard : Nat.card S = p ^ k) : False := by
  have : Fact p.Prime := ⟨hp⟩
  have hP : IsPGroup p S := IsPGroup.of_card hcard
  have hbot_lt : ⊥ < Subgroup.center S := hP.bot_lt_center
  have htop : Subgroup.center S = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance).resolve_left
      hbot_lt.ne'
  apply hnc
  refine ⟨⟨fun a b => ?_⟩⟩
  have hb : b ∈ Subgroup.center S := htop ▸ Subgroup.mem_top b
  exact Subgroup.mem_center_iff.mp hb a

lemma exists_conjClass_prime_pow {S : Type*} [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (h2p : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S → p = q ∨ p = r ∨ q = r) :
    ∃ (p r : ℕ) (g₀ : S), p.Prime ∧ 1 ≤ r ∧ g₀ ≠ 1 ∧
      Nat.card {x : S // ∃ s : S, s * g₀ * s⁻¹ = x} = p ^ r := by
  classical
  have hgt1 : 1 < Nat.card S := Finite.one_lt_card
  let p := (Nat.card S).minFac
  have hp : p.Prime := Nat.minFac_prime hgt1.ne'
  have hp_dvd : p ∣ Nat.card S := Nat.minFac_dvd _
  let a := (Nat.card S).factorization p
  have hpa_dvd : p ^ a ∣ Nat.card S := Nat.ordProj_dvd _ _
  obtain ⟨m, hm_mul⟩ := hpa_dvd
  have hm0 : 0 < m := by
    have hpos : 0 < Nat.card S := by omega
    rw [hm_mul] at hpos
    exact Nat.pos_of_mul_pos_left hpos
  have hm_gt1 : 1 < m := by
    by_contra hle1
    have hm1 : m = 1 := by omega
    rw [hm1, mul_one] at hm_mul
    exact not_card_prime_pow hnc p a hp hm_mul
  let q := m.minFac
  have hq : q.Prime := Nat.minFac_prime hm_gt1.ne'
  have hq_dvd_m : q ∣ m := Nat.minFac_dvd m
  have hq_dvd_S : q ∣ Nat.card S := hm_mul.symm ▸ dvd_mul_of_dvd_right hq_dvd_m _
  have hm_eq_div : m = Nat.card S / p ^ a := by
    rw [hm_mul, Nat.mul_div_cancel_left m (Nat.pow_pos hp.pos)]
  have hnot_p_m : ¬ p ∣ m := by
    rw [hm_eq_div]
    exact Nat.not_dvd_ordCompl hp (by omega)
  have hqp_ne : q ≠ p := fun h => hnot_p_m (h ▸ hq_dvd_m)
  -- Every prime factor of `m` is `q`
  have hm_pow_q : ∃ b : ℕ, 1 ≤ b ∧ m = q ^ b := by
    let b := m.factorization q
    have hqb_dvd : q ^ b ∣ m := Nat.ordProj_dvd m q
    obtain ⟨u, hu_mul⟩ := hqb_dvd
    have hu0 : 0 < u := Nat.pos_of_mul_pos_left (hu_mul ▸ hm0)
    have hu_eq1 : u = 1 := by
      by_contra hu_ne1
      have hu_gt1 : 1 < u := by omega
      let r := u.minFac
      have hr : r.Prime := Nat.minFac_prime hu_gt1.ne'
      have hr_dvd_u : r ∣ u := Nat.minFac_dvd u
      have hr_dvd_m : r ∣ m := hu_mul.symm ▸ dvd_mul_of_dvd_right hr_dvd_u _
      have hr_dvd_S : r ∣ Nat.card S := hm_mul.symm ▸ dvd_mul_of_dvd_right hr_dvd_m _
      have hu_eq_div : u = m / q ^ b := by
        rw [hu_mul, Nat.mul_div_cancel_left u (Nat.pow_pos hq.pos)]
      have hnot_q_u : ¬ q ∣ u := by
        rw [hu_eq_div]
        exact Nat.not_dvd_ordCompl hq (by omega)
      rcases h2p p q r hp hq hr hp_dvd hq_dvd_S hr_dvd_S with hpq | hpr | hqr
      · exact hqp_ne hpq.symm
      · exact hnot_p_m (hpr ▸ hr_dvd_m)
      · exact hnot_q_u (hqr ▸ hr_dvd_u)
    rw [hu_eq1, mul_one] at hu_mul
    have hb_ge1 : 1 ≤ b := by
      by_contra hb0; have hbz : b = 0 := by omega
      rw [hbz, pow_zero] at hu_mul; omega
    exact ⟨b, hb_ge1, hu_mul⟩
  obtain ⟨b, hb_ge1, hm_eq⟩ := hm_pow_q
  have hS_card : Nat.card S = p ^ a * q ^ b := hm_mul.trans (by rw [hm_eq])
  have : Fact q.Prime := ⟨hq⟩
  let Q : Sylow q S := Classical.arbitrary (Sylow q S)
  have hnot_q_pa : ¬ q ∣ p ^ a := fun hqp =>
    hqp_ne ((hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hqp)).resolve_left hq.ne_one)
  have hQ_card : Nat.card Q = q ^ b := by
    rw [Q.card_eq_multiplicity, hS_card,
      Nat.factorization_mul (pow_pos hp.pos a).ne' (pow_pos hq.pos b).ne',
      Finsupp.coe_add, Pi.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnot_q_pa,
      hq.factorization_pow, zero_add, Finsupp.single_eq_same]
  have hQ_gt1 : 1 < Nat.card Q.toSubgroup := by
    rw [show Nat.card Q.toSubgroup = q ^ b from hQ_card]
    calc 1 < q ^ 1 := by rw [pow_one]; exact hq.one_lt
      _ ≤ q ^ b := Nat.pow_le_pow_right hq.pos hb_ge1
  have : Nontrivial Q.toSubgroup := Finite.one_lt_card_iff_nontrivial.mp hQ_gt1
  have hZ_gt : ⊥ < Subgroup.center Q.toSubgroup := Q.isPGroup'.bot_lt_center
  obtain ⟨gQ, hgQ_mem, hgQ_ne1⟩ : ∃ gQ : Q.toSubgroup, gQ ∈ Subgroup.center Q.toSubgroup ∧ gQ ≠ 1 := by
    by_contra! hall
    exact hZ_gt.ne' (eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (hall x hx))
  let g₀ : S := gQ.1
  have hg₀_ne1 : g₀ ≠ 1 := fun h => hgQ_ne1 (Subtype.ext h)
  let C_g := Subgroup.centralizer ({g₀} : Set S)
  have hQ_le_Cg : Q.toSubgroup ≤ C_g := by
    intro x hx
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    rw [Set.mem_singleton_iff.mp hy]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hgQ_mem ⟨x, hx⟩).symm
  let Cls := {x : S // ∃ s : S, s * g₀ * s⁻¹ = x}
  let φ_orb : S ⧸ C_g → Cls :=
    Quotient.lift (fun s => ⟨s * g₀ * s⁻¹, ⟨s, rfl⟩⟩) (by
      intro s₁ s₂ hrel
      have hmem : s₁⁻¹ * s₂ ∈ C_g := QuotientGroup.leftRel_apply.mp hrel
      have hcomm : g₀ * (s₁⁻¹ * s₂) = (s₁⁻¹ * s₂) * g₀ :=
        Subgroup.mem_centralizer_iff.mp hmem g₀ rfl
      apply Subtype.ext; dsimp
      calc s₁ * g₀ * s₁⁻¹ = s₁ * ((s₁⁻¹ * s₂) * g₀ * (s₂⁻¹ * s₁)) * s₁⁻¹ := by
            have h1 : (s₁⁻¹ * s₂) * g₀ * (s₂⁻¹ * s₁) = g₀ := by
              calc (s₁⁻¹ * s₂) * g₀ * (s₂⁻¹ * s₁) = g₀ * (s₁⁻¹ * s₂) * (s₂⁻¹ * s₁) := by rw [← hcomm]
                _ = g₀ := by group
            rw [h1]
        _ = s₂ * g₀ * s₂⁻¹ := by group)
  have hφ_bij : Function.Bijective φ_orb := by
    refine ⟨?_, fun ⟨x, s, hs⟩ => ⟨QuotientGroup.mk s, Subtype.ext hs⟩⟩
    intro q₁ q₂ hq12
    obtain ⟨s₁, rfl⟩ := Quotient.exists_rep q₁
    obtain ⟨s₂, rfl⟩ := Quotient.exists_rep q₂
    have heq : s₁ * g₀ * s₁⁻¹ = s₂ * g₀ * s₂⁻¹ := congrArg Subtype.val hq12
    apply QuotientGroup.eq.mpr
    refine Subgroup.mem_centralizer_iff.mpr fun y hy => ?_
    rw [Set.mem_singleton_iff.mp hy]
    calc g₀ * (s₁⁻¹ * s₂) = s₁⁻¹ * (s₁ * g₀ * s₁⁻¹) * s₂ := by group
      _ = s₁⁻¹ * (s₂ * g₀ * s₂⁻¹) * s₂ := by rw [heq]
      _ = (s₁⁻¹ * s₂) * g₀ := by group
  have hCls_card : Nat.card Cls = C_g.index :=
    (Nat.card_congr (Equiv.ofBijective φ_orb hφ_bij)).symm.trans C_g.index_eq_card.symm
  have hqb_dvd_Cg : q ^ b ∣ Nat.card C_g := by
    have hd := Subgroup.card_dvd_of_le hQ_le_Cg
    rwa [show Nat.card Q.toSubgroup = q ^ b from hQ_card] at hd
  obtain ⟨k_c, hCg_eq⟩ := hqb_dvd_Cg
  have hmul_Cg := C_g.index_mul_card
  rw [← hCls_card, hCg_eq, hS_card] at hmul_Cg
  have hCls_dvd_pa : Nat.card Cls ∣ p ^ a := ⟨k_c, by
    have h1 : (Nat.card Cls * k_c) * q ^ b = p ^ a * q ^ b := by linarith
    exact (Nat.eq_of_mul_eq_mul_right (Nat.pow_pos hq.pos) h1).symm⟩
  obtain ⟨r, _, hCls_pr⟩ := (Nat.dvd_prime_pow hp).mp hCls_dvd_pa
  have hr_ge1 : 1 ≤ r := by
    by_contra hr0
    have hrz : r = 0 := by omega
    rw [hrz, pow_zero] at hCls_pr
    have hidx1 : C_g.index = 1 := hCls_card.symm.trans hCls_pr
    have hCg_top : C_g = ⊤ := Subgroup.index_eq_one.mp hidx1
    have hg0_Z : g₀ ∈ Subgroup.center S := by
      refine Subgroup.mem_center_iff.mpr fun s => ?_
      have hs_mem : s ∈ C_g := hCg_top ▸ Subgroup.mem_top s
      exact (Subgroup.mem_centralizer_iff.mp hs_mem g₀ rfl).symm
    have hZ_bot : Subgroup.center S = ⊥ := by
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal (Subgroup.center S) inferInstance with hb | ht
      · exact hb
      · exfalso; apply hnc; refine ⟨⟨fun x y => ?_⟩⟩
        exact Subgroup.mem_center_iff.mp (ht ▸ Subgroup.mem_top y) x
    rw [hZ_bot, Subgroup.mem_bot] at hg0_Z
    exact hg₀_ne1 hg0_Z
  exact ⟨p, r, g₀, hp, hr_ge1, hg₀_ne1, hCls_pr⟩

/-!
Section 2: Direct-sum / complement trace & intertwining helpers, and cyclic restriction
showing `σ.character g = ∑ i, ζ i` with `ζ i ^ N = 1` and rigidity `∀ i, ζ i = α → σ g = α • id`.
-/

lemma subsingleton_of_finrank_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (h : Module.finrank ℂ V = 0) : Subsingleton V :=
  (Module.finrank_zero_iff (R := ℂ) (M := V)).mp h

lemma trace_eq_zero_of_subsingleton {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Subsingleton V] (f : V →ₗ[ℂ] V) : LinearMap.trace ℂ V f = 0 := by
  have hf : f = 0 := Subsingleton.elim f 0
  rw [hf, map_zero]

lemma subrep_prod_equiv {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ} (hc : IsCompl W₁ W₂) :
    Nonempty ((W₁.toRepresentation.prod W₂.toRepresentation).Equiv ρ) := by
  have hc_sub : IsCompl W₁.toSubmodule W₂.toSubmodule :=
    IsCompl.mk
      (by rw [disjoint_iff, ← Subrepresentation.toSubmodule_inf, hc.disjoint.eq_bot]; rfl)
      (by rw [codisjoint_iff, ← Subrepresentation.toSubmodule_sup, hc.codisjoint.eq_top]; rfl)
  let e : (W₁.toSubmodule × W₂.toSubmodule) ≃ₗ[ℂ] V := Submodule.prodEquivOfIsCompl _ _ hc_sub
  refine ⟨Representation.Equiv.mk e (fun g => ?_)⟩
  apply LinearMap.ext
  rintro ⟨u₁, u₂⟩
  change (W₁.toRepresentation g u₁ : V) + (W₂.toRepresentation g u₂ : V) = ρ g (u₁.1 + u₂.1)
  rw [map_add]
  rfl

lemma char_prod_eq {G V₁ V₂ : Type*} [Group G]
    [AddCommGroup V₁] [Module ℂ V₁] [FiniteDimensional ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂] [FiniteDimensional ℂ V₂]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) (g : G) :
    (ρ₁.prod ρ₂).character g = ρ₁.character g + ρ₂.character g := by
  unfold Representation.character
  exact LinearMap.trace_prodMap' (ρ₁ g) (ρ₂ g)

lemma subrep_isCompl_char_add {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ}
    (hc : IsCompl W₁ W₂) (g : G) :
    ρ.character g = W₁.toRepresentation.character g + W₂.toRepresentation.character g := by
  obtain ⟨φ⟩ := subrep_prod_equiv hc
  rw [← Representation.char_iso φ, char_prod_eq]

lemma subrep_isCompl_finrank_add {G V : Type*} [Group G] [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {ρ : Representation ℂ G V} {W₁ W₂ : Subrepresentation ρ}
    (hc : IsCompl W₁ W₂) :
    Module.finrank ℂ V = Module.finrank ℂ W₁.toSubmodule + Module.finrank ℂ W₂.toSubmodule := by
  obtain ⟨φ⟩ := subrep_prod_equiv hc
  rw [← φ.toLinearEquiv.finrank_eq, Module.finrank_prod]

lemma char_sum_roots_of_comm {H : Type*} [CommGroup H] [Finite H]
    (n : ℕ) :
    ∀ (W : Type*) [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
      (τ : Representation ℂ H W), Module.finrank ℂ W = n →
      ∀ (h₀ : H) (N : ℕ), h₀ ^ N = 1 →
        ∃ ζ : Fin n → ℂ, (∀ i, ζ i ^ N = 1) ∧
          τ.character h₀ = ∑ i, ζ i ∧
          (∀ α : ℂ, (∀ i, ζ i = α) → τ h₀ = α • LinearMap.id) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W _ _ _ τ hdim h₀ N hh₀N
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton W := subsingleton_of_finrank_eq_zero hdim
      refine ⟨Fin.elim0, fun i => Fin.elim0 i, ?_, fun α _ => ?_⟩
      · simp [Representation.character, trace_eq_zero_of_subsingleton]
      · ext x; exact Subsingleton.elim _ _
    · have hn_pos : 0 < Module.finrank ℂ W := by omega
      have : Nontrivial W := Module.nontrivial_of_finrank_pos hn_pos
      by_cases hirr : IsIrreducible τ
      · have : IsIrreducible τ := hirr
        have hdim1 : Module.finrank ℂ W = 1 :=
          IsIrreducible.finrank_eq_one_of_isMulCommutative τ
        have hn1 : n = 1 := hdim.symm.trans hdim1
        subst hn1
        let f_h0 : IntertwiningMap τ τ :=
          (τ h₀).intertwiningMap_of_isIntertwiningMap τ τ (fun h v => by
            change (τ h₀ * τ h) v = (τ h * τ h₀) v
            rw [← map_mul, ← map_mul, mul_comm])
        obtain ⟨ζ₀, hζ₀⟩ :=
          (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := τ)).2 f_h0
        have hτ_eq : τ h₀ = ζ₀ • LinearMap.id := by
          ext v
          have hv := congrArg (fun φ : IntertwiningMap τ τ => φ v) hζ₀.symm
          simpa [f_h0, Algebra.algebraMap_eq_smul_one] using hv
        obtain ⟨v₀, hv₀⟩ := exists_ne (0 : W)
        have hζN : ζ₀ ^ N = 1 := by
          have hpow : ∀ k : ℕ, (τ h₀ ^ k) v₀ = (ζ₀ ^ k) • v₀ := by
            intro k; induction k with
            | zero => simp
            | succ k hk =>
              rw [pow_succ', Module.End.mul_apply, hk, hτ_eq, LinearMap.smul_apply,
                LinearMap.id_apply, smul_smul, ← pow_succ']
          have h1 := hpow N
          rw [← map_pow, hh₀N, map_one, Module.End.one_apply] at h1
          have hsub : (ζ₀ ^ N - 1) • v₀ = 0 := by rw [sub_smul, one_smul, ← h1, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
        refine ⟨fun _ => ζ₀, fun _ => hζN, ?_, fun α hα => ?_⟩
        · rw [Representation.character, hτ_eq, LinearMap.map_smul, LinearMap.trace_id,
            hdim1, Nat.cast_one, smul_eq_mul, mul_one, Fin.sum_univ_one]
        · have h0 := hα 0; dsimp at h0; rw [hτ_eq, h0]
      · have hnot_simple : ¬ IsSimpleOrder (Subrepresentation τ) := hirr
        rw [isSimpleOrder_iff] at hnot_simple
        have hbot_ne_top : (⊥ : Subrepresentation τ) ≠ ⊤ := by
          intro hbt
          obtain ⟨v, hv⟩ := exists_ne (0 : W)
          have hmem : v ∈ (⊤ : Subrepresentation τ) := trivial
          rw [← hbt] at hmem
          exact hv hmem
        have hex_sub : ∃ W₁ : Subrepresentation τ, W₁ ≠ ⊥ ∧ W₁ ≠ ⊤ := by
          by_contra! hall
          exact hnot_simple ⟨⟨⟨⊥, ⊤, hbot_ne_top⟩⟩, fun a => by
            by_cases hb : a = ⊥
            · exact Or.inl hb
            · exact Or.inr (hall a hb)⟩
        obtain ⟨W₁, hW₁_ne_bot, hW₁_ne_top⟩ := hex_sub
        have : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
        obtain ⟨W₂, hc⟩ := ComplementedLattice.exists_isCompl W₁
        have hsum_dim := subrep_isCompl_finrank_add hc
        let d₁ := Module.finrank ℂ W₁.toSubmodule
        let d₂ := Module.finrank ℂ W₂.toSubmodule
        have hd1_pos : 0 < d₁ := by
          by_contra hd10
          have hsub1 : Subsingleton W₁.toSubmodule := subsingleton_of_finrank_eq_zero (by omega)
          apply hW₁_ne_bot
          ext x
          constructor
          · intro hx
            have heq : (⟨x, hx⟩ : W₁.toSubmodule) = 0 := Subsingleton.elim _ _
            exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val heq)
          · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact W₁.toSubmodule.zero_mem
        have hd2_pos : 0 < d₂ := by
          by_contra hd20
          have hsub2 : Subsingleton W₂.toSubmodule := subsingleton_of_finrank_eq_zero (by omega)
          have hW2_bot : W₂ = ⊥ := by
            ext x; constructor
            · intro hx
              have heq : (⟨x, hx⟩ : W₂.toSubmodule) = 0 := Subsingleton.elim _ _
              exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val heq)
            · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact W₂.toSubmodule.zero_mem
          have hsup := hc.codisjoint.eq_top
          rw [hW2_bot, sup_bot_eq] at hsup
          exact hW₁_ne_top hsup
        have hd1_lt : d₁ < n := by omega
        have hd2_lt : d₂ < n := by omega
        obtain ⟨ζ₁, hζ₁N, hchar₁, hrig₁⟩ :=
          ih d₁ hd1_lt W₁.toSubmodule W₁.toRepresentation rfl h₀ N hh₀N
        obtain ⟨ζ₂, hζ₂N, hchar₂, hrig₂⟩ :=
          ih d₂ hd2_lt W₂.toSubmodule W₂.toRepresentation rfl h₀ N hh₀N
        have hdn : d₁ + d₂ = n := hsum_dim.symm.trans hdim
        let eFin : Fin n ≃ Fin d₁ ⊕ Fin d₂ := (finCongr hdn.symm).trans finSumFinEquiv.symm
        refine ⟨fun i => Sum.elim ζ₁ ζ₂ (eFin i), ?_, ?_, ?_⟩
        · intro i
          dsimp
          cases eFin i with
          | inl i₁ => exact hζ₁N i₁
          | inr i₂ => exact hζ₂N i₂
        · rw [subrep_isCompl_char_add hc h₀, hchar₁, hchar₂]
          have hsum_elim : (∑ x : Fin d₁ ⊕ Fin d₂, Sum.elim ζ₁ ζ₂ x) =
              (∑ i₁ : Fin d₁, ζ₁ i₁) + ∑ i₂ : Fin d₂, ζ₂ i₂ := Fintype.sum_sum_type _
          rw [← hsum_elim]
          exact (Equiv.sum_comp eFin (Sum.elim ζ₁ ζ₂)).symm
        · intro α hα
          have hα₁ : ∀ i₁, ζ₁ i₁ = α := fun i₁ => by
            have := hα (eFin.symm (Sum.inl i₁))
            simpa using this
          have hα₂ : ∀ i₂, ζ₂ i₂ = α := fun i₂ => by
            have := hα (eFin.symm (Sum.inr i₂))
            simpa using this
          have hr₁ := hrig₁ α hα₁
          have hr₂ := hrig₂ α hα₂
          ext v
          have hsup_top : W₁.toSubmodule ⊔ W₂.toSubmodule = ⊤ := by
            rw [← Subrepresentation.toSubmodule_sup, hc.codisjoint.eq_top]; rfl
          have hv_mem : v ∈ W₁.toSubmodule ⊔ W₂.toSubmodule := hsup_top ▸ Submodule.mem_top
          obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp hv_mem
          have hu1_eq : τ h₀ u₁ = α • u₁ :=
            congrArg Subtype.val (LinearMap.congr_fun hr₁ ⟨u₁, hu₁⟩)
          have hu2_eq : τ h₀ u₂ = α • u₂ :=
            congrArg Subtype.val (LinearMap.congr_fun hr₂ ⟨u₂, hu₂⟩)
          rw [map_add, hu1_eq, hu2_eq, LinearMap.smul_apply, LinearMap.id_apply, smul_add]

lemma rep_char_roots_of_unity {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) (g : G) :
    ∃ ζ : Fin (Module.finrank ℂ V) → ℂ,
      (∀ i, ζ i ^ Fintype.card G = 1) ∧
      σ.character g = ∑ i, ζ i ∧
      (∀ α : ℂ, (∀ i, ζ i = α) → σ g = α • LinearMap.id) := by
  let H := Subgroup.zpowers g
  let _ : CommGroup H :=
    { H.toGroup with
      mul_comm := fun a b => by
        obtain ⟨na, hna⟩ := Subgroup.mem_zpowers_iff.mp a.2
        obtain ⟨nb, hnb⟩ := Subgroup.mem_zpowers_iff.mp b.2
        apply Subtype.ext; simp only [Subgroup.coe_mul]
        rw [← hna, ← hnb, ← zpow_add, add_comm, zpow_add] }
  let τ : Representation ℂ H V := σ.comp H.subtype
  let h₀ : H := ⟨g, Subgroup.mem_zpowers g⟩
  have hh₀N : h₀ ^ Fintype.card G = 1 := Subtype.ext (pow_card_eq_one (x := g))
  obtain ⟨ζ, hζN, hchar, hrig⟩ := char_sum_roots_of_comm (Module.finrank ℂ V) V τ rfl h₀ (Fintype.card G) hh₀N
  exact ⟨ζ, hζN, hchar, hrig⟩

lemma isIntegral_root_of_unity {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1) :
    IsIntegral ℤ z := by
  refine ⟨Polynomial.X ^ N - 1, Polynomial.monic_X_pow_sub_C 1 hN.ne', ?_⟩
  simp [hz]

lemma isIntegral_character {G V : Type*} [Group G] [Fintype G]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (σ : Representation ℂ G V) (g : G) : IsIntegral ℤ (σ.character g) := by
  obtain ⟨ζ, hζN, hchar, _⟩ := rep_char_roots_of_unity σ g
  rw [hchar]
  exact (integralClosure ℤ ℂ).sum_mem fun i _ =>
    isIntegral_root_of_unity Fintype.card_pos (hζN i)

/-!
Section 3: Kronecker's theorem + `Complex.normSq` rigidity: if `α = (∑ ζ_i) / d` (`d ≥ 1`) is
an algebraic integer with `ζ_i ^ N = 1`, then either `∑ ζ_i = 0` or `∀ i, ζ_i = α`.
-/

lemma norm_eq_one_of_pow_eq_one {z : ℂ} {N : ℕ} (hN : 0 < N) (hz : z ^ N = 1) : ‖z‖ = 1 := by
  have h1 : ‖z‖ ^ N = 1 := by rw [← norm_pow, hz, norm_one]
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : ‖z‖ ^ N < 1 ^ N := pow_lt_pow_left₀ hlt hnn hN.ne'
    rw [one_pow] at this; linarith
  · have : 1 ^ N < ‖z‖ ^ N := pow_lt_pow_left₀ hgt zero_le_one hN.ne'
    rw [one_pow] at this; linarith

lemma sum_roots_div_eq_zero_or_all_eq {d N : ℕ} (hd : 1 ≤ d) (hN : 0 < N)
    (ζ : Fin d → ℂ) (hζ : ∀ i, ζ i ^ N = 1)
    (hint : IsIntegral ℤ ((∑ i, ζ i) / (d : ℂ))) :
    (∑ i, ζ i) = 0 ∨ ∃ α : ℂ, ∀ i, ζ i = α := by
  classical
  by_cases hsum0 : ∑ i, ζ i = 0
  · exact Or.inl hsum0
  · right
    let α : ℂ := (∑ i, ζ i) / (d : ℂ)
    have hd_ne0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hα_ne0 : α ≠ 0 := div_ne_zero hsum0 hd_ne0
    let K : IntermediateField ℚ ℂ := IntermediateField.adjoin ℚ (Set.range ζ)
    have hζ_alg : ∀ i : Fin d, IsIntegral ℚ (ζ i) := fun i =>
      IsIntegral.tower_top (R := ℤ) (isIntegral_root_of_unity hN (hζ i))
    have : FiniteDimensional ℚ K := by
      let S_fin : Finset ℂ := Finset.univ.image ζ
      have hrange_eq : Set.range ζ = (S_fin : Set ℂ) := by
        ext x; simp [S_fin]
      change FiniteDimensional ℚ (IntermediateField.adjoin ℚ (Set.range ζ))
      rw [hrange_eq]
      exact IntermediateField.finiteDimensional_adjoin fun z hz => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
        exact hζ_alg i
    have : NumberField K := {}
    let ζK : Fin d → K := fun i => ⟨ζ i, IntermediateField.subset_adjoin ℚ (Set.range ζ) ⟨i, rfl⟩⟩
    let αK : K := (∑ i, ζK i) / (d : K)
    have hval_α : (αK : ℂ) = α := by
      dsimp [αK, α, ζK]
      push_cast
      rfl
    have hαK_ne0 : αK ≠ 0 := fun h => hα_ne0 (by rw [← hval_α, h]; rfl)
    have hint_K : IsIntegral ℤ αK := by
      obtain ⟨P, hP_monic, hP_eval⟩ := hint
      refine ⟨P, hP_monic, ?_⟩
      apply Subtype.ext
      let φK : K →+* ℂ := K.val.toRingHom
      change φK (Polynomial.eval₂ (algebraMap ℤ K) αK P) = 0
      have hhom : φK.comp (algebraMap ℤ K) = algebraMap ℤ ℂ :=
        RingHom.eq_intCast' _
      have hmap : φK (Polynomial.eval₂ (algebraMap ℤ K) αK P) =
          Polynomial.eval₂ (algebraMap ℤ ℂ) (φK αK) P := by
        rw [← hhom]
        exact Polynomial.hom_eval₂ P (algebraMap ℤ K) φK αK
      have hφK_α : φK αK = α := hval_α
      rw [hmap, hφK_α]
      exact hP_eval
    have hconj_le1 : ∀ φ : K →+* ℂ, ‖φ αK‖ ≤ 1 := by
      intro φ
      have hφ_α : φ αK = (∑ i, φ (ζK i)) / (d : ℂ) := by
        simp [αK, map_div₀, map_sum, map_natCast]
      rw [hφ_α, norm_div, Complex.norm_natCast]
      have hsum_le : ‖∑ i, φ (ζK i)‖ ≤ d := by
        calc ‖∑ i, φ (ζK i)‖ ≤ ∑ i : Fin d, ‖φ (ζK i)‖ := norm_sum_le _ _
          _ = ∑ _i : Fin d, (1 : ℝ) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              have hp1 : (φ (ζK i)) ^ N = 1 := by
                rw [← map_pow]
                have hK1 : ζK i ^ N = 1 := Subtype.ext (by simp [ζK, hζ i])
                rw [hK1, map_one]
              exact norm_eq_one_of_pow_eq_one hN hp1
          _ = d := by simp
      exact (div_le_one (by positivity : (0 : ℝ) < d)).mpr hsum_le
    obtain ⟨m, hm_pos, hαK_pow⟩ :=
      NumberField.Embeddings.pow_eq_one_of_norm_le_one K ℂ hαK_ne0 hint_K hconj_le1
    have hα_pow : α ^ m = 1 := by
      have := congrArg (K.val : K → ℂ) hαK_pow
      simpa [hval_α] using this
    have hα_norm1 : ‖α‖ = 1 := norm_eq_one_of_pow_eq_one hm_pos hα_pow
    have hα_sq1 : Complex.normSq α = 1 := by
      rw [Complex.normSq_eq_norm_sq, hα_norm1, one_pow]
    have hζ_sq1 : ∀ i, Complex.normSq (ζ i) = 1 := fun i => by
      rw [Complex.normSq_eq_norm_sq, norm_eq_one_of_pow_eq_one hN (hζ i), one_pow]
    have hsum_eq : ∑ i, ζ i = (d : ℂ) * α := by
      dsimp [α]; rw [mul_div_cancel₀ _ hd_ne0]
    have hsum_re : (∑ i, (ζ i).re) = (d : ℝ) * α.re := by
      have := congrArg Complex.re hsum_eq
      simpa [Complex.re_sum] using this
    have hsum_im : (∑ i, (ζ i).im) = (d : ℝ) * α.im := by
      have := congrArg Complex.im hsum_eq
      simpa [Complex.im_sum] using this
    have hα_re_im : α.re * α.re + α.im * α.im = 1 := by
      simpa [Complex.normSq_apply] using hα_sq1
    refine ⟨α, fun i₀ => ?_⟩
    have hterm_nn : ∀ i : Fin d, 0 ≤ Complex.normSq (ζ i - α) := fun i => Complex.normSq_nonneg _
    have hsum_sq_zero : ∑ i : Fin d, Complex.normSq (ζ i - α) = 0 := by
      have hexpand : ∀ i : Fin d, Complex.normSq (ζ i - α) =
          Complex.normSq (ζ i) + Complex.normSq α - 2 * ((ζ i).re * α.re + (ζ i).im * α.im) := by
        intro i; simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]; ring
      simp_rw [hexpand, hζ_sq1, hα_sq1]
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hconst : ∑ _i : Fin d, (1 : ℝ) = (d : ℝ) := by simp
      rw [hconst, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
        hsum_re, hsum_im]
      calc (d : ℝ) + d - 2 * ((d : ℝ) * α.re * α.re + (d : ℝ) * α.im * α.im)
          = 2 * (d : ℝ) * (1 - (α.re * α.re + α.im * α.im)) := by ring
        _ = 0 := by rw [hα_re_im, sub_self, mul_zero]
    have hi0_zero : Complex.normSq (ζ i₀ - α) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hterm_nn i).mp hsum_sq_zero i₀ (Finset.mem_univ i₀)
    exact sub_eq_zero.mp (Complex.normSq_eq_zero.mp hi0_zero)

/-!
Section 4: Burnside's character lemma for a simple group `S`: if `|Cls(g₀)| = p^r` (`g₀ ≠ 1`)
and `σ` is an irreducible representation of `S` with `¬ p ∣ finrank ℂ V` and `σ.character g₀ ≠ 0`,
then `σ` is trivial.
-/

lemma isTrivial_of_coprime_conjClass {S V : Type*} [Group S] [Fintype S] [IsSimpleGroup S]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hnc : ¬ IsMulCommutative S) {g₀ : S} (hg₀_ne1 : g₀ ≠ 1) {p r : ℕ} (hp : p.Prime)
    (hCls_card : Nat.card {x : S // ∃ s : S, s * g₀ * s⁻¹ = x} = p ^ r)
    (σ : Representation ℂ S V) [IsIrreducible σ]
    (hnot_dvd : ¬ p ∣ Module.finrank ℂ V) (hchar_ne0 : σ.character g₀ ≠ 0) :
    ∀ s : S, σ s = LinearMap.id := by
  classical
  let Cls := {x : S // ∃ s : S, s * g₀ * s⁻¹ = x}
  let _ : Fintype Cls := Fintype.ofFinite Cls
  have hCls_fin : Fintype.card Cls = p ^ r := by rw [← Nat.card_eq_fintype_card, hCls_card]
  let d := Module.finrank ℂ V
  have hd_pos : 0 < d := by
    by_contra hd0
    have : Subsingleton V := subsingleton_of_finrank_eq_zero (by omega)
    rw [Representation.character, trace_eq_zero_of_subsingleton] at hchar_ne0
    exact hchar_ne0 rfl
  let z_map : V →ₗ[ℂ] V := ∑ x : Cls, σ x.1
  have hz_comm : ∀ (s : S) (v : V), z_map (σ s v) = σ s (z_map v) := by
    intro s v
    simp only [z_map, LinearMap.sum_apply, map_sum]
    let conjS : Cls ≃ Cls :=
      { toFun := fun x =>
          ⟨s * x.1 * s⁻¹, by obtain ⟨u, hu⟩ := x.2; exact ⟨s * u, by rw [← hu]; group⟩⟩
        invFun := fun x =>
          ⟨s⁻¹ * x.1 * s, by obtain ⟨u, hu⟩ := x.2; exact ⟨s⁻¹ * u, by rw [← hu]; group⟩⟩
        left_inv := fun x => by apply Subtype.ext; dsimp; group
        right_inv := fun x => by apply Subtype.ext; dsimp; group }
    conv_lhs => rw [← Equiv.sum_comp conjS]
    refine Finset.sum_congr rfl fun x _ => ?_
    dsimp [conjS]
    have hmul : s * x.1 * s⁻¹ * s = s * x.1 := by group
    change (σ (s * x.1 * s⁻¹) * σ s) v = (σ s * σ x.1) v
    rw [← map_mul, ← map_mul, hmul]
  let z_int : IntertwiningMap σ σ := z_map.intertwiningMap_of_isIntertwiningMap σ σ hz_comm
  obtain ⟨ω, hω_eq⟩ :=
    (IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed (ρ := σ)).2 z_int
  have hz_scalar : z_map = ω • LinearMap.id := by
    ext v
    have hv := congrArg (fun φ : IntertwiningMap σ σ => φ v) hω_eq.symm
    simpa [z_int, Algebra.algebraMap_eq_smul_one] using hv
  have hω_int : IsIntegral ℤ ω := by
    let S_img : Finset (V →ₗ[ℂ] V) := Finset.univ.image (fun s : S => σ s)
    let N_sub : Submodule ℤ (V →ₗ[ℂ] V) := Submodule.span ℤ (S_img : Set (V →ₗ[ℂ] V))
    have hN_fg : N_sub.FG := ⟨S_img, rfl⟩
    have hN_ne_bot : N_sub ≠ ⊥ := by
      intro hbot
      have hid_mem : (LinearMap.id : V →ₗ[ℂ] V) ∈ N_sub := by
        have h1 : σ 1 = LinearMap.id := map_one σ
        rw [← h1]
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨1, Finset.mem_univ 1, rfl⟩))
      rw [hbot, Submodule.mem_bot] at hid_mem
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
      obtain ⟨v, hv⟩ := exists_ne (0 : V)
      exact hv (by simpa using congrArg (fun f : V →ₗ[ℂ] V => f v) hid_mem)
    refine isIntegral_of_smul_mem_submodule N_sub hN_ne_bot hN_fg ω (fun n hn => ?_)
    refine Submodule.span_induction (p := fun n _ => ω • n ∈ N_sub)
      (fun f hf => ?_) (by simp) (fun a b _ _ ha hb => by rw [smul_add]; exact N_sub.add_mem ha hb)
      (fun k a _ ha => by rw [smul_comm]; exact N_sub.smul_mem k ha) hn
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hf
    have hsmul_eq : ω • σ s = ∑ x : Cls, σ (x.1 * s) := by
      ext v
      simp only [LinearMap.smul_apply, LinearMap.sum_apply]
      have h1 := congrArg (fun f : V →ₗ[ℂ] V => f (σ s v)) hz_scalar.symm
      simp only [z_map, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1
      rw [h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      change (σ x.1 * σ s) v = σ (x.1 * s) v
      rw [map_mul]
    rw [hsmul_eq]
    exact N_sub.sum_mem fun x _ =>
      Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x.1 * s, Finset.mem_univ _, rfl⟩))
  have htrace_eq : ((p ^ r : ℕ) : ℂ) * σ.character g₀ = (d : ℂ) * ω := by
    have ht := congrArg (LinearMap.trace ℂ V) hz_scalar
    rw [LinearMap.map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm ω (d : ℂ)] at ht
    rw [← ht]
    dsimp [z_map]
    rw [map_sum]
    have hchar_const : ∀ x : Cls, LinearMap.trace ℂ V (σ x.1) = σ.character g₀ := by
      rintro ⟨x, s, rfl⟩
      exact σ.char_conj g₀ s
    simp_rw [hchar_const, Finset.sum_const, Finset.card_univ, hCls_fin, nsmul_eq_mul]
  have hcop : Nat.Coprime (p ^ r) d :=
    (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left r
  have hbez : ((Nat.gcd (p ^ r) d : ℕ) : ℤ) =
      (p ^ r : ℤ) * Nat.gcdA (p ^ r) d + (d : ℤ) * Nat.gcdB (p ^ r) d :=
    Nat.gcd_eq_gcd_ab (p ^ r) d
  rw [hcop, Nat.cast_one] at hbez
  have hbez_C : (1 : ℂ) = ((p ^ r : ℕ) : ℂ) * (Nat.gcdA (p ^ r) d : ℂ) +
      (d : ℂ) * (Nat.gcdB (p ^ r) d : ℂ) := by
    exact_mod_cast hbez
  have hd_ne0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  have hdiv_eq : σ.character g₀ / (d : ℂ) =
      (Nat.gcdA (p ^ r) d : ℂ) * ω + (Nat.gcdB (p ^ r) d : ℂ) * σ.character g₀ := by
    apply mul_left_cancel₀ hd_ne0
    rw [mul_div_cancel₀ _ hd_ne0]
    calc σ.character g₀ = 1 * σ.character g₀ := (one_mul _).symm
      _ = (((p ^ r : ℕ) : ℂ) * (Nat.gcdA (p ^ r) d : ℂ) +
            (d : ℂ) * (Nat.gcdB (p ^ r) d : ℂ)) * σ.character g₀ := by rw [← hbez_C]
      _ = (Nat.gcdA (p ^ r) d : ℂ) * (((p ^ r : ℕ) : ℂ) * σ.character g₀) +
            (d : ℂ) * ((Nat.gcdB (p ^ r) d : ℂ) * σ.character g₀) := by ring
      _ = (d : ℂ) * ((Nat.gcdA (p ^ r) d : ℂ) * ω +
            (Nat.gcdB (p ^ r) d : ℂ) * σ.character g₀) := by rw [htrace_eq]; ring
  have hdiv_int : IsIntegral ℤ (σ.character g₀ / (d : ℂ)) := by
    rw [hdiv_eq]
    exact IsIntegral.add
      (IsIntegral.mul (isIntegral_intCast (Nat.gcdA (p ^ r) d)) hω_int)
      (IsIntegral.mul (isIntegral_intCast (Nat.gcdB (p ^ r) d)) (isIntegral_character σ g₀))
  obtain ⟨ζ, hζN, hchar_ζ, hrig⟩ := rep_char_roots_of_unity σ g₀
  rw [hchar_ζ] at hdiv_int hchar_ne0
  obtain ⟨α, hα_all⟩ :=
    (sum_roots_div_eq_zero_or_all_eq hd_pos Fintype.card_pos ζ hζN hdiv_int).resolve_left hchar_ne0
  have hg₀_scalar : σ g₀ = α • LinearMap.id := hrig α hα_all
  have : Nontrivial V := Module.nontrivial_of_finrank_pos hd_pos
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
  let K_sc : Subgroup S :=
    { carrier := {s : S | ∃ c : ℂ, σ s = c • LinearMap.id}
      one_mem' := ⟨1, by ext v; simp⟩
      mul_mem' := fun {a b} ⟨ca, hca⟩ ⟨cb, hcb⟩ =>
        ⟨ca * cb, by
          ext v
          rw [map_mul, Module.End.mul_apply, hcb, hca, LinearMap.smul_apply, LinearMap.id_apply,
            LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.id_apply, mul_smul]⟩
      inv_mem' := fun {a} ⟨ca, hca⟩ => by
        have hca_ne0 : ca ≠ 0 := by
          intro h0; rw [h0, zero_smul] at hca
          have h1 : σ a (σ a⁻¹ v₀) = v₀ := σ.self_inv_apply a v₀
          rw [hca] at h1; simp at h1; exact hv₀ h1.symm
        refine ⟨ca⁻¹, ?_⟩
        ext v
        apply (σ.apply_bijective a).1
        rw [σ.self_inv_apply, hca]
        simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul,
          mul_inv_cancel₀ hca_ne0, one_smul] }
  have hK_sc_norm : K_sc.Normal :=
    ⟨fun s ⟨c, hc⟩ t => ⟨c, by
      ext v
      have h1 : σ (t * s * t⁻¹) v = σ t (σ s (σ t⁻¹ v)) := by
        simp only [map_mul, Module.End.mul_apply]
      rw [h1, hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul, σ.self_inv_apply]
      rfl⟩⟩
  have hK_sc_ne_bot : K_sc ≠ ⊥ := by
    intro hbot
    have hg0_mem : g₀ ∈ K_sc := ⟨α, hg₀_scalar⟩
    rw [hbot, Subgroup.mem_bot] at hg0_mem
    exact hg₀_ne1 hg0_mem
  have hK_sc_top : K_sc = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal K_sc hK_sc_norm).resolve_left hK_sc_ne_bot
  have hscalar_unique : ∀ {c₁ c₂ : ℂ}, c₁ • (LinearMap.id : V →ₗ[ℂ] V) = c₂ • LinearMap.id → c₁ = c₂ := by
    intro c₁ c₂ h
    have hv := congrArg (fun f : V →ₗ[ℂ] V => f v₀) h
    simp only [LinearMap.smul_apply, LinearMap.id_apply] at hv
    have hsub : (c₁ - c₂) • v₀ = 0 := by rw [sub_smul, hv, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv₀)
  let χ_hom : S →* ℂˣ :=
    { toFun := fun s =>
        let c := (hK_sc_top ▸ Subgroup.mem_top s : s ∈ K_sc).choose
        let hc : σ s = c • LinearMap.id := (hK_sc_top ▸ Subgroup.mem_top s : s ∈ K_sc).choose_spec
        let cinv := (hK_sc_top ▸ Subgroup.mem_top s⁻¹ : s⁻¹ ∈ K_sc).choose
        let hcinv : σ s⁻¹ = cinv • LinearMap.id := (hK_sc_top ▸ Subgroup.mem_top s⁻¹ : s⁻¹ ∈ K_sc).choose_spec
        ⟨c, cinv, hscalar_unique (by
            ext v
            have h1 := σ.self_inv_apply s v
            rw [hc, hcinv, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
              LinearMap.id_apply, smul_smul] at h1
            simp only [LinearMap.smul_apply, LinearMap.id_apply, one_smul]
            exact h1),
          hscalar_unique (by
            ext v
            have h1 := σ.inv_self_apply s v
            rw [hc, hcinv, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.smul_apply,
              LinearMap.id_apply, smul_smul] at h1
            simp only [LinearMap.smul_apply, LinearMap.id_apply, one_smul]
            exact h1)⟩
      map_one' := by
        ext; dsimp
        exact hscalar_unique (by
          rw [← (hK_sc_top ▸ Subgroup.mem_top (1 : S) : (1 : S) ∈ K_sc).choose_spec, map_one, one_smul]
          rfl)
      map_mul' := fun a b => by
        ext; dsimp
        exact hscalar_unique (by
          have ha := (hK_sc_top ▸ Subgroup.mem_top a : a ∈ K_sc).choose_spec
          have hb := (hK_sc_top ▸ Subgroup.mem_top b : b ∈ K_sc).choose_spec
          have hab := (hK_sc_top ▸ Subgroup.mem_top (a * b) : a * b ∈ K_sc).choose_spec
          ext v
          have h := congrArg (fun f : V →ₗ[ℂ] V => f v) (hab.symm.trans (map_mul σ a b))
          rw [Module.End.mul_apply, ha, hb] at h
          simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul] at h ⊢
          exact h) }
  have hker_ne_bot : χ_hom.ker ≠ ⊥ := by
    intro hbot
    have hinj : Function.Injective χ_hom := (MonoidHom.ker_eq_bot_iff χ_hom).mp hbot
    apply hnc
    refine ⟨⟨fun a b => hinj ?_⟩⟩
    rw [map_mul, map_mul, mul_comm]
  have hker_top : χ_hom.ker = ⊤ :=
    (IsSimpleGroup.eq_bot_or_eq_top_of_normal χ_hom.ker inferInstance).resolve_left hker_ne_bot
  intro s
  have hs1 : χ_hom s = 1 := MonoidHom.mem_ker.mp (hker_top ▸ Subgroup.mem_top s)
  have hc1 : (hK_sc_top ▸ Subgroup.mem_top s : s ∈ K_sc).choose = 1 := congrArg Units.val hs1
  rw [(hK_sc_top ▸ Subgroup.mem_top s : s ∈ K_sc).choose_spec, hc1, one_smul]

/-!
Section 5: Regular representation decomposition into irreducibles, character at `g₀ ≠ 1` is `0`,
and impossibility of `-(1 : ℂ) / p` being integral over `ℤ`.
-/

lemma list_map_sum_eq_fin_sum {α M : Type*} [AddCommMonoid M] (L : List α) (f : α → M) :
    (L.map f).sum = ∑ i : Fin L.length, f (L.get i) := by
  induction L with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.sum_cons, ih]
    exact (Fin.sum_univ_succ (fun i : Fin (tl.length + 1) => f ((hd :: tl).get i))).symm

lemma not_isIntegral_neg_inv_prime {p : ℕ} (hp : p.Prime) :
    ¬ IsIntegral ℤ (-(1 : ℂ) / (p : ℂ)) := by
  rintro ⟨P, hP_monic, hP_eval⟩
  let m := P.natDegree
  have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  change Polynomial.aeval (-(1 : ℂ) / (p : ℂ)) P = 0 at hP_eval
  by_cases hm0 : m = 0
  · have hP1 : P = 1 := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hm0]
      have hc0 : P.coeff 0 = 1 := by
        have hlc : P.coeff m = 1 := hP_monic.leadingCoeff
        rwa [hm0] at hlc
      rw [hc0]; simp
    rw [hP1] at hP_eval
    simp at hP_eval
  · have hmul0 : (p : ℂ) ^ m * Polynomial.aeval (-(1 : ℂ) / (p : ℂ)) P = 0 := by
      rw [hP_eval, mul_zero]
    rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum] at hmul0
    have hterm_eq : ∀ i ∈ Finset.range (m + 1),
        (p : ℂ) ^ m * (Polynomial.coeff P i • (-(1 : ℂ) / (p : ℂ)) ^ i) =
          ((Polynomial.coeff P i * (-1 : ℤ) ^ i * (p : ℤ) ^ (m - i) : ℤ) : ℂ) := by
      intro i hi
      have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsplit : (p : ℂ) ^ m = (p : ℂ) ^ (m - i) * (p : ℂ) ^ i := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [zsmul_eq_mul, div_pow, hsplit]
      have hpi_ne : (p : ℂ) ^ i ≠ 0 := pow_ne_zero i hp_ne0
      push_cast
      field_simp [hpi_ne]
    rw [Finset.sum_congr rfl hterm_eq] at hmul0
    rw [← Int.cast_sum] at hmul0
    have hsum_Z : (∑ i ∈ Finset.range (m + 1),
        Polynomial.coeff P i * (-1 : ℤ) ^ i * (p : ℤ) ^ (m - i)) = 0 :=
      Int.cast_eq_zero.mp hmul0
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one,
      show Polynomial.coeff P m = 1 from hP_monic.leadingCoeff, one_mul] at hsum_Z
    have hp_dvd_sum : (p : ℤ) ∣ ∑ i ∈ Finset.range m,
        Polynomial.coeff P i * (-1 : ℤ) ^ i * (p : ℤ) ^ (m - i) := by
      refine Finset.dvd_sum fun i hi => ?_
      have hlt : i < m := Finset.mem_range.mp hi
      exact dvd_mul_of_dvd_right (dvd_pow_self (p : ℤ) (by omega)) _
    have hp_dvd_neg1 : (p : ℤ) ∣ (-1 : ℤ) ^ m := by
      obtain ⟨k_z, hkz⟩ := hp_dvd_sum
      refine ⟨-k_z, ?_⟩
      linarith
    have hp_dvd_1 : (p : ℤ) ∣ 1 := by
      have hsq : ((-1 : ℤ) ^ m) * ((-1 : ℤ) ^ m) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      rw [← hsq]
      exact dvd_mul_of_dvd_left hp_dvd_neg1 _
    have hp_dvd_nat : p ∣ 1 := Int.ofNat_dvd.mp hp_dvd_1
    exact hp.not_dvd_one hp_dvd_nat

/-- Left regular representation of `S` on `S → ℂ`. -/
def regRep (S : Type*) [Group S] : Representation ℂ S (S → ℂ) where
  toFun s :=
    { toFun := fun f t => f (s⁻¹ * t)
      map_add' := fun f₁ f₂ => by ext t; simp
      map_smul' := fun c f => by ext t; simp }
  map_one' := by ext f t; simp
  map_mul' a b := by ext f t; simp [mul_assoc]

lemma regRep_char_of_ne_one {S : Type*} [Group S] [Fintype S] {g₀ : S} (hg₀ : g₀ ≠ 1) :
    (regRep S).character g₀ = 0 := by
  classical
  unfold Representation.character
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ S)]
  simp only [Matrix.trace, Matrix.diag]
  refine Finset.sum_eq_zero fun t _ => ?_
  simp only [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
  change (Pi.single t (1 : ℂ) : S → ℂ) (g₀⁻¹ * t) = 0
  have hne : g₀⁻¹ * t ≠ t := by
    intro h
    have h1 : g₀⁻¹ = 1 := mul_right_cancel (h.trans (one_mul t).symm)
    exact hg₀ (inv_eq_one.mp h1)
  exact Pi.single_eq_of_ne hne 1

/-- Frobenius reciprocity / Yoneda `IntertwiningMap (regRep S) σ ≃ₗ[ℂ] V`. -/
def regRepIntertwiningEquiv {S V : Type*} [Group S] [Fintype S] [DecidableEq S]
    [AddCommMonoid V] [Module ℂ V] (σ : Representation ℂ S V) :
    IntertwiningMap (regRep S) σ ≃ₗ[ℂ] V where
  toFun φ := φ (Pi.single 1 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v :=
    { toFun := fun f => ∑ s : S, f s • σ s v
      map_add' := fun f₁ f₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by simp [Finset.smul_sum, mul_smul]
      isIntertwining' := fun g => by
        apply LinearMap.ext
        intro f
        change (∑ s : S, f (g⁻¹ * s) • σ s v) = σ g (∑ s : S, f s • σ s v)
        rw [map_sum]
        let mulG : S ≃ S := Equiv.mulLeft g
        rw [← Equiv.sum_comp mulG]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp [mulG]
        rw [inv_mul_cancel_left, map_smul]
        change f s • (σ (g * s)) v = f s • (σ g * σ s) v
        rw [map_mul] }
  left_inv φ := by
    apply IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    change (∑ s : S, f s • σ s (φ (Pi.single 1 1))) = φ f
    have hf_decomp : f = ∑ s : S, f s • (regRep S s (Pi.single 1 1)) := by
      ext t
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      change f t = ∑ s : S, f s * ((Pi.single (1 : S) (1 : ℂ) : S → ℂ) (s⁻¹ * t))
      rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hst
        have hne1 : s⁻¹ * t ≠ 1 := fun h => hst (inv_mul_eq_one.mp h)
        rw [Pi.single_eq_of_ne hne1, mul_zero]
      · intro ht; exact absurd (Finset.mem_univ t) ht
    conv_rhs => rw [hf_decomp]
    rw [map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, IntertwiningMap.isIntertwining]
  right_inv v := by
    dsimp
    rw [Finset.sum_eq_single 1]
    · simp
    · intro s _ hs1; rw [Pi.single_eq_of_ne hs1, zero_smul]
    · intro h1; exact absurd (Finset.mem_univ 1) h1

lemma finrank_zero_of_subsingleton' {M : Type*} [AddCommMonoid M] [Module ℂ M] [Subsingleton M] :
    Module.finrank ℂ M = 0 := by
  let e : M ≃ₗ[ℂ] (Fin 0 → ℂ) :=
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => 0
      map_add' := fun _ _ => by ext i; exact i.elim0
      map_smul' := fun _ _ => by ext i; exact i.elim0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => by ext i; exact i.elim0 }
  rw [e.finrank_eq, Module.finrank_fin_fun]

lemma finrank_prod_intertwining {G W₁ W₂ V : Type*} [Group G]
    [AddCommMonoid W₁] [Module ℂ W₁] [Module.Finite ℂ W₁]
    [AddCommMonoid W₂] [Module ℂ W₂] [Module.Finite ℂ W₂]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ₁ : Representation ℂ G W₁) (ρ₂ : Representation ℂ G W₂) (σ : Representation ℂ G V) :
    Module.finrank ℂ (IntertwiningMap ρ₁ σ × IntertwiningMap ρ₂ σ) =
      Module.finrank ℂ (IntertwiningMap ρ₁ σ) + Module.finrank ℂ (IntertwiningMap ρ₂ σ) := by
  -- Note `W₁ →ₗ[ℂ] V` and `W₂ →ₗ[ℂ] V` are finite-dimensional `ℂ`-vector spaces (`AddCommGroup` from `V`)!
  let f₁ : IntertwiningMap ρ₁ σ →ₗ[ℂ] (W₁ →ₗ[ℂ] V) :=
    { toFun := IntertwiningMap.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let f₂ : IntertwiningMap ρ₂ σ →ₗ[ℂ] (W₂ →ₗ[ℂ] V) :=
    { toFun := IntertwiningMap.toLinearMap, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let e₁ : IntertwiningMap ρ₁ σ ≃ₗ[ℂ] LinearMap.range f₁ :=
    LinearEquiv.ofInjective f₁ (IntertwiningMap.toLinearMap_injective ρ₁ σ)
  let e₂ : IntertwiningMap ρ₂ σ ≃ₗ[ℂ] LinearMap.range f₂ :=
    LinearEquiv.ofInjective f₂ (IntertwiningMap.toLinearMap_injective ρ₂ σ)
  let eProd : (IntertwiningMap ρ₁ σ × IntertwiningMap ρ₂ σ) ≃ₗ[ℂ]
      (LinearMap.range f₁ × LinearMap.range f₂) := e₁.prodCongr e₂
  -- Embed `W₁ →ₗ[ℂ] V` into `Fin n₁ → V` using a finite generating family of `W₁`!
  obtain ⟨s₁, hs₁⟩ := ‹Module.Finite ℂ W₁›
  let ev₁ : (W₁ →ₗ[ℂ] V) →ₗ[ℂ] (s₁ → V) :=
    { toFun := fun g x => g x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev₁ : Function.Injective ev₁ := by
    intro g₁ g₂ h
    apply LinearMap.ext; intro w
    have hw : w ∈ Submodule.span ℂ (s₁ : Set W₁) := hs₁ ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ => g₁ w = g₂ w)
      (fun x hx => congrFun h ⟨x, hx⟩) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun c a _ ha => by rw [map_smul, map_smul, ha]) hw
  let _ : FiniteDimensional ℂ (W₁ →ₗ[ℂ] V) := FiniteDimensional.of_injective ev₁ hev₁
  obtain ⟨s₂, hs₂⟩ := ‹Module.Finite ℂ W₂›
  let ev₂ : (W₂ →ₗ[ℂ] V) →ₗ[ℂ] (s₂ → V) :=
    { toFun := fun g x => g x.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hev₂ : Function.Injective ev₂ := by
    intro g₁ g₂ h
    apply LinearMap.ext; intro w
    have hw : w ∈ Submodule.span ℂ (s₂ : Set W₂) := hs₂ ▸ Submodule.mem_top
    refine Submodule.span_induction (p := fun w _ => g₁ w = g₂ w)
      (fun x hx => congrFun h ⟨x, hx⟩) (by simp)
      (fun a b _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun c a _ ha => by rw [map_smul, map_smul, ha]) hw
  let _ : FiniteDimensional ℂ (W₂ →ₗ[ℂ] V) := FiniteDimensional.of_injective ev₂ hev₂
  rw [eProd.finrank_eq, Module.finrank_prod, ← e₁.finrank_eq, ← e₂.finrank_eq]

lemma intertwining_prod_left_equiv {G V₁ V₂ W : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    [AddCommMonoid W] [Module ℂ W]
    (ρ₁ : Representation ℂ G V₁) (ρ₂ : Representation ℂ G V₂) (σ : Representation ℂ G W) :
    Nonempty (IntertwiningMap (ρ₁.prod ρ₂) σ ≃ₗ[ℂ] IntertwiningMap ρ₁ σ × IntertwiningMap ρ₂ σ) := by
  refine ⟨{
    toFun := fun φ =>
      ( { toFun := fun v₁ => φ (v₁, 0)
          map_add' := fun a b => by
            have h : (a + b, (0 : V₂)) = (a, 0) + (b, 0) := by simp
            rw [h, map_add]
          map_smul' := fun c a => by
            have h : (c • a, (0 : V₂)) = c • (a, (0 : V₂)) := by simp
            dsimp; rw [h, map_smul]
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro v₁
            simpa [Representation.prod] using LinearMap.congr_fun (φ.isIntertwining' g) (v₁, (0 : V₂)) },
        { toFun := fun v₂ => φ (0, v₂)
          map_add' := fun a b => by
            have h : ((0 : V₁), a + b) = (0, a) + (0, b) := by simp
            rw [h, map_add]
          map_smul' := fun c a => by
            have h : ((0 : V₁), c • a) = c • ((0 : V₁), a) := by simp
            dsimp; rw [h, map_smul]
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro v₂
            simpa [Representation.prod] using LinearMap.congr_fun (φ.isIntertwining' g) ((0 : V₁), v₂) } )
    map_add' := fun _ _ => rfl
    map_smul' := fun _ _ => rfl
    invFun := fun p =>
      { toFun := fun x => p.1 x.1 + p.2 x.2
        map_add' := fun x y => by simp [add_add_add_comm]
        map_smul' := fun c x => by simp [smul_add]
        isIntertwining' := fun g => by
          apply LinearMap.ext; rintro ⟨x₁, x₂⟩
          change p.1 (ρ₁ g x₁) + p.2 (ρ₂ g x₂) = σ g (p.1 x₁ + p.2 x₂)
          have h1 : p.1 (ρ₁ g x₁) = σ g (p.1 x₁) := LinearMap.congr_fun (p.1.isIntertwining' g) x₁
          have h2 : p.2 (ρ₂ g x₂) = σ g (p.2 x₂) := LinearMap.congr_fun (p.2.isIntertwining' g) x₂
          rw [h1, h2, map_add] }
    left_inv := fun φ => by
      apply IntertwiningMap.ext; apply LinearMap.ext; rintro ⟨v₁, v₂⟩
      change φ (v₁, 0) + φ (0, v₂) = φ (v₁, v₂)
      have hsplit : (v₁, v₂) = (v₁, (0 : V₂)) + ((0 : V₁), v₂) := by simp
      conv_rhs => rw [hsplit, map_add]
    right_inv := fun ⟨p₁, p₂⟩ => by
      apply Prod.ext
      · apply IntertwiningMap.ext; apply LinearMap.ext; intro v₁; simp
      · apply IntertwiningMap.ext; apply LinearMap.ext; intro v₂; simp }⟩

def intertwining_congr_left {G V₁ V₂ W : Type*} [Group G]
    [AddCommMonoid V₁] [Module ℂ V₁] [AddCommMonoid V₂] [Module ℂ V₂]
    [AddCommMonoid W] [Module ℂ W]
    {ρ₁ : Representation ℂ G V₁} {ρ₂ : Representation ℂ G V₂}
    (e : ρ₁.Equiv ρ₂) (σ : Representation ℂ G W) :
    IntertwiningMap ρ₁ σ ≃ₗ[ℂ] IntertwiningMap ρ₂ σ where
  toFun φ :=
    { toFun := fun v₂ => φ (e.symm v₂)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v₂; dsimp
        have h1 : e.symm (ρ₂ g v₂) = ρ₁ g (e.symm v₂) :=
          LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) v₂
        have h2 : φ (ρ₁ g (e.symm v₂)) = σ g (φ (e.symm v₂)) :=
          LinearMap.congr_fun (φ.isIntertwining' g) (e.symm v₂)
        rw [h1, h2] }
  map_add' _ _ := rfl
  map_smul' := fun _ _ => rfl
  invFun ψ :=
    { toFun := fun v₁ => ψ (e v₁)
      map_add' := fun a b => by simp
      map_smul' := fun c a => by simp
      isIntertwining' := fun g => by
        apply LinearMap.ext; intro v₁; dsimp
        have h1 : e (ρ₁ g v₁) = ρ₂ g (e v₁) :=
          LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v₁
        have h2 : ψ (ρ₂ g (e v₁)) = σ g (ψ (e v₁)) :=
          LinearMap.congr_fun (ψ.isIntertwining' g) (e v₁)
        rw [h1, h2] }
  left_inv φ := by apply IntertwiningMap.ext; apply LinearMap.ext; intro v₁; simp
  right_inv ψ := by apply IntertwiningMap.ext; apply LinearMap.ext; intro v₂; simp

lemma decompose_into_irreducibles {S : Type*} [Group S] [Fintype S] (n : ℕ) :
    ∀ (W : Subrepresentation (regRep S)), Module.finrank ℂ W.toSubmodule = n →
      ∃ L : List { U : Subrepresentation (regRep S) // IsIrreducible U.toRepresentation },
        (∀ g : S, W.toRepresentation.character g =
          (L.map fun U => U.1.toRepresentation.character g).sum) ∧
        (∀ (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
          (σ : Representation ℂ S V),
          Module.finrank ℂ (IntertwiningMap W.toRepresentation σ) =
            (L.map fun U => Module.finrank ℂ (IntertwiningMap U.1.toRepresentation σ)).sum) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro W hdim
    by_cases hn0 : n = 0
    · subst hn0
      have : Subsingleton W.toSubmodule := subsingleton_of_finrank_eq_zero hdim
      refine ⟨[], fun g => ?_, fun V _ _ _ σ => ?_⟩
      · simp [Representation.character, trace_eq_zero_of_subsingleton]
      · have : Subsingleton (IntertwiningMap W.toRepresentation σ) :=
          ⟨fun f₁ f₂ => by
            apply IntertwiningMap.ext; apply LinearMap.ext; intro x
            rw [Subsingleton.elim x 0, map_zero, map_zero]⟩
        simp [finrank_zero_of_subsingleton']
    · have hn_pos : 0 < Module.finrank ℂ W.toSubmodule := by omega
      have : Nontrivial W.toSubmodule := Module.nontrivial_of_finrank_pos hn_pos
      by_cases hirr : IsIrreducible W.toRepresentation
      · refine ⟨[⟨W, hirr⟩], fun g => by simp, fun V _ _ _ σ => by simp⟩
      · have hnot_simple : ¬ IsSimpleOrder (Subrepresentation W.toRepresentation) := hirr
        rw [isSimpleOrder_iff] at hnot_simple
        have hbot_ne_top : (⊥ : Subrepresentation W.toRepresentation) ≠ ⊤ := by
          intro hbt
          obtain ⟨v, hv⟩ := exists_ne (0 : W.toSubmodule)
          have hmem : v ∈ (⊤ : Subrepresentation W.toRepresentation) := trivial
          rw [← hbt] at hmem; exact hv hmem
        have hex_sub : ∃ A₁ : Subrepresentation W.toRepresentation, A₁ ≠ ⊥ ∧ A₁ ≠ ⊤ := by
          by_contra! hall
          exact hnot_simple ⟨⟨⟨⊥, ⊤, hbot_ne_top⟩⟩, fun a => by
            by_cases hb : a = ⊥
            · exact Or.inl hb
            · exact Or.inr (hall a hb)⟩
        obtain ⟨A₁, hA₁_ne_bot, hA₁_ne_top⟩ := hex_sub
        have : NeZero (Nat.card S : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
        obtain ⟨A₂, hc⟩ := ComplementedLattice.exists_isCompl A₁
        let liftSub (A : Subrepresentation W.toRepresentation) : Subrepresentation (regRep S) :=
          { toSubmodule := A.toSubmodule.map W.toSubmodule.subtype
            apply_mem_toSubmodule := fun g v hv => by
              obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hv
              exact ⟨W.toRepresentation g u, A.apply_mem_toSubmodule g hu, rfl⟩ }
        have hlift_equiv : ∀ A : Subrepresentation W.toRepresentation,
            Nonempty (A.toRepresentation.Equiv (liftSub A).toRepresentation) := by
          intro A
          let leq : A.toSubmodule ≃ₗ[ℂ] (liftSub A).toSubmodule :=
            A.toSubmodule.equivMapOfInjective W.toSubmodule.subtype Subtype.val_injective
          refine ⟨Representation.Equiv.mk leq (fun g => ?_)⟩
          apply LinearMap.ext; intro u; rfl
        let U₁ := liftSub A₁
        let U₂ := liftSub A₂
        obtain ⟨e₁⟩ := hlift_equiv A₁
        obtain ⟨e₂⟩ := hlift_equiv A₂
        have hd1_eq : Module.finrank ℂ U₁.toSubmodule = Module.finrank ℂ A₁.toSubmodule :=
          e₁.toLinearEquiv.symm.finrank_eq
        have hd2_eq : Module.finrank ℂ U₂.toSubmodule = Module.finrank ℂ A₂.toSubmodule :=
          e₂.toLinearEquiv.symm.finrank_eq
        have hsum_dim := subrep_isCompl_finrank_add hc
        have hd1_pos : 0 < Module.finrank ℂ A₁.toSubmodule := by
          by_contra hd0
          have hsub : Subsingleton A₁.toSubmodule := subsingleton_of_finrank_eq_zero (by omega)
          apply hA₁_ne_bot; ext x; constructor
          · intro hx; exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A₁.toSubmodule) 0))
          · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact A₁.toSubmodule.zero_mem
        have hd2_pos : 0 < Module.finrank ℂ A₂.toSubmodule := by
          by_contra hd0
          have hsub : Subsingleton A₂.toSubmodule := subsingleton_of_finrank_eq_zero (by omega)
          have hA2_bot : A₂ = ⊥ := by
            ext x; constructor
            · intro hx; exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A₂.toSubmodule) 0))
            · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact A₂.toSubmodule.zero_mem
          have hsup := hc.codisjoint.eq_top
          rw [hA2_bot, sup_bot_eq] at hsup
          exact hA₁_ne_top hsup
        obtain ⟨L₁, hchar₁, hint₁⟩ := ih (Module.finrank ℂ U₁.toSubmodule) (by omega) U₁ rfl
        obtain ⟨L₂, hchar₂, hint₂⟩ := ih (Module.finrank ℂ U₂.toSubmodule) (by omega) U₂ rfl
        refine ⟨L₁ ++ L₂, fun g => ?_, fun V _ _ _ σ => ?_⟩
        · rw [List.map_append, List.sum_append, ← hchar₁ g, ← hchar₂ g,
            subrep_isCompl_char_add hc g]
          congr 1
          · unfold Representation.character
            let b := Module.finBasis ℂ U₁.toSubmodule
            let b' := b.map e₁.toLinearEquiv.symm
            rw [LinearMap.trace_eq_matrix_trace ℂ b', LinearMap.trace_eq_matrix_trace ℂ b]
            congr 1; ext i j
            simp only [LinearMap.toMatrix_apply, b', Module.Basis.map_apply, Module.Basis.map_repr,
              LinearEquiv.symm_symm, LinearEquiv.trans_apply]
            have h1 : e₁ (A₁.toRepresentation g (e₁.symm (b j))) =
                U₁.toRepresentation g (e₁ (e₁.symm (b j))) :=
              LinearMap.congr_fun (e₁.toIntertwiningMap.isIntertwining' g) (e₁.symm (b j))
            change (b.repr (e₁ (A₁.toRepresentation g (e₁.symm (b j))))) i =
              (b.repr (U₁.toRepresentation g (b j))) i
            rw [h1]
            have h2 : e₁ (e₁.symm (b j)) = b j := e₁.toLinearEquiv.apply_symm_apply _
            rw [h2]
          · unfold Representation.character
            let b := Module.finBasis ℂ U₂.toSubmodule
            let b' := b.map e₂.toLinearEquiv.symm
            rw [LinearMap.trace_eq_matrix_trace ℂ b', LinearMap.trace_eq_matrix_trace ℂ b]
            congr 1; ext i j
            simp only [LinearMap.toMatrix_apply, b', Module.Basis.map_apply, Module.Basis.map_repr,
              LinearEquiv.symm_symm, LinearEquiv.trans_apply]
            have h1 : e₂ (A₂.toRepresentation g (e₂.symm (b j))) =
                U₂.toRepresentation g (e₂ (e₂.symm (b j))) :=
              LinearMap.congr_fun (e₂.toIntertwiningMap.isIntertwining' g) (e₂.symm (b j))
            change (b.repr (e₂ (A₂.toRepresentation g (e₂.symm (b j))))) i =
              (b.repr (U₂.toRepresentation g (b j))) i
            rw [h1]
            have h2 : e₂ (e₂.symm (b j)) = b j := e₂.toLinearEquiv.apply_symm_apply _
            rw [h2]
        · obtain ⟨eW⟩ := subrep_prod_equiv hc
          obtain ⟨eProd⟩ := intertwining_prod_left_equiv A₁.toRepresentation A₂.toRepresentation σ
          have hfrW : Module.finrank ℂ (IntertwiningMap W.toRepresentation σ) =
              Module.finrank ℂ (IntertwiningMap A₁.toRepresentation σ) +
              Module.finrank ℂ (IntertwiningMap A₂.toRepresentation σ) := by
            rw [← (intertwining_congr_left eW σ).finrank_eq, eProd.finrank_eq,
              finrank_prod_intertwining A₁.toRepresentation A₂.toRepresentation σ]
          rw [List.map_append, List.sum_append, ← hint₁ V σ, ← hint₂ V σ, hfrW,
            (intertwining_congr_left e₁ σ).finrank_eq, (intertwining_congr_left e₂ σ).finrank_eq]

/-- **Burnside's $p^a q^b$ Theorem for nonabelian simple groups**: no finite nonabelian simple
group has at most two distinct prime divisors. -/
theorem no_simple_two_primes (S : Type*) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S)
    (h2p : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S → p = q ∨ p = r ∨ q = r) :
    False := by
  classical
  let _ : Fintype S := Fintype.ofFinite S
  obtain ⟨p, r, g₀, hp, _hr_ge1, hg₀_ne1, hCls_pr⟩ := exists_conjClass_prime_pow hnc h2p
  let topSub : Subrepresentation (regRep S) := ⊤
  let eTop : topSub.toRepresentation.Equiv (regRep S) :=
    Representation.Equiv.mk Submodule.topEquiv (fun _ => by apply LinearMap.ext; intro _; rfl)
  obtain ⟨L, hL_char, hL_int⟩ :=
    decompose_into_irreducibles (Module.finrank ℂ topSub.toSubmodule) topSub rfl
  let IrrSub := { U : Subrepresentation (regRep S) // IsIrreducible U.toRepresentation }
  let rel : Setoid IrrSub :=
    { r := fun U₁ U₂ => Nonempty (U₁.1.toRepresentation.Equiv U₂.1.toRepresentation)
      iseqv :=
        { refl := fun U => ⟨Representation.Equiv.mk (LinearEquiv.refl ℂ _) (fun _ => rfl)⟩
          symm := fun ⟨e⟩ => ⟨e.symm⟩
          trans := fun ⟨e₁⟩ ⟨e₂⟩ => ⟨e₁.trans e₂⟩ } }
  let oneFn : S → ℂ := fun _ => 1
  have honeFn_ne0 : oneFn ≠ 0 := fun h => one_ne_zero (congrFun h 1)
  let W_triv : Subrepresentation (regRep S) :=
    { toSubmodule := Submodule.span ℂ ({oneFn} : Set (S → ℂ))
      apply_mem_toSubmodule := fun g v hv => by
        obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
        have hfix : regRep S g (c • oneFn) = c • oneFn := by ext t; simp [regRep, oneFn]
        rw [hfix]; exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩ }
  have hW_triv_dim1 : Module.finrank ℂ W_triv.toSubmodule = 1 :=
    finrank_span_singleton honeFn_ne0
  have hW_triv_irr : IsIrreducible W_triv.toRepresentation := by
    change IsSimpleOrder (Subrepresentation W_triv.toRepresentation)
    rw [isSimpleOrder_iff]
    refine ⟨⟨⟨⊥, ⊤, ?_⟩⟩, fun A => ?_⟩
    · intro hbt
      have hm : (⟨oneFn, Submodule.mem_span_singleton_self oneFn⟩ : W_triv.toSubmodule) ∈
          (⊤ : Subrepresentation W_triv.toRepresentation) := trivial
      rw [← hbt] at hm
      exact honeFn_ne0 (congrArg Subtype.val hm)
    · by_cases hd0 : Module.finrank ℂ A.toSubmodule = 0
      · left
        have hsub : Subsingleton A.toSubmodule := subsingleton_of_finrank_eq_zero hd0
        ext x; constructor
        · intro hx; exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : A.toSubmodule) 0))
        · intro hx; rw [(Submodule.mem_bot ℂ).mp hx]; exact A.toSubmodule.zero_mem
      · right
        have hle : Module.finrank ℂ A.toSubmodule ≤ Module.finrank ℂ W_triv.toSubmodule :=
          Submodule.finrank_le A.toSubmodule
        have hd1 : Module.finrank ℂ A.toSubmodule = 1 := by omega
        have htop_sub : A.toSubmodule = ⊤ :=
          Submodule.eq_top_of_finrank_eq (hd1.trans hW_triv_dim1.symm)
        ext x; constructor
        · intro _; trivial
        · intro _; exact htop_sub.symm ▸ Submodule.mem_top
  have hW_triv_id : ∀ s : S, W_triv.toRepresentation s = LinearMap.id := by
    intro s
    apply LinearMap.ext
    rintro ⟨v, hv⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv
    apply Subtype.ext; ext t; simp [Subrepresentation.toRepresentation, regRep, oneFn]
  have hW_triv_char : ∀ s : S, W_triv.toRepresentation.character s = 1 := by
    intro s
    rw [Representation.character, hW_triv_id s, LinearMap.trace_id, hW_triv_dim1, Nat.cast_one]
  let U₀ : IrrSub := ⟨W_triv, hW_triv_irr⟩
  let c₀ : Quotient rel := Quotient.mk rel U₀
  let clsOf (i : Fin L.length) : Quotient rel := Quotient.mk rel (L.get i)
  have hfiber_card : ∀ U : IrrSub,
      (Finset.univ.filter fun i : Fin L.length => clsOf i = Quotient.mk rel U).card =
        Module.finrank ℂ U.1.toSubmodule := by
    intro U
    have : IsIrreducible U.1.toRepresentation := U.2
    have hint_eq := hL_int U.1.toSubmodule U.1.toRepresentation
    have hlhs : Module.finrank ℂ (IntertwiningMap topSub.toRepresentation U.1.toRepresentation) =
        Module.finrank ℂ U.1.toSubmodule := by
      rw [(intertwining_congr_left eTop U.1.toRepresentation).finrank_eq,
        (regRepIntertwiningEquiv U.1.toRepresentation).finrank_eq]
    rw [hlhs, list_map_sum_eq_fin_sum] at hint_eq
    rw [hint_eq]
    have hterm_01 : ∀ i : Fin L.length,
        Module.finrank ℂ (IntertwiningMap (L.get i).1.toRepresentation U.1.toRepresentation) =
          if clsOf i = Quotient.mk rel U then 1 else 0 := by
      intro i
      have : IsIrreducible (L.get i).1.toRepresentation := (L.get i).2
      by_cases heq : clsOf i = Quotient.mk rel U
      · rw [if_pos heq]
        obtain ⟨e_iU⟩ : Nonempty ((L.get i).1.toRepresentation.Equiv U.1.toRepresentation) :=
          Quotient.exact heq
        rw [(intertwining_congr_left e_iU U.1.toRepresentation).finrank_eq,
          IsIrreducible.finrank_intertwiningMap_self]
      · rw [if_neg heq]
        have : IsEmpty ((L.get i).1.toRepresentation.Equiv U.1.toRepresentation) :=
          ⟨fun e => heq (Quotient.sound ⟨e⟩)⟩
        exact finrank_zero_of_subsingleton'
    simp_rw [hterm_01]
    simp [Finset.sum_boole]
  let S_cls : Finset (Quotient rel) := Finset.univ.image clsOf
  have hc₀_mem : c₀ ∈ S_cls := by
    have hcard1 : (Finset.univ.filter fun i : Fin L.length => clsOf i = c₀).card = 1 :=
      (hfiber_card U₀).trans hW_triv_dim1
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun i => clsOf i = c₀).card)
    exact Finset.mem_image.mpr ⟨i₀, Finset.mem_univ i₀, (Finset.mem_filter.mp hi₀).2⟩
  have hsum_zero : ∑ c ∈ S_cls,
      (Module.finrank ℂ (Quotient.out c).1.toSubmodule : ℂ) *
        (Quotient.out c).1.toRepresentation.character g₀ = 0 := by
    have h0 : topSub.toRepresentation.character g₀ = 0 :=
      (congrFun (Representation.char_iso eTop) g₀).trans (regRep_char_of_ne_one hg₀_ne1)
    rw [hL_char g₀, list_map_sum_eq_fin_sum] at h0
    rw [← Finset.sum_fiberwise_of_maps_to (g := clsOf)
      (fun i _ => Finset.mem_image_of_mem clsOf (Finset.mem_univ i))] at h0
    rw [← h0]
    refine Finset.sum_congr rfl fun c _ => ?_
    let U_c : IrrSub := Quotient.out c
    have hU_c_eq : Quotient.mk rel U_c = c := Quotient.out_eq c
    have hcongr : ∑ i ∈ Finset.univ.filter (fun i => clsOf i = c),
        (L.get i).1.toRepresentation.character g₀ =
          ∑ _i ∈ Finset.univ.filter (fun i => clsOf i = c),
            U_c.1.toRepresentation.character g₀ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have heq_c : clsOf i = Quotient.mk rel U_c := (Finset.mem_filter.mp hi).2.trans hU_c_eq.symm
      obtain ⟨e_i⟩ := Quotient.exact heq_c
      exact congrFun (Representation.char_iso e_i) g₀
    rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    have hcard_c : (Finset.univ.filter fun i => clsOf i = c).card =
        Module.finrank ℂ U_c.1.toSubmodule := by
      conv_lhs => rw [← hU_c_eq]
      exact hfiber_card U_c
    rw [hcard_c]
  rw [← Finset.add_sum_erase S_cls _ hc₀_mem] at hsum_zero
  have hc₀_term : (Module.finrank ℂ (Quotient.out c₀).1.toSubmodule : ℂ) *
      (Quotient.out c₀).1.toRepresentation.character g₀ = 1 := by
    obtain ⟨e₀⟩ : Nonempty ((Quotient.out c₀).1.toRepresentation.Equiv U₀.1.toRepresentation) :=
      Quotient.exact (Quotient.out_eq c₀)
    have hdim_eq : Module.finrank ℂ (Quotient.out c₀).1.toSubmodule = 1 :=
      e₀.toLinearEquiv.finrank_eq.trans hW_triv_dim1
    have hch_eq : (Quotient.out c₀).1.toRepresentation.character g₀ = 1 :=
      (congrFun (Representation.char_iso e₀) g₀).trans (hW_triv_char g₀)
    rw [hdim_eq, hch_eq, Nat.cast_one, mul_one]
  rw [hc₀_term] at hsum_zero
  by_cases hex : ∃ c ∈ S_cls.erase c₀,
      (Quotient.out c).1.toRepresentation.character g₀ ≠ 0 ∧
      ¬ (p ∣ Module.finrank ℂ (Quotient.out c).1.toSubmodule)
  · obtain ⟨c, hc_mem, hch_ne0, hnot_dvd⟩ := hex
    have hc_ne_c0 : c ≠ c₀ := (Finset.mem_erase.mp hc_mem).1
    let U_c : IrrSub := Quotient.out c
    have : IsIrreducible U_c.1.toRepresentation := U_c.2
    have htriv_all : ∀ s : S, U_c.1.toRepresentation s = LinearMap.id :=
      isTrivial_of_coprime_conjClass hnc hg₀_ne1 hp hCls_pr U_c.1.toRepresentation hnot_dvd hch_ne0
    have hdim_Uc : Module.finrank ℂ U_c.1.toSubmodule = 1 := by
      have hnot_sub : ¬ Subsingleton U_c.1.toSubmodule := by
        intro hsub
        rw [Representation.character, trace_eq_zero_of_subsingleton] at hch_ne0
        exact hch_ne0 rfl
      have : Nontrivial U_c.1.toSubmodule := not_subsingleton_iff_nontrivial.mp hnot_sub
      obtain ⟨u₀, hu₀⟩ := exists_ne (0 : U_c.1.toSubmodule)
      let L_u : Subrepresentation U_c.1.toRepresentation :=
        { toSubmodule := Submodule.span ℂ ({u₀} : Set U_c.1.toSubmodule)
          apply_mem_toSubmodule := fun g v hv => by rw [htriv_all g]; exact hv }
      have hLu_ne_bot : L_u ≠ ⊥ := by
        intro hb
        have hm : u₀ ∈ L_u := Submodule.mem_span_singleton_self u₀
        rw [hb] at hm
        exact hu₀ hm
      have hLu_top : L_u = ⊤ := (eq_bot_or_eq_top L_u).resolve_left hLu_ne_bot
      have hsub_top : Submodule.span ℂ ({u₀} : Set U_c.1.toSubmodule) = ⊤ :=
        congrArg Subrepresentation.toSubmodule hLu_top
      rw [← finrank_top ℂ U_c.1.toSubmodule, ← hsub_top, finrank_span_singleton hu₀]
    let linEq : U_c.1.toSubmodule ≃ₗ[ℂ] U₀.1.toSubmodule :=
      LinearEquiv.ofFinrankEq U_c.1.toSubmodule U₀.1.toSubmodule (hdim_Uc.trans hW_triv_dim1.symm)
    have heq_rep : Nonempty (U_c.1.toRepresentation.Equiv U₀.1.toRepresentation) :=
      ⟨Representation.Equiv.mk linEq (fun s => by
        apply LinearMap.ext; intro v
        dsimp
        rw [htriv_all s, hW_triv_id s]; rfl)⟩
    have hc_eq : c = c₀ := (Quotient.out_eq c).symm.trans (Quotient.sound heq_rep)
    exact hc_ne_c0 hc_eq
  · have hall : ∀ c : {x // x ∈ S_cls.erase c₀},
        ∃ z_c : ℂ, IsIntegral ℤ z_c ∧
          (Module.finrank ℂ (Quotient.out c.1).1.toSubmodule : ℂ) *
            (Quotient.out c.1).1.toRepresentation.character g₀ = (p : ℂ) * z_c := by
      intro ⟨c, hc⟩
      by_cases hch0 : (Quotient.out c).1.toRepresentation.character g₀ = 0
      · exact ⟨0, isIntegral_zero, by rw [hch0, mul_zero, mul_zero]⟩
      · have hdvd_p : p ∣ Module.finrank ℂ (Quotient.out c).1.toSubmodule := by
          by_contra hnd
          exact hex ⟨c, hc, hch0, hnd⟩
        obtain ⟨k_d, hkd⟩ := hdvd_p
        refine ⟨(k_d : ℂ) * (Quotient.out c).1.toRepresentation.character g₀,
          IsIntegral.mul (isIntegral_intCast (k_d : ℤ)) (isIntegral_character _ g₀), ?_⟩
        rw [hkd, Nat.cast_mul, mul_assoc]
    choose z_fn hz_int hz_eq using hall
    have hsum_p : ∑ c ∈ S_cls.erase c₀,
        (Module.finrank ℂ (Quotient.out c).1.toSubmodule : ℂ) *
          (Quotient.out c).1.toRepresentation.character g₀ =
        (p : ℂ) * ∑ c : {x // x ∈ S_cls.erase c₀}, z_fn c := by
      rw [← Finset.sum_attach (S_cls.erase c₀), Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => hz_eq c
    rw [hsum_p] at hsum_zero
    have hp_ne0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    have hneg_inv : -(1 : ℂ) / (p : ℂ) = ∑ c : {x // x ∈ S_cls.erase c₀}, z_fn c := by
      apply mul_left_cancel₀ hp_ne0
      rw [mul_div_cancel₀ _ hp_ne0]
      exact add_eq_zero_iff_neg_eq.mp hsum_zero
    have hint_sum : IsIntegral ℤ (∑ c : {x // x ∈ S_cls.erase c₀}, z_fn c) :=
      (integralClosure ℤ ℂ).sum_mem fun c _ => hz_int c
    rw [← hneg_inv] at hint_sum
    exact not_isIntegral_neg_inv_prime hp hint_sum

end OMA.BurnsidePaQb

namespace OMA.TwoPrimeSolvability

universe u

/-- Induct on group order using the simple-group form of Burnside's theorem. -/
theorem solvable_of_two_prime_divisors
    (simpleObstruction : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S →
      (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
        p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S →
        p = q ∨ p = r ∨ q = r) → False)
    (G : Type u) [Group G] [Finite G]
    (support : ∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
      p ∣ Nat.card G → q ∣ Nat.card G → r ∣ Nat.card G →
      p = q ∨ p = r ∨ q = r) : Group.IsSolvable G := by
  classical
  let claim (n : ℕ) : Prop :=
    ∀ (K : Type u) [Group K] [Finite K], Nat.card K = n →
      (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
        p ∣ n → q ∣ n → r ∣ n → p = q ∨ p = r ∨ q = r) → Group.IsSolvable K
  have step (n : ℕ) : claim n := by
    induction n using Nat.strong_induction_on with
    | h n below =>
      intro K _ _ hK hn
      by_cases htriv : Subsingleton K
      · letI := htriv
        exact Group.isSolvable_of_comm fun _ _ => Subsingleton.elim _ _
      · letI : Nontrivial K := not_subsingleton_iff_nontrivial.mp htriv
        by_cases hsimple : IsSimpleGroup K
        · letI := hsimple
          by_cases hcomm : IsMulCommutative K
          · exact Group.isSolvable_of_comm (isMulCommutative_iff.mp hcomm)
          · exact (simpleObstruction K hcomm (by simpa only [hK] using hn)).elim
        · have hex : ∃ S : Subgroup K, S.Normal ∧ S ≠ ⊥ ∧ S ≠ ⊤ := by
            by_contra hnone
            apply hsimple
            refine { toNontrivial := inferInstance, eq_bot_or_eq_top_of_normal := ?_ }
            intro S hnormal
            by_cases hbot : S = ⊥
            · exact Or.inl hbot
            · exact Or.inr (by by_contra htop; exact hnone ⟨S, hnormal, hbot, htop⟩)
          obtain ⟨S, hnormal, hbot, htop⟩ := hex
          letI := hnormal
          have hS : 1 < Nat.card S := S.one_lt_card_iff_ne_bot.mpr hbot
          have hQ : 1 < Nat.card (K ⧸ S) := S.one_lt_index_of_ne_top htop
          have hmul : n = Nat.card (K ⧸ S) * Nat.card S :=
            hK.symm.trans S.card_eq_card_quotient_mul_card_subgroup
          have hSlt : Nat.card S < n := by
            rw [hmul]
            simpa only [one_mul] using mul_lt_mul_of_pos_right hQ (Nat.card_pos (α := S))
          have hQlt : Nat.card (K ⧸ S) < n := by
            rw [hmul]
            simpa only [mul_one] using
              mul_lt_mul_of_pos_left hS (Nat.card_pos (α := K ⧸ S))
          have hSd : Nat.card S ∣ n := ⟨_, hmul.trans (mul_comm _ _)⟩
          have hQd : Nat.card (K ⧸ S) ∣ n := ⟨_, hmul⟩
          have inheritedSupport {d : ℕ} (hd : d ∣ n) (p q r : ℕ)
              (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
              (dp : p ∣ d) (dq : q ∣ d) (dr : r ∣ d) :
              p = q ∨ p = r ∨ q = r :=
            hn p q r hp hq hr (dp.trans hd) (dq.trans hd) (dr.trans hd)
          exact (Group.isSolvable_iff_subgroup_quotient S).2
            ⟨below _ hSlt S rfl (inheritedSupport hSd),
              below _ hQlt (K ⧸ S) rfl (inheritedSupport hQd)⟩
  exact step _ G rfl support

theorem solvable_of_primeFactors_card_le_two
    (simpleObstruction : ∀ (S : Type u) [Group S] [Finite S] [IsSimpleGroup S],
      ¬ IsMulCommutative S →
      (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime →
        p ∣ Nat.card S → q ∣ Nat.card S → r ∣ Nat.card S →
        p = q ∨ p = r ∨ q = r) → False)
    (G : Type u) [Group G] [Finite G]
    (support : (Nat.card G).primeFactors.card ≤ 2) : Group.IsSolvable G := by
  refine solvable_of_two_prime_divisors simpleObstruction G ?_
  intro p q r hp hq hr dp dq dr
  by_contra! h
  obtain ⟨hpq, hpr, hqr⟩ := h
  have hn : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have hpm := Nat.mem_primeFactors.mpr ⟨hp, dp, hn⟩
  have hqm := Nat.mem_primeFactors.mpr ⟨hq, dq, hn⟩
  have hrm := Nat.mem_primeFactors.mpr ⟨hr, dr, hn⟩
  have hsub : ({p, q, r} : Finset ℕ) ⊆ (Nat.card G).primeFactors := by
    simp [Finset.insert_subset_iff, hpm, hqm, hrm]
  have hcard := Finset.card_le_card hsub
  have hthree : ({p, q, r} : Finset ℕ).card = 3 := by simp [hpq, hpr, hqr]
  rw [hthree] at hcard
  exact (by decide : ¬ 3 ≤ 2) (hcard.trans support)

end OMA.TwoPrimeSolvability

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R2_H2_R1_H3_R1_H2_R3.H1 := by
  intro G _ _ hcard
  exact OMA.TwoPrimeSolvability.solvable_of_primeFactors_card_le_two
    OMA.BurnsidePaQb.no_simple_two_primes G hcard
