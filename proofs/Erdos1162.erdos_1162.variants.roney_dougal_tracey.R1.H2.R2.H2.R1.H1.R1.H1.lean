import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1
import Mathlib

/-!
# Proof of `Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H2.R1.H1.R1.H1`

Roney-Dougal and Tracey, Theorem 7 for short-orbit solvable permutation groups:
for every `C : ℕ`, there exists `B ≥ 0` such that any solvable `D ≤ Perm (Fin n)`
whose orbits all have size `< C` admits `k ≤ B * √n` such that every `S ≤ D` satisfies
`S = A ⊔ ⟨x_1, ..., x_k⟩` for some nilpotent `A ≤ D`.

Proof outline:
1. Embed `S ≤ Perm (Fin n)` into `∏ i : Fin n, Im(S → Perm (orbit S i))`, whose
   factors are solvable groups of order `≤ C!`, hence of derived length `≤ C!`.
2. Induct on the derived length `d`: peel off the last abelian derived term coordinatewise
   `N_i = derivedSeries G_i (d - 1)`, reducing to `N ⊲ H` abelian with `H / N` nilpotent.
3. Peel off prime-power layers `N_i ↦ N_i^p` over primes `p ≤ C!`, reducing to
   `V ⊲ H` an elementary abelian `p`-group (`V = H ∩ ∏ V_i`) with `H / V` nilpotent.
4. Let `P / V = O_p(H / V)` and take a Schur-Zassenhaus complement `K` to `P` in `H`,
   so `H = P ⋊ K` with `K` a nilpotent `p'`-group and `[K, P] ≤ V`.
5. Iteratively descend `K → K ∩ ker(σ)` whenever a nontrivial irreducible `K`-isotypic
   component of `V` has multiplicity `≥ T := ⌊√n⌋ + 1`. Each step increases `dim C_V(K)`
   by `≥ T` and costs index `≤ C!` (hence `≤ log₂(C!)` generators). When all nontrivial
   multiplicities are `< T`, `T` vectors generate `[K_*, V]` as a `K_*`-module via
   Maschke and Schur. Finally `A := C_P(K_*) ⊔ K_*` is nilpotent and `C_P(K_*) · V = P`
   by 1-cocycle averaging over `K_*`.
-/

namespace Erdos1162H1Proof

open scoped BigOperators
open Finset Subgroup

/- ### Section 1: Elementary Finite Group Helpers -/

lemma orderOf_eq_prime_pow_of_isPGroup {G : Type*} [Group G] {p : ℕ} (hp : p.Prime)
    (hP : IsPGroup p G) (g : G) : ∃ k : ℕ, orderOf g = p ^ k := by
  obtain ⟨n, hn⟩ := hP g
  have hdvd : orderOf g ∣ p ^ n := orderOf_dvd_of_pow_eq_one hn
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  exact ⟨k, hk⟩

lemma exists_finset_sup_closure_eq_top {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    ∃ X : Finset G, X.card ≤ Nat.log 2 H.index ∧ H ⊔ Subgroup.closure (X : Set G) = ⊤ := by
  classical
  suffices ∀ m : ℕ, ∀ K : Subgroup G, K.index = m →
      ∃ X : Finset G, X.card ≤ Nat.log 2 m ∧ K ⊔ Subgroup.closure (X : Set G) = ⊤ by
    exact this H.index H rfl
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K hKm
    by_cases htop : K = ⊤
    · refine ⟨∅, Nat.zero_le _, ?_⟩
      simp [htop]
    · have hne : ∃ g : G, g ∉ K := by
        by_contra hall
        push Not at hall
        apply htop
        ext g
        simp [hall g]
      obtain ⟨g, hg⟩ := hne
      let K' : Subgroup G := K ⊔ Subgroup.closure {g}
      have hle : K ≤ K' := le_sup_left
      have hlt : K < K' := lt_of_le_of_ne hle (fun heq => by
        have hmem : g ∈ K' := Subgroup.mem_sup_right (subset_closure (Set.mem_singleton g))
        exact hg (heq ▸ hmem))
      have hcard_lt : Nat.card K < Nat.card K' := by
        have hsub : (K : Set G) ⊂ (K' : Set G) := hlt
        change Nat.card (K : Set G) < Nat.card (K' : Set G)
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        exact Set.ncard_lt_ncard hsub (Set.toFinite _)
      have hdvd : Nat.card K ∣ Nat.card K' := Subgroup.card_dvd_of_le hle
      have hposK : 0 < Nat.card K := Nat.card_pos
      have h2le : 2 * Nat.card K ≤ Nat.card K' := by
        obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          by_contra hqlt
          have hq1 : q = 0 ∨ q = 1 := by omega
          rcases hq1 with rfl | rfl
          · simp at hq; omega
          · simp at hq; omega
        nlinarith
      have hmul1 : K.index * Nat.card K = Nat.card G := K.index_mul_card
      have hmul2 : K'.index * Nat.card K' = Nat.card G := K'.index_mul_card
      have hidx_pos : 0 < K'.index := by
        have hposG : 0 < Nat.card G := Nat.card_pos
        by_contra h0
        have h0' : K'.index = 0 := by omega
        rw [h0', zero_mul] at hmul2
        omega
      have h2idx : 2 * K'.index ≤ K.index := by nlinarith
      have hlt_idx : K'.index < m := by omega
      obtain ⟨X', hX'card, hX'eq⟩ := ih K'.index hlt_idx K' rfl
      refine ⟨insert g X', ?_, ?_⟩
      · have hlog : Nat.log 2 K'.index + 1 ≤ Nat.log 2 m := by
          have hle2 : 2 * K'.index ≤ m := by omega
          calc Nat.log 2 K'.index + 1 = Nat.log 2 (K'.index * 2) := by
                rw [Nat.log_mul_base (by norm_num) (by omega)]
            _ = Nat.log 2 (2 * K'.index) := by rw [mul_comm]
            _ ≤ Nat.log 2 m := Nat.log_mono_right hle2
        exact (Finset.card_insert_le g X').trans (by omega)
      · rw [Finset.coe_insert, Set.insert_eq, Subgroup.closure_union, ← sup_assoc]
        exact hX'eq

lemma isNilpotent_sup_of_commute {G : Type*} [Group G] (A B : Subgroup G)
    [Group.IsNilpotent A] [Group.IsNilpotent B]
    (hcomm : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) :
    Group.IsNilpotent (A ⊔ B : Subgroup G) := by
  let f : A × B →* (A ⊔ B : Subgroup G) :=
    { toFun := fun p => ⟨p.1.1 * p.2.1, mul_mem (Subgroup.mem_sup_left p.1.2)
        (Subgroup.mem_sup_right p.2.2)⟩
      map_one' := by ext; simp
      map_mul' := fun p q => by
        ext
        simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul]
        calc p.1.1 * q.1.1 * (p.2.1 * q.2.1)
            = p.1.1 * (q.1.1 * p.2.1) * q.2.1 := by group
          _ = p.1.1 * (p.2.1 * q.1.1) * q.2.1 := by rw [hcomm q.1.1 q.1.2 p.2.1 p.2.2]
          _ = p.1.1 * p.2.1 * (q.1.1 * q.2.1) := by group }
  have hsurj : Function.Surjective f := by
    rw [← MonoidHom.range_eq_top]
    have hle : (⊤ : Subgroup (A ⊔ B : Subgroup G)) ≤ f.range := by
      have hmap : (A ⊔ B : Subgroup G) ≤ f.range.map (A ⊔ B).subtype := by
        refine sup_le ?_ ?_
        · intro a ha
          refine ⟨⟨a, Subgroup.mem_sup_left ha⟩, ⟨(⟨a, ha⟩, 1), ?_⟩, rfl⟩
          ext; simp [f]
        · intro b hb
          refine ⟨⟨b, Subgroup.mem_sup_right hb⟩, ⟨(1, ⟨b, hb⟩), ?_⟩, rfl⟩
          ext; simp [f]
      intro x _
      have hx := hmap x.2
      rw [Subgroup.mem_map] at hx
      obtain ⟨y, hy, hyx⟩ := hx
      exact (Subtype.ext hyx) ▸ hy
    exact top_unique hle
  have : Group.IsNilpotent (A × B) := Group.isNilpotent_prod
  exact Group.nilpotent_of_surjective f hsurj

lemma commute_of_coprime_order_nilpotent {G : Type*} [Group G] [Finite G]
    [Group.IsNilpotent G] {a b : G} (hcop : Nat.Coprime (orderOf a) (orderOf b)) :
    a * b = b * a := by
  obtain ⟨e⟩ := (Group.isNilpotent_of_finite_tfae (G := G)).out 0 4 |>.mp ‹_›
  have hcomm_prod : e.symm a * e.symm b = e.symm b * e.symm a := by
    funext q Q
    have hqprime : Nat.Prime (q : ℕ) := Nat.prime_of_mem_primeFactors q.2
    let proj : G →* (Q : Subgroup G) :=
      (Pi.evalMonoidHom _ Q).comp ((Pi.evalMonoidHom _ q).comp e.symm.toMonoidHom)
    have ha_dvd : orderOf (proj a) ∣ orderOf a := orderOf_map_dvd proj a
    have hb_dvd : orderOf (proj b) ∣ orderOf b := orderOf_map_dvd proj b
    have hcop_q : Nat.Coprime (orderOf (proj a)) (orderOf (proj b)) :=
      (hcop.coprime_dvd_left ha_dvd).coprime_dvd_right hb_dvd
    obtain ⟨ka, hka⟩ := orderOf_eq_prime_pow_of_isPGroup hqprime Q.isPGroup' (proj a)
    obtain ⟨kb, hkb⟩ := orderOf_eq_prime_pow_of_isPGroup hqprime Q.isPGroup' (proj b)
    have hcases : ka = 0 ∨ kb = 0 := by
      by_contra hboth
      push Not at hboth
      have hpa : (q : ℕ) ∣ orderOf (proj a) := by
        rw [hka]; exact dvd_pow_self _ hboth.1
      have hpb : (q : ℕ) ∣ orderOf (proj b) := by
        rw [hkb]; exact dvd_pow_self _ hboth.2
      have hdvd1 : (q : ℕ) ∣ 1 := by
        rw [← hcop_q.gcd_eq_one]; exact Nat.dvd_gcd hpa hpb
      exact hqprime.not_dvd_one hdvd1
    change proj a * proj b = proj b * proj a
    rcases hcases with h0 | h0
    · rw [h0, pow_zero] at hka
      have h1 : proj a = 1 := orderOf_eq_one_iff.mp hka
      simp [h1]
    · rw [h0, pow_zero] at hkb
      have h1 : proj b = 1 := orderOf_eq_one_iff.mp hkb
      simp [h1]
  calc a * b = e (e.symm a * e.symm b) := by simp
    _ = e (e.symm b * e.symm a) := by rw [hcomm_prod]
    _ = b * a := by simp

lemma derivedSeries_eq_bot_of_card_le {G : Type*} [Group G] [Finite G] [hS : Group.IsSolvable G]
    {M : ℕ} (hM : Nat.card G ≤ M) : derivedSeries G M = ⊥ := by
  have hstep : ∀ k : ℕ, derivedSeries G k ≠ ⊥ →
      Nat.card (derivedSeries G (k + 1)) < Nat.card (derivedSeries G k) := by
    intro k hk
    have hle : derivedSeries G (k + 1) ≤ derivedSeries G k :=
      derivedSeries_antitone (G := G) (Nat.le_succ k)
    have hlt : derivedSeries G (k + 1) < derivedSeries G k := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      have hconst : ∀ j : ℕ, derivedSeries G (k + j) = derivedSeries G k := by
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          rw [show k + (j + 1) = (k + j) + 1 by omega, derivedSeries_succ, ih,
            ← derivedSeries_succ, heq]
      obtain ⟨m, hm⟩ := hS
      have hbot : derivedSeries G (k + m) = ⊥ := by
        have hle2 : derivedSeries G (k + m) ≤ derivedSeries G m :=
          derivedSeries_antitone (G := G) (by omega)
        rw [hm] at hle2
        exact le_bot_iff.mp hle2
      rw [hconst m] at hbot
      exact hk hbot
    have hsub : (derivedSeries G (k + 1) : Set G) ⊂ (derivedSeries G k : Set G) := hlt
    change Nat.card (derivedSeries G (k + 1) : Set G) < Nat.card (derivedSeries G k : Set G)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact Set.ncard_lt_ncard hsub (Set.toFinite _)
  have hdec : ∀ k : ℕ, derivedSeries G k = ⊥ ∨ Nat.card (derivedSeries G k) + k ≤ Nat.card G := by
    intro k
    induction k with
    | zero =>
      right
      simp [derivedSeries_zero]
    | succ k ih =>
      rcases ih with hbot | hle
      · left
        have h2 : derivedSeries G (k + 1) ≤ derivedSeries G k :=
          derivedSeries_antitone (G := G) (Nat.le_succ k)
        rw [hbot] at h2
        exact le_bot_iff.mp h2
      · by_cases hbot : derivedSeries G k = ⊥
        · left
          have h2 : derivedSeries G (k + 1) ≤ derivedSeries G k :=
            derivedSeries_antitone (G := G) (Nat.le_succ k)
          rw [hbot] at h2
          exact le_bot_iff.mp h2
        · right
          have hlt := hstep k hbot
          omega
  rcases hdec M with hbot | hle
  · exact hbot
  · have hpos : 0 < Nat.card (derivedSeries G M) := Nat.card_pos
    omega

/- ### Section 2: Elementary Abelian `p`-Group as `ZMod p`-Vector Space and Coprime Action -/

section ZModModule

variable {p : ℕ} [hp : Fact p.Prime]

noncomputable def zmodModuleOfExp {V : Type*} [AddCommGroup V] (hexp : ∀ v : V, p • v = 0) :
    Module (ZMod p) V :=
  { smul := fun a v => a.val • v
    one_smul := fun v => by
      change (1 : ZMod p).val • v = v
      haveI : NeZero p := ⟨hp.out.ne_zero⟩
      rw [ZMod.val_one, one_smul]
    mul_smul := fun a b v => by
      change (a * b).val • v = a.val • (b.val • v)
      rw [← mul_smul, ZMod.val_mul]
      have hdiv : a.val * b.val = p * ((a.val * b.val) / p) + (a.val * b.val) % p :=
        (Nat.div_add_mod _ _).symm
      conv_rhs => rw [hdiv, add_nsmul, mul_comm p, mul_nsmul, hexp, zero_add]
    smul_zero := fun a => nsmul_zero a.val
    smul_add := fun a v w => nsmul_add v w a.val
    add_smul := fun a b v => by
      change (a + b).val • v = a.val • v + b.val • v
      rw [← add_nsmul, ZMod.val_add]
      have hdiv : a.val + b.val = p * ((a.val + b.val) / p) + (a.val + b.val) % p :=
        (Nat.div_add_mod _ _).symm
      conv_rhs => rw [hdiv, add_nsmul, mul_comm p, mul_nsmul, hexp, zero_add]
    zero_smul := fun v => by
      change (0 : ZMod p).val • v = 0
      simp }

def linearMapOfAddMonoidHom {V W : Type*} [AddCommGroup V] [AddCommGroup W]
    [Module (ZMod p) V] [Module (ZMod p) W]
    (hsmulV : ∀ (a : ZMod p) (v : V), a • v = a.val • v)
    (hsmulW : ∀ (a : ZMod p) (w : W), a • w = a.val • w)
    (f : V →+ W) : V →ₗ[ZMod p] W :=
  { toFun := f
    map_add' := f.map_add
    map_smul' := fun a v => by
      rw [RingHom.id_apply, hsmulV, hsmulW]
      exact map_nsmul f a.val v }

lemma zmod_cast_ne_zero_of_coprime {m : ℕ} (hcop : Nat.Coprime p m) : (m : ZMod p) ≠ 0 := by
  intro h0
  have hdvd : p ∣ m := (ZMod.natCast_eq_zero_iff m p).mp h0
  have hd1 : p ∣ 1 := by
    rw [← hcop.gcd_eq_one]
    exact Nat.dvd_gcd dvd_rfl hdvd
  exact hp.out.not_dvd_one hd1

/-- Coprime action 1-cocycle lifting: `C_P(K) · V = P` when `V ⊲ H` is elementary abelian
of exponent `p`, `V ≤ P`, `K` is a `p'`-subgroup, and `[K, P] ≤ V`. -/
lemma coprime_lift_centralizer {H : Type*} [Group H] [Finite H]
    (V P K : Subgroup H) [hVn : V.Normal]
    (hVcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a)
    (hVexp : ∀ a ∈ V, a ^ p = 1)
    (hKcop : Nat.Coprime p (Nat.card K))
    (hKP : ∀ k ∈ K, ∀ x ∈ P, x⁻¹ * (k * x * k⁻¹) ∈ V)
    (x : H) (hx : x ∈ P) :
    ∃ w ∈ V, ∀ k ∈ K, k * (x * w) * k⁻¹ = x * w := by
  classical
  letI : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => Subtype.ext (hVcomm a.1 a.2 b.1 b.2) }
  have hexpAdd : ∀ v : Additive V, p • v = 0 := fun v => by
    change Additive.ofMul ((Additive.toMul v) ^ p) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (hVexp (Additive.toMul v).1 (Additive.toMul v).2)
  letI : Module (ZMod p) (Additive V) := zmodModuleOfExp hexpAdd
  have hsmul : ∀ (a : ZMod p) (v : Additive V), a • v = a.val • v := fun _ _ => rfl
  letI : Fintype K := Fintype.ofFinite K
  let conjV : K → (Additive V →ₗ[ZMod p] Additive V) := fun k =>
    linearMapOfAddMonoidHom hsmul hsmul
      { toFun := fun v => Additive.ofMul ⟨k.1 * (Additive.toMul v).1 * k.1⁻¹,
          hVn.conj_mem _ (Additive.toMul v).2 k.1⟩
        map_zero' := by
          change Additive.ofMul (⟨k.1 * 1 * k.1⁻¹, _⟩ : V) = Additive.ofMul 1
          congr 1; ext; simp
        map_add' := fun u v => by
          change Additive.ofMul (⟨k.1 * ((Additive.toMul u).1 * (Additive.toMul v).1) * k.1⁻¹, _⟩ : V) =
            Additive.ofMul (⟨k.1 * (Additive.toMul u).1 * k.1⁻¹ * (k.1 * (Additive.toMul v).1 * k.1⁻¹), _⟩ : V)
          congr 1; ext; group }
  let f : K → Additive V := fun k => Additive.ofMul ⟨x⁻¹ * (k.1 * x * k.1⁻¹), hKP k.1 k.2 x hx⟩
  have hcocycle : ∀ k₁ k₂ : K, f (k₁ * k₂) = f k₁ + conjV k₁ (f k₂) := by
    intro k₁ k₂
    change Additive.ofMul (⟨x⁻¹ * (k₁.1 * k₂.1 * x * (k₁.1 * k₂.1)⁻¹), _⟩ : V) =
      Additive.ofMul (⟨x⁻¹ * (k₁.1 * x * k₁.1⁻¹) * (k₁.1 * (x⁻¹ * (k₂.1 * x * k₂.1⁻¹)) * k₁.1⁻¹), _⟩ : V)
    congr 1; ext; group
  let s : Additive V := ∑ k : K, f k
  have hc_ne : (Nat.card K : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_coprime hKcop
  let c : ZMod p := (Nat.card K : ZMod p)⁻¹
  let wAdd : Additive V := c • s
  have hshift : ∀ k₁ : K, conjV k₁ wAdd + f k₁ = wAdd := by
    intro k₁
    have hsum : conjV k₁ s = ∑ k₂ : K, conjV k₁ (f k₂) := map_sum (conjV k₁) f Finset.univ
    have hreidx : (∑ k₂ : K, f (k₁ * k₂)) = s :=
      Fintype.sum_equiv (Equiv.mulLeft k₁) _ _ (fun _ => rfl)
    have hadd_sum : ∑ k₂ : K, (f k₁ + conjV k₁ (f k₂)) =
        (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, ← hsum,
        Nat.card_eq_fintype_card]
      congr 1
      rw [← Nat.cast_smul_eq_nsmul (ZMod p)]
    have hrel : s = (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := by
      calc s = ∑ k₂ : K, f (k₁ * k₂) := hreidx.symm
        _ = ∑ k₂ : K, (f k₁ + conjV k₁ (f k₂)) :=
            Finset.sum_congr rfl (fun k₂ _ => hcocycle k₁ k₂)
        _ = (Nat.card K : ZMod p) • f k₁ + conjV k₁ s := hadd_sum
    calc conjV k₁ wAdd + f k₁
        = c • conjV k₁ s + (c * (Nat.card K : ZMod p)) • f k₁ := by
          have hc1 : c * (Nat.card K : ZMod p) = 1 := inv_mul_cancel₀ hc_ne
          rw [hc1, one_smul]
          exact congrArg (· + f k₁) (map_smul (conjV k₁) c s)
      _ = c • conjV k₁ s + c • ((Nat.card K : ZMod p) • f k₁) := by rw [mul_smul]
      _ = c • ((Nat.card K : ZMod p) • f k₁ + conjV k₁ s) := by rw [smul_add, add_comm]
      _ = c • s := by rw [← hrel]
      _ = wAdd := rfl
  let w : V := Additive.toMul wAdd
  refine ⟨w.1, w.2, fun k hk => ?_⟩
  have h1 := hshift ⟨k, hk⟩
  have h2 : (k * w.1 * k⁻¹) * (x⁻¹ * (k * x * k⁻¹)) = w.1 := by
    have h3 := congrArg (fun z : Additive V => (Additive.toMul z).1) h1
    simpa [conjV, linearMapOfAddMonoidHom, f, w] using h3
  have h4 : (x⁻¹ * (k * x * k⁻¹)) * (k * w.1 * k⁻¹) = w.1 := by
    rw [hVcomm _ (hKP k hk x hx) _ (hVn.conj_mem _ w.2 k), h2]
  calc k * (x * w.1) * k⁻¹
      = x * ((x⁻¹ * (k * x * k⁻¹)) * (k * w.1 * k⁻¹)) := by group
    _ = x * w.1 := by rw [h4]

end ZModModule

/- ### Section 3: Self-Contained `𝔽_p[K]`-Module Theory (Maschke, Schur, Iterative Kernel Descent) -/

section RepTheory

variable {p : ℕ} [hp : Fact p.Prime] {G : Type*} [Group G] [Finite G]
variable {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]

structure LinAction (p : ℕ) (G V : Type*) [Group G] [AddCommGroup V] [Module (ZMod p) V] where
  act : G → (V →ₗ[ZMod p] V)
  act_one : act 1 = LinearMap.id
  act_mul : ∀ g₁ g₂ : G, act (g₁ * g₂) = (act g₁).comp (act g₂)

namespace LinAction

variable (ρ : LinAction p G V)

lemma act_mul_apply (g₁ g₂ : G) (v : V) : ρ.act (g₁ * g₂) v = ρ.act g₁ (ρ.act g₂ v) := by
  rw [ρ.act_mul]; rfl

lemma act_inv_act (g : G) (v : V) : ρ.act g⁻¹ (ρ.act g v) = v := by
  rw [← ρ.act_mul_apply, inv_mul_cancel, ρ.act_one]; rfl

lemma act_act_inv (g : G) (v : V) : ρ.act g (ρ.act g⁻¹ v) = v := by
  rw [← ρ.act_mul_apply, mul_inv_cancel, ρ.act_one]; rfl

def IsInv (K : Subgroup G) (U : Submodule (ZMod p) V) : Prop :=
  ∀ k ∈ K, ∀ v ∈ U, ρ.act k v ∈ U

def IsIrred (K : Subgroup G) (W : Submodule (ZMod p) V) : Prop :=
  W ≠ ⊥ ∧ ρ.IsInv K W ∧ ∀ U ≤ W, ρ.IsInv K U → U = ⊥ ∨ U = W

def fixedSubspace (K : Subgroup G) : Submodule (ZMod p) V where
  carrier := {v : V | ∀ k ∈ K, ρ.act k v = v}
  add_mem' := fun {a b} ha hb k hk => by rw [map_add, ha k hk, hb k hk]
  zero_mem' := fun k _ => map_zero _
  smul_mem' := fun c {a} ha k hk => by rw [map_smul, ha k hk]

lemma isInv_fixedSubspace (K : Subgroup G) : ρ.IsInv K (ρ.fixedSubspace K) := by
  intro k hk v hv k' hk'
  rw [hv k hk, hv k' hk']

lemma isInv_top (K : Subgroup G) : ρ.IsInv K ⊤ := fun _ _ _ _ => trivial

lemma isInv_bot (K : Subgroup G) : ρ.IsInv K ⊥ := by
  intro k _ v hv
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, map_zero]

lemma isInv_inf {K : Subgroup G} {U W : Submodule (ZMod p) V}
    (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) : ρ.IsInv K (U ⊓ W) :=
  fun k hk v hv => ⟨hU k hk v hv.1, hW k hk v hv.2⟩

lemma isInv_sup {K : Subgroup G} {U W : Submodule (ZMod p) V}
    (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) : ρ.IsInv K (U ⊔ W) := by
  intro k hk v hv
  rw [Submodule.mem_sup] at hv
  obtain ⟨u, hu, w, hw, rfl⟩ := hv
  rw [map_add]
  exact Submodule.add_mem_sup (hU k hk u hu) (hW k hk w hw)

lemma isInv_iSup {ι : Type*} {K : Subgroup G} {U : ι → Submodule (ZMod p) V}
    (hU : ∀ i, ρ.IsInv K (U i)) : ρ.IsInv K (⨆ i, U i) := by
  intro k hk v hv
  induction hv using Submodule.iSup_induction' with
  | mem i x hx => exact Submodule.mem_iSup_of_mem i (hU i k hk x hx)
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy

def actionKer (K : Subgroup G) (W : Submodule (ZMod p) V) : Subgroup G where
  carrier := {k : G | k ∈ K ∧ ∀ w ∈ W, ρ.act k w = w}
  mul_mem' := fun {a b} ha hb => ⟨K.mul_mem ha.1 hb.1, fun w hw => by
    rw [ρ.act_mul_apply, hb.2 w hw, ha.2 w hw]⟩
  one_mem' := ⟨K.one_mem, fun w _ => by rw [ρ.act_one]; rfl⟩
  inv_mem' := fun {a} ha => ⟨K.inv_mem ha.1, fun w hw => by
    calc ρ.act a⁻¹ w = ρ.act a⁻¹ (ρ.act a w) := by rw [ha.2 w hw]
      _ = w := ρ.act_inv_act a w⟩

lemma actionKer_le (K : Subgroup G) (W : Submodule (ZMod p) V) : ρ.actionKer K W ≤ K :=
  fun _ h => h.1

def IsEquiv (K : Subgroup G) (W₁ W₂ : Submodule (ZMod p) V) : Prop :=
  ∃ e : W₁ ≃ₗ[ZMod p] W₂, ∀ k ∈ K, ∀ (w₁ w₁' : W₁), w₁'.1 = ρ.act k w₁.1 →
    (e w₁' : V) = ρ.act k (e w₁).1

lemma isEquiv_refl {K : Subgroup G} {W : Submodule (ZMod p) V} : ρ.IsEquiv K W W :=
  ⟨LinearEquiv.refl (ZMod p) W, fun _ _ _ _ h => h⟩

lemma isEquiv_symm {K : Subgroup G} {W₁ W₂ : Submodule (ZMod p) V}
    (hW₁ : ρ.IsInv K W₁) (h : ρ.IsEquiv K W₁ W₂) : ρ.IsEquiv K W₂ W₁ := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm, fun k hk w₂ w₂' hw => ?_⟩
  let u : W₁ := e.symm w₂
  let u' : W₁ := ⟨ρ.act k u.1, hW₁ k hk u.1 u.2⟩
  have heu' : (e u' : V) = w₂'.1 := by
    rw [he k hk u u' rfl, hw]
    simp [u]
  have heq : e u' = w₂' := Subtype.ext heu'
  have : e.symm w₂' = u' := by rw [← heq, LinearEquiv.symm_apply_apply]
  rw [this]

lemma isEquiv_trans {K : Subgroup G} {W₁ W₂ W₃ : Submodule (ZMod p) V}
    (hW₂ : ρ.IsInv K W₂) (h12 : ρ.IsEquiv K W₁ W₂) (h23 : ρ.IsEquiv K W₂ W₃) :
    ρ.IsEquiv K W₁ W₃ := by
  obtain ⟨e₁, he₁⟩ := h12
  obtain ⟨e₂, he₂⟩ := h23
  refine ⟨e₁.trans e₂, fun k hk w₁ w₁' hw => ?_⟩
  have hmid : (e₁ w₁' : V) = ρ.act k (e₁ w₁).1 := he₁ k hk w₁ w₁' hw
  exact he₂ k hk (e₁ w₁) (e₁ w₁') hmid

lemma actionKer_eq_of_isEquiv {K : Subgroup G} {W₁ W₂ : Submodule (ZMod p) V}
    (hW₁ : ρ.IsInv K W₁) (heq : ρ.IsEquiv K W₁ W₂) :
    ρ.actionKer K W₁ = ρ.actionKer K W₂ := by
  obtain ⟨e, he⟩ := heq
  ext k
  simp only [actionKer, Subgroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · rintro ⟨hk, hact⟩
    refine ⟨hk, fun w₂ hw₂ => ?_⟩
    let w₁ : W₁ := e.symm ⟨w₂, hw₂⟩
    have hfix : ρ.act k w₁.1 = w₁.1 := hact w₁.1 w₁.2
    have h1 := he k hk w₁ w₁ hfix.symm
    have hew : (e w₁ : V) = w₂ := by simp [w₁]
    rw [hew] at h1
    exact h1.symm
  · rintro ⟨hk, hact⟩
    refine ⟨hk, fun w₁ hw₁ => ?_⟩
    let u : W₁ := ⟨w₁, hw₁⟩
    let u' : W₁ := ⟨ρ.act k w₁, hW₁ k hk w₁ hw₁⟩
    have h1 := he k hk u u' rfl
    have h2 : ρ.act k (e u).1 = (e u).1 := hact (e u).1 (e u).2
    have h3 : e u' = e u := Subtype.ext (h1.trans h2)
    have h4 : u' = u := e.injective h3
    exact congrArg Subtype.val h4

/-- Maschke's theorem for `K`-invariant subspaces when `p ∤ |K|`. -/
lemma maschke {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    {U W : Submodule (ZMod p) V} (hU : ρ.IsInv K U) (hW : ρ.IsInv K W) (hUW : U ≤ W) :
    ∃ U' ≤ W, ρ.IsInv K U' ∧ U ⊔ U' = W ∧ U ⊓ U' = ⊥ := by
  classical
  letI : Fintype K := Fintype.ofFinite K
  let U0 : Submodule (ZMod p) W := U.comap W.subtype
  obtain ⟨Q0, hQ0⟩ := Submodule.exists_isCompl U0
  let projW : W →ₗ[ZMod p] W := U0.subtype.comp (Submodule.linearProjOfIsCompl U0 Q0 hQ0)
  have hproj_mem : ∀ w : W, (projW w : V) ∈ U := fun w =>
    (Submodule.linearProjOfIsCompl U0 Q0 hQ0 w).2
  have hproj_id : ∀ u : W, (u : V) ∈ U → projW u = u := by
    intro u hu
    change (U0.subtype (Submodule.linearProjOfIsCompl U0 Q0 hQ0 u)) = u
    have hu0 : u ∈ U0 := hu
    have h1 : Submodule.linearProjOfIsCompl U0 Q0 hQ0 u = ⟨u, hu0⟩ :=
      Submodule.linearProjOfIsCompl_apply_left hQ0 ⟨u, hu0⟩
    rw [h1]; rfl
  let actW : K → (W →ₗ[ZMod p] W) := fun k =>
    { toFun := fun w => ⟨ρ.act k.1 w.1, hW k.1 k.2 w.1 w.2⟩
      map_add' := fun a b => Subtype.ext (map_add _ _ _)
      map_smul' := fun c a => Subtype.ext (map_smul _ _ _) }
  have hactW_mul : ∀ k₁ k₂ : K, ∀ w : W, actW (k₁ * k₂) w = actW k₁ (actW k₂ w) :=
    fun k₁ k₂ w => Subtype.ext (ρ.act_mul_apply k₁.1 k₂.1 w.1)
  have hactW_inv : ∀ k : K, ∀ w : W, actW k (actW k⁻¹ w) = w :=
    fun k w => Subtype.ext (ρ.act_act_inv k.1 w.1)
  have hc_ne : (Nat.card K : ZMod p) ≠ 0 := zmod_cast_ne_zero_of_coprime hcop
  let c : ZMod p := (Nat.card K : ZMod p)⁻¹
  let avg : W →ₗ[ZMod p] W := c • ∑ k : K, (actW k).comp (projW.comp (actW k⁻¹))
  have havg_apply : ∀ w : W, avg w = c • ∑ k : K, actW k (projW (actW k⁻¹ w)) := fun w => by
    simp [avg]
  have havg_mem : ∀ w : W, (avg w : V) ∈ U := by
    intro w
    rw [havg_apply, Submodule.coe_smul_of_tower]
    refine U.smul_mem c ?_
    rw [AddSubmonoidClass.coe_finset_sum]
    exact U.sum_mem (fun k _ => hU k.1 k.2 _ (hproj_mem _))
  have havg_id : ∀ u : W, (u : V) ∈ U → avg u = u := by
    intro u hu
    have hterm : ∀ k : K, actW k (projW (actW k⁻¹ u)) = u := by
      intro k
      have h1 : (actW k⁻¹ u : V) ∈ U := hU k⁻¹.1 k⁻¹.2 u.1 hu
      rw [hproj_id _ h1, hactW_inv]
    rw [havg_apply]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card]
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), smul_smul, inv_mul_cancel₀ hc_ne, one_smul]
  have havg_equiv : ∀ k₀ : K, ∀ w : W, avg (actW k₀ w) = actW k₀ (avg w) := by
    intro k₀ w
    rw [havg_apply, havg_apply, map_smul, map_sum]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft k₀⁻¹) _ _ (fun k => ?_)
    change actW k (projW (actW k⁻¹ (actW k₀ w))) =
      actW k₀ (actW (k₀⁻¹ * k) (projW (actW (k₀⁻¹ * k)⁻¹ w)))
    rw [← hactW_mul, ← hactW_mul, mul_inv_cancel_left]
    congr 2
    rw [mul_inv_rev, inv_inv]
  let U' : Submodule (ZMod p) V := (LinearMap.ker avg).map W.subtype
  refine ⟨U', ?_, ?_, ?_, ?_⟩
  · rintro v ⟨w, -, rfl⟩
    exact w.2
  · intro k hk v hv
    rcases hv with ⟨w, hw, rfl⟩
    refine ⟨actW ⟨k, hk⟩ w, ?_, rfl⟩
    change avg (actW ⟨k, hk⟩ w) = 0
    have hw0 : avg w = 0 := hw
    rw [havg_equiv ⟨k, hk⟩ w, hw0, map_zero]
  · refine le_antisymm (sup_le hUW (by rintro v ⟨w, -, rfl⟩; exact w.2)) ?_
    intro v hv
    let w : W := ⟨v, hv⟩
    have h1 : (avg w : V) ∈ U := havg_mem w
    have h2 : (w - avg w : V) ∈ U' := by
      refine ⟨w - avg w, ?_, rfl⟩
      change avg (w - avg w) = 0
      rw [map_sub, havg_id (avg w) (havg_mem w), sub_self]
    have hsum : (avg w : V) + (w - avg w : V) = v := by simp [w]
    rw [← hsum]
    exact Submodule.add_mem_sup h1 h2
  · rw [eq_bot_iff]
    intro v ⟨hvU, hvU'⟩
    rcases hvU' with ⟨w, hw, rfl⟩
    have hw0 : avg w = 0 := hw
    have hid := havg_id w hvU
    rw [hw0] at hid
    exact Submodule.mem_bot (ZMod p) |>.mpr (congrArg Subtype.val hid.symm)

/-- Every `K`-invariant subspace decomposes as an independent finite direct sum of irreducibles. -/
lemma exists_irred_decomp {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    (W : Submodule (ZMod p) V) (hW : ρ.IsInv K W) :
    ∃ (m : ℕ) (U : Fin m → Submodule (ZMod p) V),
      (∀ i, ρ.IsIrred K (U i)) ∧ (⨆ i, U i) = W ∧ iSupIndep U := by
  classical
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  suffices ∀ d : ℕ, ∀ W : Submodule (ZMod p) V, ρ.IsInv K W → Module.finrank (ZMod p) W = d →
      ∃ (m : ℕ) (U : Fin m → Submodule (ZMod p) V),
        (∀ i, ρ.IsIrred K (U i)) ∧ (⨆ i, U i) = W ∧ iSupIndep U by
    exact this (Module.finrank (ZMod p) W) W hW rfl
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro W hW hd
    by_cases hbot : W = ⊥
    · refine ⟨0, Fin.elim0, fun i => i.elim0, ?_, ?_⟩
      · simp [hbot]
      · rw [iSupIndep_def]; intro i; exact i.elim0
    · by_cases hirr : ρ.IsIrred K W
      · refine ⟨1, fun _ => W, fun _ => hirr, ?_, ?_⟩
        · simp
        · rw [iSupIndep_def]; intro i
          have h0 : (⨆ j ≠ i, (fun _ : Fin 1 => W) j) = ⊥ := by
            rw [eq_bot_iff]
            exact iSup_le fun j => iSup_le fun hji => (hji (Subsingleton.elim j i)).elim
          rw [h0]; exact disjoint_bot_right
      · have hprop : ∃ U₀ ≤ W, ρ.IsInv K U₀ ∧ U₀ ≠ ⊥ ∧ U₀ ≠ W := by
          unfold IsIrred at hirr
          push Not at hirr
          obtain ⟨U₀, hle, hinv, h1, h2⟩ := hirr hbot hW
          exact ⟨U₀, hle, hinv, h1, h2⟩
        obtain ⟨U₀, hU₀W, hU₀inv, hU₀ne, hU₀neW⟩ := hprop
        obtain ⟨U₁, hU₁W, hU₁inv, hsup, hinf⟩ := ρ.maschke hcop hU₀inv hW hU₀W
        have hpos0 : 0 < Module.finrank (ZMod p) U₀ := by
          by_contra h0
          have h0' : Module.finrank (ZMod p) U₀ = 0 := by omega
          exact hU₀ne (Submodule.finrank_eq_zero.mp h0')
        have hpos1 : 0 < Module.finrank (ZMod p) U₁ := by
          by_contra h0
          have h0' : Module.finrank (ZMod p) U₁ = 0 := by omega
          have hU₁bot : U₁ = ⊥ := Submodule.finrank_eq_zero.mp h0'
          rw [hU₁bot, sup_bot_eq] at hsup
          exact hU₀neW hsup
        have hsum_dim : Module.finrank (ZMod p) U₀ + Module.finrank (ZMod p) U₁ = d := by
          have h1 := Submodule.finrank_sup_add_finrank_inf_eq U₀ U₁
          rw [hsup, hinf, finrank_bot, add_zero, hd] at h1
          exact h1.symm
        obtain ⟨m₀, A, hAirr, hAsup, hAind⟩ := ih _ (by omega) U₀ hU₀inv rfl
        obtain ⟨m₁, B, hBirr, hBsup, hBind⟩ := ih _ (by omega) U₁ hU₁inv rfl
        let U : Fin (m₀ + m₁) → Submodule (ZMod p) V := Fin.append A B
        refine ⟨m₀ + m₁, U, ?_, ?_, ?_⟩
        · intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simpa [U] using hAirr j
          · simpa [U] using hBirr j
        · have hUeq : (⨆ i, U i) = (⨆ j, A j) ⊔ (⨆ j, B j) := by
            apply le_antisymm
            · refine iSup_le (fun i => Fin.addCases (fun j => ?_) (fun j => ?_) i)
              · rw [show U (Fin.castAdd m₁ j) = A j from Fin.append_left A B j]
                exact (le_iSup A j).trans le_sup_left
              · rw [show U (Fin.natAdd m₀ j) = B j from Fin.append_right A B j]
                exact (le_iSup B j).trans le_sup_right
            · refine sup_le (iSup_le fun j => ?_) (iSup_le fun j => ?_)
              · exact le_iSup_of_le (Fin.castAdd m₁ j) (by simp [U])
              · exact le_iSup_of_le (Fin.natAdd m₀ j) (by simp [U])
          rw [hUeq, hAsup, hBsup, hsup]
        · rw [iSupIndep_def]
          intro i
          refine Fin.addCases (fun j => ?_) (fun j => ?_) i
          · simp only [U, Fin.append_left]
            have hle_rest : (⨆ k ≠ Fin.castAdd m₁ j, U k) ≤ (⨆ k ≠ j, A k) ⊔ U₁ := by
              refine iSup_le fun k => ?_
              refine Fin.addCases (fun a => ?_) (fun b => ?_) k
              · refine iSup_le fun hk => ?_
                have haj : a ≠ j := fun h => hk (by rw [h])
                have h1 : U (Fin.castAdd m₁ a) = A a := Fin.append_left A B a
                rw [h1]
                have h2 : A a ≤ ⨆ k ≠ j, A k := le_iSup_of_le a (le_iSup_of_le haj le_rfl)
                exact h2.trans le_sup_left
              · refine iSup_le fun _ => ?_
                have h1 : U (Fin.natAdd m₀ b) = B b := Fin.append_right A B b
                rw [h1, ← hBsup]
                exact (le_iSup B b).trans le_sup_right
            have hdisj : Disjoint (A j) ((⨆ k ≠ j, A k) ⊔ U₁) := by
              rw [disjoint_iff, eq_bot_iff]
              intro x ⟨hxA, hxR⟩
              have hxR' : x ∈ (⨆ k ≠ j, A k) ⊔ U₁ := hxR
              rw [Submodule.mem_sup] at hxR'
              obtain ⟨y, hy, z, hz, rfl⟩ := hxR'
              have hxy : y + z - y ∈ U₀ ⊓ U₁ := by
                refine ⟨U₀.sub_mem (hAsup ▸ Submodule.mem_iSup_of_mem j hxA)
                  (hAsup ▸ (iSup_le fun k => iSup_le fun _ => le_iSup A k) hy), by simpa using hz⟩
              have hz0 : z = 0 := by
                have hbot_mem : y + z - y ∈ (⊥ : Submodule (ZMod p) V) := hinf ▸ hxy
                have h0 : y + z - y = 0 := (Submodule.mem_bot (ZMod p)).mp hbot_mem
                simpa using h0
              rw [hz0, add_zero] at hxA ⊢
              exact (iSupIndep_def.mp hAind j).le_bot ⟨hxA, hy⟩
            exact hdisj.mono_right hle_rest
          · simp only [U, Fin.append_right]
            have hle_rest : (⨆ k ≠ Fin.natAdd m₀ j, U k) ≤ U₀ ⊔ (⨆ k ≠ j, B k) := by
              refine iSup_le fun k => ?_
              refine Fin.addCases (fun a => ?_) (fun b => ?_) k
              · refine iSup_le fun _ => ?_
                have h1 : U (Fin.castAdd m₁ a) = A a := Fin.append_left A B a
                rw [h1, ← hAsup]
                exact (le_iSup A a).trans le_sup_left
              · refine iSup_le fun hk => ?_
                have hbj : b ≠ j := fun h => hk (by rw [h])
                have h1 : U (Fin.natAdd m₀ b) = B b := Fin.append_right A B b
                rw [h1]
                have h2 : B b ≤ ⨆ k ≠ j, B k := le_iSup_of_le b (le_iSup_of_le hbj le_rfl)
                exact h2.trans le_sup_right
            have hdisj : Disjoint (B j) (U₀ ⊔ (⨆ k ≠ j, B k)) := by
              rw [disjoint_iff, eq_bot_iff]
              intro x ⟨hxB, hxR⟩
              have hxR' : x ∈ U₀ ⊔ (⨆ k ≠ j, B k) := hxR
              rw [Submodule.mem_sup] at hxR'
              obtain ⟨y, hy, z, hz, rfl⟩ := hxR'
              have hxz : y + z - z ∈ U₀ ⊓ U₁ := by
                refine ⟨by simpa using hy, U₁.sub_mem (hBsup ▸ Submodule.mem_iSup_of_mem j hxB)
                  (hBsup ▸ (iSup_le fun k => iSup_le fun _ => le_iSup B k) hz)⟩
              have hy0 : y = 0 := by
                have hbot_mem : y + z - z ∈ (⊥ : Submodule (ZMod p) V) := hinf ▸ hxz
                have h0 : y + z - z = 0 := (Submodule.mem_bot (ZMod p)).mp hbot_mem
                simpa using h0
              rw [hy0, zero_add] at hxB ⊢
              exact (iSupIndep_def.mp hBind j).le_bot ⟨hxB, hz⟩
            exact hdisj.mono_right hle_rest

/-- Schur's Lemma: a nonzero `K`-equivariant linear map between irreducibles is an isomorphism. -/
lemma schur {K : Subgroup G} {W₁ W₂ : Submodule (ZMod p) V}
    (h₁ : ρ.IsIrred K W₁) (h₂ : ρ.IsIrred K W₂)
    (f : W₁ →ₗ[ZMod p] W₂)
    (heq : ∀ k ∈ K, ∀ (w₁ w₁' : W₁), w₁'.1 = ρ.act k w₁.1 → (f w₁' : V) = ρ.act k (f w₁).1)
    (hne : f ≠ 0) :
    ρ.IsEquiv K W₁ W₂ := by
  have hker_inv : ρ.IsInv K ((LinearMap.ker f).map W₁.subtype) := by
    intro k hk v hv
    rcases hv with ⟨w, hw, rfl⟩
    refine ⟨⟨ρ.act k w.1, h₁.2.1 k hk w.1 w.2⟩, ?_, rfl⟩
    change f ⟨ρ.act k w.1, h₁.2.1 k hk w.1 w.2⟩ = 0
    have hw0 : f w = 0 := hw
    apply Subtype.ext
    rw [heq k hk w ⟨ρ.act k w.1, h₁.2.1 k hk w.1 w.2⟩ rfl, hw0]
    simp
  have hker_bot : LinearMap.ker f = ⊥ := by
    have hle : (LinearMap.ker f).map W₁.subtype ≤ W₁ := by rintro v ⟨w, -, rfl⟩; exact w.2
    rcases h₁.2.2 _ hle hker_inv with hbot | htop
    · rw [eq_bot_iff]
      intro w hw
      have hmem : (w : V) ∈ (⊥ : Submodule (ZMod p) V) := hbot ▸ ⟨w, hw, rfl⟩
      exact (Submodule.mem_bot (ZMod p)).mpr (Subtype.ext ((Submodule.mem_bot (ZMod p)).mp hmem))
    · exfalso
      apply hne
      ext w
      have hmem : (w : V) ∈ (LinearMap.ker f).map W₁.subtype := htop.symm ▸ w.2
      rcases hmem with ⟨u, hu, huw⟩
      have heq_u : u = w := Subtype.ext huw
      have hu0 : f u = 0 := hu
      rw [← heq_u, hu0]; rfl
  have hran_inv : ρ.IsInv K ((LinearMap.range f).map W₂.subtype) := by
    intro k hk v hv
    rcases hv with ⟨y, ⟨w, rfl⟩, rfl⟩
    let w' : W₁ := ⟨ρ.act k w.1, h₁.2.1 k hk w.1 w.2⟩
    refine ⟨f w', ⟨w', rfl⟩, heq k hk w w' rfl⟩
  have hran_top : LinearMap.range f = ⊤ := by
    have hle : (LinearMap.range f).map W₂.subtype ≤ W₂ := by rintro v ⟨y, -, rfl⟩; exact y.2
    rcases h₂.2.2 _ hle hran_inv with hbot | htop
    · exfalso
      apply hne
      ext w
      have hmem : (f w : V) ∈ (⊥ : Submodule (ZMod p) V) := hbot ▸ ⟨f w, ⟨w, rfl⟩, rfl⟩
      exact (Submodule.mem_bot (ZMod p)).mp hmem
    · rw [eq_top_iff]
      intro y _
      have hmem : (y : V) ∈ (LinearMap.range f).map W₂.subtype := htop.symm ▸ y.2
      rcases hmem with ⟨z, hz, hzy⟩
      exact (Subtype.ext hzy) ▸ hz
  have hbij : Function.Bijective f :=
    ⟨LinearMap.ker_eq_bot.mp hker_bot, LinearMap.range_eq_top.mp hran_top⟩
  exact ⟨LinearEquiv.ofBijective f hbij, heq⟩

/-- Cyclic generation of a direct sum of pairwise non-isomorphic irreducibles by a single vector
with nonzero component in every summand. -/
lemma cyclic_gen_distinct_irred {K : Subgroup G} {m : ℕ}
    (U : Fin m → Submodule (ZMod p) V)
    (hirr : ∀ i, ρ.IsIrred K (U i))
    (hind : iSupIndep U)
    (hnoniso : ∀ i j, i ≠ j → ¬ ρ.IsEquiv K (U i) (U j))
    (w : Fin m → V) (hw_mem : ∀ i, w i ∈ U i) (hw_ne : ∀ i, w i ≠ 0)
    (M : Submodule (ZMod p) V) (hMinv : ρ.IsInv K M) (hsum : (∑ i, w i) ∈ M) :
    (⨆ i, U i) ≤ M := by
  induction m generalizing M with
  | zero =>
    simp
  | succ m ih =>
    let U' : Fin m → Submodule (ZMod p) V := fun i => U i.castSucc
    let Wlast : Submodule (ZMod p) V := U (Fin.last m)
    let S' : Submodule (ZMod p) V := ⨆ i, U' i
    have hS'inv : ρ.IsInv K S' := ρ.isInv_iSup (fun i => (hirr i.castSucc).2.1)
    have hdisj : Disjoint S' Wlast := by
      have h1 := iSupIndep_def.mp hind (Fin.last m)
      have hle : S' ≤ ⨆ i ≠ Fin.last m, U i := by
        refine iSup_le fun i => le_iSup_of_le i.castSucc (le_iSup_of_le (Fin.castSucc_ne_last i) le_rfl)
      exact (h1.mono_right hle).symm
    have hsum_split : (∑ i : Fin (m + 1), w i) = (∑ i : Fin m, w i.castSucc) + w (Fin.last m) :=
      Fin.sum_univ_castSucc w
    have hWlast_in_M : Wlast ≤ M := by
      by_contra hnot
      have hinf_bot : M ⊓ Wlast = ⊥ := by
        rcases (hirr (Fin.last m)).2.2 (M ⊓ Wlast) inf_le_right (ρ.isInv_inf hMinv (hirr _).2.1) with h0 | h1
        · exact h0
        · exfalso
          apply hnot
          calc Wlast = M ⊓ Wlast := h1.symm
            _ ≤ M := inf_le_left
      let N : Submodule (ZMod p) V := M ⊓ (S' ⊔ Wlast)
      have hNinv : ρ.IsInv K N := ρ.isInv_inf hMinv (ρ.isInv_sup hS'inv (hirr _).2.1)
      have hN_sum : (∑ i : Fin m, w i.castSucc) + w (Fin.last m) ∈ N := by
        refine ⟨hsum_split ▸ hsum, Submodule.add_mem_sup ?_ (hw_mem (Fin.last m))⟩
        exact S'.sum_mem (fun i _ => Submodule.mem_iSup_of_mem i (hw_mem i.castSucc))
      let S0 : Submodule (ZMod p) (S' ⊔ Wlast : Submodule (ZMod p) V) := S'.comap (S' ⊔ Wlast).subtype
      let W0 : Submodule (ZMod p) (S' ⊔ Wlast : Submodule (ZMod p) V) := Wlast.comap (S' ⊔ Wlast).subtype
      have hcompl : IsCompl S0 W0 := by
        constructor
        · rw [disjoint_iff, eq_bot_iff]
          intro x ⟨hx1, hx2⟩
          exact (Submodule.mem_bot (ZMod p)).mpr
            (Subtype.ext ((Submodule.mem_bot (ZMod p)).mp (hdisj.le_bot ⟨hx1, hx2⟩)))
        · rw [codisjoint_iff, eq_top_iff]
          intro x _
          obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.2
          have h1 : (⟨a, Submodule.mem_sup_left ha⟩ : (S' ⊔ Wlast : Submodule (ZMod p) V)) ∈ S0 := ha
          have h2 : (⟨b, Submodule.mem_sup_right hb⟩ : (S' ⊔ Wlast : Submodule (ZMod p) V)) ∈ W0 := hb
          have h3 : (⟨a, Submodule.mem_sup_left ha⟩ : (S' ⊔ Wlast : Submodule (ZMod p) V)) +
              ⟨b, Submodule.mem_sup_right hb⟩ = x := Subtype.ext hab
          rw [← h3]
          exact Submodule.add_mem_sup h1 h2
      let projS : (S' ⊔ Wlast : Submodule (ZMod p) V) →ₗ[ZMod p] S' :=
        { toFun := fun x => ⟨(Submodule.linearProjOfIsCompl S0 W0 hcompl x).1.1,
            (Submodule.linearProjOfIsCompl S0 W0 hcompl x).2⟩
          map_add' := fun a b => by ext; simp
          map_smul' := fun c a => by ext; simp }
      let projW : (S' ⊔ Wlast : Submodule (ZMod p) V) →ₗ[ZMod p] Wlast :=
        { toFun := fun x => ⟨(Submodule.linearProjOfIsCompl W0 S0 hcompl.symm x).1.1,
            (Submodule.linearProjOfIsCompl W0 S0 hcompl.symm x).2⟩
          map_add' := fun a b => by ext; simp
          map_smul' := fun c a => by ext; simp }
      have hdecomp : ∀ x : (S' ⊔ Wlast : Submodule (ZMod p) V), (projS x : V) + (projW x : V) = x.1 := by
        intro x
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.2
        let xa : (S' ⊔ Wlast : Submodule (ZMod p) V) := ⟨a, Submodule.mem_sup_left ha⟩
        let xb : (S' ⊔ Wlast : Submodule (ZMod p) V) := ⟨b, Submodule.mem_sup_right hb⟩
        have hx_eq : x = xa + xb := Subtype.ext hab.symm
        have hpa : projS xa = ⟨a, ha⟩ := by
          apply Subtype.ext
          change (Submodule.linearProjOfIsCompl S0 W0 hcompl xa).1.1 = a
          have h1 : Submodule.linearProjOfIsCompl S0 W0 hcompl xa = ⟨xa, ha⟩ :=
            Submodule.linearProjOfIsCompl_apply_left hcompl ⟨xa, ha⟩
          rw [h1]
        have hpb : projS xb = 0 := by
          apply Subtype.ext
          change (Submodule.linearProjOfIsCompl S0 W0 hcompl xb).1.1 = 0
          have h1 : Submodule.linearProjOfIsCompl S0 W0 hcompl xb = 0 :=
            Submodule.linearProjOfIsCompl_apply_right hcompl ⟨xb, hb⟩
          rw [h1]; rfl
        have hqa : projW xa = 0 := by
          apply Subtype.ext
          change (Submodule.linearProjOfIsCompl W0 S0 hcompl.symm xa).1.1 = 0
          have h1 : Submodule.linearProjOfIsCompl W0 S0 hcompl.symm xa = 0 :=
            Submodule.linearProjOfIsCompl_apply_right hcompl.symm ⟨xa, ha⟩
          rw [h1]; rfl
        have hqb : projW xb = ⟨b, hb⟩ := by
          apply Subtype.ext
          change (Submodule.linearProjOfIsCompl W0 S0 hcompl.symm xb).1.1 = b
          have h1 : Submodule.linearProjOfIsCompl W0 S0 hcompl.symm xb = ⟨xb, hb⟩ :=
            Submodule.linearProjOfIsCompl_apply_left hcompl.symm ⟨xb, hb⟩
          rw [h1]
        rw [hx_eq, map_add, map_add, hpa, hpb, hqa, hqb]
        simpa [xa, xb] using hab
      have huniq : ∀ (a : S') (b : Wlast) (x : (S' ⊔ Wlast : Submodule (ZMod p) V)),
          (a : V) + (b : V) = x.1 → projS x = a ∧ projW x = b := by
        intro a b x hx
        have h1 := hdecomp x
        rw [← hx] at h1
        have hdiff : (projS x : V) - a.1 = b.1 - (projW x : V) := by
          apply sub_eq_of_eq_add
          rw [sub_add_eq_add_sub, eq_sub_iff_add_eq, add_comm (b : V) (a : V)]
          exact h1
        have hmem : (projS x : V) - a.1 ∈ S' ⊓ Wlast :=
          ⟨S'.sub_mem (projS x).2 a.2, hdiff ▸ Wlast.sub_mem b.2 (projW x).2⟩
        have h0 : (projS x : V) - a.1 = 0 := (Submodule.mem_bot (ZMod p)).mp (hdisj.le_bot hmem)
        have h0' : b.1 - (projW x : V) = 0 := hdiff ▸ h0
        exact ⟨Subtype.ext (sub_eq_zero.mp h0), Subtype.ext (sub_eq_zero.mp h0').symm⟩
      let Nsub : Submodule (ZMod p) (S' ⊔ Wlast : Submodule (ZMod p) V) := N.comap (S' ⊔ Wlast).subtype
      let M' : Submodule (ZMod p) V := (Nsub.map projS).map S'.subtype
      have hM'inv : ρ.IsInv K M' := by
        intro k hk v hv
        rcases hv with ⟨a, ⟨x, hxN, rfl⟩, rfl⟩
        let x' : (S' ⊔ Wlast : Submodule (ZMod p) V) :=
          ⟨ρ.act k x.1, (ρ.isInv_sup hS'inv (hirr _).2.1) k hk x.1 x.2⟩
        have hx'N : x' ∈ Nsub := hNinv k hk x.1 hxN
        let a' : S' := ⟨ρ.act k (projS x).1, hS'inv k hk _ (projS x).2⟩
        let b' : Wlast := ⟨ρ.act k (projW x).1, (hirr _).2.1 k hk _ (projW x).2⟩
        have hsum' : (a' : V) + (b' : V) = x'.1 := by
          change ρ.act k (projS x).1 + ρ.act k (projW x).1 = ρ.act k x.1
          rw [← map_add, hdecomp x]
        have hpa := (huniq a' b' x' hsum').1
        exact ⟨projS x', ⟨x', hx'N, rfl⟩, congrArg Subtype.val hpa⟩
      have hM'sum : (∑ i : Fin m, w i.castSucc) ∈ M' := by
        let x0 : (S' ⊔ Wlast : Submodule (ZMod p) V) :=
          ⟨(∑ i : Fin m, w i.castSucc) + w (Fin.last m), hN_sum.2⟩
        let a0 : S' := ⟨∑ i : Fin m, w i.castSucc,
          S'.sum_mem (fun i _ => Submodule.mem_iSup_of_mem i (hw_mem i.castSucc))⟩
        let b0 : Wlast := ⟨w (Fin.last m), hw_mem (Fin.last m)⟩
        have hp0 := (huniq a0 b0 x0 rfl).1
        exact ⟨projS x0, ⟨x0, hN_sum, rfl⟩, congrArg Subtype.val hp0⟩
      have hind' : iSupIndep U' := by
        rw [iSupIndep_def]
        intro i
        have h1 := iSupIndep_def.mp hind i.castSucc
        have hle : (⨆ j ≠ i, U' j) ≤ (⨆ k ≠ i.castSucc, U k) :=
          iSup_le fun j => iSup_le fun hji =>
            le_iSup_of_le j.castSucc (le_iSup_of_le (fun heq => hji (Fin.castSucc_inj.mp heq)) le_rfl)
        exact h1.mono_right hle
      have hS'_le_M' : S' ≤ M' := ih U' (fun i => hirr i.castSucc) hind'
        (fun i j hij => hnoniso i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
        (fun i => w i.castSucc) (fun i => hw_mem i.castSucc) (fun i => hw_ne i.castSucc)
        M' hM'inv hM'sum
      let fS : Nsub →ₗ[ZMod p] S' := projS.comp Nsub.subtype
      have hfS_inj : Function.Injective fS := by
        rw [← LinearMap.ker_eq_bot, eq_bot_iff]
        intro x hx
        have hps0 : (projS x.1 : V) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hx)
        have hxW : x.1.1 ∈ Wlast := by
          have hd := hdecomp x.1
          rw [hps0, zero_add] at hd
          exact hd ▸ (projW x.1).2
        have hxMW : x.1.1 ∈ M ⊓ Wlast := ⟨x.2.1, hxW⟩
        rw [hinf_bot] at hxMW
        exact (Submodule.mem_bot (ZMod p)).mpr
          (Subtype.ext (Subtype.ext ((Submodule.mem_bot (ZMod p)).mp hxMW)))
      have hfS_surj : Function.Surjective fS := by
        intro a
        have ha : (a : V) ∈ M' := hS'_le_M' a.2
        rcases ha with ⟨a', ⟨x, hxN, rfl⟩, haeq⟩
        exact ⟨⟨x, hxN⟩, Subtype.ext haeq⟩
      let eS : S' ≃ₗ[ZMod p] Nsub := (LinearEquiv.ofBijective fS ⟨hfS_inj, hfS_surj⟩).symm
      let φ : S' →ₗ[ZMod p] Wlast := (projW.comp Nsub.subtype).comp eS.toLinearMap
      have hφ_graph : ∀ a : S', (a : V) + (φ a : V) ∈ N := by
        intro a
        have h1 : fS (eS a) = a := LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective fS ⟨hfS_inj, hfS_surj⟩) a
        have hd := hdecomp (eS a).1
        have hps : (projS (eS a).1 : V) = a.1 := congrArg Subtype.val h1
        rw [hps] at hd
        exact hd ▸ (eS a).2
      have hφ_equiv : ∀ k ∈ K, ∀ (a a' : S'), a'.1 = ρ.act k a.1 → (φ a' : V) = ρ.act k (φ a).1 := by
        intro k hk a a' ha
        have hmem1 : (a' : V) + (φ a' : V) ∈ N := hφ_graph a'
        have hmem2 : (a' : V) + ρ.act k (φ a).1 ∈ N := by
          have h := hNinv k hk _ (hφ_graph a)
          rw [map_add, ← ha] at h
          exact h
        have hdiff : (φ a' : V) - ρ.act k (φ a).1 ∈ M ⊓ Wlast := by
          have hd := N.sub_mem hmem1 hmem2
          have heq : (a'.1 + (φ a').1) - (a'.1 + ρ.act k (φ a).1) = (φ a').1 - ρ.act k (φ a).1 := by abel
          rw [heq] at hd
          exact ⟨hd.1, Wlast.sub_mem (φ a').2 ((hirr _).2.1 k hk _ (φ a).2)⟩
        rw [hinf_bot] at hdiff
        exact sub_eq_zero.mp ((Submodule.mem_bot (ZMod p)).mp hdiff)
      have hφ_zero_i : ∀ i : Fin m, ∀ (u : V) (hu : u ∈ U' i), φ ⟨u, Submodule.mem_iSup_of_mem i hu⟩ = 0 := by
        intro i
        let incl : U' i →ₗ[ZMod p] S' := Submodule.inclusion (le_iSup U' i)
        let ψ : U' i →ₗ[ZMod p] Wlast := φ.comp incl
        by_cases hψ : ψ = 0
        · intro u hu
          exact LinearMap.congr_fun hψ ⟨u, hu⟩
        · exfalso
          have hiso := ρ.schur (hirr i.castSucc) (hirr (Fin.last m)) ψ
            (fun k hk u u' hu => hφ_equiv k hk (incl u) (incl u') hu) hψ
          exact hnoniso i.castSucc (Fin.last m) (Fin.castSucc_ne_last i) hiso
      let a0 : S' := ⟨∑ i : Fin m, w i.castSucc,
        S'.sum_mem (fun i _ => Submodule.mem_iSup_of_mem i (hw_mem i.castSucc))⟩
      have hφa0 : φ a0 = 0 := by
        have ha0_eq : a0 = ∑ i : Fin m, (⟨w i.castSucc, Submodule.mem_iSup_of_mem i (hw_mem i.castSucc)⟩ : S') := by
          ext; simp [a0]
        rw [ha0_eq, map_sum]
        exact Finset.sum_eq_zero (fun i _ => hφ_zero_i i (w i.castSucc) (hw_mem i.castSucc))
      have hmem_a0 : (a0 : V) ∈ N := by
        have h := hφ_graph a0
        rw [hφa0] at h
        simpa using h
      have hwlast_mem : w (Fin.last m) ∈ M ⊓ Wlast := by
        have hsub := N.sub_mem hN_sum hmem_a0
        have heq : ((∑ i : Fin m, w i.castSucc) + w (Fin.last m)) - a0.1 = w (Fin.last m) := by
          simp [a0]
        rw [heq] at hsub
        exact ⟨hsub.1, hw_mem (Fin.last m)⟩
      rw [hinf_bot] at hwlast_mem
      exact hw_ne (Fin.last m) ((Submodule.mem_bot (ZMod p)).mp hwlast_mem)
    have hsum' : (∑ i : Fin m, w i.castSucc) ∈ M := by
      have h := M.sub_mem hsum (hWlast_in_M (hw_mem (Fin.last m)))
      rw [hsum_split, add_sub_cancel_right] at h
      exact h
    have hind' : iSupIndep U' := by
      rw [iSupIndep_def]
      intro i
      have h1 := iSupIndep_def.mp hind i.castSucc
      have hle : (⨆ j ≠ i, U' j) ≤ (⨆ k ≠ i.castSucc, U k) :=
        iSup_le fun j => iSup_le fun hji =>
          le_iSup_of_le j.castSucc (le_iSup_of_le (fun heq => hji (Fin.castSucc_inj.mp heq)) le_rfl)
      exact h1.mono_right hle
    have hS'_le_M : S' ≤ M := ih U' (fun i => hirr i.castSucc) hind'
      (fun i j hij => hnoniso i.castSucc j.castSucc (fun h => hij (Fin.castSucc_inj.mp h)))
      (fun i => w i.castSucc) (fun i => hw_mem i.castSucc) (fun i => hw_ne i.castSucc)
      M hMinv hsum'
    refine iSup_le fun i => ?_
    refine Fin.lastCases hWlast_in_M (fun j => (le_iSup U' j).trans hS'_le_M) i

def kSpan (K : Subgroup G) (X : Finset V) : Submodule (ZMod p) V :=
  Submodule.span (ZMod p) {v : V | ∃ k ∈ K, ∃ x ∈ X, v = ρ.act k x}

lemma isInv_kSpan (K : Subgroup G) (X : Finset V) : ρ.IsInv K (ρ.kSpan K X) := by
  intro k hk v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    rcases hy with ⟨k', hk', x, hx, rfl⟩
    refine Submodule.subset_span ⟨k * k', K.mul_mem hk hk', x, hx, ?_⟩
    rw [ρ.act_mul_apply]
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

lemma mem_kSpan_of_mem (K : Subgroup G) {X : Finset V} {x : V} (hx : x ∈ X) :
    x ∈ ρ.kSpan K X := by
  refine Submodule.subset_span ⟨1, K.one_mem, x, hx, ?_⟩
  rw [ρ.act_one]; rfl

/-- Iterative kernel descent. -/
lemma iterative_kernel_descent {K : Subgroup G} (hcop : Nat.Coprime p (Nat.card K))
    {M_bound T : ℕ} (hT : 1 ≤ T)
    (hker_bound : ∀ K' ≤ K, ∀ W : Submodule (ZMod p) V, ρ.IsIrred K' W →
      ((ρ.actionKer K' W).subgroupOf K').index ≤ M_bound) :
    ∃ (K_star : Subgroup G) (Y : Finset G) (X : Finset V),
      K_star ≤ K ∧ (∀ y ∈ Y, y ∈ K) ∧
      Y.card ≤ (Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) / T) * Nat.log 2 M_bound ∧
      K_star ⊔ Subgroup.closure (Y : Set G) = K ∧
      X.card ≤ T ∧
      ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X = ⊤ := by
  classical
  have : Module.Finite (ZMod p) V := Module.Finite.of_finite
  suffices ∀ d : ℕ, ∀ K₀ ≤ K,
      Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) - Module.finrank (ZMod p) (ρ.fixedSubspace K₀) ≤ d →
      ∃ (K_star : Subgroup G) (Y : Finset G) (X : Finset V),
        K_star ≤ K₀ ∧ (∀ y ∈ Y, y ∈ K₀) ∧
        Y.card ≤ (d / T) * Nat.log 2 M_bound ∧
        K_star ⊔ Subgroup.closure (Y : Set G) = K₀ ∧
        X.card ≤ T ∧
        ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X = ⊤ by
    exact this _ K le_rfl (Nat.sub_le _ _)
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro K₀ hK₀K hd
    have hcop₀ : Nat.Coprime p (Nat.card K₀) :=
      hcop.coprime_dvd_right (Subgroup.card_dvd_of_le hK₀K)
    obtain ⟨W_plus, -, hW_inv, hW_sup, hW_inf⟩ :=
      ρ.maschke hcop₀ (ρ.isInv_fixedSubspace K₀) (ρ.isInv_top K₀) le_top
    obtain ⟨m, U, hUirr, hUsup, hUind⟩ := ρ.exists_irred_decomp hcop₀ W_plus hW_inv
    by_cases hbig : ∃ i₀ : Fin m, T ≤ (Finset.univ.filter fun i => ρ.IsEquiv K₀ (U i₀) (U i)).card
    · obtain ⟨i₀, hi₀⟩ := hbig
      let C₀ : Finset (Fin m) := Finset.univ.filter fun i => ρ.IsEquiv K₀ (U i₀) (U i)
      have hTC₀ : T ≤ C₀.card := hi₀
      let K₁ : Subgroup G := ρ.actionKer K₀ (U i₀)
      have hK₁le : K₁ ≤ K₀ := ρ.actionKer_le K₀ (U i₀)
      have hfix_le : ρ.fixedSubspace K₀ ⊔ (⨆ i ∈ C₀, U i) ≤ ρ.fixedSubspace K₁ := by
        refine sup_le ?_ ?_
        · intro v hv k hk
          exact hv k (hK₁le hk)
        · refine iSup₂_le fun i hi v hv k hk => ?_
          have heq : ρ.IsEquiv K₀ (U i₀) (U i) := (Finset.mem_filter.mp hi).2
          have hker_eq := ρ.actionKer_eq_of_isEquiv (hUirr i₀).2.1 heq
          have hk' : k ∈ ρ.actionKer K₀ (U i) := hker_eq ▸ hk
          exact hk'.2 v hv
      have hdim_C₀ : C₀.card ≤ Module.finrank (ZMod p) (⨆ i ∈ C₀, U i : Submodule (ZMod p) V) := by
        have hstep : ∀ S : Finset (Fin m),
            S.card ≤ Module.finrank (ZMod p) (⨆ i ∈ S, U i : Submodule (ZMod p) V) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simp
          | insert a S ha ihS =>
            rw [Finset.card_insert_of_notMem ha]
            have hsup_eq : (⨆ i ∈ insert a S, U i) = U a ⊔ (⨆ i ∈ S, U i) := by
              apply le_antisymm
              · refine iSup₂_le fun i hi => ?_
                rcases Finset.mem_insert.mp hi with rfl | hiS
                · exact le_sup_left
                · exact (le_iSup₂ (f := fun j (_ : j ∈ S) => U j) i hiS).trans le_sup_right
              · exact sup_le (le_iSup₂ (f := fun j (_ : j ∈ insert a S) => U j) a (Finset.mem_insert_self a S))
                  (iSup₂_le fun i hi => le_iSup₂ (f := fun j (_ : j ∈ insert a S) => U j) i (Finset.mem_insert_of_mem hi))
            rw [hsup_eq]
            have hdisj_a : Disjoint (U a) (⨆ i ∈ S, U i) := by
              have h1 := iSupIndep_def.mp hUind a
              refine h1.mono_right (iSup₂_le fun j hj => ?_)
              exact le_iSup_of_le j (le_iSup_of_le (fun heq => ha (heq ▸ hj)) le_rfl)
            have hdim_add := Submodule.finrank_sup_add_finrank_inf_eq (U a) (⨆ i ∈ S, U i)
            rw [disjoint_iff.mp hdisj_a, finrank_bot, add_zero] at hdim_add
            have hpos_a : 1 ≤ Module.finrank (ZMod p) (U a) := by
              by_contra h0
              have h0' : Module.finrank (ZMod p) (U a) = 0 := by omega
              exact (hUirr a).1 (Submodule.finrank_eq_zero.mp h0')
            omega
        exact hstep C₀
      have hdisj_fix : Disjoint (ρ.fixedSubspace K₀) (⨆ i ∈ C₀, U i) := by
        have hleW : (⨆ i ∈ C₀, U i) ≤ W_plus := by
          rw [← hUsup]; exact iSup₂_le fun i _ => le_iSup U i
        rw [disjoint_iff]
        exact le_bot_iff.mp ((inf_le_inf_left _ hleW).trans hW_inf.le)
      have hdim_fix1 : Module.finrank (ZMod p) (ρ.fixedSubspace K₀) + T ≤
          Module.finrank (ZMod p) (ρ.fixedSubspace K₁) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (ρ.fixedSubspace K₀) (⨆ i ∈ C₀, U i)
        rw [disjoint_iff.mp hdisj_fix, finrank_bot, add_zero] at h1
        have h2 := Submodule.finrank_mono hfix_le
        omega
      obtain ⟨Y₀, hY₀card, hY₀eq⟩ := exists_finset_sup_closure_eq_top (K₁.subgroupOf K₀)
      have hidx_le : (K₁.subgroupOf K₀).index ≤ M_bound := hker_bound K₀ hK₀K (U i₀) (hUirr i₀)
      have hY₀log : Y₀.card ≤ Nat.log 2 M_bound := hY₀card.trans (Nat.log_mono_right hidx_le)
      let Y_step : Finset G := Y₀.image Subtype.val
      have hY_step_card : Y_step.card ≤ Nat.log 2 M_bound := Finset.card_image_le.trans hY₀log
      have hY_step_mem : ∀ y ∈ Y_step, y ∈ K₀ := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, _, rfl⟩
        exact z.2
      have hK₁_sup : K₁ ⊔ Subgroup.closure (Y_step : Set G) = K₀ := by
        apply le_antisymm
        · exact sup_le hK₁le ((Subgroup.closure_le K₀).mpr fun y hy => hY_step_mem y hy)
        · intro g hg
          have hmem : (⟨g, hg⟩ : K₀) ∈ K₁.subgroupOf K₀ ⊔ Subgroup.closure (Y₀ : Set K₀) := by
            rw [hY₀eq]; trivial
          have hmap := Subgroup.mem_map_of_mem K₀.subtype hmem
          rw [Subgroup.map_sup, MonoidHom.map_closure] at hmap
          have hsub_map : (K₁.subgroupOf K₀).map K₀.subtype = K₁ := by
            ext x
            simp only [Subgroup.mem_map, Subgroup.mem_subgroupOf, Subgroup.coe_subtype]
            exact ⟨fun ⟨y, hy, hyx⟩ => hyx ▸ hy, fun hx => ⟨⟨x, hK₁le hx⟩, hx, rfl⟩⟩
          rw [hsub_map] at hmap
          simpa [Y_step, Finset.coe_image] using hmap
      have hd_pos : T ≤ d := by
        have hle_top := Submodule.finrank_mono (le_top : ρ.fixedSubspace K₁ ≤ ⊤)
        omega
      have hlt_d : d - T < d := by omega
      have hd₁ : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) V) -
          Module.finrank (ZMod p) (ρ.fixedSubspace K₁) ≤ d - T := by omega
      obtain ⟨K_star, Y_rest, X, hKs_le, hYr_mem, hYr_card, hYr_eq, hXcard, hXspan⟩ :=
        ih (d - T) hlt_d K₁ (hK₁le.trans hK₀K) hd₁
      refine ⟨K_star, Y_rest ∪ Y_step, X, hKs_le.trans hK₁le, ?_, ?_, ?_, hXcard, hXspan⟩
      · intro y hy
        rcases Finset.mem_union.mp hy with h1 | h2
        · exact hK₁le (hYr_mem y h1)
        · exact hY_step_mem y h2
      · have hdiv_eq : (d - T) / T + 1 = d / T := by
          have := Nat.div_eq_sub_div (by omega : 0 < T) hd_pos
          omega
        calc (Y_rest ∪ Y_step).card ≤ Y_rest.card + Y_step.card := Finset.card_union_le _ _
          _ ≤ ((d - T) / T) * Nat.log 2 M_bound + Nat.log 2 M_bound := add_le_add hYr_card hY_step_card
          _ = ((d - T) / T + 1) * Nat.log 2 M_bound := by ring
          _ = (d / T) * Nat.log 2 M_bound := by rw [hdiv_eq]
      · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc, hYr_eq, hK₁_sup]
    · push Not at hbig
      let cls (i : Fin m) : Finset (Fin m) :=
        Finset.univ.filter fun j => ρ.IsEquiv K₀ (U i) (U j)
      have hcls_lt : ∀ i : Fin m, (cls i).card < T := hbig
      have hw_ex : ∀ i : Fin m, ∃ v : V, v ∈ U i ∧ v ≠ 0 := by
        intro i
        by_contra hall
        push Not at hall
        apply (hUirr i).1
        rw [eq_bot_iff]
        intro v hv
        exact (Submodule.mem_bot (ZMod p)).mpr (hall v hv)
      choose w hw_mem hw_ne using hw_ex
      let pos (i : Fin m) : Fin T :=
        ⟨((cls i).filter (· < i)).card, by
          calc ((cls i).filter (· < i)).card ≤ (cls i).card := Finset.card_filter_le _ _
            _ < T := hcls_lt i⟩
      have hpos_inj : ∀ i j : Fin m, i ≠ j → ρ.IsEquiv K₀ (U i) (U j) → pos i ≠ pos j := by
        intro i j hij heq
        have hcls_eq : cls i = cls j := by
          ext k
          simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun h => ρ.isEquiv_trans (hUirr i).2.1 (ρ.isEquiv_symm (hUirr i).2.1 heq) h,
            fun h => ρ.isEquiv_trans (hUirr j).2.1 heq h⟩
        intro hpeq
        have hcard_eq : ((cls i).filter (· < i)).card = ((cls j).filter (· < j)).card :=
          congrArg Fin.val hpeq
        rw [hcls_eq] at hcard_eq
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have hss : (cls j).filter (· < i) ⊂ (cls j).filter (· < j) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun k hk => ?_, fun h => ?_⟩
            · simp only [Finset.mem_filter] at hk ⊢
              exact ⟨hk.1, hk.2.trans hlt⟩
            · have hi_in : i ∈ (cls j).filter (· < j) := by
                simp only [Finset.mem_filter, cls, Finset.mem_univ, true_and]
                exact ⟨ρ.isEquiv_symm (hUirr i).2.1 heq, hlt⟩
              rw [← h, Finset.mem_filter] at hi_in
              exact lt_irrefl i hi_in.2
          exact (Finset.card_lt_card hss).ne hcard_eq
        · have hss : (cls j).filter (· < j) ⊂ (cls j).filter (· < i) := by
            rw [Finset.ssubset_iff_subset_ne]
            refine ⟨fun k hk => ?_, fun h => ?_⟩
            · simp only [Finset.mem_filter] at hk ⊢
              exact ⟨hk.1, hk.2.trans hgt⟩
            · have hj_in : j ∈ (cls j).filter (· < i) := by
                simp only [Finset.mem_filter, cls, Finset.mem_univ, true_and]
                exact ⟨ρ.isEquiv_refl, hgt⟩
              rw [← h, Finset.mem_filter] at hj_in
              exact lt_irrefl j hj_in.2
          exact (Finset.card_lt_card hss).ne hcard_eq.symm
      let layer (t : Fin T) : Finset (Fin m) := Finset.univ.filter (fun i => pos i = t)
      let xvec (t : Fin T) : V := ∑ i ∈ layer t, w i
      let X : Finset V := Finset.univ.image xvec
      refine ⟨K₀, ∅, X, le_rfl, fun _ h => (Finset.notMem_empty _ h).elim, Nat.zero_le _,
        by simp, ?_, ?_⟩
      · calc X.card ≤ (Finset.univ : Finset (Fin T)).card := Finset.card_image_le
          _ = T := by simp
      · rw [eq_top_iff, ← hW_sup]
        refine sup_le le_sup_left ?_
        rw [← hUsup]
        refine iSup_le fun i => ?_
        let t := pos i
        have hi_mem : i ∈ layer t := by simp [layer, t]
        let e_t : Fin (layer t).card ≃ layer t :=
          (Fintype.equivFinOfCardEq (Fintype.card_coe (layer t))).symm
        let Ut : Fin (layer t).card → Submodule (ZMod p) V := fun j => U (e_t j).1
        have hUt_irr : ∀ j, ρ.IsIrred K₀ (Ut j) := fun j => hUirr (e_t j).1
        have hUt_ind : iSupIndep Ut := by
          rw [iSupIndep_def]
          intro j
          have h1 := iSupIndep_def.mp hUind (e_t j).1
          refine h1.mono_right (iSup_le fun j' => iSup_le fun hjj' => ?_)
          have hne : (e_t j').1 ≠ (e_t j).1 := fun h => hjj' (e_t.injective (Subtype.ext h))
          exact le_iSup_of_le (e_t j').1 (le_iSup_of_le hne le_rfl)
        have hUt_noniso : ∀ j₁ j₂, j₁ ≠ j₂ → ¬ ρ.IsEquiv K₀ (Ut j₁) (Ut j₂) := by
          intro j₁ j₂ hne heq
          have hne' : (e_t j₁).1 ≠ (e_t j₂).1 := fun h => hne (e_t.injective (Subtype.ext h))
          have hp1 : pos (e_t j₁).1 = t := (Finset.mem_filter.mp (e_t j₁).2).2
          have hp2 : pos (e_t j₂).1 = t := (Finset.mem_filter.mp (e_t j₂).2).2
          exact hpos_inj _ _ hne' heq (hp1.trans hp2.symm)
        have hsum_eq : (∑ j : Fin (layer t).card, w (e_t j).1) = xvec t := by
          calc ∑ j : Fin (layer t).card, w (e_t j).1
              = ∑ a : layer t, w a.1 := Fintype.sum_equiv e_t _ _ (fun _ => rfl)
            _ = ∑ a ∈ layer t, w a := Finset.sum_coe_sort (layer t) w
            _ = xvec t := rfl
        have hx_in : xvec t ∈ ρ.kSpan K₀ X :=
          ρ.mem_kSpan_of_mem K₀ (Finset.mem_image_of_mem xvec (Finset.mem_univ t))
        have hle_span := ρ.cyclic_gen_distinct_irred Ut hUt_irr hUt_ind hUt_noniso
          (fun j => w (e_t j).1) (fun j => hw_mem _) (fun j => hw_ne _)
          (ρ.kSpan K₀ X) (ρ.isInv_kSpan K₀ X) (hsum_eq ▸ hx_in)
        let j0 : Fin (layer t).card := e_t.symm ⟨i, hi_mem⟩
        have hUi_eq : U i = Ut j0 := by simp [Ut, j0]
        rw [hUi_eq]
        exact ((le_iSup Ut j0).trans hle_span).trans le_sup_right

end LinAction

end RepTheory

/- ### Section 4: Atomic Lemma (Elementary Abelian `p`-Kernel + Nilpotent Quotient) -/

lemma atomic_elem_abelian_step {p M n : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hGcard : ∀ i, Nat.card (G i) ≤ M)
    (Vi : ∀ i, Subgroup (G i)) [∀ i, (Vi i).Normal]
    (hVicomm : ∀ i, ∀ a ∈ Vi i, ∀ b ∈ Vi i, a * b = b * a)
    (hViexp : ∀ i, ∀ a ∈ Vi i, a ^ p = 1)
    (H : Subgroup (∀ i, G i))
    (V : Subgroup H)
    (hVdef : ∀ h : H, h ∈ V ↔ ∀ i, h.1 i ∈ Vi i)
    [hVn : V.Normal]
    [Group.IsNilpotent (H ⧸ V)] :
    ∃ (A : Subgroup H) (X : Finset H),
      Group.IsNilpotent A ∧
      X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) ∧
      A ⊔ Subgroup.closure (X : Set H) = ⊤ := by
  classical
  have : Finite H := Subtype.finite
  have hVcomm : ∀ a ∈ V, ∀ b ∈ V, a * b = b * a := fun a ha b hb => by
    ext i; exact hVicomm i (a.1 i) ((hVdef a).mp ha i) (b.1 i) ((hVdef b).mp hb i)
  have hVexp : ∀ a ∈ V, a ^ p = 1 := fun a ha => by
    ext i
    have h1 : ((a ^ p : H).1 i) = (a.1 i) ^ p := by simp
    rw [h1, hViexp i (a.1 i) ((hVdef a).mp ha i)]
    rfl
  let Qbar : Sylow p (H ⧸ V) := Classical.arbitrary (Sylow p (H ⧸ V))
  haveI : Qbar.toSubgroup.Normal := inferInstance
  let π : H →* H ⧸ V := QuotientGroup.mk' V
  let P : Subgroup H := Qbar.toSubgroup.comap π
  haveI : P.Normal := Subgroup.Normal.comap (inferInstance : Qbar.toSubgroup.Normal) π
  have hVP : V ≤ P := fun v hv => by
    change π v ∈ Qbar.toSubgroup
    have h1 : π v = 1 := (QuotientGroup.eq_one_iff v).mpr hv
    rw [h1]
    exact Qbar.toSubgroup.one_mem
  have hV_pgroup : IsPGroup p V := by
    intro v
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact Subtype.ext (hVexp v.1 v.2)
  have hP_pgroup : IsPGroup p P := by
    rw [IsPGroup.iff_card]
    obtain ⟨kV, hkV⟩ := IsPGroup.iff_card.mp hV_pgroup
    obtain ⟨kQ, hkQ⟩ := IsPGroup.iff_card.mp Qbar.isPGroup'
    have hVsub : V.subgroupOf P ≃* V := Subgroup.subgroupOfEquivOfLe hVP
    have hquot_equiv : (P ⧸ V.subgroupOf P) ≃* Qbar.toSubgroup := by
      let f : P →* Qbar.toSubgroup :=
        { toFun := fun x => ⟨π x.1, x.2⟩
          map_one' := by ext; simp
          map_mul' := fun a b => by ext; simp }
      have hf_surj : Function.Surjective f := by
        rintro ⟨q, hq⟩
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective V q
        exact ⟨⟨h, hq⟩, rfl⟩
      have hf_ker : f.ker = V.subgroupOf P := by
        ext x
        simp [f, MonoidHom.mem_ker, Subgroup.mem_subgroupOf, π, QuotientGroup.eq_one_iff]
      exact (QuotientGroup.quotientMulEquivOfEq hf_ker.symm).trans
        (QuotientGroup.quotientKerEquivOfSurjective f hf_surj)
    have hcardP : Nat.card P = Nat.card Qbar.toSubgroup * Nat.card V := by
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (V.subgroupOf P)
      rw [h1, Nat.card_congr hquot_equiv.toEquiv, Nat.card_congr hVsub.toEquiv]
    refine ⟨kQ + kV, ?_⟩
    rw [hcardP, hkQ, hkV, pow_add]
  have hP_idx_cop : Nat.Coprime (Nat.card P) P.index := by
    obtain ⟨kP, hkP⟩ := IsPGroup.iff_card.mp hP_pgroup
    rw [hkP]
    refine Nat.Coprime.pow_left kP ?_
    have hidx_eq : P.index = Qbar.toSubgroup.index :=
      Subgroup.index_comap_of_surjective Qbar.toSubgroup (QuotientGroup.mk'_surjective V)
    rw [hidx_eq]
    exact (hp.out.coprime_iff_not_dvd).mpr (Sylow.not_dvd_index Qbar)
  obtain ⟨K, hPK⟩ := Subgroup.exists_right_complement'_of_coprime hP_idx_cop
  have hKcard : Nat.card K = P.index := by
    have hbij : Function.Bijective (fun x : P × K => x.1.1 * x.2.1) := hPK
    have hprod : Nat.card P * Nat.card K = Nat.card H := by
      rw [← Nat.card_prod]
      exact Nat.card_congr (Equiv.ofBijective _ hbij)
    have hidx := P.index_mul_card
    have hposP : 0 < Nat.card P := Nat.card_pos
    nlinarith
  have hKcop : Nat.Coprime p (Nat.card K) := by
    rw [hKcard]
    have hidx_eq : P.index = Qbar.toSubgroup.index :=
      Subgroup.index_comap_of_surjective Qbar.toSubgroup (QuotientGroup.mk'_surjective V)
    rw [hidx_eq]
    exact (hp.out.coprime_iff_not_dvd).mpr (Sylow.not_dvd_index Qbar)
  have hK_nilp : Group.IsNilpotent K := by
    let fK : K →* (H ⧸ P) := (QuotientGroup.mk' P).comp K.subtype
    have hfK_inj : Function.Injective fK := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro k hk
      rw [MonoidHom.mem_ker] at hk
      have hkP : k.1 ∈ P := (QuotientGroup.eq_one_iff k.1).mp hk
      have hdisj : P ⊓ K = ⊥ := hPK.disjoint.eq_bot
      have hmem : k.1 ∈ P ⊓ K := ⟨hkP, k.2⟩
      rw [hdisj, Subgroup.mem_bot] at hmem
      exact Subtype.ext hmem
    have hfK_surj : Function.Surjective fK := by
      intro q
      obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective P q
      obtain ⟨⟨p0, k0⟩, hpk⟩ := hPK.2 h
      dsimp only at hpk
      refine ⟨k0, ?_⟩
      change QuotientGroup.mk' P k0.1 = QuotientGroup.mk' P h
      have hp1 : QuotientGroup.mk' P p0.1 = 1 := (QuotientGroup.eq_one_iff p0.1).mpr p0.2
      rw [← hpk, map_mul, hp1, one_mul]
    have heK : K ≃* (H ⧸ P) := MulEquiv.ofBijective fK ⟨hfK_inj, hfK_surj⟩
    have hHP_nilp : Group.IsNilpotent (H ⧸ P) := by
      let g : (H ⧸ V) →* (H ⧸ P) := QuotientGroup.map V P (MonoidHom.id H) hVP
      have hg_surj : Function.Surjective g := by
        intro q
        obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective P q
        exact ⟨QuotientGroup.mk' V h, rfl⟩
      exact Group.nilpotent_of_surjective g hg_surj
    exact Group.nilpotent_of_mulEquiv heK.symm
  have hKP : ∀ k ∈ K, ∀ x ∈ P, x⁻¹ * (k * x * k⁻¹) ∈ V := by
    intro k hk x hx
    rw [← QuotientGroup.eq_one_iff (N := V)]
    change π (x⁻¹ * (k * x * k⁻¹)) = 1
    obtain ⟨kx, hkx⟩ := orderOf_eq_prime_pow_of_isPGroup hp.out Qbar.isPGroup' ⟨π x, hx⟩
    have hord_x : orderOf (π x) = p ^ kx := by
      rw [← hkx]
      exact Subgroup.orderOf_coe (⟨π x, hx⟩ : Qbar.toSubgroup)
    have hord_k_dvd : orderOf (π k) ∣ Nat.card K := by
      have h1 : orderOf (π k) ∣ orderOf (⟨k, hk⟩ : K) :=
        orderOf_map_dvd (π.comp K.subtype) ⟨k, hk⟩
      exact h1.trans (orderOf_dvd_natCard (x := (⟨k, hk⟩ : K)))
    have hcop_xk : Nat.Coprime (orderOf (π x)) (orderOf (π k)) := by
      rw [hord_x]
      exact (hKcop.coprime_dvd_right hord_k_dvd).pow_left kx
    have hcomm := commute_of_coprime_order_nilpotent hcop_xk
    simp only [map_mul, map_inv]
    calc (π x)⁻¹ * (π k * π x * (π k)⁻¹)
        = (π x)⁻¹ * (π x * π k * (π k)⁻¹) := by rw [← hcomm]
      _ = 1 := by group
  letI : CommGroup V :=
    { (inferInstance : Group V) with
      mul_comm := fun a b => Subtype.ext (hVcomm a.1 a.2 b.1 b.2) }
  have hexpAdd : ∀ v : Additive V, p • v = 0 := fun v => by
    change Additive.ofMul ((Additive.toMul v) ^ p) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (hVexp (Additive.toMul v).1 (Additive.toMul v).2)
  letI : Module (ZMod p) (Additive V) := zmodModuleOfExp hexpAdd
  have hsmul : ∀ (a : ZMod p) (v : Additive V), a • v = a.val • v := fun _ _ => rfl
  have hAddFin : Finite (Additive V) := Subtype.finite
  letI : Fintype (Additive V) := Fintype.ofFinite (Additive V)
  let ρ : LinAction p H (Additive V) :=
    { act := fun g =>
        linearMapOfAddMonoidHom hsmul hsmul
          { toFun := fun v => Additive.ofMul ⟨g * (Additive.toMul v).1 * g⁻¹,
              hVn.conj_mem _ (Additive.toMul v).2 g⟩
            map_zero' := by
              change Additive.ofMul (⟨g * 1 * g⁻¹, _⟩ : V) = Additive.ofMul 1
              congr 1; ext; simp
            map_add' := fun u v => by
              change Additive.ofMul (⟨g * ((Additive.toMul u).1 * (Additive.toMul v).1) * g⁻¹, _⟩ : V) =
                Additive.ofMul (⟨g * (Additive.toMul u).1 * g⁻¹ * (g * (Additive.toMul v).1 * g⁻¹), _⟩ : V)
              congr 1; ext; group }
      act_one := by
        apply LinearMap.ext; intro v
        apply Additive.toMul.injective; apply Subtype.ext
        change 1 * (Additive.toMul v).1 * 1⁻¹ = (Additive.toMul v).1
        simp
      act_mul := fun g₁ g₂ => by
        apply LinearMap.ext; intro v
        apply Additive.toMul.injective; apply Subtype.ext
        change (g₁ * g₂) * (Additive.toMul v).1 * (g₁ * g₂)⁻¹ =
          g₁ * (g₂ * (Additive.toMul v).1 * g₂⁻¹) * g₁⁻¹
        group }
  have hρ_apply : ∀ (g : H) (v : Additive V),
      (Additive.toMul (ρ.act g v)).1 = g * (Additive.toMul v).1 * g⁻¹ := fun _ _ => rfl
  have hker_bound : ∀ K' ≤ K, ∀ W : Submodule (ZMod p) (Additive V), ρ.IsIrred K' W →
      ((ρ.actionKer K' W).subgroupOf K').index ≤ M := by
    intro K' _ W hWirr
    have hne0 : ∃ v ∈ W, v ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hWirr.1 (eq_bot_iff.mpr fun v hv => (Submodule.mem_bot (ZMod p)).mpr (hall v hv))
    obtain ⟨v0, hv0W, hv0ne⟩ := hne0
    have hex_coord : ∃ i : Fin n, (Additive.toMul v0).1.1 i ≠ 1 := by
      by_contra hall
      push Not at hall
      apply hv0ne
      change v0 = Additive.ofMul 1
      have h1 : Additive.toMul v0 = 1 := Subtype.ext (Subtype.ext (funext hall))
      simpa using congrArg Additive.ofMul h1
    obtain ⟨i0, hi0⟩ := hex_coord
    let ker_i0 : Submodule (ZMod p) (Additive V) :=
      { carrier := {v : Additive V | (Additive.toMul v).1.1 i0 = 1}
        add_mem' := fun {a b} ha hb => by
          change (Additive.toMul a).1.1 i0 * (Additive.toMul b).1.1 i0 = 1
          rw [ha, hb, mul_one]
        zero_mem' := rfl
        smul_mem' := fun c {a} ha => by
          rw [Set.mem_setOf_eq, hsmul]
          have hpow : (Additive.toMul (c.val • a)).1.1 i0 = ((Additive.toMul a).1.1 i0) ^ c.val := by
            have h1 : Additive.toMul (c.val • a) = (Additive.toMul a) ^ c.val := toMul_nsmul c.val a
            rw [h1]; simp
          rw [hpow, ha, one_pow] }
    have hker_inv : ρ.IsInv K' ker_i0 := by
      intro k _ v hv
      change (Additive.toMul (ρ.act k v)).1.1 i0 = 1
      rw [hρ_apply]
      have hhv : (Additive.toMul v).1.1 i0 = 1 := hv
      simp [hhv]
    have hinf_bot : W ⊓ ker_i0 = ⊥ := by
      rcases hWirr.2.2 (W ⊓ ker_i0) inf_le_left (ρ.isInv_inf hWirr.2.1 hker_inv) with h0 | h1
      · exact h0
      · exfalso
        have hv0ker : v0 ∈ W ⊓ ker_i0 := h1.symm ▸ hv0W
        exact hi0 hv0ker.2
    let proj_i0 : K' →* G i0 := (Pi.evalMonoidHom G i0).comp (H.subtype.comp K'.subtype)
    have hker_le : proj_i0.ker ≤ (ρ.actionKer K' W).subgroupOf K' := by
      intro k hk
      rw [MonoidHom.mem_ker] at hk
      refine ⟨k.2, fun w hw => ?_⟩
      have hdiff_in_W : ρ.act k.1 w - w ∈ W := W.sub_mem (hWirr.2.1 k.1 k.2 w hw) hw
      have hdiff_in_ker : ρ.act k.1 w - w ∈ ker_i0 := by
        change (Additive.toMul (ρ.act k.1 w - w)).1.1 i0 = 1
        have hsub : Additive.toMul (ρ.act k.1 w - w) = Additive.toMul (ρ.act k.1 w) / Additive.toMul w :=
          toMul_sub _ _
        rw [hsub, div_eq_mul_inv]
        have hki : k.1.1 i0 = 1 := hk
        simp [hρ_apply, hki]
      have h0 : ρ.act k.1 w - w = 0 :=
        (Submodule.mem_bot (ZMod p)).mp (hinf_bot ▸ ⟨hdiff_in_W, hdiff_in_ker⟩)
      exact sub_eq_zero.mp h0
    have hidx_le_ker : ((ρ.actionKer K' W).subgroupOf K').index ≤ proj_i0.ker.index :=
      Subgroup.index_antitone hker_le
    have hker_idx_eq : proj_i0.ker.index = Nat.card proj_i0.range := by
      rw [Subgroup.index_eq_card]
      exact Nat.card_congr (QuotientGroup.quotientKerEquivRange proj_i0).toEquiv
    calc ((ρ.actionKer K' W).subgroupOf K').index
        ≤ proj_i0.ker.index := hidx_le_ker
      _ = Nat.card proj_i0.range := hker_idx_eq
      _ ≤ Nat.card (G i0) := Subgroup.card_le_card_group _
      _ ≤ M := hGcard i0
  have : Module.Finite (ZMod p) (Additive V) := Module.Finite.of_finite
  have hfinrank_V : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) ≤
      n * (Nat.log 2 M + 1) := by
    have hcard_eq : Nat.card (Additive V) = p ^ Module.finrank (ZMod p) (Additive V) := by
      rw [Nat.card_eq_fintype_card]
      simpa [ZMod.card p] using Module.card_eq_pow_finrank (K := ZMod p) (V := Additive V)
    have hcard_V_le : Nat.card (Additive V) ≤ M ^ n := by
      have h1 : Nat.card (Additive V) = Nat.card V := rfl
      rw [h1]
      have h2 : Nat.card V ≤ Nat.card H := Subgroup.card_le_card_group V
      have h3 : Nat.card H ≤ Nat.card (∀ i : Fin n, G i) := Subgroup.card_le_card_group H
      have h4 : Nat.card (∀ i : Fin n, G i) ≤ M ^ n := by
        rw [Nat.card_pi]
        calc ∏ i : Fin n, Nat.card (G i) ≤ ∏ _i : Fin n, M :=
              Finset.prod_le_prod' (fun i _ => hGcard i)
          _ = M ^ n := by simp
      exact h2.trans (h3.trans h4)
    have hM_le : M ≤ 2 ^ (Nat.log 2 M + 1) := (Nat.lt_pow_succ_log_self (by norm_num) M).le
    have h2pow : 2 ^ Module.finrank (ZMod p) (Additive V) ≤ 2 ^ (n * (Nat.log 2 M + 1)) := by
      calc 2 ^ Module.finrank (ZMod p) (Additive V)
          ≤ p ^ Module.finrank (ZMod p) (Additive V) :=
            Nat.pow_le_pow_left hp.out.two_le _
        _ = Nat.card (Additive V) := hcard_eq.symm
        _ ≤ M ^ n := hcard_V_le
        _ ≤ (2 ^ (Nat.log 2 M + 1)) ^ n := Nat.pow_le_pow_left hM_le n
        _ = 2 ^ (n * (Nat.log 2 M + 1)) := by rw [← pow_mul, mul_comm]
    have hle_fr : Module.finrank (ZMod p) (Additive V) ≤ n * (Nat.log 2 M + 1) :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h2pow
    simpa [finrank_top] using hle_fr
  let T : ℕ := Nat.sqrt n + 1
  obtain ⟨K_star, Y, X_add, hKs_le, hY_mem, hY_card, hY_eq, hX_card, hX_span⟩ :=
    ρ.iterative_kernel_descent hKcop (by omega : 1 ≤ T) hker_bound
  have hdiv_bound : Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T ≤
      (Nat.log 2 M + 1) * (Nat.sqrt n + 1) := by
    have hn_le : n ≤ T * T := (Nat.lt_succ_sqrt n).le
    calc Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T
        ≤ (n * (Nat.log 2 M + 1)) / T := Nat.div_le_div_right hfinrank_V
      _ ≤ (T * T * (Nat.log 2 M + 1)) / T := Nat.div_le_div_right (Nat.mul_le_mul_right _ hn_le)
      _ = ((Nat.log 2 M + 1) * T * T) / T := by ring_nf
      _ = (Nat.log 2 M + 1) * T := Nat.mul_div_cancel _ (by omega)
  let CP : Subgroup H :=
    { carrier := {x : H | x ∈ P ∧ ∀ k ∈ K_star, k * x * k⁻¹ = x}
      mul_mem' := fun {a b} ha hb => ⟨P.mul_mem ha.1 hb.1, fun k hk => by
        calc k * (a * b) * k⁻¹ = (k * a * k⁻¹) * (k * b * k⁻¹) := by group
          _ = a * b := by rw [ha.2 k hk, hb.2 k hk]⟩
      one_mem' := ⟨P.one_mem, fun k _ => by group⟩
      inv_mem' := fun {a} ha => ⟨P.inv_mem ha.1, fun k hk => by
        calc k * a⁻¹ * k⁻¹ = (k * a * k⁻¹)⁻¹ := by group
          _ = a⁻¹ := by rw [ha.2 k hk]⟩ }
  have hCP_le_P : CP ≤ P := fun _ h => h.1
  have hCP_pgroup : IsPGroup p CP := fun x => by
    obtain ⟨k, hk⟩ := hP_pgroup ⟨x.1, x.2.1⟩
    exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
  have : Group.IsNilpotent CP := hCP_pgroup.isNilpotent
  have : Group.IsNilpotent K_star := by
    have : Group.IsNilpotent (K_star.subgroupOf K) := inferInstance
    exact Group.nilpotent_of_mulEquiv (Subgroup.subgroupOfEquivOfLe hKs_le)
  let A : Subgroup H := CP ⊔ K_star
  have hA_nilp : Group.IsNilpotent A :=
    isNilpotent_sup_of_commute CP K_star (fun a ha b hb => by
      have h1 := ha.2 b hb
      calc a * b = (b * a * b⁻¹) * b := by rw [h1]
        _ = b * a := by group)
  let X_V : Finset H := X_add.image (fun v => (Additive.toMul v).1)
  refine ⟨A, Y ∪ X_V, hA_nilp, ?_, ?_⟩
  · calc (Y ∪ X_V).card ≤ Y.card + X_V.card := Finset.card_union_le _ _
      _ ≤ (Module.finrank (ZMod p) (⊤ : Submodule (ZMod p) (Additive V)) / T) * Nat.log 2 M +
          X_add.card := add_le_add hY_card Finset.card_image_le
      _ ≤ ((Nat.log 2 M + 1) * T) * Nat.log 2 M + T :=
          add_le_add (Nat.mul_le_mul_right _ hdiv_bound) hX_card
      _ = ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * T := by ring
  · let L : Subgroup H := A ⊔ Subgroup.closure ((Y ∪ X_V : Finset H) : Set H)
    have hCP_le_L : CP ≤ L := le_sup_left.trans le_sup_left
    have hKs_le_L : K_star ≤ L := le_sup_right.trans le_sup_left
    have hY_le_L : Subgroup.closure (Y : Set H) ≤ L :=
      (Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)).trans le_sup_right
    have hXV_le_L : Subgroup.closure (X_V : Set H) ≤ L :=
      (Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_right)).trans le_sup_right
    have hK_le_L : K ≤ L := hY_eq ▸ sup_le hKs_le_L hY_le_L
    have hV_le_L : V ≤ L := by
      intro v hv
      have hv_top : Additive.ofMul (⟨v, hv⟩ : V) ∈ ρ.fixedSubspace K_star ⊔ ρ.kSpan K_star X_add := by
        rw [hX_span]; trivial
      rw [Submodule.mem_sup] at hv_top
      obtain ⟨u₁, hu₁, u₂, hu₂, hu_sum⟩ := hv_top
      have hu₁_L : (Additive.toMul u₁).1 ∈ L := by
        refine hCP_le_L ⟨hVP (Additive.toMul u₁).2, fun k hk => ?_⟩
        have hfix := hu₁ k hk
        have h1 := congrArg (fun z : Additive V => (Additive.toMul z).1) hfix
        rw [hρ_apply] at h1
        exact h1
      have hu₂_L : ∀ z ∈ ρ.kSpan K_star X_add, (Additive.toMul z).1 ∈ L := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem y hy =>
          rcases hy with ⟨k, hk, x, hx, rfl⟩
          have hx_in : (Additive.toMul x).1 ∈ L :=
            hXV_le_L (subset_closure (Finset.mem_image_of_mem _ hx))
          have hk_in : k ∈ L := hKs_le_L hk
          rw [hρ_apply]
          exact L.mul_mem (L.mul_mem hk_in hx_in) (L.inv_mem hk_in)
        | zero => exact L.one_mem
        | add a b _ _ ha hb =>
          have hadd : (Additive.toMul (a + b)).1 = (Additive.toMul a).1 * (Additive.toMul b).1 := rfl
          rw [hadd]
          exact L.mul_mem ha hb
        | smul c a _ ha =>
          rw [hsmul]
          have hpow : (Additive.toMul (c.val • a)).1 = (Additive.toMul a).1 ^ c.val := by
            have h1 := toMul_nsmul c.val a
            rw [h1]; simp
          rw [hpow]
          exact L.pow_mem ha c.val
      have hmul : (Additive.toMul u₁).1 * (Additive.toMul u₂).1 = v := by
        have h1 := congrArg (fun z : Additive V => (Additive.toMul z).1) hu_sum
        simpa using h1
      rw [← hmul]
      exact L.mul_mem hu₁_L (hu₂_L u₂ hu₂)
    have hKs_cop : Nat.Coprime p (Nat.card K_star) :=
      hKcop.coprime_dvd_right (Subgroup.card_dvd_of_le hKs_le)
    have hP_le_L : P ≤ L := by
      intro x hx
      obtain ⟨w, hwV, hfix⟩ := coprime_lift_centralizer V P K_star hVcomm hVexp hKs_cop
        (fun k hk => hKP k (hKs_le hk)) x hx
      have hxw_CP : x * w ∈ CP := ⟨P.mul_mem hx (hVP hwV), hfix⟩
      have hxw_L : x * w ∈ L := hCP_le_L hxw_CP
      have hw_L : w ∈ L := hV_le_L hwV
      have heq : (x * w) * w⁻¹ = x := by group
      rw [← heq]
      exact L.mul_mem hxw_L (L.inv_mem hw_L)
    rw [eq_top_iff, ← Subgroup.IsComplement'.sup_eq_top hPK]
    exact sup_le hP_le_L hK_le_L

/- ### Section 5: Abelian Normal Subgroup Lemma (Prime-Power Peeling) -/

def powSubgroup {G : Type*} [Group G] (N : Subgroup G) (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : Subgroup G where
  carrier := {x : G | ∃ y ∈ N, y ^ p = x}
  mul_mem' := fun {a b} ⟨y₁, hy₁, hy₁eq⟩ ⟨y₂, hy₂, hy₂eq⟩ =>
    ⟨y₁ * y₂, N.mul_mem hy₁ hy₂, by
      rw [← hy₁eq, ← hy₂eq]
      exact Commute.mul_pow (hcomm y₁ hy₁ y₂ hy₂) p⟩
  one_mem' := ⟨1, N.one_mem, one_pow p⟩
  inv_mem' := fun {a} ⟨y, hy, hyeq⟩ => ⟨y⁻¹, N.inv_mem hy, by rw [inv_pow, hyeq]⟩

lemma powSubgroup_le {G : Type*} [Group G] (N : Subgroup G) (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : powSubgroup N p hcomm ≤ N := by
  rintro x ⟨y, hy, rfl⟩
  exact N.pow_mem hy p

lemma powSubgroup_normal {G : Type*} [Group G] (N : Subgroup G) [hNn : N.Normal] (p : ℕ)
    (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) : (powSubgroup N p hcomm).Normal where
  conj_mem := fun a ⟨y, hy, hyeq⟩ g =>
    ⟨g * y * g⁻¹, hNn.conj_mem y hy g, by rw [conj_pow, hyeq]⟩

lemma card_powSubgroup_lt {G : Type*} [Group G] [Finite G] (N : Subgroup G) {p : ℕ}
    (hp : p.Prime) (hcomm : ∀ a ∈ N, ∀ b ∈ N, a * b = b * a) (hdvd : p ∣ Nat.card N) :
    Nat.card (powSubgroup N p hcomm) < Nat.card N := by
  haveI : Fact p.Prime := ⟨hp⟩
  letI : Fintype N := Fintype.ofFinite N
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨y, hy_ord⟩ := exists_prime_orderOf_dvd_card p hdvd
  let f : N →* powSubgroup N p hcomm :=
    { toFun := fun a => ⟨a.1 ^ p, ⟨a.1, a.2, rfl⟩⟩
      map_one' := by ext; simp
      map_mul' := fun a b => by
        ext
        exact Commute.mul_pow (hcomm a.1 a.2 b.1 b.2) p }
  have hf_surj : Function.Surjective f := by
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  have hcard_eq : Nat.card N = Nat.card (powSubgroup N p hcomm) * Nat.card f.ker := by
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup f.ker
    rw [h1, Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective f hf_surj).toEquiv]
  have hy_ker : y ∈ f.ker := by
    rw [MonoidHom.mem_ker]
    apply Subtype.ext
    change y.1 ^ p = 1
    have h1 : y ^ p = 1 := by rw [← hy_ord]; exact pow_orderOf_eq_one y
    exact congrArg Subtype.val h1
  have hy_ne1 : y ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hy_ord
    exact hp.ne_one hy_ord.symm
  have hker_ge2 : 2 ≤ Nat.card f.ker := by
    have h1_mem : (1 : N) ∈ f.ker := f.ker.one_mem
    let e : Fin 2 → f.ker := ![⟨1, h1_mem⟩, ⟨y, hy_ker⟩]
    have hinj : Function.Injective e := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [e, hy_ne1.symm]
    simpa using Nat.card_le_card_of_injective e hinj
  have hpos : 0 < Nat.card (powSubgroup N p hcomm) := Nat.card_pos
  nlinarith

lemma peel_one_prime {p M n : ℕ} [hp : Fact p.Prime] (hM : 1 ≤ M)
    (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)]
    (hGcard : ∀ i, Nat.card (G i) ≤ M)
    (Ni : ∀ i, Subgroup (G i)) [hNin : ∀ i, (Ni i).Normal]
    (hNicomm : ∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a)
    (H : Subgroup (∀ i, G i))
    (N : Subgroup H)
    (hNdef : ∀ h : H, h ∈ N ↔ ∀ i, h.1 i ∈ Ni i)
    [N.Normal]
    [Group.IsNilpotent (H ⧸ N)] :
    let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
    ∃ (H' : Subgroup (∀ i, G i)) (X : Finset H),
      H' ≤ H ∧
      X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) ∧
      H'.subgroupOf H ⊔ Subgroup.closure (X : Set H) = ⊤ ∧
      ∃ (K' : Subgroup H') (_ : K'.Normal),
        (∀ h : H', h ∈ K' ↔ ∀ i, h.1 i ∈ Ki i) ∧
        Group.IsNilpotent (H' ⧸ K') := by
  classical
  let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
  have hKin : ∀ i, (Ki i).Normal := fun i => powSubgroup_normal (Ni i) p (hNicomm i)
  letI : ∀ i, (Ki i).Normal := hKin
  let Gbar : Fin n → Type _ := fun i => G i ⧸ Ki i
  let q_i : ∀ i, G i →* Gbar i := fun i => QuotientGroup.mk' (Ki i)
  let q : (∀ i, G i) →* (∀ i, Gbar i) := Pi.monoidHom fun i => (q_i i).comp (Pi.evalMonoidHom G i)
  let Hbar : Subgroup (∀ i, Gbar i) := H.map q
  let Vi : ∀ i, Subgroup (Gbar i) := fun i => (Ni i).map (q_i i)
  have hVin : ∀ i, (Vi i).Normal := fun i =>
    Subgroup.Normal.map (hNin i) (q_i i) (QuotientGroup.mk'_surjective (Ki i))
  letI : ∀ i, (Vi i).Normal := hVin
  have hVicomm : ∀ i, ∀ a ∈ Vi i, ∀ b ∈ Vi i, a * b = b * a := by
    intro i a ha b hb
    rcases ha with ⟨x, hx, rfl⟩
    rcases hb with ⟨y, hy, rfl⟩
    rw [← map_mul, ← map_mul, hNicomm i x hx y hy]
  have hViexp : ∀ i, ∀ a ∈ Vi i, a ^ p = 1 := by
    intro i a ha
    rcases ha with ⟨x, hx, rfl⟩
    rw [← map_pow]
    exact (QuotientGroup.eq_one_iff (x ^ p)).mpr ⟨x, hx, rfl⟩
  have hGbar_card : ∀ i, Nat.card (Gbar i) ≤ M := by
    intro i
    have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ki i)
    have hpos : 0 < Nat.card (Ki i) := Nat.card_pos
    have hle : Nat.card (Gbar i) ≤ Nat.card (G i) := by nlinarith
    exact hle.trans (hGcard i)
  let qH : H →* Hbar := q.subgroupMap H
  have hqH_surj : Function.Surjective qH := by
    rintro ⟨y, hy⟩
    rcases hy with ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx⟩, rfl⟩
  let V : Subgroup Hbar :=
    { carrier := {h : Hbar | ∀ i, h.1 i ∈ Vi i}
      mul_mem' := fun {a b} ha hb i => (Vi i).mul_mem (ha i) (hb i)
      one_mem' := fun i => (Vi i).one_mem
      inv_mem' := fun {a} ha i => (Vi i).inv_mem (ha i) }
  haveI : V.Normal :=
    { conj_mem := fun a ha g i => (hVin i).conj_mem _ (ha i) (g.1 i) }
  have hN_eq_comap : N = V.comap qH := by
    ext h
    rw [hNdef h]
    change (∀ i, h.1 i ∈ Ni i) ↔ ∀ i, q_i i (h.1 i) ∈ (Ni i).map (q_i i)
    constructor
    · intro hi i; exact ⟨h.1 i, hi i, rfl⟩
    · intro hi i
      rcases hi i with ⟨y, hy, hyq⟩
      have hdiv : y⁻¹ * h.1 i ∈ Ki i := by
        rw [← QuotientGroup.eq_one_iff (N := Ki i)]
        change q_i i (y⁻¹ * h.1 i) = 1
        rw [map_mul, map_inv, hyq, inv_mul_cancel]
      have hmem : y * (y⁻¹ * h.1 i) ∈ Ni i :=
        (Ni i).mul_mem hy (powSubgroup_le (Ni i) p (hNicomm i) hdiv)
      simpa using hmem
  have hHV_nilp : Group.IsNilpotent (Hbar ⧸ V) := by
    let φ : (H ⧸ N) →* (Hbar ⧸ V) :=
      QuotientGroup.map N V qH (by rw [hN_eq_comap])
    have hφ_surj : Function.Surjective φ := by
      intro x
      obtain ⟨y, rfl⟩ := QuotientGroup.mk'_surjective V x
      obtain ⟨h, rfl⟩ := hqH_surj y
      exact ⟨QuotientGroup.mk' N h, rfl⟩
    exact Group.nilpotent_of_surjective φ hφ_surj
  obtain ⟨Abar, Xbar, hAbar_nilp, hXbar_card, hXbar_eq⟩ :=
    atomic_elem_abelian_step hM Gbar hGbar_card Vi hVicomm hViexp Hbar V (fun _ => Iff.rfl)
  let A_H : Subgroup H := Abar.comap qH
  let H' : Subgroup (∀ i, G i) := A_H.map H.subtype
  have hH'le : H' ≤ H := by rintro x ⟨h, -, rfl⟩; exact h.2
  have hsub_eq : H'.subgroupOf H = A_H := by
    ext x
    simp only [Subgroup.mem_subgroupOf, H', Subgroup.mem_map, Subgroup.coe_subtype]
    exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
  have hlift_ex : ∀ z : Hbar, ∃ h : H, qH h = z := hqH_surj
  choose lift hlift using hlift_ex
  let X : Finset H := Xbar.image lift
  have hXcard : X.card ≤ ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) :=
    Finset.card_image_le.trans hXbar_card
  have hXeq : H'.subgroupOf H ⊔ Subgroup.closure (X : Set H) = ⊤ := by
    rw [hsub_eq, eq_top_iff]
    intro h _
    have hmem : qH h ∈ Abar ⊔ Subgroup.closure (Xbar : Set Hbar) := by rw [hXbar_eq]; trivial
    have hker_le : qH.ker ≤ A_H := fun x hx => by
      change qH x ∈ Abar
      rw [MonoidHom.mem_ker.mp hx]
      exact Abar.one_mem
    have hmap_eq : (A_H ⊔ Subgroup.closure (X : Set H)).map qH =
        Abar ⊔ Subgroup.closure (Xbar : Set Hbar) := by
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hqH_surj,
        MonoidHom.map_closure]
      congr 2
      ext z
      simp only [Set.mem_image, Finset.mem_coe, X, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hlift w]
      · intro hz; exact ⟨lift z, ⟨z, hz, rfl⟩, hlift z⟩
    rw [← hmap_eq] at hmem
    rcases hmem with ⟨h', hh', hqeq⟩
    have hdiff : h'⁻¹ * h ∈ qH.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, hqeq, inv_mul_cancel]
    have h1 : h' * (h'⁻¹ * h) ∈ A_H ⊔ Subgroup.closure (X : Set H) :=
      (A_H ⊔ Subgroup.closure (X : Set H)).mul_mem hh' (Subgroup.mem_sup_left (hker_le hdiff))
    simpa using h1
  let K' : Subgroup H' :=
    { carrier := {h : H' | ∀ i, h.1 i ∈ Ki i}
      mul_mem' := fun {a b} ha hb i => (Ki i).mul_mem (ha i) (hb i)
      one_mem' := fun i => (Ki i).one_mem
      inv_mem' := fun {a} ha i => (Ki i).inv_mem (ha i) }
  have hK'n : K'.Normal :=
    { conj_mem := fun a ha g i => (hKin i).conj_mem _ (ha i) (g.1 i) }
  letI : K'.Normal := hK'n
  let φ' : H' →* Abar :=
    { toFun := fun h => ⟨qH ⟨h.1, hH'le h.2⟩, by
        have hmem : (⟨h.1, hH'le h.2⟩ : H) ∈ A_H := by
          rw [← hsub_eq]; exact h.2
        exact hmem⟩
      map_one' := by
        apply Subtype.ext; apply Subtype.ext; funext i
        change q_i i 1 = 1
        exact map_one (q_i i)
      map_mul' := fun a b => by
        apply Subtype.ext; apply Subtype.ext; funext i
        change q_i i (a.1 i * b.1 i) = q_i i (a.1 i) * q_i i (b.1 i)
        exact map_mul (q_i i) _ _ }
  have hφ'_ker : φ'.ker = K' := by
    ext h
    simp only [MonoidHom.mem_ker, K', Subgroup.mem_mk, Set.mem_setOf_eq]
    constructor
    · intro hk i
      have h1 := congrArg (fun z : Abar => z.1.1 i) hk
      exact (QuotientGroup.eq_one_iff (h.1 i)).mp h1
    · intro hi
      apply Subtype.ext; apply Subtype.ext; funext i
      exact (QuotientGroup.eq_one_iff (h.1 i)).mpr (hi i)
  have hK'_nilp : Group.IsNilpotent (H' ⧸ K') := by
    let e : (H' ⧸ K') ≃* φ'.range :=
      (QuotientGroup.quotientMulEquivOfEq hφ'_ker.symm).trans (QuotientGroup.quotientKerEquivRange φ')
    haveI : Group.IsNilpotent Abar := hAbar_nilp
    haveI : Group.IsNilpotent φ'.range := inferInstance
    exact Group.nilpotent_of_mulEquiv e.symm
  exact ⟨H', X, hH'le, hXcard, hXeq, K', hK'n, fun _ => Iff.rfl, hK'_nilp⟩

lemma abelian_normal_step {M n : ℕ} (hM : 1 ≤ M) :
    ∀ m : ℕ, 1 ≤ m →
    ∀ (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      (∀ i, Nat.card (G i) ≤ M) →
    ∀ (Ni : ∀ i, Subgroup (G i)) [∀ i, (Ni i).Normal],
      (∀ i, Nat.card (Ni i) ≤ m) →
      (∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a) →
    ∀ (H : Subgroup (∀ i, G i)) (N : Subgroup H) [N.Normal],
      (∀ h : H, h ∈ N ↔ ∀ i, h.1 i ∈ Ni i) →
      Group.IsNilpotent (H ⧸ N) →
      ∃ (A : Subgroup H) (X : Finset H),
        Group.IsNilpotent A ∧
        X.card ≤ (m - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) ∧
        A ⊔ Subgroup.closure (X : Set H) = ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm G _ _ hGcard Ni _ hNicard hNicomm H N _ hNdef hHN_nilp
    classical
    by_cases hm1 : m = 1
    · have hNbot : N = ⊥ := by
        rw [eq_bot_iff]
        intro h hh
        rw [Subgroup.mem_bot]
        ext i
        have hi : h.1 i ∈ Ni i := (hNdef h).mp hh i
        have hcard1 : Nat.card (Ni i) = 1 := by
          have hpos : 0 < Nat.card (Ni i) := Nat.card_pos
          have hle := hNicard i
          omega
        haveI : Subsingleton (Ni i) := (Nat.card_eq_one_iff_unique.mp hcard1).1
        have h1 : (⟨h.1 i, hi⟩ : Ni i) = 1 := Subsingleton.elim _ _
        exact congrArg Subtype.val h1
      have : Group.IsNilpotent H :=
        Group.nilpotent_of_mulEquiv ((QuotientGroup.quotientMulEquivOfEq hNbot).trans
          QuotientGroup.quotientBot)
      exact ⟨⊤, ∅, inferInstance, Nat.zero_le _, by simp⟩
    · by_cases hlt : ∀ i, Nat.card (Ni i) ≤ m - 1
      · obtain ⟨A, X, hAnilp, hXcard, hXeq⟩ :=
          ih (m - 1) (by omega) (by omega) G hGcard Ni hlt hNicomm H N hNdef hHN_nilp
        refine ⟨A, X, hAnilp, hXcard.trans ?_, hXeq⟩
        exact Nat.mul_le_mul_right _ (by omega)
      · push Not at hlt
        obtain ⟨i0, hi0⟩ := hlt
        have hp_ex : ∃ p, p.Prime ∧ p ∣ m := Nat.exists_prime_and_dvd (by omega)
        obtain ⟨p, hp, hpm⟩ := hp_ex
        haveI : Fact p.Prime := ⟨hp⟩
        obtain ⟨H', X₁, hH'le, hX₁card, hX₁eq, K', hK'norm, hK'def, hH'K'_nilp⟩ :=
          peel_one_prime (p := p) hM G hGcard Ni hNicomm H N hNdef
        let Ki : ∀ i, Subgroup (G i) := fun i => powSubgroup (Ni i) p (hNicomm i)
        haveI : ∀ i, (Ki i).Normal := fun i => powSubgroup_normal (Ni i) p (hNicomm i)
        have hKicard : ∀ i, Nat.card (Ki i) ≤ m - 1 := by
          intro i
          by_cases heq : Nat.card (Ni i) = m
          · have hlt_i : Nat.card (Ki i) < Nat.card (Ni i) :=
              card_powSubgroup_lt (Ni i) hp (hNicomm i) (heq.symm ▸ hpm)
            omega
          · have hle_i : Nat.card (Ki i) ≤ Nat.card (Ni i) :=
              Subgroup.card_le_of_le (powSubgroup_le (Ni i) p (hNicomm i))
            have := hNicard i
            omega
        have hKicomm : ∀ i, ∀ a ∈ Ki i, ∀ b ∈ Ki i, a * b = b * a := fun i a ha b hb =>
          hNicomm i a (powSubgroup_le _ _ _ ha) b (powSubgroup_le _ _ _ hb)
        obtain ⟨A', X₂, hA'nilp, hX₂card, hX₂eq⟩ :=
          ih (m - 1) (by omega) (by omega) G hGcard Ki hKicard hKicomm H' K' hK'def hH'K'_nilp
        let incl : H' →* H := Subgroup.inclusion hH'le
        let A : Subgroup H := A'.map incl
        have hAnilp : Group.IsNilpotent A := by
          have hsurj : Function.Surjective (incl.subgroupMap A') := by
            rintro ⟨x, hx⟩; rcases hx with ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
          exact Group.nilpotent_of_surjective _ hsurj
        let X₂H : Finset H := X₂.image incl
        refine ⟨A, X₂H ∪ X₁, hAnilp, ?_, ?_⟩
        · have hm_eq : (m - 1 - 1) + 1 = m - 1 := by omega
          calc (X₂H ∪ X₁).card ≤ X₂H.card + X₁.card := Finset.card_union_le _ _
            _ ≤ X₂.card + X₁.card := add_le_add Finset.card_image_le le_rfl
            _ ≤ (m - 1 - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) +
                ((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1) :=
                add_le_add hX₂card hX₁card
            _ = ((m - 1 - 1) + 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) := by
                ring
            _ = (m - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) := by
                rw [hm_eq]
        · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc]
          have hA_X2 : A ⊔ Subgroup.closure (X₂H : Set H) = H'.subgroupOf H := by
            have h1 : (A' ⊔ Subgroup.closure (X₂ : Set H')).map incl = (⊤ : Subgroup H').map incl := by
              rw [hX₂eq]
            rw [Subgroup.map_sup, MonoidHom.map_closure] at h1
            have htop_map : (⊤ : Subgroup H').map incl = H'.subgroupOf H := by
              ext x
              simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.mem_subgroupOf]
              exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
            simpa [A, X₂H, Finset.coe_image, htop_map] using h1
          rw [hA_X2, hX₁eq]

/- ### Section 6: Derived-Length Induction and Permutation Orbit Embedding -/

lemma derived_length_step {M n : ℕ} (hM : 1 ≤ M) :
    ∀ d : ℕ,
    ∀ (G : Fin n → Type*) [∀ i, Group (G i)] [∀ i, Finite (G i)],
      (∀ i, Nat.card (G i) ≤ M) →
      (∀ i, derivedSeries (G i) d = ⊥) →
    ∀ (S : Subgroup (∀ i, G i)),
      ∃ (A : Subgroup S) (X : Finset S),
        Group.IsNilpotent A ∧
        X.card ≤ d * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) ∧
        A ⊔ Subgroup.closure (X : Set S) = ⊤ := by
  intro d
  induction d with
  | zero =>
    intro G _ _ _ hder S
    have hbot : ∀ i, ∀ g : G i, g = 1 := fun i g => by
      have h1 : g ∈ derivedSeries (G i) 0 := by rw [derivedSeries_zero]; trivial
      rw [hder i, Subgroup.mem_bot] at h1
      exact h1
    haveI : Subsingleton S := ⟨fun a b => Subtype.ext (funext fun i => (hbot i _).trans (hbot i _).symm)⟩
    have : Group.IsNilpotent S := inferInstance
    exact ⟨⊤, ∅, inferInstance, Nat.zero_le _, by simp⟩
  | succ d ih =>
    intro G _ _ hGcard hder S
    classical
    let Ni : ∀ i, Subgroup (G i) := fun i => derivedSeries (G i) d
    have hNin : ∀ i, (Ni i).Normal := fun i => derivedSeries_normal (G := G i) d
    letI : ∀ i, (Ni i).Normal := hNin
    have hNicomm : ∀ i, ∀ a ∈ Ni i, ∀ b ∈ Ni i, a * b = b * a := by
      intro i a ha b hb
      open scoped commutatorElement in
      have hcomm : ⁅a, b⁆ ∈ derivedSeries (G i) (d + 1) := by
        rw [derivedSeries_succ]
        exact Subgroup.commutator_mem_commutator ha hb
      open scoped commutatorElement in
      rw [hder i, Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm] at hcomm
      exact hcomm
    have hNicard : ∀ i, Nat.card (Ni i) ≤ M :=
      fun i => (Subgroup.card_le_card_group (Ni i)).trans (hGcard i)
    let Gbar : Fin n → Type _ := fun i => G i ⧸ Ni i
    let q_i : ∀ i, G i →* Gbar i := fun i => QuotientGroup.mk' (Ni i)
    let q : (∀ i, G i) →* (∀ i, Gbar i) := Pi.monoidHom fun i => (q_i i).comp (Pi.evalMonoidHom G i)
    have hGbar_card : ∀ i, Nat.card (Gbar i) ≤ M := by
      intro i
      have h1 := Subgroup.card_eq_card_quotient_mul_card_subgroup (Ni i)
      have hpos : 0 < Nat.card (Ni i) := Nat.card_pos
      have hle : Nat.card (Gbar i) ≤ Nat.card (G i) := by nlinarith
      exact hle.trans (hGcard i)
    have hGbar_der : ∀ i, derivedSeries (Gbar i) d = ⊥ := by
      intro i
      have hmap := map_derivedSeries_eq (f := q_i i) (QuotientGroup.mk'_surjective (Ni i)) d
      rw [← hmap, eq_bot_iff]
      rintro y ⟨x, hx, rfl⟩
      rw [Subgroup.mem_bot]
      exact (QuotientGroup.eq_one_iff x).mpr hx
    let Sbar : Subgroup (∀ i, Gbar i) := S.map q
    obtain ⟨Abar, Xbar, hAbar_nilp, hXbar_card, hXbar_eq⟩ := ih Gbar hGbar_card hGbar_der Sbar
    let qS : S →* Sbar := q.subgroupMap S
    have hqS_surj : Function.Surjective qS := by
      rintro ⟨y, ⟨x, hx, rfl⟩⟩; exact ⟨⟨x, hx⟩, rfl⟩
    let A_S : Subgroup S := Abar.comap qS
    let H : Subgroup (∀ i, G i) := A_S.map S.subtype
    have hHle : H ≤ S := by rintro x ⟨s, -, rfl⟩; exact s.2
    have hsub_eq : H.subgroupOf S = A_S := by
      ext x
      simp only [Subgroup.mem_subgroupOf, H, Subgroup.mem_map, Subgroup.coe_subtype]
      exact ⟨fun ⟨y, hy, hyx⟩ => (Subtype.ext hyx) ▸ hy, fun hx => ⟨x, hx, rfl⟩⟩
    have hqS_surj' : ∀ z : Sbar, ∃ s : S, qS s = z := hqS_surj
    choose lift hlift using hqS_surj'
    let X₁ : Finset S := Xbar.image lift
    have hX₁eq : H.subgroupOf S ⊔ Subgroup.closure (X₁ : Set S) = ⊤ := by
      rw [hsub_eq, eq_top_iff]
      intro s _
      have hmem : qS s ∈ Abar ⊔ Subgroup.closure (Xbar : Set Sbar) := by rw [hXbar_eq]; trivial
      have hker_le : qS.ker ≤ A_S := fun x hx => by
        change qS x ∈ Abar
        rw [MonoidHom.mem_ker.mp hx]
        exact Abar.one_mem
      have hmap_eq : (A_S ⊔ Subgroup.closure (X₁ : Set S)).map qS =
          Abar ⊔ Subgroup.closure (Xbar : Set Sbar) := by
        rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective hqS_surj,
          MonoidHom.map_closure]
        congr 2
        ext z
        simp only [Set.mem_image, Finset.mem_coe, X₁, Finset.mem_image]
        constructor
        · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; rwa [hlift w]
        · intro hz; exact ⟨lift z, ⟨z, hz, rfl⟩, hlift z⟩
      rw [← hmap_eq] at hmem
      rcases hmem with ⟨s', hs', hqeq⟩
      have hdiff : s'⁻¹ * s ∈ qS.ker := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, hqeq, inv_mul_cancel]
      have h1 : s' * (s'⁻¹ * s) ∈ A_S ⊔ Subgroup.closure (X₁ : Set S) :=
        (A_S ⊔ Subgroup.closure (X₁ : Set S)).mul_mem hs' (Subgroup.mem_sup_left (hker_le hdiff))
      simpa using h1
    let N : Subgroup H :=
      { carrier := {h : H | ∀ i, h.1 i ∈ Ni i}
        mul_mem' := fun {a b} ha hb i => (Ni i).mul_mem (ha i) (hb i)
        one_mem' := fun i => (Ni i).one_mem
        inv_mem' := fun {a} ha i => (Ni i).inv_mem (ha i) }
    haveI : N.Normal :=
      { conj_mem := fun a ha g i => (hNin i).conj_mem _ (ha i) (g.1 i) }
    let φ : H →* Abar :=
      { toFun := fun h => ⟨qS ⟨h.1, hHle h.2⟩, by
          have hmem : (⟨h.1, hHle h.2⟩ : S) ∈ A_S := by rw [← hsub_eq]; exact h.2
          exact hmem⟩
        map_one' := by
          apply Subtype.ext; apply Subtype.ext; funext i
          change q_i i 1 = 1
          exact map_one (q_i i)
        map_mul' := fun a b => by
          apply Subtype.ext; apply Subtype.ext; funext i
          change q_i i (a.1 i * b.1 i) = q_i i (a.1 i) * q_i i (b.1 i)
          exact map_mul (q_i i) _ _ }
    have hφ_ker : φ.ker = N := by
      ext h
      simp only [MonoidHom.mem_ker, N, Subgroup.mem_mk, Set.mem_setOf_eq]
      constructor
      · intro hk i
        have h1 := congrArg (fun z : Abar => z.1.1 i) hk
        exact (QuotientGroup.eq_one_iff (h.1 i)).mp h1
      · intro hi
        apply Subtype.ext; apply Subtype.ext; funext i
        exact (QuotientGroup.eq_one_iff (h.1 i)).mpr (hi i)
    have hHN_nilp : Group.IsNilpotent (H ⧸ N) := by
      let e : (H ⧸ N) ≃* φ.range :=
        (QuotientGroup.quotientMulEquivOfEq hφ_ker.symm).trans (QuotientGroup.quotientKerEquivRange φ)
      haveI : Group.IsNilpotent Abar := hAbar_nilp
      haveI : Group.IsNilpotent φ.range := inferInstance
      exact Group.nilpotent_of_mulEquiv e.symm
    obtain ⟨A_H, X₂, hAH_nilp, hX₂card, hX₂eq⟩ :=
      abelian_normal_step hM M hM G hGcard Ni hNicard hNicomm H N (fun _ => Iff.rfl) hHN_nilp
    let incl : H →* S := Subgroup.inclusion hHle
    let A : Subgroup S := A_H.map incl
    have hAnilp : Group.IsNilpotent A := by
      have hsurj : Function.Surjective (incl.subgroupMap A_H) := by
        rintro ⟨x, hx⟩; rcases hx with ⟨y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      exact Group.nilpotent_of_surjective _ hsurj
    let X₂S : Finset S := X₂.image incl
    refine ⟨A, X₂S ∪ X₁, hAnilp, ?_, ?_⟩
    · calc (X₂S ∪ X₁).card ≤ X₂S.card + X₁.card := Finset.card_union_le _ _
        _ ≤ X₂.card + Xbar.card := add_le_add Finset.card_image_le Finset.card_image_le
        _ ≤ (M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)) +
            d * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) :=
            add_le_add hX₂card hXbar_card
        _ = (d + 1) * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1))) := by
            ring
    · rw [Finset.coe_union, Subgroup.closure_union, ← sup_assoc]
      have hA_X2 : A ⊔ Subgroup.closure (X₂S : Set S) = H.subgroupOf S := by
        have h1 : (A_H ⊔ Subgroup.closure (X₂ : Set H)).map incl = (⊤ : Subgroup H).map incl := by
          rw [hX₂eq]
        rw [Subgroup.map_sup, MonoidHom.map_closure] at h1
        have htop_map : (⊤ : Subgroup H).map incl = H.subgroupOf S := by
          ext x
          simp only [Subgroup.mem_map, Subgroup.mem_top, true_and, Subgroup.mem_subgroupOf]
          exact ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x.1, hx⟩, rfl⟩⟩
        simpa [A, X₂S, Finset.coe_image, htop_map] using h1
      rw [hA_X2, hX₁eq]

end Erdos1162H1Proof

theorem OMA.solution :
    OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H2_R1_H1_R1.H1 := by
  intro C
  classical
  let M : ℕ := max 1 (Nat.factorial C)
  have hM : 1 ≤ M := le_max_left 1 _
  let B_nat : ℕ := 2 * (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)))
  refine ⟨(B_nat : ℝ), Nat.cast_nonneg B_nat, ?_⟩
  intro n D hDsolv horb
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨0, by simp, fun S => ?_⟩
    haveI : Subsingleton D := by
      refine ⟨fun a b => Subtype.ext (Equiv.ext fun i => i.elim0)⟩
    haveI : Subsingleton S := inferInstance
    have : Group.IsNilpotent S := inferInstance
    exact ⟨S, Fin.elim0, inferInstance, by simp⟩
  · have hn_pos : 1 ≤ n := Nat.pos_of_ne_zero hn0
    let k : ℕ := M * ((M - 1) * (((Nat.log 2 M + 1) * Nat.log 2 M + 1) * (Nat.sqrt n + 1)))
    have hk_le : (k : ℝ) ≤ (B_nat : ℝ) * Real.sqrt n := by
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg n)]
        exact_mod_cast hn_pos
      have hnsqrt_le : (Nat.sqrt n : ℝ) ≤ Real.sqrt n := by
        rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
        exact_mod_cast Nat.sqrt_le n
      have h1 : (Nat.sqrt n + 1 : ℝ) ≤ 2 * Real.sqrt n := by linarith
      have hk_eq : (k : ℝ) = (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)) : ℕ) *
          (Nat.sqrt n + 1 : ℝ) := by
        dsimp [k]; push_cast; ring
      have hB_eq : (B_nat : ℝ) = 2 * (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)) : ℕ) := by
        dsimp [B_nat]; push_cast; ring
      rw [hk_eq, hB_eq]
      nlinarith [Nat.cast_nonneg (α := ℝ) (M * ((M - 1) * ((Nat.log 2 M + 1) * Nat.log 2 M + 1)))]
    refine ⟨k, hk_le, fun S => ?_⟩
    let actOrb (i : Fin n) : D →* Equiv.Perm (MulAction.orbit D i) :=
      { toFun := fun g =>
          { toFun := fun x => ⟨g.1 x.1, by
              obtain ⟨d, hd⟩ := x.2
              change d • i = x.1 at hd
              exact ⟨g * d, by change (g * d) • i = g.1 x.1; rw [mul_smul, hd]; rfl⟩⟩
            invFun := fun x => ⟨g⁻¹.1 x.1, by
              obtain ⟨d, hd⟩ := x.2
              change d • i = x.1 at hd
              exact ⟨g⁻¹ * d, by change (g⁻¹ * d) • i = g⁻¹.1 x.1; rw [mul_smul, hd]; rfl⟩⟩
            left_inv := fun x => Subtype.ext (by simp)
            right_inv := fun x => Subtype.ext (by simp) }
        map_one' := by ext x; simp
        map_mul' := fun g₁ g₂ => by ext x; simp }
    let G : Fin n → Type := fun i => (actOrb i).range
    have hGcard : ∀ i, Nat.card (G i) ≤ M := fun i => by
      have h1 : Nat.card (G i) ≤ Nat.card (Equiv.Perm (MulAction.orbit D i)) :=
        Subgroup.card_le_card_group (actOrb i).range
      have h2 : Nat.card (Equiv.Perm (MulAction.orbit D i)) =
          Nat.factorial (Nat.card (MulAction.orbit D i)) := by
        simp [Nat.card_eq_fintype_card, Fintype.card_perm]
      have h3 : Nat.factorial (Nat.card (MulAction.orbit D i)) ≤ Nat.factorial C :=
        Nat.factorial_le (horb i).le
      exact h1.trans (h2 ▸ h3.trans (le_max_right 1 _))
    have hGsolv : ∀ i, Group.IsSolvable (G i) := fun i => by
      have hsurj : Function.Surjective (actOrb i).rangeRestrict := (actOrb i).rangeRestrict_surjective
      exact Group.isSolvable_of_surjective hsurj
    have hGder : ∀ i, derivedSeries (G i) M = ⊥ := fun i => by
      haveI := hGsolv i
      exact Erdos1162H1Proof.derivedSeries_eq_bot_of_card_le (hGcard i)
    let emb : D →* (∀ i : Fin n, G i) :=
      Pi.monoidHom fun i => (actOrb i).rangeRestrict
    have hemb_inj : Function.Injective emb := by
      rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
      intro g hg
      rw [MonoidHom.mem_ker] at hg
      rw [Subgroup.mem_bot]
      apply Subtype.ext
      apply Equiv.ext
      intro i
      have hi := congrArg (fun f : ∀ j : Fin n, G j => (f i).1 ⟨i, MulAction.mem_orbit_self i⟩) hg
      exact congrArg Subtype.val hi
    let S' : Subgroup (∀ i, G i) := S.map emb
    obtain ⟨A', X', hA'nilp, hX'card, hX'eq⟩ :=
      Erdos1162H1Proof.derived_length_step hM M G hGcard hGder S'
    let eS : S ≃* S' := MulEquiv.ofBijective (emb.subgroupMap S)
      ⟨fun a b hab => Subtype.ext (hemb_inj (congrArg Subtype.val hab)),
       fun ⟨y, x, hx, hy⟩ => ⟨⟨x, hx⟩, Subtype.ext hy⟩⟩
    let A_S : Subgroup S := A'.comap eS.toMonoidHom
    let A : Subgroup D := A_S.map S.subtype
    have hAnilp : Group.IsNilpotent A := by
      haveI : Group.IsNilpotent A_S :=
        Group.nilpotent_of_mulEquiv ((eS.subgroupMap A_S).trans
          (MulEquiv.subgroupCongr (Subgroup.map_comap_eq_self_of_surjective eS.surjective A'))).symm
      have hsurj : Function.Surjective (S.subtype.subgroupMap A_S) := by
        rintro ⟨x, y, hy, rfl⟩; exact ⟨⟨y, hy⟩, rfl⟩
      exact Group.nilpotent_of_surjective _ hsurj
    let X_S : Finset S := X'.image eS.symm
    have hXS_card : X_S.card ≤ k := Finset.card_image_le.trans hX'card
    let eX : Fin X_S.card ≃ X_S := (Fintype.equivFinOfCardEq (Fintype.card_coe X_S)).symm
    let x : Fin k → D := fun j =>
      if hj : j.val < X_S.card then (eX ⟨j.val, hj⟩).1.1 else 1
    refine ⟨A, x, hAnilp, ?_⟩
    have hAx_le : A ⊔ Subgroup.closure (Set.range x) ≤ S := by
      refine sup_le (by rintro d ⟨s, -, rfl⟩; exact s.2) ?_
      rw [Subgroup.closure_le]
      rintro d ⟨j, rfl⟩
      dsimp only [x]
      split_ifs with hj
      · exact (eX ⟨j.val, hj⟩).1.2
      · exact S.one_mem
    refine le_antisymm hAx_le ?_
    intro d hd
    have hmem' : eS ⟨d, hd⟩ ∈ A' ⊔ Subgroup.closure (X' : Set S') := by rw [hX'eq]; trivial
    have hmap : (A_S ⊔ Subgroup.closure (X_S : Set S)).map eS.toMonoidHom =
        A' ⊔ Subgroup.closure (X' : Set S') := by
      have heS_surj : Function.Surjective eS.toMonoidHom := eS.surjective
      rw [Subgroup.map_sup, Subgroup.map_comap_eq_self_of_surjective heS_surj,
        MonoidHom.map_closure]
      congr 2
      ext z
      simp only [Set.mem_image, Finset.mem_coe, X_S, Finset.mem_image]
      constructor
      · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; simpa using hw
      · intro hz; exact ⟨eS.symm z, ⟨z, hz, rfl⟩, by simp⟩
    rw [← hmap] at hmem'
    rcases hmem' with ⟨s, hs, hse⟩
    have hsd : s = ⟨d, hd⟩ := eS.injective hse
    rw [hsd] at hs
    have hsub : (A_S ⊔ Subgroup.closure (X_S : Set S)).map S.subtype ≤
        A ⊔ Subgroup.closure (Set.range x) := by
      rw [Subgroup.map_sup, MonoidHom.map_closure]
      refine sup_le le_sup_left ?_
      refine (Subgroup.closure_mono ?_).trans le_sup_right
      rintro u ⟨t, ht, rfl⟩
      let idx := eX.symm ⟨t, ht⟩
      refine ⟨⟨idx.val, idx.isLt.trans_le hXS_card⟩, ?_⟩
      simp [x, idx]
    exact hsub ⟨⟨d, hd⟩, hs, rfl⟩
