import OMAReductions.R_Erdos1160_erdos_1160_R1_H1_R1
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.IntegralDomain

-- Reduction Erdos1160.erdos_1160.R1.H1.R1.H3.R1 of step Erdos1160.erdos_1160.R1.H1.R1.H3
-- Credit: @wojcik-kacper

/-!
# Reduction Erdos1160.erdos_1160.R1.H1.R1.H3.R1 of Erdos1160.erdos_1160.R1.H1.R1.H3

1. Unconditionally proves `g(p * q) ≤ 2` for **all** primes `p < q`, including the non-cyclic
   case `p ∣ q - 1`: every group of order `p * q` is either abelian (hence isomorphic to
   `C_p × C_q`) or non-abelian with unique normal Sylow `q`-subgroup `⟨y⟩` and Sylow `p`-subgroup
   `⟨x⟩` satisfying `x * y = y ^ r * x` for a nontrivial `p`-th root of unity `r` in `(ZMod q)ˣ`;
   replacing `x` by a suitable generator `x ^ k` aligns the conjugation exponent across any two
   non-abelian groups of order `p * q`, yielding at most one non-abelian isomorphism type.
   Combined with `2 ≤ g(2 ^ m)`, this unconditionally discharges all remaining semiprime orders
   `n = p * q` across all `m ≥ 5`.
2. Splits the remaining composite solvable odd orders (`Ω(n) ≥ 3`) in `5 ≤ m < 1700` into:
   - `H1`: intermediate solvable Pantelidakis regime `300 ≤ m < 1700`,
   - `H2`: small-exponent solvable odd orders `5 ≤ m < 300` with primes, prime squares, and
     **all** semiprimes `p * q` excluded.
-/

namespace OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n m : ℕ, 300 ≤ m → m < 1700 → Odd n → 2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

def H2 : Prop :=
  ∀ n m : ℕ, 5 ≤ m → m < 300 → Odd n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → n ≠ p ^ 2) →
    (∀ p q : ℕ, p.Prime → q.Prime → p < q → n ≠ p * q) →
    2 ^ (m - 1) < n → n < 2 ^ m →
    (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
      {G : FiniteGrp.{0} | Nat.card G = n ∧ Group.IsSolvable G}).ncard ≤ Erdos1160.g (2 ^ m)

lemma pow_eq_pow_mod_orderOf {G : Type*} [Group G] (g : G) (b : ℕ) :
    g ^ b = g ^ (b % orderOf g) := by
  have hdiv := (Nat.div_add_mod b (orderOf g)).symm
  calc g ^ b
      = g ^ (orderOf g * (b / orderOf g) + b % orderOf g) := by rw [← hdiv]
    _ = (g ^ orderOf g) ^ (b / orderOf g) * g ^ (b % orderOf g) := by rw [pow_add, pow_mul]
    _ = g ^ (b % orderOf g) := by rw [pow_orderOf_eq_one, one_pow, one_mul]

lemma pow_mul_pow_rel {G : Type*} [Group G] {x y : G} {r : ℕ} (hxy : x * y = y ^ r * x) :
    ∀ a c : ℕ, x ^ a * y ^ c = y ^ (r ^ a * c) * x ^ a := by
  have hstep : ∀ c : ℕ, x * y ^ c = y ^ (r * c) * x := by
    intro c
    induction c with
    | zero => simp
    | succ c ih =>
      have he : r * c + r = r * (c + 1) := by ring
      calc x * y ^ (c + 1)
          = (x * y ^ c) * y := by rw [pow_succ, ← mul_assoc]
        _ = y ^ (r * c) * (x * y) := by rw [ih, mul_assoc]
        _ = y ^ (r * c) * (y ^ r * x) := by rw [hxy]
        _ = y ^ (r * c + r) * x := by rw [← mul_assoc, ← pow_add]
        _ = y ^ (r * (c + 1)) * x := by rw [he]
  intro a
  induction a with
  | zero => intro c; simp
  | succ a ih =>
    intro c
    have he : r ^ a * (r * c) = r ^ (a + 1) * c := by ring
    calc x ^ (a + 1) * y ^ c
        = (x ^ a * x) * y ^ c := by rw [pow_succ]
      _ = x ^ a * (x * y ^ c) := by rw [mul_assoc]
      _ = (x ^ a * y ^ (r * c)) * x := by rw [hstep, ← mul_assoc]
      _ = y ^ (r ^ a * (r * c)) * (x ^ a * x) := by rw [ih (r * c), mul_assoc]
      _ = y ^ (r ^ (a + 1) * c) * x ^ (a + 1) := by rw [he, ← pow_succ]

lemma fin_pow_injective {G : Type*} [Group G] {g : G} {n : ℕ} (hg : orderOf g = n) :
    Function.Injective (fun i : Fin n => g ^ (i : ℕ)) := by
  intro i₁ i₂ heq
  have haux : ∀ a b : Fin n, (a : ℕ) ≤ (b : ℕ) → g ^ (a : ℕ) = g ^ (b : ℕ) → a = b := by
    intro a b hle hab
    have hsplit : (b : ℕ) = ((b : ℕ) - (a : ℕ)) + (a : ℕ) := (Nat.sub_add_cancel hle).symm
    have hmul : 1 * g ^ (a : ℕ) = g ^ ((b : ℕ) - (a : ℕ)) * g ^ (a : ℕ) := by
      rw [one_mul, ← pow_add, ← hsplit, hab]
    have hpow1 : g ^ ((b : ℕ) - (a : ℕ)) = 1 := (mul_left_inj (g ^ (a : ℕ))).mp hmul.symm
    have hdvd : n ∣ (b : ℕ) - (a : ℕ) := by
      have hd := orderOf_dvd_of_pow_eq_one hpow1
      rwa [hg] at hd
    have hlt : (b : ℕ) - (a : ℕ) < n := Nat.lt_of_le_of_lt (Nat.sub_le _ _) b.isLt
    have hzero : (b : ℕ) - (a : ℕ) = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)
  rcases le_total (i₁ : ℕ) (i₂ : ℕ) with hle | hle
  · exact haux i₁ i₂ hle heq
  · exact (haux i₂ i₁ hle heq.symm).symm

lemma prod_pow_bijective {G : Type*} [Group G] [Finite G] {p q : ℕ}
    (hc : Nat.card G = p * q) {x y : G} (hx : orderOf x = p) (hy : orderOf y = q)
    (hinf : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥) :
    Function.Bijective (fun z : Fin q × Fin p => y ^ (z.1 : ℕ) * x ^ (z.2 : ℕ)) := by
  have hinj : Function.Injective (fun z : Fin q × Fin p => y ^ (z.1 : ℕ) * x ^ (z.2 : ℕ)) := by
    intro z₁ z₂ heq
    dsimp only at heq
    have hrearrange : (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ) =
        x ^ (z₂.2 : ℕ) * (x ^ (z₁.2 : ℕ))⁻¹ := by
      calc (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ)
          = (y ^ (z₂.1 : ℕ))⁻¹ * (y ^ (z₁.1 : ℕ) * x ^ (z₁.2 : ℕ)) * (x ^ (z₁.2 : ℕ))⁻¹ := by
            group
        _ = (y ^ (z₂.1 : ℕ))⁻¹ * (y ^ (z₂.1 : ℕ) * x ^ (z₂.2 : ℕ)) * (x ^ (z₁.2 : ℕ))⁻¹ := by
            rw [heq]
        _ = x ^ (z₂.2 : ℕ) * (x ^ (z₁.2 : ℕ))⁻¹ := by group
    have hmemY : (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ) ∈ Subgroup.zpowers y :=
      Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _))
        (Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _)
    have hmemX : (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ) ∈ Subgroup.zpowers x := by
      rw [hrearrange]
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _)
        (Subgroup.inv_mem _ (Subgroup.pow_mem _ (Subgroup.mem_zpowers x) _))
    have hbot : (y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ) = 1 :=
      Subgroup.mem_bot.mp (hinf ▸ ⟨hmemX, hmemY⟩)
    have hy_eq : y ^ (z₁.1 : ℕ) = y ^ (z₂.1 : ℕ) := by
      calc y ^ (z₁.1 : ℕ)
          = y ^ (z₂.1 : ℕ) * ((y ^ (z₂.1 : ℕ))⁻¹ * y ^ (z₁.1 : ℕ)) := by group
        _ = y ^ (z₂.1 : ℕ) := by rw [hbot, mul_one]
    have hx_eq : x ^ (z₁.2 : ℕ) = x ^ (z₂.2 : ℕ) := by
      rw [hy_eq] at heq
      exact mul_left_cancel heq
    exact Prod.ext (fin_pow_injective hy hy_eq) (fin_pow_injective hx hx_eq)
  let _ : Fintype G := Fintype.ofFinite G
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨hinj, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← Nat.card_eq_fintype_card, hc,
    Nat.mul_comm]

lemma mulEquiv_of_same_rel {p q r : ℕ} (hp : 0 < p) (hq : 0 < q)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hc₁ : Nat.card G₁ = p * q) {x₁ y₁ : G₁} (hx₁ : orderOf x₁ = p) (hy₁ : orderOf y₁ = q)
    (hinf₁ : Subgroup.zpowers x₁ ⊓ Subgroup.zpowers y₁ = ⊥) (hrel₁ : x₁ * y₁ = y₁ ^ r * x₁)
    (hc₂ : Nat.card G₂ = p * q) {x₂ y₂ : G₂} (hx₂ : orderOf x₂ = p) (hy₂ : orderOf y₂ = q)
    (hinf₂ : Subgroup.zpowers x₂ ⊓ Subgroup.zpowers y₂ = ⊥) (hrel₂ : x₂ * y₂ = y₂ ^ r * x₂) :
    Nonempty (G₁ ≃* G₂) := by
  let f₁ : Fin q × Fin p → G₁ := fun z => y₁ ^ (z.1 : ℕ) * x₁ ^ (z.2 : ℕ)
  let f₂ : Fin q × Fin p → G₂ := fun z => y₂ ^ (z.1 : ℕ) * x₂ ^ (z.2 : ℕ)
  have hb₁ : Function.Bijective f₁ := prod_pow_bijective hc₁ hx₁ hy₁ hinf₁
  have hb₂ : Function.Bijective f₂ := prod_pow_bijective hc₂ hx₂ hy₂ hinf₂
  let e₁ : Fin q × Fin p ≃ G₁ := Equiv.ofBijective f₁ hb₁
  let e₂ : Fin q × Fin p ≃ G₂ := Equiv.ofBijective f₂ hb₂
  let ψ : G₁ ≃ G₂ := e₁.symm.trans e₂
  have hψ_fin : ∀ z : Fin q × Fin p, ψ (f₁ z) = f₂ z := fun z => by
    change e₂ (e₁.symm (e₁ z)) = f₂ z
    rw [e₁.symm_apply_apply]
    rfl
  have hψ_nat : ∀ b a : ℕ, ψ (y₁ ^ b * x₁ ^ a) = y₂ ^ b * x₂ ^ a := fun b a => by
    let z : Fin q × Fin p := (⟨b % q, Nat.mod_lt b hq⟩, ⟨a % p, Nat.mod_lt a hp⟩)
    have h₁ : y₁ ^ b * x₁ ^ a = f₁ z := by
      dsimp [f₁, z]
      rw [pow_eq_pow_mod_orderOf y₁ b, pow_eq_pow_mod_orderOf x₁ a, hy₁, hx₁]
    have h₂ : y₂ ^ b * x₂ ^ a = f₂ z := by
      dsimp [f₂, z]
      rw [pow_eq_pow_mod_orderOf y₂ b, pow_eq_pow_mod_orderOf x₂ a, hy₂, hx₂]
    rw [h₁, h₂, hψ_fin]
  refine ⟨MulEquiv.mk ψ (fun g h => by
    obtain ⟨z₁, rfl⟩ := hb₁.2 g
    obtain ⟨z₂, rfl⟩ := hb₁.2 h
    change ψ (f₁ z₁ * f₁ z₂) = ψ (f₁ z₁) * ψ (f₁ z₂)
    rw [hψ_fin z₁, hψ_fin z₂]
    have hm₁ : f₁ z₁ * f₁ z₂ =
        y₁ ^ ((z₁.1 : ℕ) + r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) * x₁ ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
      dsimp [f₁]
      calc (y₁ ^ (z₁.1 : ℕ) * x₁ ^ (z₁.2 : ℕ)) * (y₁ ^ (z₂.1 : ℕ) * x₁ ^ (z₂.2 : ℕ))
          = y₁ ^ (z₁.1 : ℕ) * (x₁ ^ (z₁.2 : ℕ) * y₁ ^ (z₂.1 : ℕ)) * x₁ ^ (z₂.2 : ℕ) := by
            group
        _ = y₁ ^ (z₁.1 : ℕ) * (y₁ ^ (r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) * x₁ ^ (z₁.2 : ℕ)) *
            x₁ ^ (z₂.2 : ℕ) := by rw [pow_mul_pow_rel hrel₁]
        _ = y₁ ^ ((z₁.1 : ℕ) + r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) *
            x₁ ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
            rw [← mul_assoc (y₁ ^ (z₁.1 : ℕ)), ← pow_add, mul_assoc, ← pow_add]
    have hm₂ : f₂ z₁ * f₂ z₂ =
        y₂ ^ ((z₁.1 : ℕ) + r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) * x₂ ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
      dsimp [f₂]
      calc (y₂ ^ (z₁.1 : ℕ) * x₂ ^ (z₁.2 : ℕ)) * (y₂ ^ (z₂.1 : ℕ) * x₂ ^ (z₂.2 : ℕ))
          = y₂ ^ (z₁.1 : ℕ) * (x₂ ^ (z₁.2 : ℕ) * y₂ ^ (z₂.1 : ℕ)) * x₂ ^ (z₂.2 : ℕ) := by
            group
        _ = y₂ ^ (z₁.1 : ℕ) * (y₂ ^ (r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) * x₂ ^ (z₁.2 : ℕ)) *
            x₂ ^ (z₂.2 : ℕ) := by rw [pow_mul_pow_rel hrel₂]
        _ = y₂ ^ ((z₁.1 : ℕ) + r ^ (z₁.2 : ℕ) * (z₂.1 : ℕ)) *
            x₂ ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
            rw [← mul_assoc (y₂ ^ (z₁.1 : ℕ)), ← pow_add, mul_assoc, ← pow_add]
    rw [hm₁, hm₂, hψ_nat])⟩

lemma nonabelian_semiprime_presentation {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {G : Type*} [Group G] [Finite G] (hc : Nat.card G = p * q)
    (hnc : ¬ ∀ a b : G, a * b = b * a) :
    ∃ (x y : G) (r : ℕ),
      orderOf x = p ∧ orderOf y = q ∧ Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ ∧
      0 < r ∧ r < q ∧ r ≠ 1 ∧ x * y = y ^ r * x ∧ r ^ p % q = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hne : p ≠ q := ne_of_lt hpq
  let P : Sylow p G := Classical.arbitrary (Sylow p G)
  let Q : Sylow q G := Classical.arbitrary (Sylow q G)
  have hcardP : Nat.card P = p := by
    rw [Sylow.card_eq_multiplicity, hc,
      Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
        ((hq.dvd_iff_eq hp.ne_one).not.mpr hne.symm), add_zero, pow_one]
  have hcardQ : Nat.card Q = q := by
    rw [Sylow.card_eq_multiplicity, hc,
      Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
      hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd
        ((hp.dvd_iff_eq hq.ne_one).not.mpr hne), zero_add, pow_one]
  have hindQ : Q.1.index = p := by
    have hm := Subgroup.index_mul_card Q.1
    rw [hc] at hm
    change Q.1.index * Nat.card Q = p * q at hm
    rw [hcardQ] at hm
    exact Nat.eq_of_mul_eq_mul_right hq.pos hm
  have hnQ : Nat.card (Sylow q G) = 1 := by
    have hdvd : Nat.card (Sylow q G) ∣ p := hindQ ▸ Sylow.card_dvd_index Q
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact h1
    · have hmod := card_sylow_modEq_one q G
      rw [hp'] at hmod
      have hdq : q ∣ p - 1 := (Nat.modEq_iff_dvd' hp.pos).mp hmod.symm
      have hle : q ≤ p - 1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hp.one_lt) hdq
      omega
  have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hnQ).1
  have hQN : Q.1.Normal := Sylow.normal_of_subsingleton Q
  have hcardP1 : Nat.card P.1 = p := hcardP
  have hcardQ1 : Nat.card Q.1 = q := hcardQ
  have hinfPQ : P.1 ⊓ Q.1 = ⊥ := by
    have hdP : Nat.card ↥(P.1 ⊓ Q.1) ∣ p := by
      have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card P.1 := Subgroup.card_dvd_of_le inf_le_left
      rwa [hcardP1] at h
    have hdQ : Nat.card ↥(P.1 ⊓ Q.1) ∣ q := by
      have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card Q.1 := Subgroup.card_dvd_of_le inf_le_right
      rwa [hcardQ1] at h
    rcases hp.eq_one_or_self_of_dvd _ hdP with h1 | hp'
    · exact Subgroup.eq_bot_of_card_eq _ h1
    · rw [hp'] at hdQ
      exact False.elim (hne ((hq.dvd_iff_eq hp.ne_one).mp hdQ).symm)
  have hntP : Nontrivial P.1 :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardP1]; exact hp.one_lt)
  have hntQ : Nontrivial Q.1 :=
    Finite.one_lt_card_iff_nontrivial.mp (by rw [hcardQ1]; exact hq.one_lt)
  obtain ⟨x₀, hx₀1⟩ := exists_ne (1 : P.1)
  obtain ⟨y₀, hy₀1⟩ := exists_ne (1 : Q.1)
  let x : G := x₀
  let y : G := y₀
  have hx1 : x ≠ 1 := fun h => hx₀1 (Subtype.ext h)
  have hy1 : y ≠ 1 := fun h => hy₀1 (Subtype.ext h)
  have hx : orderOf x = p := by
    have hdvd : orderOf x ∣ p := by
      have hd := orderOf_dvd_natCard x₀
      rw [hcardP1, ← Subgroup.orderOf_coe] at hd
      exact hd
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact False.elim (hx1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hy : orderOf y = q := by
    have hdvd : orderOf y ∣ q := by
      have hd := orderOf_dvd_natCard y₀
      rw [hcardQ1, ← Subgroup.orderOf_coe] at hd
      exact hd
    rcases hq.eq_one_or_self_of_dvd _ hdvd with h1 | hq'
    · exact False.elim (hy1 (orderOf_eq_one_iff.mp h1))
    · exact hq'
  have hzP : Subgroup.zpowers x = P.1 :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr x₀.2)
      (by rw [Nat.card_zpowers, hx, hcardP1])
  have hzQ : Subgroup.zpowers y = Q.1 :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr y₀.2)
      (by rw [Nat.card_zpowers, hy, hcardQ1])
  have hinf : Subgroup.zpowers x ⊓ Subgroup.zpowers y = ⊥ := by
    rw [hzP, hzQ]
    exact hinfPQ
  have hconj_mem : x * y * x⁻¹ ∈ Subgroup.zpowers y := by
    rw [hzQ]
    exact hQN.conj_mem y y₀.2 x
  let gQ : Fin q → Subgroup.zpowers y :=
    fun j => ⟨y ^ (j : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers y) _⟩
  have hgQ_bij : Function.Bijective gQ := by
    let _ : Fintype (Subgroup.zpowers y) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun j₁ j₂ hj => fin_pow_injective hy (Subtype.ext_iff.mp hj), ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hy]
  obtain ⟨j, hj⟩ := hgQ_bij.2 ⟨x * y * x⁻¹, hconj_mem⟩
  let r : ℕ := (j : ℕ)
  have hrq : r < q := j.isLt
  have hconj : y ^ r = x * y * x⁻¹ := Subtype.ext_iff.mp hj
  have hrel : x * y = y ^ r * x := by
    calc x * y
        = (x * y * x⁻¹) * x := by group
      _ = y ^ r * x := by rw [← hconj]
  have hr0 : 0 < r := by
    rcases Nat.eq_zero_or_pos r with hr_zero | hr_pos
    · exfalso
      have hxy : x * y = x * 1 := by
        calc x * y = y ^ r * x := hrel
          _ = 1 * x := by rw [hr_zero, pow_zero]
          _ = x * 1 := by rw [one_mul, mul_one]
      exact hy1 (mul_left_cancel hxy)
    · exact hr_pos
  have hr1 : r ≠ 1 := by
    intro hr_one
    apply hnc
    intro a b
    have hbij := prod_pow_bijective hc hx hy hinf
    obtain ⟨z₁, rfl⟩ := hbij.2 a
    obtain ⟨z₂, rfl⟩ := hbij.2 b
    have hcomm_pow : ∀ u v : ℕ, x ^ u * y ^ v = y ^ v * x ^ u := fun u v => by
      have h := pow_mul_pow_rel hrel u v
      rwa [hr_one, one_pow, one_mul] at h
    calc (y ^ (z₁.1 : ℕ) * x ^ (z₁.2 : ℕ)) * (y ^ (z₂.1 : ℕ) * x ^ (z₂.2 : ℕ))
        = y ^ (z₁.1 : ℕ) * (x ^ (z₁.2 : ℕ) * y ^ (z₂.1 : ℕ)) * x ^ (z₂.2 : ℕ) := by group
      _ = y ^ ((z₁.1 : ℕ) + (z₂.1 : ℕ)) * x ^ ((z₁.2 : ℕ) + (z₂.2 : ℕ)) := by
          rw [hcomm_pow, ← mul_assoc (y ^ (z₁.1 : ℕ)), ← pow_add, mul_assoc, ← pow_add]
      _ = y ^ ((z₂.1 : ℕ) + (z₁.1 : ℕ)) * x ^ ((z₂.2 : ℕ) + (z₁.2 : ℕ)) := by
          rw [Nat.add_comm (z₁.1 : ℕ), Nat.add_comm (z₁.2 : ℕ)]
      _ = y ^ (z₂.1 : ℕ) * (x ^ (z₂.2 : ℕ) * y ^ (z₁.1 : ℕ)) * x ^ (z₁.2 : ℕ) := by
          rw [hcomm_pow, ← mul_assoc (y ^ (z₂.1 : ℕ)), ← pow_add, mul_assoc, ← pow_add]
      _ = (y ^ (z₂.1 : ℕ) * x ^ (z₂.2 : ℕ)) * (y ^ (z₁.1 : ℕ) * x ^ (z₁.2 : ℕ)) := by group
  have hrp : r ^ p % q = 1 := by
    have hxp : x ^ p = 1 := hx ▸ pow_orderOf_eq_one x
    have hyp : y ^ 1 = y ^ (r ^ p % q) := by
      calc y ^ 1
          = x ^ p * y ^ 1 := by rw [hxp, one_mul]
        _ = y ^ (r ^ p * 1) * x ^ p := pow_mul_pow_rel hrel p 1
        _ = y ^ (r ^ p) := by rw [Nat.mul_one, hxp, mul_one]
        _ = y ^ (r ^ p % q) := by rw [pow_eq_pow_mod_orderOf y (r ^ p), hy]
    have hfin := fin_pow_injective hy
      (a₁ := ⟨1, hq.one_lt⟩) (a₂ := ⟨r ^ p % q, Nat.mod_lt _ hq.pos⟩) hyp
    exact (congr_arg Fin.val hfin).symm
  exact ⟨x, y, r, hx, hy, hinf, hr0, hrq, hr1, hrel, hrp⟩

lemma zmod_prime_root_align {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    {r₁ r₂ : ℕ} (hr₁0 : 0 < r₁) (hr₁q : r₁ < q) (hr₁1 : r₁ ≠ 1) (hr₁p : r₁ ^ p % q = 1)
    (hr₂0 : 0 < r₂) (hr₂q : r₂ < q) (hr₂1 : r₂ ≠ 1) (hr₂p : r₂ ^ p % q = 1) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (r₁ ^ k) % q = r₂ := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (1 < q) := ⟨hq.one_lt⟩
  let a₁ : ZMod q := r₁
  let a₂ : ZMod q := r₂
  have ha₁0 : a₁ ≠ 0 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁q, ZMod.val_zero] at hv
    omega
  have ha₁1 : a₁ ≠ 1 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₁q, ZMod.val_one] at hv
    omega
  have ha₂0 : a₂ ≠ 0 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₂q, ZMod.val_zero] at hv
    omega
  have ha₂1 : a₂ ≠ 1 := by
    intro h
    have hv := congr_arg ZMod.val h
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr₂q, ZMod.val_one] at hv
    omega
  have ha₁p : a₁ ^ p = 1 := by
    dsimp [a₁]
    rw [← Nat.cast_one, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, hr₁p, Nat.mod_eq_of_lt hq.one_lt]
  have ha₂p : a₂ ^ p = 1 := by
    dsimp [a₂]
    rw [← Nat.cast_one, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff,
      Nat.ModEq, hr₂p, Nat.mod_eq_of_lt hq.one_lt]
  let u₁ : (ZMod q)ˣ := Units.mk0 a₁ ha₁0
  let u₂ : (ZMod q)ˣ := Units.mk0 a₂ ha₂0
  have hu₁1 : u₁ ≠ 1 := fun h => ha₁1 (congr_arg Units.val h)
  have hu₂1 : u₂ ≠ 1 := fun h => ha₂1 (congr_arg Units.val h)
  have hu₁p : u₁ ^ p = 1 := Units.ext (by simp [u₁, ha₁p])
  have hu₂p : u₂ ^ p = 1 := Units.ext (by simp [u₂, ha₂p])
  have hord₁ : orderOf u₁ = p := by
    rcases hp.eq_one_or_self_of_dvd _ (orderOf_dvd_of_pow_eq_one hu₁p) with h1 | hp'
    · exact False.elim (hu₁1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  let φ : (ZMod q)ˣ →* (ZMod q)ˣ :=
    { toFun := fun u => u ^ p
      map_one' := one_pow p
      map_mul' := fun x y => mul_pow x y p }
  let K : Subgroup (ZMod q)ˣ := φ.ker
  obtain ⟨γ, hγ⟩ := (K.isCyclic_iff_exists_zpowers_eq_top).mp (isCyclic_subgroup_units K)
  have hγ_mem : γ ∈ K := hγ ▸ Subgroup.mem_zpowers γ
  have hγp : γ ^ p = 1 := MonoidHom.mem_ker.mp hγ_mem
  have hcardK : Nat.card K ≤ p := by
    have hc : Nat.card K = orderOf γ := by
      rw [← hγ, Nat.card_zpowers]
    rw [hc]
    exact Nat.le_of_dvd hp.pos (orderOf_dvd_of_pow_eq_one hγp)
  have hu₁K : u₁ ∈ K := MonoidHom.mem_ker.mpr hu₁p
  have hu₂K : u₂ ∈ K := MonoidHom.mem_ker.mpr hu₂p
  have hzK : Subgroup.zpowers u₁ = K :=
    Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hu₁K)
      (by rw [Nat.card_zpowers, hord₁]; exact hcardK)
  have hu₂_zpow : u₂ ∈ Subgroup.zpowers u₁ := hzK.symm ▸ hu₂K
  let gP : Fin p → Subgroup.zpowers u₁ :=
    fun k => ⟨u₁ ^ (k : ℕ), Subgroup.pow_mem _ (Subgroup.mem_zpowers u₁) _⟩
  have hgP_bij : Function.Bijective gP := by
    let _ : Fintype (Subgroup.zpowers u₁) := Fintype.ofFinite _
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun k₁ k₂ hk => fin_pow_injective hord₁ (Subtype.ext_iff.mp hk), ?_⟩
    rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, Nat.card_zpowers, hord₁]
  obtain ⟨k, hk⟩ := hgP_bij.2 ⟨u₂, hu₂_zpow⟩
  have huk : u₁ ^ (k : ℕ) = u₂ := Subtype.ext_iff.mp hk
  have hk0 : 0 < (k : ℕ) := by
    rcases Nat.eq_zero_or_pos (k : ℕ) with hzero | hpos
    · exfalso
      rw [hzero, pow_zero] at huk
      exact hu₂1 huk.symm
    · exact hpos
  have hcast : ((r₁ ^ (k : ℕ) : ℕ) : ZMod q) = (r₂ : ZMod q) := by
    have hv := congr_arg Units.val huk
    simpa [u₁, u₂, a₁, a₂, Nat.cast_pow] using hv
  have hmod : (r₁ ^ (k : ℕ)) % q = r₂ := by
    have hv := congr_arg ZMod.val hcast
    rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hr₂q] at hv
  exact ⟨(k : ℕ), hk0, k.isLt, hmod⟩

lemma nonabelian_semiprime_mulEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {G₁ G₂ : Type*} [Group G₁] [Finite G₁] [Group G₂] [Finite G₂]
    (hc₁ : Nat.card G₁ = p * q) (hnc₁ : ¬ ∀ a b : G₁, a * b = b * a)
    (hc₂ : Nat.card G₂ = p * q) (hnc₂ : ¬ ∀ a b : G₂, a * b = b * a) :
    Nonempty (G₁ ≃* G₂) := by
  obtain ⟨x₁, y₁, r₁, hx₁, hy₁, hinf₁, hr₁0, hr₁q, hr₁1, hrel₁, hr₁p⟩ :=
    nonabelian_semiprime_presentation hp hq hpq hc₁ hnc₁
  obtain ⟨x₂, y₂, r₂, hx₂, hy₂, hinf₂, hr₂0, hr₂q, hr₂1, hrel₂, hr₂p⟩ :=
    nonabelian_semiprime_presentation hp hq hpq hc₂ hnc₂
  obtain ⟨k, hk0, hkp, hkmod⟩ :=
    zmod_prime_root_align hp hq hr₁0 hr₁q hr₁1 hr₁p hr₂0 hr₂q hr₂1 hr₂p
  let x₁' : G₁ := x₁ ^ k
  have hx₁'1 : x₁' ≠ 1 := by
    intro h1
    have hdvd : p ∣ k := hx₁ ▸ orderOf_dvd_of_pow_eq_one h1
    exact absurd (Nat.le_of_dvd hk0 hdvd) (not_le.mpr hkp)
  have hx₁' : orderOf x₁' = p := by
    have hdvd : orderOf x₁' ∣ p := orderOf_dvd_of_pow_eq_one (by
      dsimp [x₁']
      rw [← pow_mul, Nat.mul_comm, pow_mul, ← hx₁, pow_orderOf_eq_one, one_pow])
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp'
    · exact False.elim (hx₁'1 (orderOf_eq_one_iff.mp h1))
    · exact hp'
  have hz₁' : Subgroup.zpowers x₁' = Subgroup.zpowers x₁ :=
    Subgroup.eq_of_le_of_card_ge
      (Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers x₁) k))
      (by rw [Nat.card_zpowers, Nat.card_zpowers, hx₁', hx₁])
  have hinf₁' : Subgroup.zpowers x₁' ⊓ Subgroup.zpowers y₁ = ⊥ := by
    rw [hz₁']
    exact hinf₁
  have hrel₁' : x₁' * y₁ = y₁ ^ r₂ * x₁' := by
    calc x₁' * y₁
        = x₁ ^ k * y₁ ^ 1 := by rw [pow_one]
      _ = y₁ ^ (r₁ ^ k * 1) * x₁ ^ k := pow_mul_pow_rel hrel₁ k 1
      _ = y₁ ^ (r₁ ^ k % q) * x₁' := by
          rw [Nat.mul_one, pow_eq_pow_mod_orderOf y₁ (r₁ ^ k), hy₁]
      _ = y₁ ^ r₂ * x₁' := by rw [hkmod]
  exact mulEquiv_of_same_rel hp.pos hq.pos hc₁ hx₁' hy₁ hinf₁' hrel₁' hc₂ hx₂ hy₂ hinf₂ hrel₂

lemma g_semiprime_le_two {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) :
    Erdos1160.g (p * q) ≤ 2 := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  let S_ab : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p * q ∧ ∀ a b : G, a * b = b * a}
  let S_non : Set FiniteGrp.{0} :=
    {G : FiniteGrp.{0} | Nat.card G = p * q ∧ ¬ ∀ a b : G, a * b = b * a}
  have hunion : {G : FiniteGrp.{0} | Nat.card G = p * q} = S_ab ∪ S_non := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_union, S_ab, S_non]
    by_cases hab : ∀ a b : G, a * b = b * a <;> tauto
  have hab_le : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_ab).ncard ≤ 1 := by
    let M : FiniteGrp.{0} := FiniteGrp.of (Multiplicative (ZMod p) × Multiplicative (ZMod q))
    let c₀ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) M
    have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_ab ⊆ {c₀} := by
      rintro _ ⟨G, ⟨hG, hab⟩, rfl⟩
      rw [Set.mem_singleton_iff]
      apply Quotient.sound
      have hne : p ≠ q := ne_of_lt hpq
      let P : Sylow p G := Classical.arbitrary (Sylow p G)
      let Q : Sylow q G := Classical.arbitrary (Sylow q G)
      have hcardP1 : Nat.card P.1 = p := by
        rw [Sylow.card_eq_multiplicity, hG,
          Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            ((hq.dvd_iff_eq hp.ne_one).not.mpr hne.symm), add_zero, pow_one]
      have hcardQ1 : Nat.card Q.1 = q := by
        rw [Sylow.card_eq_multiplicity, hG,
          Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
          hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd
            ((hp.dvd_iff_eq hq.ne_one).not.mpr hne), zero_add, pow_one]
      have hinf : P.1 ⊓ Q.1 = ⊥ := by
        have hdP : Nat.card ↥(P.1 ⊓ Q.1) ∣ p := by
          have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card P.1 := Subgroup.card_dvd_of_le inf_le_left
          rwa [hcardP1] at h
        have hdQ : Nat.card ↥(P.1 ⊓ Q.1) ∣ q := by
          have h : Nat.card ↥(P.1 ⊓ Q.1) ∣ Nat.card Q.1 := Subgroup.card_dvd_of_le inf_le_right
          rwa [hcardQ1] at h
        rcases hp.eq_one_or_self_of_dvd _ hdP with h1 | hp'
        · exact Subgroup.eq_bot_of_card_eq _ h1
        · rw [hp'] at hdQ
          exact False.elim (hne ((hq.dvd_iff_eq hp.ne_one).mp hdQ).symm)
      have zmodEq {a b : ℕ} (heq : a = b) :
          Multiplicative (ZMod a) ≃* Multiplicative (ZMod b) :=
        heq ▸ MulEquiv.refl _
      have eP : Multiplicative (ZMod p) ≃* P.1 :=
        (zmodEq hcardP1.symm).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardP1))
      have eQ : Multiplicative (ZMod q) ≃* Q.1 :=
        (zmodEq hcardQ1.symm).trans (zmodCyclicMulEquiv (isCyclic_of_prime_card hcardQ1))
      let φ : Multiplicative (ZMod p) × Multiplicative (ZMod q) →* G :=
        { toFun := fun z => (eP z.1 : G) * (eQ z.2 : G)
          map_one' := by simp
          map_mul' := fun z₁ z₂ => by
            simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
            calc (eP z₁.1 : G) * (eP z₂.1 : G) * ((eQ z₁.2 : G) * (eQ z₂.2 : G))
                = (eP z₁.1 : G) * ((eP z₂.1 : G) * (eQ z₁.2 : G)) * (eQ z₂.2 : G) := by group
              _ = (eP z₁.1 : G) * ((eQ z₁.2 : G) * (eP z₂.1 : G)) * (eQ z₂.2 : G) := by
                  rw [hab (eP z₂.1 : G) (eQ z₁.2 : G)]
              _ = (eP z₁.1 : G) * (eQ z₁.2 : G) * ((eP z₂.1 : G) * (eQ z₂.2 : G)) := by group }
      have hinj : Function.Injective φ := by
        rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
        rintro ⟨u, v⟩ huv
        rw [MonoidHom.mem_ker] at huv
        change (eP u : G) * (eQ v : G) = 1 at huv
        have heq_inv : (eP u : G) = ((eQ v : G))⁻¹ := eq_inv_of_mul_eq_one_left huv
        have hmem : (eP u : G) ∈ P.1 ⊓ Q.1 := ⟨(eP u).2, heq_inv ▸ Subgroup.inv_mem _ (eQ v).2⟩
        rw [hinf, Subgroup.mem_bot] at hmem
        have hu1 : u = 1 := eP.injective (by ext; simpa using hmem)
        subst hu1
        simp only [map_one, Subgroup.coe_one, one_mul] at huv
        have hv1 : v = 1 := eQ.injective (by ext; simpa using huv)
        subst hv1
        rfl
      have hbij : Function.Bijective φ := by
        let _ : Fintype (Multiplicative (ZMod p) × Multiplicative (ZMod q)) := Fintype.ofFinite _
        let _ : Fintype G := Fintype.ofFinite G
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨hinj, ?_⟩
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hG,
          Nat.card_prod, Nat.card_congr Multiplicative.toAdd, Nat.card_congr Multiplicative.toAdd,
          Nat.card_zmod, Nat.card_zmod]
      exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv
        (MulEquiv.ofBijective φ hbij).symm
    exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₀)).trans (by simp)
  have hnon_le :
      (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non).ncard ≤ 1 := by
    by_cases hne_set : S_non.Nonempty
    · obtain ⟨G₀, hG₀⟩ := hne_set
      let c₁ := Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) G₀
      have hsub : Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) '' S_non ⊆ {c₁} := by
        rintro _ ⟨G, hG, rfl⟩
        rw [Set.mem_singleton_iff]
        apply Quotient.sound
        obtain ⟨e⟩ := nonabelian_semiprime_mulEquiv hp hq hpq hG.1 hG.2 hG₀.1 hG₀.2
        exact OMA.R_Erdos1160_erdos_1160_R1.finiteGrp_iso_of_mulEquiv e
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton c₁)).trans (by simp)
    · rw [Set.not_nonempty_iff_eq_empty.mp hne_set, Set.image_empty, Set.ncard_empty]
      omega
  change (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = p * q}).ncard ≤ 2
  rw [hunion, Set.image_union]
  exact (Set.ncard_union_le _ _).trans (by omega)

theorem main : H1 → H2 → OMA.R_Erdos1160_erdos_1160_R1_H1_R1.H3 := by
  intro h300 hsmall n m hm5 hm1700 hodd hpr hsq _hsemi_cyc hgt hlt
  by_cases hm300 : 300 ≤ m
  · exact h300 n m hm300 hm1700 hodd hgt hlt
  · have hm300' : m < 300 := Nat.lt_of_not_ge hm300
    by_cases hsemi : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p * q
    · obtain ⟨p, q, hp, hq, hpq, rfl⟩ := hsemi
      have hsub : (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
          {G : FiniteGrp.{0} | Nat.card G = p * q ∧ Group.IsSolvable G}).ncard ≤
          Erdos1160.g (p * q) :=
        Set.ncard_le_ncard (Set.image_mono (fun _ h => h.1))
          (OMA.R_Erdos1160_erdos_1160_R1.finite_groups_of_order (p * q))
      have hg2 : 2 ≤ Erdos1160.g (2 ^ m) :=
        OMA.R_Erdos1160_erdos_1160_R1_H1_R1.two_le_g_two_pow (by omega)
      exact hsub.trans ((g_semiprime_le_two hp hq hpq).trans hg2)
    · exact hsmall n m hm5 hm300' hodd hpr hsq
        (fun p q hp hq hpq heq => hsemi ⟨p, q, hp, hq, hpq, heq⟩) hgt hlt

end OMA.R_Erdos1160_erdos_1160_R1_H1_R1_H3_R1
