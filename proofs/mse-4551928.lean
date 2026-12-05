import OMAStatements.S_mse_4551928

namespace OMA.S_mse_4551928_Disproof

open scoped Matrix

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

/-!
# Counterexample to Thompson's Problem (1987)

Following Peter Müller (arXiv:2408.07732, 2024), we construct a finite solvable group
`G = S1 × S2 × S3` and a finite non-solvable group `H = S4 × S5 × S6 × S7` of order
`2^13 * 3^4 * 7^3 = 227598336` and exponent `168` having the same order type
`L n G = L n H` for all `n : ℕ`.
-/

private noncomputable def L (X : Type) [Group X] (n : ℕ) : ℕ :=
  Nat.card {x : X // x ^ n = 1}

private noncomputable def N (X : Type) [Group X] (z : X) (n : ℕ) : ℕ :=
  Nat.card {x : X // x ^ n = z}

private instance instFiniteSemidirect {N K : Type} [Group N] [Group K] {φ : K →* MulAut N}
    [Finite N] [Finite K] : Finite (N ⋊[φ] K) :=
  Finite.of_equiv (N × K)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private instance instFintypeSemidirect {N K : Type} [Group N] [Group K] {φ : K →* MulAut N}
    [Fintype N] [Fintype K] : Fintype (N ⋊[φ] K) :=
  Fintype.ofEquiv (N × K)
    { toFun := fun p => ⟨p.1, p.2⟩
      invFun := fun x => (x.left, x.right)
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }

private instance instDecidableEqSemidirect {N K : Type} [Group N] [Group K] {φ : K →* MulAut N}
    [DecidableEq N] [DecidableEq K] : DecidableEq (N ⋊[φ] K) :=
  fun x y => decidable_of_iff (x.left = y.left ∧ x.right = y.right) SemidirectProduct.ext_iff.symm

/-! ## Section 1: General algebraic lemmas for `L` and solvability -/

private lemma L_prod (A B : Type) [Group A] [Group B] (n : ℕ) :
    L (A × B) n = L A n * L B n := by
  unfold L
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun ⟨⟨a, b⟩, h⟩ =>
        (⟨a, by simpa [Prod.ext_iff] using congrArg Prod.fst h⟩,
         ⟨b, by simpa [Prod.ext_iff] using congrArg Prod.snd h⟩)
      invFun := fun ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ =>
        ⟨(a, b), by ext <;> simp [ha, hb]⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }

private lemma L_eq_gcd (X : Type) [Group X] {m : ℕ} (hm : ∀ x : X, x ^ m = 1) (n : ℕ) :
    L X n = L X (Nat.gcd n m) := by
  unfold L
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  constructor
  · intro hn
    have h1 : orderOf x ∣ n := orderOf_dvd_of_pow_eq_one hn
    have h2 : orderOf x ∣ m := orderOf_dvd_of_pow_eq_one (hm x)
    exact orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_gcd h1 h2)
  · intro hg
    obtain ⟨k, hk⟩ := Nat.gcd_dvd_left n m
    rw [hk, pow_mul, hg, one_pow]

private lemma isSolvable_prod {A B : Type} [Group A] [Group B]
    [Group.IsSolvable A] [Group.IsSolvable B] : Group.IsSolvable (A × B) := by
  refine Group.isSolvable_of_ker_le_range (MonoidHom.inl A B) (MonoidHom.snd A B) ?_
  intro ⟨a, b⟩ h
  have hb : b = 1 := h
  exact ⟨a, by ext <;> [rfl; exact hb.symm]⟩

private lemma isSolvable_semidirect {N K : Type} [Group N] [Group K]
    {φ : K →* MulAut N} [Group.IsSolvable N] [Group.IsSolvable K] :
    Group.IsSolvable (N ⋊[φ] K) := by
  refine Group.isSolvable_of_ker_le_range (SemidirectProduct.inl (φ := φ))
    (SemidirectProduct.rightHom (φ := φ)) ?_
  rw [SemidirectProduct.range_inl_eq_ker_rightHom]

private lemma isSolvable_of_surjective_hom {A B : Type} [Group A] [Group B]
    (f : A →* B) (hf : Function.Surjective f) [Group.IsSolvable A] :
    Group.IsSolvable B :=
  Group.isSolvable_of_surjective hf

/-! ## Section 2: Semidirect products `Multiplicative (ZMod p) ⋊ K` -/

private def mulAutOfUnit {p : ℕ} (u : (ZMod p)ˣ) : MulAut (Multiplicative (ZMod p)) where
  toFun x := Multiplicative.ofAdd ((u : ZMod p) * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x)
  left_inv x := by
    change Multiplicative.ofAdd (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * ((u : ZMod p) * Multiplicative.toAdd x)) = x
    rw [← mul_assoc]
    have : ((u⁻¹ : (ZMod p)ˣ) : ZMod p) * (u : ZMod p) = 1 := by
      exact_mod_cast Units.inv_mul u
    rw [this, one_mul, ofAdd_toAdd]
  right_inv x := by
    change Multiplicative.ofAdd ((u : ZMod p) * (((u⁻¹ : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x)) = x
    rw [← mul_assoc]
    have : (u : ZMod p) * ((u⁻¹ : (ZMod p)ˣ) : ZMod p) = 1 := by
      exact_mod_cast Units.mul_inv u
    rw [this, one_mul, ofAdd_toAdd]
  map_mul' x y := by
    change Multiplicative.ofAdd ((u : ZMod p) * (Multiplicative.toAdd x + Multiplicative.toAdd y)) =
      Multiplicative.ofAdd ((u : ZMod p) * Multiplicative.toAdd x) *
      Multiplicative.ofAdd ((u : ZMod p) * Multiplicative.toAdd y)
    rw [mul_add, ofAdd_add]

private def zmodAction {p : ℕ} {K : Type} [Group K] (ψ : K →* (ZMod p)ˣ) :
    K →* MulAut (Multiplicative (ZMod p)) where
  toFun k := mulAutOfUnit (ψ k)
  map_one' := by
    ext x
    change Multiplicative.ofAdd (((ψ 1 : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x) = x
    simp
  map_mul' k1 k2 := by
    ext x
    change Multiplicative.ofAdd (((ψ (k1 * k2) : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x) =
      Multiplicative.ofAdd (((ψ k1 : (ZMod p)ˣ) : ZMod p) * (((ψ k2 : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd x))
    rw [ψ.map_mul, Units.val_mul, mul_assoc]

private lemma zmodSemidirect_pow_right {p : ℕ} {K : Type} [Group K] (ψ : K →* (ZMod p)ˣ)
    (x : Multiplicative (ZMod p) ⋊[zmodAction ψ] K) (n : ℕ) :
    (x ^ n).right = x.right ^ n :=
  (SemidirectProduct.rightHom (φ := zmodAction ψ)).map_pow x n

private lemma zmodSemidirect_pow_left {p : ℕ} {K : Type} [Group K] (ψ : K →* (ZMod p)ˣ)
    (x : Multiplicative (ZMod p) ⋊[zmodAction ψ] K) (n : ℕ) :
    Multiplicative.toAdd (x ^ n).left =
      Multiplicative.toAdd x.left * ∑ j ∈ Finset.range n, ((ψ x.right : (ZMod p)ˣ) : ZMod p) ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change Multiplicative.toAdd (x.left * (zmodAction ψ x.right) (x ^ n).left) = _
    rw [toAdd_mul]
    change Multiplicative.toAdd x.left +
        ((ψ x.right : (ZMod p)ˣ) : ZMod p) * Multiplicative.toAdd (x ^ n).left = _
    rw [ih, Finset.sum_range_succ']
    simp only [pow_zero, pow_succ', ← Finset.mul_sum]
    ring

private lemma geom_sum_zmod_eq_zero {p : ℕ} [Fact p.Prime] {u : ZMod p} {n : ℕ}
    (hu : u ≠ 1) (hun : u ^ n = 1) :
    ∑ j ∈ Finset.range n, u ^ j = 0 := by
  have h1 : (u - 1) * ∑ j ∈ Finset.range n, u ^ j = 0 := by
    rw [mul_geom_sum, hun, sub_self]
  exact (mul_eq_zero.mp h1).resolve_left (sub_ne_zero.mpr hu)

private lemma zmodSemidirect_pow_eq_one_iff {p : ℕ} [Fact p.Prime] {K : Type} [Group K]
    (ψ : K →* (ZMod p)ˣ) (x : Multiplicative (ZMod p) ⋊[zmodAction ψ] K) (n : ℕ) :
    x ^ n = 1 ↔ x.right ^ n = 1 ∧
      (ψ x.right = 1 → ¬ (p ∣ n) → Multiplicative.toAdd x.left = 0) := by
  constructor
  · intro h
    have hr : x.right ^ n = 1 := by
      rw [← zmodSemidirect_pow_right ψ x n, h]; rfl
    refine ⟨hr, fun hψ hndvd => ?_⟩
    have hl : Multiplicative.toAdd (x ^ n).left = 0 := by rw [h]; rfl
    rw [zmodSemidirect_pow_left, hψ] at hl
    simp only [Units.val_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one] at hl
    have hn0 : (n : ZMod p) ≠ 0 := by
      intro hz
      exact hndvd ((ZMod.natCast_eq_zero_iff n p).mp hz)
    exact (mul_eq_zero.mp hl).resolve_right hn0
  · rintro ⟨hr, hl⟩
    ext
    · apply Multiplicative.toAdd.injective
      change Multiplicative.toAdd (x ^ n).left = 0
      rw [zmodSemidirect_pow_left]
      by_cases hψ : ψ x.right = 1
      · rw [hψ]
        simp only [Units.val_one, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          mul_one]
        by_cases hdvd : p ∣ n
        · rw [(ZMod.natCast_eq_zero_iff n p).mpr hdvd, mul_zero]
        · rw [hl hψ hdvd, zero_mul]
      · have hu : ((ψ x.right : (ZMod p)ˣ) : ZMod p) ≠ 1 := fun h => hψ (Units.ext h)
        have hun : ((ψ x.right : (ZMod p)ˣ) : ZMod p) ^ n = 1 := by
          have : (ψ x.right) ^ n = 1 := by rw [← map_pow, hr, map_one]
          rw [← Units.val_pow_eq_pow_val, this, Units.val_one]
        rw [geom_sum_zmod_eq_zero hu hun, mul_zero]
    · rw [zmodSemidirect_pow_right, hr]; rfl

private lemma exp_zmodSemidirect {p m : ℕ} [Fact p.Prime] {K : Type} [Group K]
    (ψ : K →* (ZMod p)ˣ) (hm : ∀ k : K, k ^ m = 1)
    (x : Multiplicative (ZMod p) ⋊[zmodAction ψ] K) :
    x ^ (p * m) = 1 := by
  rw [zmodSemidirect_pow_eq_one_iff]
  refine ⟨?_, fun _ hndvd => absurd (dvd_mul_right p m) hndvd⟩
  rw [mul_comm, pow_mul, hm, one_pow]

private lemma L_zmodSemidirect_dvd {p : ℕ} [Fact p.Prime] {K : Type} [Group K] [Finite K]
    (ψ : K →* (ZMod p)ˣ) {n : ℕ} (hdvd : p ∣ n) :
    L (Multiplicative (ZMod p) ⋊[zmodAction ψ] K) n = p * L K n := by
  unfold L
  have e : {x : Multiplicative (ZMod p) ⋊[zmodAction ψ] K // x ^ n = 1} ≃
      ZMod p × {k : K // k ^ n = 1} :=
    { toFun := fun ⟨x, hx⟩ =>
        (Multiplicative.toAdd x.left, ⟨x.right, ((zmodSemidirect_pow_eq_one_iff ψ x n).mp hx).1⟩)
      invFun := fun ⟨a, ⟨k, hk⟩⟩ =>
        ⟨⟨Multiplicative.ofAdd a, k⟩,
          (zmodSemidirect_pow_eq_one_iff ψ _ n).mpr ⟨hk, fun _ h => absurd hdvd h⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_zmod]

private lemma L_zmodSemidirect_not_dvd {p : ℕ} [Fact p.Prime] {K : Type} [Group K] [Finite K]
    (ψ : K →* (ZMod p)ˣ) {n : ℕ} (hndvd : ¬ (p ∣ n)) :
    L (Multiplicative (ZMod p) ⋊[zmodAction ψ] K) n + (p - 1) * L ψ.ker n = p * L K n := by
  classical
  unfold L
  have h1 : Nat.card {x : Multiplicative (ZMod p) ⋊[zmodAction ψ] K // x ^ n = 1} =
      Nat.card {k : K // k ^ n = 1 ∧ ψ k = 1} +
      p * Nat.card {k : K // k ^ n = 1 ∧ ψ k ≠ 1} := by
    have e : {x : Multiplicative (ZMod p) ⋊[zmodAction ψ] K // x ^ n = 1} ≃
        {k : K // k ^ n = 1 ∧ ψ k = 1} ⊕ (ZMod p × {k : K // k ^ n = 1 ∧ ψ k ≠ 1}) :=
      { toFun := fun ⟨x, hx⟩ =>
          let h := (zmodSemidirect_pow_eq_one_iff ψ x n).mp hx
          if hψ : ψ x.right = 1 then
            Sum.inl ⟨x.right, h.1, hψ⟩
          else
            Sum.inr (Multiplicative.toAdd x.left, ⟨x.right, h.1, hψ⟩)
        invFun := fun s =>
          match s with
          | Sum.inl ⟨k, hk, hψ⟩ =>
            ⟨⟨1, k⟩, (zmodSemidirect_pow_eq_one_iff ψ _ n).mpr ⟨hk, fun _ _ => rfl⟩⟩
          | Sum.inr ⟨a, ⟨k, hk, hψ⟩⟩ =>
            ⟨⟨Multiplicative.ofAdd a, k⟩,
              (zmodSemidirect_pow_eq_one_iff ψ _ n).mpr ⟨hk, fun h => absurd h hψ⟩⟩
        left_inv := fun ⟨⟨l, r⟩, hx⟩ => by
          have h := (zmodSemidirect_pow_eq_one_iff ψ ⟨l, r⟩ n).mp hx
          by_cases hψ : ψ r = 1
          · simp only [hψ, ↓reduceDIte]
            ext
            · apply Multiplicative.toAdd.injective
              exact (h.2 hψ hndvd).symm
            · rfl
          · simp only [hψ, ↓reduceDIte]
            rfl
        right_inv := fun s => by
          rcases s with ⟨k, hk, hψ⟩ | ⟨a, ⟨k, hk, hψ⟩⟩
          · simp [hψ]
          · simp [hψ] }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_zmod]
  have h2 : Nat.card {k : K // k ^ n = 1 ∧ ψ k = 1} = Nat.card {k : ψ.ker // k ^ n = 1} := by
    refine Nat.card_congr
      { toFun := fun ⟨k, hk, hψ⟩ => ⟨⟨k, hψ⟩, Subtype.ext hk⟩
        invFun := fun ⟨⟨k, hψ⟩, hk⟩ => ⟨k, congrArg Subtype.val hk, hψ⟩
        left_inv := fun ⟨_, _, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  have h3 : Nat.card {k : K // k ^ n = 1} =
      Nat.card {k : K // k ^ n = 1 ∧ ψ k = 1} + Nat.card {k : K // k ^ n = 1 ∧ ψ k ≠ 1} := by
    have e : {k : K // k ^ n = 1} ≃
        {k : K // k ^ n = 1 ∧ ψ k = 1} ⊕ {k : K // k ^ n = 1 ∧ ψ k ≠ 1} :=
      { toFun := fun ⟨k, hk⟩ =>
          if hψ : ψ k = 1 then Sum.inl ⟨k, hk, hψ⟩ else Sum.inr ⟨k, hk, hψ⟩
        invFun := fun s => match s with
          | Sum.inl ⟨k, hk, _⟩ => ⟨k, hk⟩
          | Sum.inr ⟨k, hk, _⟩ => ⟨k, hk⟩
        left_inv := fun ⟨k, hk⟩ => by by_cases hψ : ψ k = 1 <;> simp [hψ]
        right_inv := fun s => by
          rcases s with ⟨k, hk, hψ⟩ | ⟨k, hk, hψ⟩ <;> simp [hψ] }
    rw [Nat.card_congr e, Nat.card_sum]
  rw [h1, ← h2, h3, Nat.mul_add]
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel (Nat.Prime.one_le Fact.out)
  calc Nat.card {k : K // k ^ n = 1 ∧ ψ k = 1} + p * Nat.card {k : K // k ^ n = 1 ∧ ψ k ≠ 1} +
        (p - 1) * Nat.card {k : K // k ^ n = 1 ∧ ψ k = 1}
      = (p - 1 + 1) * Nat.card {k : K // k ^ n = 1 ∧ ψ k = 1} +
        p * Nat.card {k : K // k ^ n = 1 ∧ ψ k ≠ 1} := by ring
    _ = p * Nat.card {k : K // k ^ n = 1 ∧ ψ k = 1} +
        p * Nat.card {k : K // k ^ n = 1 ∧ ψ k ≠ 1} := by rw [hsub]

/-! ## Section 3: Central product `(A × B) ⧸ Z` of order-2 central subgroup -/

private lemma card_fiber_quotient {G : Type} [Group G] [Finite G]
    (Z : Subgroup G) [Z.Normal] (S : Set (G ⧸ Z)) :
    Nat.card {g : G // QuotientGroup.mk' Z g ∈ S} = Nat.card Z * Nat.card S := by
  classical
  have : Fintype G := Fintype.ofFinite G
  have : Fintype (G ⧸ Z) := Fintype.ofFinite (G ⧸ Z)
  have : Fintype Z := Fintype.ofFinite Z
  have : Fintype S := Fintype.ofFinite S
  have : Fintype {g : G // QuotientGroup.mk' Z g ∈ S} := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hf : ∀ q : S, Fintype.card {g : G // QuotientGroup.mk' Z g = q.1} = Fintype.card Z := by
    intro ⟨q, _⟩
    obtain ⟨g0, rfl⟩ := QuotientGroup.mk'_surjective Z q
    refine Fintype.card_congr
      { toFun := fun ⟨g, hg⟩ =>
          ⟨g0⁻¹ * g, (QuotientGroup.eq).mp (by simpa using hg.symm)⟩
        invFun := fun ⟨z, hz⟩ =>
          ⟨g0 * z, by
            change QuotientGroup.mk (g0 * z) = QuotientGroup.mk g0
            rw [QuotientGroup.eq]
            simpa using Z.inv_mem hz⟩
        left_inv := fun ⟨g, _⟩ => by ext; simp
        right_inv := fun ⟨z, _⟩ => by ext; simp }
  have e : {g : G // QuotientGroup.mk' Z g ∈ S} ≃
      Σ q : S, {g : G // QuotientGroup.mk' Z g = q.1} :=
    { toFun := fun ⟨g, hg⟩ => ⟨⟨QuotientGroup.mk' Z g, hg⟩, ⟨g, rfl⟩⟩
      invFun := fun ⟨⟨q, hq⟩, ⟨g, hg⟩⟩ => ⟨g, hg.symm ▸ hq⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨⟨q, hq⟩, ⟨g, hg⟩⟩ => by
        cases hg
        rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  simp only [hf, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

private lemma mem_zpowers_involution {G : Type} [Group G] {z : G} (hz2 : z ^ 2 = 1) (x : G) :
    x ∈ Subgroup.zpowers z ↔ x = 1 ∨ x = z := by
  constructor
  · rintro ⟨k, rfl⟩
    dsimp only
    rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left
      rw [← two_mul, zpow_mul, zpow_two, ← sq, hz2, one_zpow]
    · right
      rw [zpow_add, zpow_mul, zpow_two, ← sq, hz2, one_zpow, one_mul, zpow_one]
  · rintro (h | h)
    · rw [h]; exact Subgroup.one_mem _
    · rw [h]; exact Subgroup.mem_zpowers z

private lemma card_zpowers_involution {G : Type} [Group G] {z : G} (hz1 : z ≠ 1) (hz2 : z ^ 2 = 1) :
    Nat.card (Subgroup.zpowers z) = 2 := by
  classical
  have e : Subgroup.zpowers z ≃ Bool :=
    { toFun := fun ⟨x, _⟩ => if x = 1 then false else true
      invFun := fun b => if b then ⟨z, Subgroup.mem_zpowers z⟩ else ⟨1, Subgroup.one_mem _⟩
      left_inv := fun ⟨x, hx⟩ => by
        rcases (mem_zpowers_involution hz2 x).mp hx with rfl | rfl
        · simp
        · simp [hz1]
      right_inv := fun b => by cases b <;> simp [hz1] }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

private lemma L_centralProd {A B : Type} [Group A] [Group B] [Finite A] [Finite B]
    {a0 : A} {b0 : B} (ha2 : a0 ^ 2 = 1) (hb2 : b0 ^ 2 = 1)
    (hne : (a0, b0) ≠ (1, 1))
    (hZ : (Subgroup.zpowers (a0, b0)).Normal) (n : ℕ) :
    2 * L ((A × B) ⧸ Subgroup.zpowers (a0, b0)) n =
      L A n * L B n + N A a0 n * N B b0 n := by
  set Z := Subgroup.zpowers (a0, b0)
  have hz2 : (a0, b0) ^ 2 = 1 := by ext <;> simp [ha2, hb2]
  have hcardZ : Nat.card Z = 2 := card_zpowers_involution hne hz2
  have hfib := card_fiber_quotient Z {q : (A × B) ⧸ Z | q ^ n = 1}
  rw [hcardZ] at hfib
  unfold L N
  change 2 * Nat.card ↑{q : (A × B) ⧸ Z | q ^ n = 1} = _
  rw [← hfib]
  have e : {p : A × B // QuotientGroup.mk' Z p ∈ {q : (A × B) ⧸ Z | q ^ n = 1}} ≃
      ({a : A // a ^ n = 1} × {b : B // b ^ n = 1}) ⊕
      ({a : A // a ^ n = a0} × {b : B // b ^ n = b0}) := by
    classical
    refine
      { toFun := fun ⟨⟨a, b⟩, h⟩ =>
          if h1 : a ^ n = 1 ∧ b ^ n = 1 then
            Sum.inl (⟨a, h1.1⟩, ⟨b, h1.2⟩)
          else
            Sum.inr (⟨a, by
              have hm : (a, b) ^ n ∈ Z := by
                have h' : QuotientGroup.mk' Z ((a, b) ^ n) = 1 := by
                  rw [map_pow]; exact h
                exact (QuotientGroup.eq_one_iff _).mp h'
              rcases (mem_zpowers_involution hz2 _).mp hm with h1' | h2'
              · exact absurd ⟨congrArg Prod.fst h1', congrArg Prod.snd h1'⟩ h1
              · exact congrArg Prod.fst h2'⟩,
              ⟨b, by
              have hm : (a, b) ^ n ∈ Z := by
                have h' : QuotientGroup.mk' Z ((a, b) ^ n) = 1 := by
                  rw [map_pow]; exact h
                exact (QuotientGroup.eq_one_iff _).mp h'
              rcases (mem_zpowers_involution hz2 _).mp hm with h1' | h2'
              · exact absurd ⟨congrArg Prod.fst h1', congrArg Prod.snd h1'⟩ h1
              · exact congrArg Prod.snd h2'⟩)
        invFun := fun s => match s with
          | Sum.inl (⟨a, ha⟩, ⟨b, hb⟩) =>
            ⟨(a, b), by
              change QuotientGroup.mk' Z (a, b) ^ n = 1
              rw [← map_pow]
              change QuotientGroup.mk ((a, b) ^ n) = (1 : (A × B) ⧸ Z)
              rw [QuotientGroup.eq_one_iff]
              have : (a, b) ^ n = 1 := Prod.ext ha hb
              rw [this]; exact Subgroup.one_mem Z⟩
          | Sum.inr (⟨a, ha⟩, ⟨b, hb⟩) =>
            ⟨(a, b), by
              change QuotientGroup.mk' Z (a, b) ^ n = 1
              rw [← map_pow]
              change QuotientGroup.mk ((a, b) ^ n) = (1 : (A × B) ⧸ Z)
              rw [QuotientGroup.eq_one_iff]
              have : (a, b) ^ n = (a0, b0) := Prod.ext ha hb
              rw [this]; exact Subgroup.mem_zpowers (a0, b0)⟩
        left_inv := fun ⟨⟨a, b⟩, h⟩ => by
          by_cases h1 : a ^ n = 1 ∧ b ^ n = 1 <;> simp [h1]
        right_inv := fun s => by
          rcases s with ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ | ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
          · simp [ha, hb]
          · have hnot : ¬ (a ^ n = 1 ∧ b ^ n = 1) := by
              rintro ⟨h1, h2⟩
              exact hne (Prod.ext (ha.symm.trans h1) (hb.symm.trans h2))
            simp [hnot] }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_prod, Nat.card_prod]

/-! ## Section 4: Base tiny groups and their counts -/

private lemma card_subtype_eq_fintype {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Nat.card {x : α // P x} = Fintype.card {x : α // P x} :=
  Nat.card_eq_fintype_card

private lemma L_zmod (m n : ℕ) [NeZero m] :
    L (Multiplicative (ZMod m)) n = Nat.gcd n m := by
  unfold L
  have e : {x : Multiplicative (ZMod m) // x ^ n = 1} ≃ {a : ZMod m // (n : ZMod m) * a = 0} :=
    { toFun := fun ⟨x, hx⟩ =>
        ⟨Multiplicative.toAdd x, by
          have : n • Multiplicative.toAdd x = 0 := by
            simpa [toAdd_pow] using congrArg Multiplicative.toAdd hx
          simpa [nsmul_eq_mul] using this⟩
      invFun := fun ⟨a, ha⟩ =>
        ⟨Multiplicative.ofAdd a, by
          apply Multiplicative.toAdd.injective
          simpa [toAdd_pow, nsmul_eq_mul] using ha⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  set g := Nat.gcd n m
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right n (NeZero.pos m)
  have hm_div : m / g * g = m := Nat.div_mul_cancel (Nat.gcd_dvd_right n m)
  have hiff : ∀ a : ZMod m, (n : ZMod m) * a = 0 ↔ m / g ∣ a.val := by
    intro a
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    rw [← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
    constructor
    · intro h
      have h1 : m / g * g ∣ n / g * g * a.val := by
        rw [hm_div, Nat.div_mul_cancel (Nat.gcd_dvd_left n m)]; exact h
      have h2 : m / g ∣ n / g * a.val := by
        rw [mul_assoc, mul_comm g a.val, ← mul_assoc] at h1
        exact (Nat.mul_dvd_mul_iff_right hg_pos).mp h1
      exact (Nat.coprime_div_gcd_div_gcd hg_pos).symm.dvd_of_dvd_mul_left h2
    · rintro ⟨k, hk⟩
      rw [hk]
      have : n * (m / g * k) = (n / g * k) * m := by
        have hn := Nat.div_mul_cancel (Nat.gcd_dvd_left n m)
        calc n * (m / g * k) = (n / g * g) * (m / g * k) := by rw [hn]
          _ = (n / g * k) * (m / g * g) := by ring
          _ = (n / g * k) * m := by rw [hm_div]
      rw [this]
      exact dvd_mul_left m _
  have e2 : {a : ZMod m // (n : ZMod m) * a = 0} ≃ Fin g :=
    { toFun := fun ⟨a, ha⟩ =>
        ⟨a.val / (m / g), by
          have hlt : a.val < m := a.val_lt
          have hpos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_right n m)) hg_pos
          exact (Nat.div_lt_iff_lt_mul hpos).mpr (by rw [mul_comm, hm_div]; exact hlt)⟩
      invFun := fun i =>
        ⟨((i.val * (m / g) : ℕ) : ZMod m), by
          rw [hiff]
          have hlt : i.val * (m / g) < m := by
            calc i.val * (m / g) < g * (m / g) :=
                  Nat.mul_lt_mul_of_pos_right i.isLt
                    (Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_right n m)) hg_pos)
              _ = m := by rw [mul_comm, hm_div]
          rw [ZMod.val_natCast_of_lt hlt]
          exact dvd_mul_left _ _⟩
      left_inv := fun ⟨a, ha⟩ => by
        ext
        dsimp only
        rw [Nat.div_mul_cancel ((hiff a).mp ha), ZMod.natCast_zmod_val]
      right_inv := fun i => by
        ext
        dsimp only
        have hpos : 0 < m / g := Nat.div_pos (Nat.le_of_dvd (NeZero.pos m) (Nat.gcd_dvd_right n m)) hg_pos
        have hlt : i.val * (m / g) < m := by
          calc i.val * (m / g) < g * (m / g) := Nat.mul_lt_mul_of_pos_right i.isLt hpos
            _ = m := by rw [mul_comm, hm_div]
        rw [ZMod.val_natCast_of_lt hlt, Nat.mul_div_cancel _ hpos] }
  rw [Fintype.card_congr e2, Fintype.card_fin]

private lemma exp_zmod (m : ℕ) [NeZero m] (x : Multiplicative (ZMod m)) : x ^ m = 1 := by
  apply Multiplicative.toAdd.injective
  simp [toAdd_pow]

/-! ### Quaternion groups `Q8 = QuaternionGroup 2` and `Q16 = QuaternionGroup 4` -/

private lemma exp_Q8 (x : QuaternionGroup 2) : x ^ 4 = 1 := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma exp_Q16 (x : QuaternionGroup 4) : x ^ 8 = 1 := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma isSolvable_Q16 : Group.IsSolvable (QuaternionGroup 4) := by
  let f : QuaternionGroup 4 →* Multiplicative (ZMod 2) :=
    { toFun := fun x => match x with
        | QuaternionGroup.a _ => Multiplicative.ofAdd 0
        | QuaternionGroup.xa _ => Multiplicative.ofAdd 1
      map_one' := rfl
      map_mul' := fun x y => by
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide }
  let g : Multiplicative (ZMod 8) →* QuaternionGroup 4 :=
    { toFun := fun x => QuaternionGroup.a (Multiplicative.toAdd x)
      map_one' := rfl
      map_mul' := fun x y => rfl }
  refine Group.isSolvable_of_ker_le_range g f ?_
  intro x hx
  rcases x with i | i
  · exact ⟨Multiplicative.ofAdd i, rfl⟩
  · exact absurd (show (1 : ZMod 2) = 0 from hx) (by decide)

private lemma isSolvable_Q8 : Group.IsSolvable (QuaternionGroup 2) := by
  let f : QuaternionGroup 2 →* Multiplicative (ZMod 2) :=
    { toFun := fun x => match x with
        | QuaternionGroup.a _ => Multiplicative.ofAdd 0
        | QuaternionGroup.xa _ => Multiplicative.ofAdd 1
      map_one' := rfl
      map_mul' := fun x y => by
        rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide }
  let g : Multiplicative (ZMod 4) →* QuaternionGroup 2 :=
    { toFun := fun x => QuaternionGroup.a (Multiplicative.toAdd x)
      map_one' := rfl
      map_mul' := fun x y => rfl }
  refine Group.isSolvable_of_ker_le_range g f ?_
  intro x hx
  rcases x with i | i
  · exact ⟨Multiplicative.ofAdd i, rfl⟩
  · exact absurd (show (1 : ZMod 2) = 0 from hx) (by decide)

private lemma L_Q8 (n : ℕ) : L (QuaternionGroup 2) n = Nat.gcd n 4 + if 4 ∣ n then 4 else 0 := by
  rw [L_eq_gcd _ exp_Q8]
  have hdvd : 4 ∣ n ↔ 4 ∣ Nat.gcd n 4 := by
    constructor
    · intro h; exact Nat.dvd_gcd h (dvd_refl 4)
    · intro h; exact dvd_trans h (Nat.gcd_dvd_left n 4)
  simp only [hdvd]
  set g := Nat.gcd n 4
  have h1 : 4 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n 4)
  have h2 : g ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 4)
  have h3 : 0 < g := Nat.gcd_pos_of_pos_right n (by decide)
  interval_cases g <;> first | omega | (unfold L; rw [Nat.card_eq_fintype_card]; decide)

private lemma N_Q8_neg1 (n : ℕ) :
    N (QuaternionGroup 2) (QuaternionGroup.a 2) n =
      if n % 4 = 2 then 6 else if n % 4 = 0 then 0 else 1 := by
  have hmod : ∀ x : QuaternionGroup 2, x ^ n = x ^ (n % 4) := by
    intro x
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, exp_Q8, one_pow, one_mul]
  unfold N
  have e : {x : QuaternionGroup 2 // x ^ n = QuaternionGroup.a 2} ≃
      {x : QuaternionGroup 2 // x ^ (n % 4) = QuaternionGroup.a 2} :=
    Equiv.subtypeEquivRight fun x => by rw [hmod]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> decide

private lemma L_Q16 (n : ℕ) : L (QuaternionGroup 4) n = Nat.gcd n 8 + if 4 ∣ n then 8 else 0 := by
  rw [L_eq_gcd _ exp_Q16]
  have hdvd : 4 ∣ n ↔ 4 ∣ Nat.gcd n 8 := by
    constructor
    · intro h; exact Nat.dvd_gcd h (by decide)
    · intro h; exact dvd_trans h (Nat.gcd_dvd_left n 8)
  simp only [hdvd]
  set g := Nat.gcd n 8
  have h1 : 8 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n 8)
  have h2 : g ≤ 8 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 8)
  have h3 : 0 < g := Nat.gcd_pos_of_pos_right n (by decide)
  interval_cases g <;> first | omega | (unfold L; rw [Nat.card_eq_fintype_card]; decide)

/-! ### `S4 = C_7 ⋊ C_3` -/

private def unit2_7 : (ZMod 7)ˣ :=
  ⟨2, 4, by decide, by decide⟩

private def psiC3To7 : Multiplicative (ZMod 3) →* (ZMod 7)ˣ where
  toFun x := unit2_7 ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨hx, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨hy, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [toAdd_mul]
    fin_cases hx <;> fin_cases hy <;> decide

private abbrev S4 : Type := Multiplicative (ZMod 7) ⋊[zmodAction psiC3To7] Multiplicative (ZMod 3)

private lemma exp_S4 (x : S4) : x ^ 21 = 1 :=
  exp_zmodSemidirect psiC3To7 (exp_zmod 3) x

private lemma card_ker_psiC3To7 (n : ℕ) : L psiC3To7.ker n = 1 := by
  unfold L
  have e : {k : psiC3To7.ker // k ^ n = 1} ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => ⟨1, one_pow n⟩
      left_inv := fun ⟨⟨k, hk⟩, _⟩ => by
        apply Subtype.ext
        apply Subtype.ext
        obtain ⟨hx, rfl⟩ := Multiplicative.ofAdd.surjective k
        change unit2_7 ^ hx.val = 1 at hk
        have h0 : hx = 0 := by
          fin_cases hx
          · rfl
          · exact absurd hk (by decide)
          · exact absurd hk (by decide)
        change (1 : Multiplicative (ZMod 3)) = Multiplicative.ofAdd hx
        rw [h0]; rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Nat.card_unique]

private lemma L_S4 (n : ℕ) :
    L S4 n = if 7 ∣ n then 7 * Nat.gcd n 3 else 1 + 7 * (Nat.gcd n 3 - 1) := by
  by_cases h7 : 7 ∣ n
  · rw [if_pos h7, L_zmodSemidirect_dvd psiC3To7 h7, L_zmod]
  · rw [if_neg h7]
    set g := Nat.gcd n 3
    have h : L S4 n + 6 * 1 = 7 * g := by
      have h' := L_zmodSemidirect_not_dvd psiC3To7 h7
      rw [card_ker_psiC3To7, L_zmod] at h'
      exact h'
    have hpos : 1 ≤ g := Nat.gcd_pos_of_pos_right n (by decide)
    omega

/-! ### `S5 = C_12 × Q_8` -/

private abbrev S5 : Type := Multiplicative (ZMod 12) × QuaternionGroup 2

private lemma exp_S5 (x : S5) : x ^ 12 = 1 := by
  ext
  · exact exp_zmod 12 x.1
  · change x.2 ^ (4 * 3) = 1
    rw [pow_mul, exp_Q8, one_pow]

private lemma L_S5 (n : ℕ) :
    L S5 n = Nat.gcd n 12 * (Nat.gcd n 4 + if 4 ∣ n then 4 else 0) := by
  rw [L_prod, L_zmod, L_Q8]

/-! ### `S1 = (ZMod 2)^3 ⋊ (C_7 ⋊ C_3)` -/

private abbrev F8 : Type := Multiplicative (ZMod 2 × ZMod 2 × ZMod 2)

private def f8T : MulAut F8 where
  toFun v :=
    let (x, y, z) := Multiplicative.toAdd v
    Multiplicative.ofAdd (z, x + z, y)
  invFun v :=
    let (x, y, z) := Multiplicative.toAdd v
    Multiplicative.ofAdd (y + x, z, x)
  left_inv v := by
    obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  right_inv v := by
    obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  map_mul' u v := by
    obtain ⟨⟨x1, y1, z1⟩, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨⟨x2, y2, z2⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    change (z1 + z2, (x1 + x2) + (z1 + z2), y1 + y2) =
      (z1 + z2, (x1 + z1) + (x2 + z2), y1 + y2)
    ext <;> ring

private def f8F : MulAut F8 where
  toFun v :=
    let (x, y, z) := Multiplicative.toAdd v
    Multiplicative.ofAdd (x, z, y + z)
  invFun v :=
    let (x, y, z) := Multiplicative.toAdd v
    Multiplicative.ofAdd (x, y + z, y)
  left_inv v := by
    obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  right_inv v := by
    obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    fin_cases x <;> fin_cases y <;> fin_cases z <;> decide
  map_mul' u v := by
    obtain ⟨⟨x1, y1, z1⟩, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨⟨x2, y2, z2⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    change (x1 + x2, z1 + z2, (y1 + y2) + (z1 + z2)) =
      (x1 + x2, z1 + z2, (y1 + z1) + (y2 + z2))
    ext <;> ring

private lemma f8T_pow7 : f8T ^ 7 = 1 := by
  apply MulEquiv.ext; intro v
  obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  apply Multiplicative.toAdd.injective
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private lemma f8F_pow3 : f8F ^ 3 = 1 := by
  apply MulEquiv.ext; intro v
  obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  apply Multiplicative.toAdd.injective
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private lemma f8F_mul_f8T : f8F * f8T = f8T ^ 2 * f8F := by
  apply MulEquiv.ext; intro v
  obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  apply Multiplicative.toAdd.injective
  fin_cases x <;> fin_cases y <;> fin_cases z <;> decide

private lemma f8F_pow_mul_f8T_pow (j a : ℕ) :
    f8F ^ j * f8T ^ a = f8T ^ (2 ^ j * a) * f8F ^ j := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
    have h1 : f8F * f8T ^ a = f8T ^ (2 * a) * f8F := by
      induction a with
      | zero => simp
      | succ a iha =>
        calc f8F * f8T ^ (a + 1) = (f8F * f8T ^ a) * f8T := by rw [pow_succ, mul_assoc]
          _ = f8T ^ (2 * a) * (f8F * f8T) := by rw [iha, mul_assoc]
          _ = f8T ^ (2 * a) * (f8T ^ 2 * f8F) := by rw [f8F_mul_f8T]
          _ = f8T ^ (2 * (a + 1)) * f8F := by rw [← mul_assoc, ← pow_add]; ring_nf
    calc f8F ^ (j + 1) * f8T ^ a = f8F ^ j * (f8F * f8T ^ a) := by rw [pow_succ, mul_assoc]
      _ = f8F ^ j * f8T ^ (2 * a) * f8F := by rw [h1, mul_assoc]
      _ = f8T ^ (2 ^ j * (2 * a)) * f8F ^ j * f8F := by rw [ih (2 * a)]
      _ = f8T ^ (2 ^ (j + 1) * a) * f8F ^ (j + 1) := by
        rw [mul_assoc, ← pow_succ]; congr 2; ring

private lemma f8T_pow_mod7 (a : ℕ) : f8T ^ a = f8T ^ (a % 7) := by
  conv_lhs => rw [← Nat.div_add_mod a 7, pow_add, pow_mul, f8T_pow7, one_pow, one_mul]

private lemma f8F_pow_mod3 (j : ℕ) : f8F ^ j = f8F ^ (j % 3) := by
  conv_lhs => rw [← Nat.div_add_mod j 3, pow_add, pow_mul, f8F_pow3, one_pow, one_mul]

private def s1Action : S4 →* MulAut F8 where
  toFun g := f8T ^ (Multiplicative.toAdd g.left).val * f8F ^ (Multiplicative.toAdd g.right).val
  map_one' := by simp
  map_mul' g1 g2 := by
    obtain ⟨g1l, g1r⟩ := g1
    obtain ⟨g2l, g2r⟩ := g2
    obtain ⟨a1, rfl⟩ := Multiplicative.ofAdd.surjective g1l
    obtain ⟨j1, rfl⟩ := Multiplicative.ofAdd.surjective g1r
    obtain ⟨a2, rfl⟩ := Multiplicative.ofAdd.surjective g2l
    obtain ⟨j2, rfl⟩ := Multiplicative.ofAdd.surjective g2r
    have hl : (Multiplicative.toAdd ((⟨Multiplicative.ofAdd a1, Multiplicative.ofAdd j1⟩ : S4) *
        ⟨Multiplicative.ofAdd a2, Multiplicative.ofAdd j2⟩).left).val =
        (a1 + (2 : ZMod 7) ^ j1.val * a2).val := by
      have hpow : ((unit2_7 ^ j1.val : (ZMod 7)ˣ) : ZMod 7) = (2 : ZMod 7) ^ j1.val := by
        rw [Units.val_pow_eq_pow_val]; rfl
      change (a1 + ((unit2_7 ^ j1.val : (ZMod 7)ˣ) : ZMod 7) * a2).val = _
      rw [hpow]
    have hr : (Multiplicative.toAdd ((⟨Multiplicative.ofAdd a1, Multiplicative.ofAdd j1⟩ : S4) *
        ⟨Multiplicative.ofAdd a2, Multiplicative.ofAdd j2⟩).right).val = (j1 + j2).val := rfl
    rw [hl, hr]
    calc f8T ^ (a1 + (2 : ZMod 7) ^ j1.val * a2).val * f8F ^ (j1 + j2).val
        = f8T ^ ((a1.val + 2 ^ j1.val * a2.val) % 7) * f8F ^ ((j1.val + j2.val) % 3) := by
          have h7 : (a1 + (2 : ZMod 7) ^ j1.val * a2).val = (a1.val + 2 ^ j1.val * a2.val) % 7 := by
            rw [← ZMod.val_natCast (n := 7)]; congr 1
            simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_zmod_val]
          have h3 : (j1 + j2).val = (j1.val + j2.val) % 3 := by
            rw [← ZMod.val_natCast (n := 3), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
          rw [h7, h3]
      _ = f8T ^ (a1.val + 2 ^ j1.val * a2.val) * f8F ^ (j1.val + j2.val) := by
          rw [← f8T_pow_mod7, ← f8F_pow_mod3]
      _ = f8T ^ a1.val * (f8T ^ (2 ^ j1.val * a2.val) * f8F ^ j1.val) * f8F ^ j2.val := by
          rw [pow_add, pow_add]; group
      _ = f8T ^ a1.val * (f8F ^ j1.val * f8T ^ a2.val) * f8F ^ j2.val := by
          rw [f8F_pow_mul_f8T_pow]
      _ = (f8T ^ a1.val * f8F ^ j1.val) * (f8T ^ a2.val * f8F ^ j2.val) := by group

private abbrev S1 : Type := F8 ⋊[s1Action] S4

private instance : Group.IsSolvable S4 := isSolvable_semidirect
private instance : Group.IsSolvable S1 := isSolvable_semidirect

private lemma s1_pow_right (x : S1) (n : ℕ) : (x ^ n).right = x.right ^ n :=
  (SemidirectProduct.rightHom (φ := s1Action)).map_pow x n

private lemma s1_pow_left (x : S1) (n : ℕ) :
    (x ^ n).left = ∏ j ∈ Finset.range n, (s1Action x.right ^ j) x.left := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    change x.left * (s1Action x.right) (x ^ n).left = _
    rw [ih, map_prod, Finset.prod_range_succ']
    simp only [pow_zero, MulAut.one_apply, pow_succ', MulAut.mul_apply, mul_comm]

private lemma f8_mul_self (v : F8) : v * v = 1 := by
  obtain ⟨⟨a, b, c⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

private lemma prod_range_mul_of_pow_eq_one {α : MulAut F8} {r q : ℕ} (hr : α ^ r = 1) (v : F8) :
    ∏ j ∈ Finset.range (r * q), (α ^ j) v = (∏ j ∈ Finset.range r, (α ^ j) v) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.prod_range_add, ih, pow_succ]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    rw [pow_add, pow_mul, hr, one_pow, one_mul]

private lemma exp_S1 (x : S1) : x ^ 42 = 1 := by
  refine SemidirectProduct.ext ?_ ?_
  · rw [s1_pow_left]
    have h21 : s1Action x.right ^ 21 = 1 := by
      rw [← map_pow, exp_S4, map_one]
    rw [show (42 : ℕ) = 21 * 2 from rfl, prod_range_mul_of_pow_eq_one h21, sq, f8_mul_self]
    exact SemidirectProduct.one_left.symm
  · rw [s1_pow_right, show (42 : ℕ) = 21 * 2 from rfl, pow_mul, exp_S4, one_pow]
    exact SemidirectProduct.one_right.symm

private def s1FiberCard (k : S4) (d : ℕ) : ℕ :=
  if k ^ d = 1 then
    Fintype.card {v : F8 // (∏ j ∈ Finset.range d, (s1Action k ^ j) v) = 1}
  else 0

private lemma L_S1_eq_sum (d : ℕ) :
    L S1 d = ∑ k : S4, s1FiberCard k d := by
  classical
  unfold L
  rw [Nat.card_eq_fintype_card]
  have e : {x : S1 // x ^ d = 1} ≃
      Σ k : S4, {v : F8 // k ^ d = 1 ∧ (∏ j ∈ Finset.range d, (s1Action k ^ j) v) = 1} :=
    { toFun := fun ⟨⟨v, k⟩, hx⟩ =>
        ⟨k, ⟨v, by rw [← s1_pow_right ⟨v, k⟩ d, hx]; rfl,
          by rw [← s1_pow_left ⟨v, k⟩ d, hx]; rfl⟩⟩
      invFun := fun ⟨k, ⟨v, hk, hv⟩⟩ =>
        ⟨⟨v, k⟩, SemidirectProduct.ext (by rw [s1_pow_left]; exact hv) (by rw [s1_pow_right]; exact hk)⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _, _⟩⟩ => rfl }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro k _
  unfold s1FiberCard
  split_ifs with hk
  · refine Fintype.card_congr (Equiv.subtypeEquivRight fun v => by simp [hk])
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨_, h, _⟩ => hk h⟩

private lemma s1FiberCard_val (k : S4) (d : ℕ) :
    s1FiberCard k d =
      if k = 1 then (if 2 ∣ d then 8 else 1)
      else if Multiplicative.toAdd k.right = 0 then (if 7 ∣ d then 8 else 0)
      else (if 6 ∣ d then 8 else if 3 ∣ d then 4 else 0) := by
  have hcardF8 : Fintype.card F8 = 8 := by decide
  by_cases hk1 : k = 1
  · subst hk1
    simp only [↓reduceIte, s1FiberCard, one_pow, map_one, one_pow, MulAut.one_apply,
      Finset.prod_const, Finset.card_range]
    by_cases h2 : 2 ∣ d
    · obtain ⟨q, rfl⟩ := h2
      simp only [dvd_mul_right, ↓reduceIte]
      have hall : ∀ v : F8, v ^ (2 * q) = 1 := fun v => by
        rw [pow_mul, sq, f8_mul_self, one_pow]
      have : Fintype.card {v : F8 // v ^ (2 * q) = 1} = Fintype.card F8 :=
        Fintype.card_of_subtype Finset.univ (fun v => ⟨fun _ => hall v, fun _ => Finset.mem_univ v⟩)
      rw [← hcardF8]; exact this
    · simp only [h2, ↓reduceIte]
      have hodd : d % 2 = 1 := by omega
      have hiff : ∀ v : F8, v ^ d = 1 ↔ v = 1 := fun v => by
        conv_lhs => rw [← Nat.div_add_mod d 2, pow_add, pow_mul, sq, f8_mul_self, one_pow, one_mul,
          hodd, pow_one]
      have e : {v : F8 // v ^ d = 1} ≃ Unit :=
        { toFun := fun _ => ()
          invFun := fun _ => ⟨1, one_pow d⟩
          left_inv := fun ⟨v, hv⟩ => Subtype.ext ((hiff v).mp hv).symm
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_unit]
  · simp only [hk1, ↓reduceIte]
    obtain ⟨kl, kr⟩ := k
    obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective kl
    obtain ⟨j, rfl⟩ := Multiplicative.ofAdd.surjective kr
    by_cases hj : j = 0
    · subst hj
      simp only [toAdd_ofAdd, ↓reduceIte]
      have ha0 : a ≠ 0 := fun h => hk1 (by subst h; rfl)
      have hk7 : (⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 0⟩ : S4) ^ 7 = 1 := by
        fin_cases a <;> first | exact absurd rfl ha0 | decide
      have hk_iff : (⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 0⟩ : S4) ^ d = 1 ↔ 7 ∣ d := by
        constructor
        · intro hd
          by_contra h7
          have hmod : d % 7 ≠ 0 := fun h => h7 (Nat.dvd_of_mod_eq_zero h)
          have hlt : d % 7 < 7 := Nat.mod_lt d (by decide)
          have hpow : (⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 0⟩ : S4) ^ (d % 7) = 1 := by
            have := hd
            conv_lhs at this => rw [← Nat.div_add_mod d 7, pow_add, pow_mul, hk7, one_pow, one_mul]
            exact this
          fin_cases a <;> first | exact absurd rfl ha0 |
            (interval_cases (d % 7) <;> first | exact absurd rfl hmod | exact absurd hpow (by decide))
        · rintro ⟨q, rfl⟩; rw [pow_mul, hk7, one_pow]
      unfold s1FiberCard
      by_cases h7 : 7 ∣ d
      · simp only [hk_iff.mpr h7, ↓reduceIte, h7]
        obtain ⟨q, rfl⟩ := h7
        have hact7 : s1Action ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 0⟩ ^ 7 = 1 := by
          rw [← map_pow, hk7, map_one]
        have hblk : ∀ v : F8,
            (∏ i ∈ Finset.range 7, (s1Action ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 0⟩ ^ i) v) = 1 := by
          intro v
          obtain ⟨⟨x, y, z⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
          fin_cases a <;> first | exact absurd rfl ha0 | (fin_cases x <;> fin_cases y <;> fin_cases z <;> decide)
        have hall : ∀ v : F8,
            (∏ i ∈ Finset.range (7 * q), (s1Action ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd 0⟩ ^ i) v) = 1 :=
          fun v => by rw [prod_range_mul_of_pow_eq_one hact7, hblk v, one_pow]
        rw [← hcardF8]
        exact Fintype.card_of_subtype Finset.univ (fun v => ⟨fun _ => hall v, fun _ => Finset.mem_univ v⟩)
      · simp only [h7, ↓reduceIte]
        rw [if_neg (mt hk_iff.mp h7)]
    · simp only [toAdd_ofAdd, hj, ↓reduceIte]
      have hk3 : (⟨Multiplicative.ofAdd a, Multiplicative.ofAdd j⟩ : S4) ^ 3 = 1 := by
        fin_cases a <;> fin_cases j <;> first | exact absurd rfl hj | decide
      have hk_iff : (⟨Multiplicative.ofAdd a, Multiplicative.ofAdd j⟩ : S4) ^ d = 1 ↔ 3 ∣ d := by
        constructor
        · intro hd
          by_contra h3
          have hmod : d % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
          have hlt : d % 3 < 3 := Nat.mod_lt d (by decide)
          have hpow : (⟨Multiplicative.ofAdd a, Multiplicative.ofAdd j⟩ : S4) ^ (d % 3) = 1 := by
            have := hd
            conv_lhs at this => rw [← Nat.div_add_mod d 3, pow_add, pow_mul, hk3, one_pow, one_mul]
            exact this
          fin_cases a <;> fin_cases j <;> first | exact absurd rfl hj |
            (interval_cases (d % 3) <;> first | exact absurd rfl hmod | exact absurd hpow (by decide))
        · rintro ⟨q, rfl⟩; rw [pow_mul, hk3, one_pow]
      have hact3 : s1Action ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd j⟩ ^ 3 = 1 := by
        rw [← map_pow, hk3, map_one]
      unfold s1FiberCard
      by_cases h6 : 6 ∣ d
      · have h3 : 3 ∣ d := dvd_trans (by decide) h6
        simp only [hk_iff.mpr h3, ↓reduceIte, h6]
        obtain ⟨q, rfl⟩ := h6
        have h6q : 6 * q = 3 * (2 * q) := by ring
        have hall : ∀ v : F8,
            (∏ i ∈ Finset.range (6 * q), (s1Action ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd j⟩ ^ i) v) = 1 := by
          intro v
          rw [h6q, prod_range_mul_of_pow_eq_one hact3, pow_mul, sq, f8_mul_self, one_pow]
        rw [← hcardF8]
        exact Fintype.card_of_subtype Finset.univ (fun v => ⟨fun _ => hall v, fun _ => Finset.mem_univ v⟩)
      · simp only [h6, ↓reduceIte]
        by_cases h3 : 3 ∣ d
        · simp only [hk_iff.mpr h3, ↓reduceIte, h3]
          obtain ⟨q, rfl⟩ := h3
          have hqodd : q % 2 = 1 := by
            have : ¬ (2 ∣ q) := fun ⟨r, hr⟩ => h6 ⟨r, by omega⟩
            omega
          have hprod : ∀ v : F8,
              (∏ i ∈ Finset.range (3 * q), (s1Action ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd j⟩ ^ i) v) =
              (∏ i ∈ Finset.range 3, (s1Action ⟨Multiplicative.ofAdd a, Multiplicative.ofAdd j⟩ ^ i) v) := by
            intro v
            rw [prod_range_mul_of_pow_eq_one hact3]
            conv_lhs => rw [← Nat.div_add_mod q 2, pow_add, pow_mul, sq, f8_mul_self, one_pow,
              one_mul, hqodd, pow_one]
          simp_rw [hprod]
          fin_cases a <;> fin_cases j <;> first | exact absurd rfl hj | decide
        · simp only [h3, ↓reduceIte]
          rw [if_neg (mt hk_iff.mp h3)]

private lemma L_S1 (d : ℕ) :
    L S1 d = (if 2 ∣ d then 8 else 1) +
      6 * (if 7 ∣ d then 8 else 0) +
      14 * (if 6 ∣ d then 8 else if 3 ∣ d then 4 else 0) := by
  rw [L_S1_eq_sum]
  simp_rw [s1FiberCard_val]
  have hcard1 : (Finset.univ.filter fun k : S4 => k = 1).card = 1 := by decide
  have hcard2 : (Finset.univ.filter fun k : S4 => k ≠ 1 ∧ Multiplicative.toAdd k.right = 0).card = 6 := by
    decide
  have hcard3 : (Finset.univ.filter fun k : S4 => Multiplicative.toAdd k.right ≠ 0).card = 14 := by
    decide
  let c1 := if 2 ∣ d then 8 else 1
  let c2 := if 7 ∣ d then 8 else 0
  let c3 := if 6 ∣ d then 8 else if 3 ∣ d then 4 else 0
  change ∑ k : S4, (if k = 1 then c1 else if Multiplicative.toAdd k.right = 0 then c2 else c3) =
    c1 + 6 * c2 + 14 * c3
  have hsplit1 : ∀ k : S4,
      (if k = 1 then c1 else if Multiplicative.toAdd k.right = 0 then c2 else c3) =
      (if k = 1 then c1 else 0) +
      (if k ≠ 1 ∧ Multiplicative.toAdd k.right = 0 then c2 else 0) +
      (if Multiplicative.toAdd k.right ≠ 0 then c3 else 0) := by
    intro k
    by_cases h1 : k = 1
    · subst h1; simp
    · by_cases h2 : Multiplicative.toAdd k.right = 0 <;> simp [h1, h2]
  simp_rw [hsplit1, Finset.sum_add_distrib, Finset.sum_ite, Finset.sum_const_zero, add_zero,
    Finset.sum_const, smul_eq_mul, hcard1, hcard2, hcard3, one_mul]

/-! ### `S2 = C_7 ⋊ (C_3 × (C_3 ⋊ Q_16))` -/

private def unitNeg1_3 : (ZMod 3)ˣ := ⟨2, 2, by decide, by decide⟩

private def psiQ16To3 : QuaternionGroup 4 →* (ZMod 3)ˣ where
  toFun x := match x with
    | QuaternionGroup.a i => if i.val % 2 = 0 then 1 else unitNeg1_3
    | QuaternionGroup.xa i => if i.val % 2 = 0 then 1 else unitNeg1_3
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

private abbrev M2 : Type := Multiplicative (ZMod 3) ⋊[zmodAction psiQ16To3] QuaternionGroup 4

private instance : Group.IsSolvable M2 := by
  haveI := isSolvable_Q16
  exact isSolvable_semidirect

private lemma exp_M2 (x : M2) : x ^ 24 = 1 :=
  exp_zmodSemidirect psiQ16To3 exp_Q16 x

private def q16ToQ8 (x : QuaternionGroup 4) : QuaternionGroup 2 :=
  match x with
  | QuaternionGroup.a i => QuaternionGroup.a (i.val / 2 : ℕ)
  | QuaternionGroup.xa i => QuaternionGroup.xa (i.val / 2 : ℕ)

private def q8ToQ16 (y : QuaternionGroup 2) : QuaternionGroup 4 :=
  match y with
  | QuaternionGroup.a j => QuaternionGroup.a (2 * j.val : ℕ)
  | QuaternionGroup.xa j => QuaternionGroup.xa (2 * j.val : ℕ)

private lemma L_ker_psiQ16To3 (n : ℕ) :
    L psiQ16To3.ker n = Nat.gcd n 4 + if 4 ∣ n then 4 else 0 := by
  have hmem : ∀ y : QuaternionGroup 2, q8ToQ16 y ∈ psiQ16To3.ker := by decide
  have e : psiQ16To3.ker ≃* QuaternionGroup 2 :=
    { toFun := fun x => q16ToQ8 x.1
      invFun := fun y => ⟨q8ToQ16 y, hmem y⟩
      left_inv := fun ⟨x, hx⟩ => by
        apply Subtype.ext
        change q8ToQ16 (q16ToQ8 x) = x
        have h : ∀ u : QuaternionGroup 4, u ∈ psiQ16To3.ker → q8ToQ16 (q16ToQ8 u) = u := by decide
        exact h x hx
      right_inv := fun y => by
        have h : ∀ u : QuaternionGroup 2, q16ToQ8 (q8ToQ16 u) = u := by decide
        exact h y
      map_mul' := fun ⟨x, hx⟩ ⟨y, hy⟩ => by
        change q16ToQ8 (x * y) = q16ToQ8 x * q16ToQ8 y
        have h : ∀ u v : QuaternionGroup 4, u ∈ psiQ16To3.ker → v ∈ psiQ16To3.ker →
            q16ToQ8 (u * v) = q16ToQ8 u * q16ToQ8 v := by decide
        exact h x y hx hy }
  have hcard : L psiQ16To3.ker n = L (QuaternionGroup 2) n := by
    unfold L
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [← map_pow, hx, map_one]⟩
        invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_pow, hy, map_one]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }
  rw [hcard, L_Q8]

private lemma L_M2 (n : ℕ) :
    L M2 n = if 3 ∣ n then 3 * (Nat.gcd n 8 + if 4 ∣ n then 8 else 0)
      else (Nat.gcd n 4 + if 4 ∣ n then 4 else 0) +
        3 * ((Nat.gcd n 8 + if 4 ∣ n then 8 else 0) - (Nat.gcd n 4 + if 4 ∣ n then 4 else 0)) := by
  by_cases h3 : 3 ∣ n
  · rw [if_pos h3, L_zmodSemidirect_dvd psiQ16To3 h3, L_Q16]
  · rw [if_neg h3]
    set a := Nat.gcd n 4 + if 4 ∣ n then 4 else 0
    set b := Nat.gcd n 8 + if 4 ∣ n then 8 else 0
    have h : L M2 n + 2 * a = 3 * b := by
      have h' := L_zmodSemidirect_not_dvd psiQ16To3 h3
      rw [L_ker_psiQ16To3, L_Q16] at h'
      exact h'
    have hle : a ≤ b := by
      have hg : Nat.gcd n 4 ≤ Nat.gcd n 8 :=
        Nat.le_of_dvd (Nat.gcd_pos_of_pos_right n (by decide))
          (Nat.dvd_gcd (Nat.gcd_dvd_left n 4) (dvd_trans (Nat.gcd_dvd_right n 4) (by decide)))
      dsimp only [a, b]
      split_ifs <;> omega
    omega

private abbrev K2 : Type := Multiplicative (ZMod 3) × M2

private instance : Group.IsSolvable K2 := isSolvable_prod

private def unitNeg1_7 : (ZMod 7)ˣ := ⟨6, 6, by decide, by decide⟩

private def psiQ16To7 : QuaternionGroup 4 →* (ZMod 7)ˣ where
  toFun x := match x with
    | QuaternionGroup.a i => if i.val % 2 = 0 then 1 else unitNeg1_7
    | QuaternionGroup.xa i => if i.val % 2 = 0 then 1 else unitNeg1_7
  map_one' := rfl
  map_mul' x y := by
    rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

private def psiK2To7 : K2 →* (ZMod 7)ˣ where
  toFun p := psiC3To7 p.1 * psiQ16To7 p.2.right
  map_one' := by simp
  map_mul' p1 p2 := by
    simp only [Prod.fst_mul, Prod.snd_mul, SemidirectProduct.mul_right, map_mul]
    exact mul_mul_mul_comm _ _ _ _

private abbrev S2 : Type := Multiplicative (ZMod 7) ⋊[zmodAction psiK2To7] K2

private instance : Group.IsSolvable S2 := isSolvable_semidirect

private lemma exp_K2 (p : K2) : p ^ 24 = 1 :=
  Prod.ext (by change p.1 ^ (3 * 8) = 1; rw [pow_mul, exp_zmod 3, one_pow]) (exp_M2 p.2)

private lemma exp_S2 (x : S2) : x ^ 168 = 1 :=
  exp_zmodSemidirect psiK2To7 exp_K2 x

private lemma L_ker_psiK2To7 (n : ℕ) :
    L psiK2To7.ker n = Nat.gcd n 3 * (Nat.gcd n 4 + if 4 ∣ n then 4 else 0) := by
  have hiff : ∀ p : K2, p ∈ psiK2To7.ker ↔ p.1 = 1 ∧ p.2.right ∈ psiQ16To3.ker := by
    intro ⟨c, ⟨m, q⟩⟩
    obtain ⟨hc, rfl⟩ := Multiplicative.ofAdd.surjective c
    change psiC3To7 (Multiplicative.ofAdd hc) * psiQ16To7 q = 1 ↔
      Multiplicative.ofAdd hc = 1 ∧ psiQ16To3 q = 1
    constructor
    · intro h
      have hq : psiQ16To7 q = 1 ∨ psiQ16To7 q = unitNeg1_7 := by
        rcases q with i | i <;> fin_cases i <;> decide
      have hc1 : hc = 0 := by
        fin_cases hc
        · rfl
        · rcases hq with hq | hq <;> rw [hq] at h <;> exact absurd h (by decide)
        · rcases hq with hq | hq <;> rw [hq] at h <;> exact absurd h (by decide)
      subst hc1
      simp only [ofAdd_zero, map_one, one_mul] at h
      refine ⟨rfl, ?_⟩
      rcases q with i | i <;> fin_cases i <;> first | decide | exact absurd h (by decide)
    · rintro ⟨hc1, hq⟩
      rw [hc1, map_one, one_mul]
      rcases q with i | i <;> fin_cases i <;> first | decide | exact absurd hq (by decide)
  have e : psiK2To7.ker ≃* Multiplicative (ZMod 3) × psiQ16To3.ker :=
    { toFun := fun ⟨p, hp⟩ => (p.2.left, ⟨p.2.right, ((hiff p).mp hp).2⟩)
      invFun := fun ⟨m, ⟨q, hq⟩⟩ => ⟨(1, ⟨m, q⟩), (hiff _).mpr ⟨rfl, hq⟩⟩
      left_inv := fun ⟨⟨c, ⟨m, q⟩⟩, hp⟩ => by
        have hc : c = 1 := ((hiff _).mp hp).1
        apply Subtype.ext
        exact Prod.ext hc.symm rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      map_mul' := fun ⟨⟨c1, ⟨m1, q1⟩⟩, hp1⟩ ⟨⟨c2, ⟨m2, q2⟩⟩, hp2⟩ => by
        have hq1 : psiQ16To3 q1 = 1 := ((hiff _).mp hp1).2
        refine Prod.ext ?_ rfl
        change m1 * mulAutOfUnit (psiQ16To3 q1) m2 = m1 * m2
        rw [hq1]
        have : mulAutOfUnit 1 m2 = m2 := by
          apply Multiplicative.toAdd.injective
          change (1 : ZMod 3) * Multiplicative.toAdd m2 = Multiplicative.toAdd m2
          rw [one_mul]
        rw [this] }
  have hcard : L psiK2To7.ker n = L (Multiplicative (ZMod 3) × psiQ16To3.ker) n := by
    unfold L
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [← map_pow, hx, map_one]⟩
        invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_pow, hy, map_one]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }
  rw [hcard, L_prod, L_zmod, L_ker_psiQ16To3]

private lemma L_S2_dvd {n : ℕ} (h7 : 7 ∣ n) :
    L S2 n = 7 * (Nat.gcd n 3 * L M2 n) := by
  rw [L_zmodSemidirect_dvd psiK2To7 h7, L_prod, L_zmod]

private lemma L_S2_not_dvd {n : ℕ} (h7 : ¬ (7 ∣ n)) :
    L S2 n + 6 * (Nat.gcd n 3 * (Nat.gcd n 4 + if 4 ∣ n then 4 else 0)) =
      7 * (Nat.gcd n 3 * L M2 n) := by
  have h := L_zmodSemidirect_not_dvd psiK2To7 h7
  rw [L_ker_psiK2To7, L_prod, L_zmod] at h
  exact h

/-! ### `S3 = C_7 ⋊ ((SL23 × H16) ⧸ Z)` -/

-- Order-3 automorphism of Q_8 = QuaternionGroup 2: a 1 -> xa 0 -> xa 3 -> a 1
private def q8Aut3 : MulAut (QuaternionGroup 2) where
  toFun x := match x with
    | QuaternionGroup.a 0 => QuaternionGroup.a 0
    | QuaternionGroup.a 1 => QuaternionGroup.xa 0
    | QuaternionGroup.a 2 => QuaternionGroup.a 2
    | QuaternionGroup.a 3 => QuaternionGroup.xa 2
    | QuaternionGroup.xa 0 => QuaternionGroup.xa 3
    | QuaternionGroup.xa 1 => QuaternionGroup.a 3
    | QuaternionGroup.xa 2 => QuaternionGroup.xa 1
    | QuaternionGroup.xa 3 => QuaternionGroup.a 1
  invFun x := match x with
    | QuaternionGroup.a 0 => QuaternionGroup.a 0
    | QuaternionGroup.a 1 => QuaternionGroup.xa 3
    | QuaternionGroup.a 2 => QuaternionGroup.a 2
    | QuaternionGroup.a 3 => QuaternionGroup.xa 1
    | QuaternionGroup.xa 0 => QuaternionGroup.a 1
    | QuaternionGroup.xa 1 => QuaternionGroup.xa 2
    | QuaternionGroup.xa 2 => QuaternionGroup.a 3
    | QuaternionGroup.xa 3 => QuaternionGroup.xa 0
  left_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  right_inv x := by rcases x with i | i <;> fin_cases i <;> rfl
  map_mul' x y := by rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

private lemma q8Aut3_pow3 : q8Aut3 ^ 3 = 1 := by
  ext x; rcases x with i | i <;> fin_cases i <;> decide

private def sl23Action : Multiplicative (ZMod 3) →* MulAut (QuaternionGroup 2) where
  toFun x := q8Aut3 ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨hx, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨hy, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [toAdd_mul]
    fin_cases hx <;> fin_cases hy <;> first | rfl | (apply MulEquiv.ext; intro q; rcases q with i | i <;> fin_cases i <;> decide)

private abbrev SL23 : Type := QuaternionGroup 2 ⋊[sl23Action] Multiplicative (ZMod 3)

private instance : Group.IsSolvable SL23 := by
  have := isSolvable_Q8
  exact isSolvable_semidirect

private def sl23Neg1 : SL23 := ⟨QuaternionGroup.a 2, 1⟩

private lemma sl23Neg1_sq : sl23Neg1 ^ 2 = 1 := by
  ext
  · change QuaternionGroup.a 2 * QuaternionGroup.a 2 = 1; decide
  · rfl

private lemma sl23Neg1_comm (x : SL23) : sl23Neg1 * x = x * sl23Neg1 := by
  obtain ⟨q, c⟩ := x
  obtain ⟨hc, rfl⟩ := Multiplicative.ofAdd.surjective c
  ext
  · change QuaternionGroup.a 2 * q = q * (q8Aut3 ^ hc.val) (QuaternionGroup.a 2)
    rcases q with i | i <;> fin_cases i <;> fin_cases hc <;> decide
  · change (1 : Multiplicative (ZMod 3)) * Multiplicative.ofAdd hc =
      Multiplicative.ofAdd hc * 1
    simp

private lemma sl23_pow3_of_ne_one (q : QuaternionGroup 2) (c : ZMod 3) (hc : c ≠ 0) :
    (⟨q, Multiplicative.ofAdd c⟩ : SL23) ^ 3 = 1 ∨
    (⟨q, Multiplicative.ofAdd c⟩ : SL23) ^ 3 = sl23Neg1 := by
  have h : ∀ (q : QuaternionGroup 2) (c : ZMod 3), c ≠ 0 →
      (⟨q, Multiplicative.ofAdd c⟩ : SL23) ^ 3 = 1 ∨
      (⟨q, Multiplicative.ofAdd c⟩ : SL23) ^ 3 = sl23Neg1 := by decide
  exact h q c hc

private lemma exp_SL23 (x : SL23) : x ^ 12 = 1 := by
  obtain ⟨q, c⟩ := x
  obtain ⟨hc, rfl⟩ := Multiplicative.ofAdd.surjective c
  by_cases h0 : hc = 0
  · subst h0
    have hpow : ∀ n : ℕ, (⟨q, 1⟩ : SL23) ^ n = ⟨q ^ n, 1⟩ := fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, ih]
        refine SemidirectProduct.ext ?_ (by rw [SemidirectProduct.mul_right, one_mul])
        change q ^ n * (sl23Action 1) q = q ^ (n + 1)
        simp [pow_succ]
    change (⟨q, 1⟩ : SL23) ^ 12 = 1
    rw [hpow 12, show (12 : ℕ) = 4 * 3 from rfl, pow_mul, exp_Q8, one_pow]; rfl
  · rw [show (12 : ℕ) = 3 * 4 from rfl, pow_mul]
    rcases sl23_pow3_of_ne_one q hc h0 with h1 | h2
    · rw [h1, one_pow]
    · rw [h2, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sl23Neg1_sq, one_pow]

-- H16 = C_4 ⋊ C_4
private def unitNeg1_4 : (ZMod 4)ˣ := ⟨3, 3, by decide, by decide⟩

private def psiC4To4 : Multiplicative (ZMod 4) →* (ZMod 4)ˣ where
  toFun x := if (Multiplicative.toAdd x).val % 2 = 0 then 1 else unitNeg1_4
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨hx, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨hy, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [toAdd_mul]
    fin_cases hx <;> fin_cases hy <;> decide

private abbrev H16 : Type := Multiplicative (ZMod 4) ⋊[zmodAction psiC4To4] Multiplicative (ZMod 4)

private instance : Group.IsSolvable H16 := isSolvable_semidirect

private def h16Z : H16 := ⟨1, Multiplicative.ofAdd 2⟩

private lemma h16Z_sq : h16Z ^ 2 = 1 := by decide

private lemma h16Z_comm (x : H16) : h16Z * x = x * h16Z := by
  obtain ⟨a, b⟩ := x
  obtain ⟨ha, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨hb, rfl⟩ := Multiplicative.ofAdd.surjective b
  fin_cases ha <;> fin_cases hb <;> decide

private lemma exp_H16 (x : H16) : x ^ 4 = 1 := by
  obtain ⟨a, b⟩ := x
  obtain ⟨ha, rfl⟩ := Multiplicative.ofAdd.surjective a
  obtain ⟨hb, rfl⟩ := Multiplicative.ofAdd.surjective b
  fin_cases ha <;> fin_cases hb <;> decide

private def Z3 : Subgroup (SL23 × H16) := Subgroup.zpowers (sl23Neg1, h16Z)

private instance : Z3.Normal where
  conj_mem x hx g := by
    rcases (mem_zpowers_involution (Prod.ext sl23Neg1_sq h16Z_sq) x).mp hx with
      rfl | rfl
    · simp
    · have hcomm : (sl23Neg1, h16Z) * g = g * (sl23Neg1, h16Z) :=
        Prod.ext (sl23Neg1_comm g.1) (h16Z_comm g.2)
      have : g * (sl23Neg1, h16Z) * g⁻¹ = (sl23Neg1, h16Z) := by
        rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
      rw [this]
      exact Subgroup.mem_zpowers _

private abbrev K3 : Type := (SL23 × H16) ⧸ Z3

private instance : Group.IsSolvable (SL23 × H16) := isSolvable_prod
private instance : Group.IsSolvable K3 :=
  isSolvable_of_surjective_hom (QuotientGroup.mk' Z3) (QuotientGroup.mk'_surjective Z3)

private lemma exp_K3 (x : K3) : x ^ 12 = 1 := by
  refine QuotientGroup.induction_on x fun ⟨a, b⟩ => ?_
  change QuotientGroup.mk ((a, b) ^ 12) = 1
  have : (a, b) ^ 12 = 1 := Prod.ext (exp_SL23 a) (by
    change b ^ (4 * 3) = 1
    rw [pow_mul, exp_H16, one_pow])
  rw [this]; rfl

private def psiH16To7 : H16 →* (ZMod 7)ˣ where
  toFun x := if (Multiplicative.toAdd x.left).val % 2 = 0 then 1 else unitNeg1_7
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨a1, b1⟩ := x
    obtain ⟨a2, b2⟩ := y
    obtain ⟨ha1, rfl⟩ := Multiplicative.ofAdd.surjective a1
    obtain ⟨hb1, rfl⟩ := Multiplicative.ofAdd.surjective b1
    obtain ⟨ha2, rfl⟩ := Multiplicative.ofAdd.surjective a2
    obtain ⟨hb2, rfl⟩ := Multiplicative.ofAdd.surjective b2
    fin_cases ha1 <;> fin_cases hb1 <;> fin_cases ha2 <;> fin_cases hb2 <;> decide

private def psiK3Raw : SL23 × H16 →* (ZMod 7)ˣ where
  toFun p := psiC3To7 p.1.right * psiH16To7 p.2
  map_one' := by simp
  map_mul' p1 p2 := by
    simp only [Prod.fst_mul, Prod.snd_mul, SemidirectProduct.mul_right, map_mul]
    exact mul_mul_mul_comm _ _ _ _

private def psiK3To7 : K3 →* (ZMod 7)ˣ :=
  QuotientGroup.lift Z3 psiK3Raw (by
    intro x hx
    rcases (mem_zpowers_involution (Prod.ext sl23Neg1_sq h16Z_sq) x).mp hx with
      rfl | rfl
    · exact map_one _
    · decide)

private abbrev S3 : Type := Multiplicative (ZMod 7) ⋊[zmodAction psiK3To7] K3

private instance : Group.IsSolvable S3 := isSolvable_semidirect

private lemma exp_S3 (x : S3) : x ^ 168 = 1 := by
  have h84 : x ^ 84 = 1 := exp_zmodSemidirect psiK3To7 exp_K3 x
  rw [show (168 : ℕ) = 84 * 2 from rfl, pow_mul, h84, one_pow]

-- Exact formulas for L SL23, N SL23 sl23Neg1, L H16, N H16 h16Z, and their kernels
private lemma L_SL23 (n : ℕ) :
    L SL23 n = L SL23 (Nat.gcd n 12) := L_eq_gcd SL23 exp_SL23 n

private lemma N_SL23_mod12 (n : ℕ) :
    N SL23 sl23Neg1 n = N SL23 sl23Neg1 (n % 12) := by
  unfold N
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  have : x ^ n = x ^ (n % 12) := by
    conv_lhs => rw [← Nat.div_add_mod n 12, pow_add, pow_mul, exp_SL23, one_pow, one_mul]
  rw [this]

private lemma L_H16_mod4 (n : ℕ) :
    L H16 n = L H16 (Nat.gcd n 4) := L_eq_gcd H16 exp_H16 n

private lemma N_H16_mod4 (n : ℕ) :
    N H16 h16Z n = N H16 h16Z (n % 4) := by
  unfold N
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  have : x ^ n = x ^ (n % 4) := by
    conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, exp_H16, one_pow, one_mul]
  rw [this]

private lemma L_H16_val (n : ℕ) :
    L H16 n = if 4 ∣ n then 16 else if 2 ∣ n then 4 else 1 := by
  rw [L_H16_mod4]
  have hd4 : 4 ∣ n ↔ 4 ∣ Nat.gcd n 4 :=
    ⟨fun h => Nat.dvd_gcd h (dvd_refl 4), fun h => dvd_trans h (Nat.gcd_dvd_left n 4)⟩
  have hd2 : 2 ∣ n ↔ 2 ∣ Nat.gcd n 4 :=
    ⟨fun h => Nat.dvd_gcd h (by decide), fun h => dvd_trans h (Nat.gcd_dvd_left n 4)⟩
  simp only [hd4, hd2]
  set g := Nat.gcd n 4
  have h1 : 4 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n 4)
  have h2 : g ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 4)
  have h3 : 0 < g := Nat.gcd_pos_of_pos_right n (by decide)
  interval_cases g <;> first | omega | (unfold L; rw [Nat.card_eq_fintype_card]; decide)

private lemma N_H16_val (n : ℕ) :
    N H16 h16Z n = if n % 4 = 2 then 8 else if n % 4 = 0 then 0 else 1 := by
  rw [N_H16_mod4]
  unfold N
  rw [Nat.card_eq_fintype_card]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> decide

private lemma sl23_pow_of_c_eq_one (q : QuaternionGroup 2) (n : ℕ) :
    (⟨q, 1⟩ : SL23) ^ n = ⟨q ^ n, 1⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ, ih]
    refine SemidirectProduct.ext ?_ (by rw [SemidirectProduct.mul_right, one_mul])
    change q ^ n * (sl23Action 1) q = q ^ (n + 1)
    simp [pow_succ]

private lemma sl23_pow_right (x : SL23) (n : ℕ) : (x ^ n).right = x.right ^ n :=
  (SemidirectProduct.rightHom (φ := sl23Action)).map_pow x n

private lemma sl23_pow_ne_one_iff (x : SL23) (hx : x.right ≠ 1) (n : ℕ) :
    (x ^ n = 1 ↔ (x ^ 3 = 1 ∧ 3 ∣ n) ∨ (x ^ 3 = sl23Neg1 ∧ 6 ∣ n)) ∧
    (x ^ n = sl23Neg1 ↔ x ^ 3 = sl23Neg1 ∧ n % 6 = 3) := by
  obtain ⟨q, c⟩ := x
  obtain ⟨hc, rfl⟩ := Multiplicative.ofAdd.surjective c
  have hc0 : hc ≠ 0 := fun h => hx (by subst h; rfl)
  have hr_dvd : ∀ m : ℕ, (⟨q, Multiplicative.ofAdd hc⟩ : SL23) ^ m = 1 ∨
      (⟨q, Multiplicative.ofAdd hc⟩ : SL23) ^ m = sl23Neg1 → 3 ∣ m := by
    intro m hm
    have hrm : (Multiplicative.ofAdd hc : Multiplicative (ZMod 3)) ^ m = 1 := by
      rcases hm with hm | hm
      · rw [← sl23_pow_right ⟨q, Multiplicative.ofAdd hc⟩ m, hm]; rfl
      · rw [← sl23_pow_right ⟨q, Multiplicative.ofAdd hc⟩ m, hm]; rfl
    have hadd : (m : ZMod 3) * hc = 0 := by
      have := congrArg Multiplicative.toAdd hrm
      simpa [toAdd_pow, nsmul_eq_mul] using this
    have hm0 : (m : ZMod 3) = 0 := (mul_eq_zero.mp hadd).resolve_right hc0
    exact (ZMod.natCast_eq_zero_iff m 3).mp hm0
  have hne : sl23Neg1 ≠ (1 : SL23) := by decide
  rcases sl23_pow3_of_ne_one q hc hc0 with h3 | h3
  · constructor
    · constructor
      · intro hn
        exact Or.inl ⟨h3, hr_dvd n (Or.inl hn)⟩
      · rintro (⟨_, ⟨k, rfl⟩⟩ | ⟨habs, _⟩)
        · rw [pow_mul, h3, one_pow]
        · exact absurd (h3.symm.trans habs) hne.symm
    · constructor
      · intro hn
        obtain ⟨k, rfl⟩ := hr_dvd n (Or.inr hn)
        rw [pow_mul, h3, one_pow] at hn
        exact absurd hn hne.symm
      · rintro ⟨habs, _⟩
        exact absurd (h3.symm.trans habs) hne.symm
  · constructor
    · constructor
      · intro hn
        obtain ⟨k, rfl⟩ := hr_dvd n (Or.inl hn)
        rw [pow_mul, h3] at hn
        have hk2 : 2 ∣ k := by
          by_contra hodd
          have hmod : k % 2 = 1 := by omega
          conv_lhs at hn => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, sl23Neg1_sq, one_pow,
            one_mul, hmod, pow_one]
          exact hne hn
        obtain ⟨r, rfl⟩ := hk2
        exact Or.inr ⟨h3, ⟨r, by ring⟩⟩
      · rintro (⟨habs, _⟩ | ⟨_, ⟨r, rfl⟩⟩)
        · exact absurd (h3.symm.trans habs) hne
        · rw [show 6 * r = 3 * (2 * r) by ring, pow_mul, h3, pow_mul, sl23Neg1_sq, one_pow]
    · constructor
      · intro hn
        obtain ⟨k, rfl⟩ := hr_dvd n (Or.inr hn)
        rw [pow_mul, h3] at hn
        have hkodd : k % 2 = 1 := by
          by_contra hev
          have h2 : k % 2 = 0 := by omega
          conv_lhs at hn => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, sl23Neg1_sq, one_pow,
            one_mul, h2, pow_zero]
          exact hne hn.symm
        exact ⟨h3, by omega⟩
      · rintro ⟨_, hmod⟩
        have h3n : 3 ∣ n := by omega
        obtain ⟨k, rfl⟩ := h3n
        have hkodd : k % 2 = 1 := by omega
        rw [pow_mul, h3]
        conv_lhs => rw [← Nat.div_add_mod k 2, pow_add, pow_mul, sl23Neg1_sq, one_pow, one_mul,
          hkodd, pow_one]

private lemma sl23_count_c_ne_one_pow3_one :
    Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ 3 = 1} = 8 := by decide

private lemma sl23_count_c_ne_one_pow3_neg1 :
    Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ 3 = sl23Neg1} = 8 := by decide

private lemma L_SL23_val (n : ℕ) :
    L SL23 n = if 6 ∣ n then (if 4 ∣ n then 24 else 18)
      else if 4 ∣ n then 8
      else if 3 ∣ n then 9
      else if 2 ∣ n then 2
      else 1 := by
  have hsplit : L SL23 n = L (QuaternionGroup 2) n +
      Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ n = 1} := by
    unfold L
    have e : {x : SL23 // x ^ n = 1} ≃
        {q : QuaternionGroup 2 // q ^ n = 1} ⊕ {x : SL23 // x.right ≠ 1 ∧ x ^ n = 1} :=
      { toFun := fun ⟨x, hx⟩ =>
          if hr : x.right = 1 then
            Sum.inl ⟨x.left, by
              have hx' : (⟨x.left, 1⟩ : SL23) ^ n = 1 := by
                have : x = ⟨x.left, 1⟩ := SemidirectProduct.ext rfl hr
                rwa [← this]
              rw [sl23_pow_of_c_eq_one] at hx'
              exact congrArg SemidirectProduct.left hx'⟩
          else Sum.inr ⟨x, hr, hx⟩
        invFun := fun s => match s with
          | Sum.inl ⟨q, hq⟩ => ⟨⟨q, 1⟩, by rw [sl23_pow_of_c_eq_one, hq]; rfl⟩
          | Sum.inr ⟨x, _, hx⟩ => ⟨x, hx⟩
        left_inv := fun ⟨⟨q, c⟩, hx⟩ => by
          by_cases hr : c = 1
          · subst hr; simp
          · dsimp only; rw [dif_neg hr]
        right_inv := fun s => by
          rcases s with ⟨q, hq⟩ | ⟨x, hr, hx⟩
          · simp
          · simp [hr] }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [hsplit, L_Q8]
  have hne_card : Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ n = 1} =
      (if 3 ∣ n then 8 else 0) + (if 6 ∣ n then 8 else 0) := by
    have h1 : Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ n = 1} =
        Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ 3 = 1 ∧ 3 ∣ n} +
        Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ 3 = sl23Neg1 ∧ 6 ∣ n} := by
      have e : {x : SL23 // x.right ≠ 1 ∧ x ^ n = 1} ≃
          {x : SL23 // x.right ≠ 1 ∧ x ^ 3 = 1 ∧ 3 ∣ n} ⊕
          {x : SL23 // x.right ≠ 1 ∧ x ^ 3 = sl23Neg1 ∧ 6 ∣ n} :=
        { toFun := fun ⟨x, hr, hx⟩ =>
            if h3 : x ^ 3 = 1 then
              Sum.inl ⟨x, hr, h3, by
                rcases (sl23_pow_ne_one_iff x hr n).1.mp hx with ⟨_, h⟩ | ⟨habs, _⟩
                · exact h
                · exact absurd (h3.symm.trans habs) (by decide)⟩
            else
              Sum.inr ⟨x, hr, by
                rcases (sl23_pow_ne_one_iff x hr n).1.mp hx with ⟨habs, _⟩ | ⟨h1, h2⟩
                · exact absurd habs h3
                · exact ⟨h1, h2⟩⟩
          invFun := fun s => match s with
            | Sum.inl y =>
              ⟨y.1, y.2.1, (sl23_pow_ne_one_iff y.1 y.2.1 n).1.mpr (Or.inl y.2.2)⟩
            | Sum.inr y =>
              ⟨y.1, y.2.1, (sl23_pow_ne_one_iff y.1 y.2.1 n).1.mpr (Or.inr y.2.2)⟩
          left_inv := fun ⟨x, hr, hx⟩ => by
            apply Subtype.ext
            by_cases h3 : x ^ 3 = 1
            · simp only [h3, ↓reduceDIte]
            · simp only [h3, ↓reduceDIte]
          right_inv := fun s => by
            rcases s with ⟨x, hr, h3, hd⟩ | ⟨x, hr, h3, hd⟩
            · simp [h3]
            · have hne : x ^ 3 ≠ 1 := by rw [h3]; decide
              simp [hne] }
      rw [Fintype.card_congr e, Fintype.card_sum]
    rw [h1]
    congr 1
    · by_cases hd : 3 ∣ n
      · rw [if_pos hd, ← sl23_count_c_ne_one_pow3_one]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp [hd])
      · rw [if_neg hd, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, _, _, h⟩ => hd h⟩
    · by_cases hd : 6 ∣ n
      · rw [if_pos hd, ← sl23_count_c_ne_one_pow3_neg1]
        exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by simp [hd])
      · rw [if_neg hd, Fintype.card_eq_zero_iff]
        exact ⟨fun ⟨_, _, _, h⟩ => hd h⟩
  rw [hne_card]
  have hgcd4 : Nat.gcd n 4 = if 4 ∣ n then 4 else if 2 ∣ n then 2 else 1 := by
    set g := Nat.gcd n 4
    have h2 : g ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 4)
    have h3 : 0 < g := Nat.gcd_pos_of_pos_right n (by decide)
    by_cases h4 : 4 ∣ n
    · rw [if_pos h4]; exact Nat.gcd_eq_right h4
    · rw [if_neg h4]
      by_cases h2' : 2 ∣ n
      · rw [if_pos h2']
        have h2g : 2 ∣ g := Nat.dvd_gcd h2' (by decide)
        have h4g : g ≠ 4 := fun h => h4 (h ▸ Nat.gcd_dvd_left n 4)
        omega
      · rw [if_neg h2']
        have h2g : ¬ (2 ∣ g) := fun h => h2' (dvd_trans h (Nat.gcd_dvd_left n 4))
        have h3g : g ≠ 3 := fun h => by
          have : 3 ∣ 4 := h ▸ Nat.gcd_dvd_right n 4
          omega
        omega
  rw [hgcd4]
  by_cases h6 : 6 ∣ n <;> by_cases h4 : 4 ∣ n <;> by_cases h3 : 3 ∣ n <;> by_cases h2 : 2 ∣ n <;>
    simp only [h6, h4, h3, h2, ↓reduceIte] <;> omega

private lemma N_SL23_val (n : ℕ) :
    N SL23 sl23Neg1 n = if n % 12 = 2 ∨ n % 12 = 10 then 6
      else if n % 12 = 6 then 6
      else if n % 12 = 3 ∨ n % 12 = 9 then 9
      else if n % 12 = 1 ∨ n % 12 = 5 ∨ n % 12 = 7 ∨ n % 12 = 11 then 1
      else 0 := by
  have hsplit : N SL23 sl23Neg1 n = N (QuaternionGroup 2) (QuaternionGroup.a 2) n +
      Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ n = sl23Neg1} := by
    unfold N
    have e : {x : SL23 // x ^ n = sl23Neg1} ≃
        {q : QuaternionGroup 2 // q ^ n = QuaternionGroup.a 2} ⊕
        {x : SL23 // x.right ≠ 1 ∧ x ^ n = sl23Neg1} :=
      { toFun := fun ⟨x, hx⟩ =>
          if hr : x.right = 1 then
            Sum.inl ⟨x.left, by
              have hx' : (⟨x.left, 1⟩ : SL23) ^ n = sl23Neg1 := by
                have : x = ⟨x.left, 1⟩ := SemidirectProduct.ext rfl hr
                rwa [← this]
              rw [sl23_pow_of_c_eq_one] at hx'
              exact congrArg SemidirectProduct.left hx'⟩
          else Sum.inr ⟨x, hr, hx⟩
        invFun := fun s => match s with
          | Sum.inl ⟨q, hq⟩ => ⟨⟨q, 1⟩, by rw [sl23_pow_of_c_eq_one, hq]; rfl⟩
          | Sum.inr ⟨x, _, hx⟩ => ⟨x, hx⟩
        left_inv := fun ⟨⟨q, c⟩, hx⟩ => by
          by_cases hr : c = 1
          · subst hr; simp
          · dsimp only; rw [dif_neg hr]
        right_inv := fun s => by
          rcases s with ⟨q, hq⟩ | ⟨x, hr, hx⟩
          · simp
          · simp [hr] }
    rw [Nat.card_congr e, Nat.card_sum, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [hsplit, N_Q8_neg1]
  have hne_card : Fintype.card {x : SL23 // x.right ≠ 1 ∧ x ^ n = sl23Neg1} =
      if n % 6 = 3 then 8 else 0 := by
    by_cases hm : n % 6 = 3
    · rw [if_pos hm, ← sl23_count_c_ne_one_pow3_neg1]
      exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by
        constructor
        · rintro ⟨hr, hx⟩; exact ⟨hr, ((sl23_pow_ne_one_iff x hr n).2.mp hx).1⟩
        · rintro ⟨hr, h3⟩; exact ⟨hr, (sl23_pow_ne_one_iff x hr n).2.mpr ⟨h3, hm⟩⟩)
    · rw [if_neg hm, Fintype.card_eq_zero_iff]
      exact ⟨fun ⟨x, hr, hx⟩ => hm ((sl23_pow_ne_one_iff x hr n).2.mp hx).2⟩
  rw [hne_card]
  have hlt : n % 12 < 12 := Nat.mod_lt n (by decide)
  have h4 : n % 4 = (n % 12) % 4 := by omega
  have h6 : n % 6 = (n % 12) % 6 := by omega
  rw [h4, h6]
  interval_cases (n % 12) <;> decide

private lemma L_K3_eq (n : ℕ) :
    2 * L K3 n = L SL23 n * L H16 n + N SL23 sl23Neg1 n * N H16 h16Z n :=
  L_centralProd sl23Neg1_sq h16Z_sq (by decide) (inferInstance : Z3.Normal) n

-- Kernel of psiK3To7: image of Q8 × R' in K3, where R' = ker(psiH16To7)
private lemma L_ker_psiK3To7_eq (n : ℕ) :
    2 * L psiK3To7.ker n =
      L (QuaternionGroup 2) n * L psiH16To7.ker n +
      N (QuaternionGroup 2) (QuaternionGroup.a 2) n *
        N psiH16To7.ker ⟨h16Z, by decide⟩ n := by
  have hiff : ∀ p : SL23 × H16, p ∈ psiK3Raw.ker ↔ p.1.right = 1 ∧ p.2 ∈ psiH16To7.ker := by
    intro ⟨⟨q, c⟩, h⟩
    obtain ⟨hc, rfl⟩ := Multiplicative.ofAdd.surjective c
    change psiC3To7 (Multiplicative.ofAdd hc) * psiH16To7 h = 1 ↔
      Multiplicative.ofAdd hc = 1 ∧ psiH16To7 h = 1
    constructor
    · intro hm
      have hh : psiH16To7 h = 1 ∨ psiH16To7 h = unitNeg1_7 := by
        obtain ⟨a, b⟩ := h
        obtain ⟨ha, rfl⟩ := Multiplicative.ofAdd.surjective a
        obtain ⟨hb, rfl⟩ := Multiplicative.ofAdd.surjective b
        fin_cases ha <;> fin_cases hb <;> decide
      have hc0 : hc = 0 := by
        fin_cases hc
        · rfl
        · rcases hh with hh | hh <;> rw [hh] at hm <;> exact absurd hm (by decide)
        · rcases hh with hh | hh <;> rw [hh] at hm <;> exact absurd hm (by decide)
      subst hc0
      simp only [ofAdd_zero, map_one, one_mul] at hm
      exact ⟨rfl, hm⟩
    · rintro ⟨hc1, hh⟩
      rw [hc1, map_one, one_mul, hh]
  -- Define Z3' inside QuaternionGroup 2 × psiH16To7.ker
  let a0 : QuaternionGroup 2 := QuaternionGroup.a 2
  let b0 : psiH16To7.ker := ⟨h16Z, by decide⟩
  let Z3' : Subgroup (QuaternionGroup 2 × psiH16To7.ker) := Subgroup.zpowers (a0, b0)
  have ha0_sq : a0 ^ 2 = 1 := by decide
  have hb0_sq : b0 ^ 2 = 1 := Subtype.ext h16Z_sq
  have hZ3'_norm : Z3'.Normal := {
    conj_mem := fun x hx g => by
      rcases (mem_zpowers_involution (Prod.ext ha0_sq hb0_sq) x).mp hx with
        rfl | rfl
      · simp
      · have hq8 : ∀ q : QuaternionGroup 2, QuaternionGroup.a 2 * q = q * QuaternionGroup.a 2 := by
          decide
        have hcomm : (a0, b0) * g = g * (a0, b0) :=
          Prod.ext (hq8 g.1) (Subtype.ext (h16Z_comm g.2.1))
        have : g * (a0, b0) * g⁻¹ = (a0, b0) := by
          rw [← hcomm, mul_assoc, mul_inv_cancel, mul_one]
        rw [this]
        exact Subgroup.mem_zpowers _ }
  -- Isomorphism (QuaternionGroup 2 × psiH16To7.ker) ⧸ Z3' ≃* psiK3To7.ker
  let emb : QuaternionGroup 2 × psiH16To7.ker →* psiK3To7.ker :=
    { toFun := fun ⟨q, ⟨h, hh⟩⟩ =>
        ⟨QuotientGroup.mk' Z3 (⟨q, 1⟩, h), by
          change psiK3Raw (⟨q, 1⟩, h) = 1
          exact (hiff _).mpr ⟨rfl, hh⟩⟩
      map_one' := rfl
      map_mul' := fun ⟨q1, ⟨h1, hh1⟩⟩ ⟨q2, ⟨h2, hh2⟩⟩ => by
        apply Subtype.ext
        change QuotientGroup.mk' Z3 (⟨q1 * q2, 1⟩, h1 * h2) =
          QuotientGroup.mk' Z3 (⟨q1, 1⟩, h1) * QuotientGroup.mk' Z3 (⟨q2, 1⟩, h2)
        rw [← map_mul]
        exact congrArg (QuotientGroup.mk' Z3)
          (Prod.ext (SemidirectProduct.ext (by change q1 * q2 = q1 * (sl23Action 1) q2; simp) (by simp)) rfl) }
  let iso : ((QuaternionGroup 2 × psiH16To7.ker) ⧸ Z3') ≃* psiK3To7.ker :=
    MulEquiv.ofBijective
      (QuotientGroup.lift Z3' emb (by
        intro x hx
        rcases (mem_zpowers_involution (Prod.ext ha0_sq hb0_sq) x).mp hx with
          rfl | rfl
        · exact map_one _
        · apply Subtype.ext
          change QuotientGroup.mk (sl23Neg1, h16Z) = (1 : K3)
          rw [QuotientGroup.eq_one_iff]
          exact Subgroup.mem_zpowers _))
      ⟨by
        intro x y hxy
        revert hxy
        refine QuotientGroup.induction_on x fun ⟨q1, ⟨h1, hh1⟩⟩ =>
          QuotientGroup.induction_on y fun ⟨q2, ⟨h2, hh2⟩⟩ h => ?_
        have h' : QuotientGroup.mk (⟨q1, 1⟩, h1) = (QuotientGroup.mk (⟨q2, 1⟩, h2) : K3) :=
          congrArg Subtype.val h
        rw [QuotientGroup.eq] at h' ⊢
        rcases (mem_zpowers_involution (Prod.ext sl23Neg1_sq h16Z_sq) _).mp h' with
          heq | heq
        · have hq : q1⁻¹ * q2 = 1 := by
            have := congrArg (fun p : SL23 × H16 => p.1.left) heq
            simpa [SemidirectProduct.inv_left] using this
          have hh : h1⁻¹ * h2 = 1 := congrArg Prod.snd heq
          have : (⟨q1, ⟨h1, hh1⟩⟩ : QuaternionGroup 2 × psiH16To7.ker)⁻¹ *
              ⟨q2, ⟨h2, hh2⟩⟩ = 1 :=
            Prod.ext hq (Subtype.ext hh)
          rw [this]; exact Subgroup.one_mem _
        · have hq : q1⁻¹ * q2 = QuaternionGroup.a 2 := by
            have := congrArg (fun p : SL23 × H16 => p.1.left) heq
            simpa [SemidirectProduct.inv_left, sl23Neg1] using this
          have hh : h1⁻¹ * h2 = h16Z := congrArg Prod.snd heq
          have : (⟨q1, ⟨h1, hh1⟩⟩ : QuaternionGroup 2 × psiH16To7.ker)⁻¹ *
              ⟨q2, ⟨h2, hh2⟩⟩ = (a0, b0) :=
            Prod.ext hq (Subtype.ext hh)
          rw [this]; exact Subgroup.mem_zpowers _,
       by
        rintro ⟨k, hk⟩
        refine QuotientGroup.induction_on k (fun ⟨⟨q, c⟩, h⟩ hk' => ?_) hk
        have ⟨hc1, hh⟩ := (hiff (⟨q, c⟩, h)).mp hk'
        subst hc1
        exact ⟨QuotientGroup.mk (q, ⟨h, hh⟩), rfl⟩⟩
  have hcard : L psiK3To7.ker n = L ((QuaternionGroup 2 × psiH16To7.ker) ⧸ Z3') n := by
    unfold L
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨iso.symm x, by rw [← map_pow, hx, map_one]⟩
        invFun := fun ⟨y, hy⟩ => ⟨iso y, by rw [← map_pow, hy, map_one]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (iso.apply_symm_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (iso.symm_apply_apply y) }
  rw [hcard]
  exact L_centralProd ha0_sq hb0_sq (by intro h; exact absurd (congrArg Prod.fst h) (by decide))
    hZ3'_norm n

private lemma L_ker_psiH16To7_val (n : ℕ) :
    L psiH16To7.ker n = if 4 ∣ n then 8 else if 2 ∣ n then 4 else 1 := by
  have hexp : ∀ x : psiH16To7.ker, x ^ 4 = 1 := fun ⟨x, _⟩ => Subtype.ext (exp_H16 x)
  rw [L_eq_gcd _ hexp]
  have hd4 : 4 ∣ n ↔ 4 ∣ Nat.gcd n 4 :=
    ⟨fun h => Nat.dvd_gcd h (dvd_refl 4), fun h => dvd_trans h (Nat.gcd_dvd_left n 4)⟩
  have hd2 : 2 ∣ n ↔ 2 ∣ Nat.gcd n 4 :=
    ⟨fun h => Nat.dvd_gcd h (by decide), fun h => dvd_trans h (Nat.gcd_dvd_left n 4)⟩
  simp only [hd4, hd2]
  set g := Nat.gcd n 4
  have h1 : 4 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n 4)
  have h2 : g ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 4)
  have h3 : 0 < g := Nat.gcd_pos_of_pos_right n (by decide)
  interval_cases g <;> first | omega | (unfold L; rw [Nat.card_eq_fintype_card]; decide)

private lemma N_ker_psiH16To7_val (n : ℕ) :
    N psiH16To7.ker ⟨h16Z, by decide⟩ n =
      if n % 4 = 2 then 4 else if n % 4 = 0 then 0 else 1 := by
  have hexp : ∀ x : psiH16To7.ker, x ^ 4 = 1 := fun ⟨x, _⟩ => Subtype.ext (exp_H16 x)
  unfold N
  have e : {x : psiH16To7.ker // x ^ n = ⟨h16Z, by decide⟩} ≃
      {x : psiH16To7.ker // x ^ (n % 4) = ⟨h16Z, by decide⟩} :=
    Equiv.subtypeEquivRight fun x => by
      have : x ^ n = x ^ (n % 4) := by
        conv_lhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, hexp, one_pow, one_mul]
      rw [this]
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have hlt : n % 4 < 4 := Nat.mod_lt n (by decide)
  interval_cases (n % 4) <;> decide

/-! ### `S6 = C_7 ⋊ (C_4 × A_4)` -/

private abbrev V4 : Type := Multiplicative (ZMod 2 × ZMod 2)

private def v4Aut3 : MulAut V4 where
  toFun v :=
    let (x, y) := Multiplicative.toAdd v
    Multiplicative.ofAdd (y, x + y)
  invFun v :=
    let (x, y) := Multiplicative.toAdd v
    Multiplicative.ofAdd (x + y, x)
  left_inv v := by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    fin_cases x <;> fin_cases y <;> decide
  right_inv v := by
    obtain ⟨⟨x, y⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    fin_cases x <;> fin_cases y <;> decide
  map_mul' u v := by
    obtain ⟨⟨x1, y1⟩, rfl⟩ := Multiplicative.ofAdd.surjective u
    obtain ⟨⟨x2, y2⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
    apply Multiplicative.toAdd.injective
    change (y1 + y2, (x1 + x2) + (y1 + y2)) = (y1 + y2, (x1 + y1) + (x2 + y2))
    ext <;> ring

private def a4Action : Multiplicative (ZMod 3) →* MulAut V4 where
  toFun x := v4Aut3 ^ (Multiplicative.toAdd x).val
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨hx, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨hy, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [toAdd_mul]
    fin_cases hx <;> fin_cases hy <;>
      first | rfl | (apply MulEquiv.ext; intro v; obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective v; apply Multiplicative.toAdd.injective; fin_cases a <;> fin_cases b <;> decide)

private abbrev A4 : Type := V4 ⋊[a4Action] Multiplicative (ZMod 3)

private lemma exp_A4 (x : A4) : x ^ 6 = 1 := by
  obtain ⟨v, c⟩ := x
  obtain ⟨⟨a, b⟩, rfl⟩ := Multiplicative.ofAdd.surjective v
  obtain ⟨hc, rfl⟩ := Multiplicative.ofAdd.surjective c
  fin_cases a <;> fin_cases b <;> fin_cases hc <;> decide

private lemma L_A4 (n : ℕ) :
    L A4 n = 1 + (if 2 ∣ n then 3 else 0) + (if 3 ∣ n then 8 else 0) := by
  rw [L_eq_gcd _ exp_A4]
  have hd2 : 2 ∣ n ↔ 2 ∣ Nat.gcd n 6 :=
    ⟨fun h => Nat.dvd_gcd h (by decide), fun h => dvd_trans h (Nat.gcd_dvd_left n 6)⟩
  have hd3 : 3 ∣ n ↔ 3 ∣ Nat.gcd n 6 :=
    ⟨fun h => Nat.dvd_gcd h (by decide), fun h => dvd_trans h (Nat.gcd_dvd_left n 6)⟩
  simp only [hd2, hd3]
  set g := Nat.gcd n 6
  have h1 : 6 % g = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right n 6)
  have h2 : g ≤ 6 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right n 6)
  have h3 : 0 < g := Nat.gcd_pos_of_pos_right n (by decide)
  interval_cases g <;> first | omega | (unfold L; rw [Nat.card_eq_fintype_card]; decide)

private abbrev K6 : Type := Multiplicative (ZMod 4) × A4

private def psiC4To7 : Multiplicative (ZMod 4) →* (ZMod 7)ˣ where
  toFun x := if (Multiplicative.toAdd x).val % 2 = 0 then 1 else unitNeg1_7
  map_one' := rfl
  map_mul' x y := by
    obtain ⟨hx, rfl⟩ := Multiplicative.ofAdd.surjective x
    obtain ⟨hy, rfl⟩ := Multiplicative.ofAdd.surjective y
    rw [toAdd_mul]
    fin_cases hx <;> fin_cases hy <;> decide

private def psiK6To7 : K6 →* (ZMod 7)ˣ where
  toFun p := psiC4To7 p.1 * psiC3To7 p.2.right
  map_one' := by simp
  map_mul' p1 p2 := by
    simp only [Prod.fst_mul, Prod.snd_mul, SemidirectProduct.mul_right, map_mul]
    exact mul_mul_mul_comm _ _ _ _

private abbrev S6 : Type := Multiplicative (ZMod 7) ⋊[zmodAction psiK6To7] K6

private lemma exp_K6 (p : K6) : p ^ 12 = 1 :=
  Prod.ext
    (by show p.1 ^ 12 = 1; rw [show (12 : ℕ) = 4 * 3 from rfl, pow_mul, exp_zmod 4, one_pow])
    (by show p.2 ^ 12 = 1; rw [show (12 : ℕ) = 6 * 2 from rfl, pow_mul, exp_A4, one_pow])

private lemma exp_S6 (x : S6) : x ^ 168 = 1 := by
  have h84 : x ^ 84 = 1 := exp_zmodSemidirect psiK6To7 exp_K6 x
  rw [show (168 : ℕ) = 84 * 2 from rfl, pow_mul, h84, one_pow]

private lemma L_ker_psiK6To7 (n : ℕ) :
    L psiK6To7.ker n = Nat.gcd n 2 * (if 2 ∣ n then 4 else 1) := by
  have hiff : ∀ p : K6, p ∈ psiK6To7.ker ↔ (Multiplicative.toAdd p.1).val % 2 = 0 ∧ p.2.right = 1 := by
    intro ⟨a, ⟨v, c⟩⟩
    obtain ⟨ha, rfl⟩ := Multiplicative.ofAdd.surjective a
    obtain ⟨hc, rfl⟩ := Multiplicative.ofAdd.surjective c
    change psiC4To7 (Multiplicative.ofAdd ha) * psiC3To7 (Multiplicative.ofAdd hc) = 1 ↔
      ha.val % 2 = 0 ∧ Multiplicative.ofAdd hc = 1
    fin_cases ha <;> fin_cases hc <;> decide
  let kerT := Multiplicative (ZMod 2) × V4
  have e : psiK6To7.ker ≃* kerT :=
    { toFun := fun ⟨⟨a, ⟨v, _⟩⟩, _⟩ => (Multiplicative.ofAdd ((Multiplicative.toAdd a).val / 2 : ℕ), v)
      invFun := fun ⟨b, v⟩ =>
        ⟨(Multiplicative.ofAdd (2 * (Multiplicative.toAdd b).val : ℕ), ⟨v, 1⟩), by
          rw [hiff]
          obtain ⟨hb, rfl⟩ := Multiplicative.ofAdd.surjective b
          exact ⟨by dsimp only; fin_cases hb <;> decide, rfl⟩⟩
      left_inv := fun ⟨⟨a, ⟨v, c⟩⟩, hp⟩ => by
        have ⟨ha, hc⟩ := (hiff _).mp hp
        apply Subtype.ext
        refine Prod.ext ?_ (SemidirectProduct.ext rfl hc.symm)
        obtain ⟨ha', rfl⟩ := Multiplicative.ofAdd.surjective a
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        change ((2 * (((ha'.val / 2 : ℕ) : ZMod 2).val) : ℕ) : ZMod 4) = ha'
        have h : ∀ x : ZMod 4, x.val % 2 = 0 → ((2 * (((x.val / 2 : ℕ) : ZMod 2).val) : ℕ) : ZMod 4) = x := by
          decide
        exact h ha' ha
      right_inv := fun ⟨b, v⟩ => by
        refine Prod.ext ?_ rfl
        obtain ⟨hb, rfl⟩ := Multiplicative.ofAdd.surjective b
        apply Multiplicative.toAdd.injective
        simp only [toAdd_ofAdd]
        change ((((2 * hb.val : ℕ) : ZMod 4).val / 2 : ℕ) : ZMod 2) = hb
        have h : ∀ x : ZMod 2, ((((2 * x.val : ℕ) : ZMod 4).val / 2 : ℕ) : ZMod 2) = x := by decide
        exact h hb
      map_mul' := fun ⟨⟨a1, ⟨v1, c1⟩⟩, hp1⟩ ⟨⟨a2, ⟨v2, c2⟩⟩, hp2⟩ => by
        have ha1 : (Multiplicative.toAdd a1).val % 2 = 0 := ((hiff _).mp hp1).1
        have hc1 : c1 = 1 := ((hiff _).mp hp1).2
        have ha2 : (Multiplicative.toAdd a2).val % 2 = 0 := ((hiff _).mp hp2).1
        refine Prod.ext ?_ ?_
        · obtain ⟨ha1', rfl⟩ := Multiplicative.ofAdd.surjective a1
          obtain ⟨ha2', rfl⟩ := Multiplicative.ofAdd.surjective a2
          apply Multiplicative.toAdd.injective
          change (((ha1' + ha2').val / 2 : ℕ) : ZMod 2) =
            ((ha1'.val / 2 : ℕ) : ZMod 2) + ((ha2'.val / 2 : ℕ) : ZMod 2)
          have h : ∀ x y : ZMod 4, x.val % 2 = 0 → y.val % 2 = 0 →
              (((x + y).val / 2 : ℕ) : ZMod 2) =
                ((x.val / 2 : ℕ) : ZMod 2) + ((y.val / 2 : ℕ) : ZMod 2) := by decide
          exact h ha1' ha2' ha1 ha2
        · change v1 * (a4Action c1) v2 = v1 * v2
          rw [hc1, map_one]; rfl }
  have hcard : L psiK6To7.ker n = L kerT n := by
    unfold L
    refine Nat.card_congr
      { toFun := fun ⟨x, hx⟩ => ⟨e x, by rw [← map_pow, hx, map_one]⟩
        invFun := fun ⟨y, hy⟩ => ⟨e.symm y, by rw [← map_pow, hy, map_one]⟩
        left_inv := fun ⟨x, _⟩ => Subtype.ext (e.symm_apply_apply x)
        right_inv := fun ⟨y, _⟩ => Subtype.ext (e.apply_symm_apply y) }
  rw [hcard, L_prod, L_zmod]
  congr 1
  have hV4 : L V4 n = L (Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) n := by
    unfold L
    refine Nat.card_congr
      { toFun := fun ⟨v, hv⟩ =>
          ⟨(Multiplicative.ofAdd (Multiplicative.toAdd v).1,
            Multiplicative.ofAdd (Multiplicative.toAdd v).2), by
            have h : n • Multiplicative.toAdd v = 0 := by
              simpa [toAdd_pow] using congrArg Multiplicative.toAdd hv
            refine Prod.ext ?_ ?_
            · apply Multiplicative.toAdd.injective
              simpa [toAdd_pow] using congrArg Prod.fst h
            · apply Multiplicative.toAdd.injective
              simpa [toAdd_pow] using congrArg Prod.snd h⟩
        invFun := fun ⟨⟨x, y⟩, hxy⟩ =>
          ⟨Multiplicative.ofAdd (Multiplicative.toAdd x, Multiplicative.toAdd y), by
            apply Multiplicative.toAdd.injective
            have h1 : n • Multiplicative.toAdd x = 0 := by
              simpa [toAdd_pow] using congrArg Multiplicative.toAdd (congrArg Prod.fst hxy)
            have h2 : n • Multiplicative.toAdd y = 0 := by
              simpa [toAdd_pow] using congrArg Multiplicative.toAdd (congrArg Prod.snd hxy)
            rw [toAdd_pow]
            exact Prod.ext h1 h2⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
  rw [hV4, L_prod, L_zmod]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2, Nat.gcd_eq_right h2]
  · rw [if_neg h2]
    have hg : Nat.gcd n 2 = 1 := by
      have h1 := Nat.gcd_dvd_right n 2
      have h2' : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by decide) h1
      have h3 : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by decide)
      have h4 : Nat.gcd n 2 ≠ 2 := fun h => h2 (h ▸ Nat.gcd_dvd_left n 2)
      omega
    rw [hg, mul_one]

/-! ### `S7 = PGL_2(7)` — exponent type via Cayley-Hamilton & non-solvability -/

private abbrev GL27 : Type := Matrix.GeneralLinearGroup (Fin 2) (ZMod 7)
private abbrev S7 : Type := GL27 ⧸ Subgroup.center GL27

private def matOf (a b c d : ZMod 7) : Matrix (Fin 2) (Fin 2) (ZMod 7) :=
  !![a, b; c, d]

private def glOf (a b c d : ZMod 7) (h : IsUnit (a * d - b * c)) : GL27 :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (matOf a b c d) (by
    simpa [matOf, Matrix.det_fin_two] using h.ne_zero)

private lemma mem_center_GL27_iff (A : GL27) :
    A ∈ Subgroup.center GL27 ↔ (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 = 0 ∧
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 ∧
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 = (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 := by
  constructor
  · intro hA
    have hE1 : A * glOf 1 1 0 1 (by decide) = glOf 1 1 0 1 (by decide) * A :=
      (Subgroup.mem_center_iff.mp hA _).symm
    have hE2 : A * glOf 1 0 1 1 (by decide) = glOf 1 0 1 1 (by decide) * A :=
      (Subgroup.mem_center_iff.mp hA _).symm
    have h1 := congrArg (fun M : GL27 => (M : Matrix (Fin 2) (Fin 2) (ZMod 7))) hE1
    have h2 := congrArg (fun M : GL27 => (M : Matrix (Fin 2) (Fin 2) (ZMod 7))) hE2
    have c10 : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 := by
      have := congrFun (congrFun h1 0) 0
      simp [glOf, matOf, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have c01 : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 = 0 := by
      have := congrFun (congrFun h2 0) 0
      simp [glOf, matOf, Matrix.mul_apply, Fin.sum_univ_two] at this
      exact this
    have c00 : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 =
        (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 := by
      have := congrFun (congrFun h1 0) 1
      simp [glOf, matOf, Matrix.mul_apply, Fin.sum_univ_two] at this
      rw [add_comm ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0)] at this
      exact add_left_cancel this
    exact ⟨c01, c10, c00⟩
  · rintro ⟨h01, h10, h00⟩
    rw [Subgroup.mem_center_iff]
    intro B
    ext i j
    simp only [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [h01, h10, h00] <;> ring

private lemma card_center_GL27 : Nat.card (Subgroup.center GL27) = 6 := by
  have e : Subgroup.center GL27 ≃ (ZMod 7)ˣ :=
    { toFun := fun ⟨A, hA⟩ =>
        Units.mk0 ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0) (by
          intro h0
          have ⟨h01, h10, h00⟩ := (mem_center_GL27_iff A).mp hA
          have hdet : Matrix.det (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) = 0 := by
            rw [Matrix.det_fin_two, h0, h01, zero_mul, zero_mul, sub_zero]
          exact A.det.ne_zero (by simpa using hdet))
      invFun := fun u =>
        ⟨glOf u 0 0 u (by simpa using u.isUnit.mul u.isUnit),
          (mem_center_GL27_iff _).mpr ⟨rfl, rfl, rfl⟩⟩
      left_inv := fun ⟨A, hA⟩ => by
        have ⟨h01, h10, h00⟩ := (mem_center_GL27_iff A).mp hA
        ext i j
        fin_cases i <;> fin_cases j <;> simp [glOf, matOf, h01, h10, h00]
      right_inv := fun u => by ext; rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  decide

-- Cayley-Hamilton linear recurrence for 2x2 matrices over ZMod 7
private def chUV (t Δ : ZMod 7) : ℕ → ZMod 7 × ZMod 7
  | 0 => (0, 1)
  | n + 1 =>
    let (u, v) := chUV t Δ n
    (t * u + v, -Δ * u)

private def chMul (t Δ : ZMod 7) (p q : ZMod 7 × ZMod 7) : ZMod 7 × ZMod 7 :=
  (t * p.1 * q.1 + p.1 * q.2 + p.2 * q.1, p.2 * q.2 - Δ * p.1 * q.1)

private lemma chUV_add (t Δ : ZMod 7) (m n : ℕ) :
    chUV t Δ (m + n) = chMul t Δ (chUV t Δ m) (chUV t Δ n) := by
  induction n with
  | zero => simp [chUV, chMul]
  | succ n ih =>
    rw [← Nat.add_assoc, chUV, ih]
    simp only [chUV, chMul]
    ext <;> ring

private def chUVFuel (t Δ : ZMod 7) : ℕ → ℕ → ZMod 7 × ZMod 7
  | 0, _ => (0, 1)
  | fuel + 1, n =>
    if n = 0 then (0, 1)
    else
      let p := chUVFuel t Δ fuel (n / 2)
      let sq := chMul t Δ p p
      if n % 2 = 0 then sq else (t * sq.1 + sq.2, -Δ * sq.1)

private lemma chUV_eq_fuel (t Δ : ZMod 7) (fuel n : ℕ) (h : n < 2 ^ fuel) :
    chUV t Δ n = chUVFuel t Δ fuel n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    subst hn; rfl
  | succ fuel ih =>
    rw [chUVFuel]
    split_ifs with h0 hev
    · subst h0; rfl
    · dsimp only
      set k := n / 2
      have hlt : k < 2 ^ fuel := by omega
      have hadd : k + k = n := by omega
      rw [← ih k hlt, ← chUV_add, hadd]
    · dsimp only
      set k := n / 2
      have hlt : k < 2 ^ fuel := by omega
      have hadd : k + k + 1 = n := by omega
      rw [← ih k hlt, ← chUV_add, ← hadd, chUV]

private def chMulNat (t Δ : ℕ) (p q : ℕ × ℕ) : ℕ × ℕ :=
  ((t * p.1 * q.1 + p.1 * q.2 + p.2 * q.1) % 7,
   (p.2 * q.2 + 6 * (Δ * p.1 * q.1 % 7)) % 7)

private def chUVFuelNat (t Δ : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 1)
  | fuel + 1, n =>
    if n = 0 then (0, 1)
    else
      let p := chUVFuelNat t Δ fuel (n / 2)
      let sq := chMulNat t Δ p p
      if n % 2 = 0 then sq else ((t * sq.1 + sq.2) % 7, (6 * (Δ * sq.1 % 7)) % 7)

private lemma zmod7_neg_eq_six_mul (x : ZMod 7) : -x = 6 * x := by
  fin_cases x <;> decide

private lemma chMul_val (t Δ : ZMod 7) (p q : ZMod 7 × ZMod 7) :
    ((chMul t Δ p q).1.val, (chMul t Δ p q).2.val) =
      chMulNat t.val Δ.val (p.1.val, p.2.val) (q.1.val, q.2.val) := by
  refine Prod.ext ?_ ?_
  · dsimp only [chMul, chMulNat]
    rw [← ZMod.val_natCast (n := 7)]
    congr 1
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
  · dsimp only [chMul, chMulNat]
    rw [← ZMod.val_natCast (n := 7)]
    congr 1
    rw [sub_eq_add_neg, zmod7_neg_eq_six_mul]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val]
    have hmod : ((Δ.val * p.1.val * q.1.val % 7 : ℕ) : ZMod 7) = Δ * p.1 * q.1 := by
      rw [ZMod.natCast_mod]
      simp only [Nat.cast_mul, ZMod.natCast_zmod_val]
    rw [hmod]

private lemma chUVFuel_val (t Δ : ZMod 7) (fuel n : ℕ) :
    ((chUVFuel t Δ fuel n).1.val, (chUVFuel t Δ fuel n).2.val) = chUVFuelNat t.val Δ.val fuel n := by
  induction fuel generalizing n with
  | zero => rfl
  | succ fuel ih =>
    rw [chUVFuel, chUVFuelNat]
    split_ifs with h0 hev
    · rfl
    · dsimp only
      rw [chMul_val, ih (n / 2)]
    · dsimp only
      have hsq := chMul_val t Δ (chUVFuel t Δ fuel (n / 2)) (chUVFuel t Δ fuel (n / 2))
      rw [ih (n / 2)] at hsq
      set sq := chMul t Δ (chUVFuel t Δ fuel (n / 2)) (chUVFuel t Δ fuel (n / 2))
      have hsq1 : sq.1.val = (chMulNat t.val Δ.val (chUVFuelNat t.val Δ.val fuel (n / 2))
          (chUVFuelNat t.val Δ.val fuel (n / 2))).1 := congrArg Prod.fst hsq
      have hsq2 : sq.2.val = (chMulNat t.val Δ.val (chUVFuelNat t.val Δ.val fuel (n / 2))
          (chUVFuelNat t.val Δ.val fuel (n / 2))).2 := congrArg Prod.snd hsq
      rw [← hsq1, ← hsq2]
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [← ZMod.val_natCast (n := 7)]
        congr 1
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val]
      · dsimp only
        rw [← ZMod.val_natCast (n := 7)]
        congr 1
        rw [neg_mul, zmod7_neg_eq_six_mul]
        simp only [Nat.cast_mul, Nat.cast_ofNat]
        rw [ZMod.natCast_mod]
        simp only [Nat.cast_mul, ZMod.natCast_zmod_val]

private lemma matrix_sq_cayley_hamilton (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) :
    M ^ 2 = (M 0 0 + M 1 1) • M + (-(M 0 0 * M 1 1 - M 0 1 * M 1 0)) • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  ext i j
  simp only [sq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.one_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma matrix_pow_chUV (M : Matrix (Fin 2) (Fin 2) (ZMod 7)) (n : ℕ) :
    M ^ n = (chUV (M 0 0 + M 1 1) (M 0 0 * M 1 1 - M 0 1 * M 1 0) n).1 • M +
      (chUV (M 0 0 + M 1 1) (M 0 0 * M 1 1 - M 0 1 * M 1 0) n).2 • (1 : Matrix (Fin 2) (Fin 2) (ZMod 7)) := by
  set t := M 0 0 + M 1 1
  set Δ := M 0 0 * M 1 1 - M 0 1 * M 1 0
  induction n with
  | zero => simp [chUV]
  | succ n ih =>
    rw [pow_succ', ih, mul_add, Matrix.mul_smul, Matrix.mul_smul, mul_one, ← sq,
      matrix_sq_cayley_hamilton M]
    simp only [chUV, smul_add, smul_smul, add_smul]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring

private lemma pow_mem_center_iff_nonScalar (A : GL27) (hns : A ∉ Subgroup.center GL27) (n : ℕ) :
    A ^ n ∈ Subgroup.center GL27 ↔
      (chUV ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 + (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1)
        ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 -
         (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0) n).1 = 0 := by
  set M : Matrix (Fin 2) (Fin 2) (ZMod 7) := A.1
  set uv := chUV (M 0 0 + M 1 1) (M 0 0 * M 1 1 - M 0 1 * M 1 0) n
  have hpow : ((A ^ n : GL27) : Matrix (Fin 2) (Fin 2) (ZMod 7)) = uv.1 • M + uv.2 • 1 := by
    rw [Units.val_pow_eq_pow_val]
    exact matrix_pow_chUV M n
  rw [mem_center_GL27_iff, hpow]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, mul_zero,
    add_zero, mul_one]
  constructor
  · rintro ⟨h01, h10, h00⟩
    by_contra hu
    apply hns
    rw [mem_center_GL27_iff]
    refine ⟨(mul_eq_zero.mp h01).resolve_left hu, (mul_eq_zero.mp h10).resolve_left hu, ?_⟩
    have hsub : uv.1 * (M 0 0 - M 1 1) = 0 := by
      have : uv.1 * M 0 0 = uv.1 * M 1 1 := add_right_cancel h00
      rw [mul_sub, this, sub_self]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hsub).resolve_left hu)
  · intro hu
    simp [hu]

private def isScalarMat (A : GL27) : Prop :=
  (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 = 0 ∧
  (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = 0 ∧
  (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 = (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1

private lemma exp_S7 (x : S7) : x ^ 168 = 1 := by
  refine QuotientGroup.induction_on x fun A => ?_
  change QuotientGroup.mk (A ^ 168) = (1 : S7)
  rw [QuotientGroup.eq_one_iff]
  by_cases hA : isScalarMat A
  · exact Subgroup.pow_mem _ ((mem_center_GL27_iff A).mpr hA) 168
  · have hns : A ∉ Subgroup.center GL27 := fun h => hA ((mem_center_GL27_iff A).mp h)
    rw [pow_mem_center_iff_nonScalar A hns 168]
    set t := (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 + (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1
    set Δ := (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0
    have hΔ : Δ ≠ 0 := by
      have := A.det.ne_zero
      simpa [Δ, Matrix.det_fin_two] using this
    rw [chUV_eq_fuel t Δ 8 168 (by decide), ← ZMod.val_eq_zero]
    have hf := congrArg Prod.fst (chUVFuel_val t Δ 8 168)
    dsimp only at hf
    rw [hf]
    have hnat : ∀ t ∈ ([0, 1, 2, 3, 4, 5, 6] : List ℕ), ∀ Δ ∈ ([1, 2, 3, 4, 5, 6] : List ℕ),
        (chUVFuelNat t Δ 8 168).1 = 0 := by decide
    have ht : t.val ∈ ([0, 1, 2, 3, 4, 5, 6] : List ℕ) := by
      have := t.val_lt; interval_cases t.val <;> decide
    have hΔ' : Δ.val ∈ ([1, 2, 3, 4, 5, 6] : List ℕ) := by
      have h1 := Δ.val_lt
      have h2 : Δ.val ≠ 0 := fun h => hΔ ((ZMod.val_eq_zero Δ).mp h)
      interval_cases Δ.val <;> first | exact absurd rfl h2 | decide
    exact hnat t.val ht Δ.val hΔ'

-- Count of non-scalar matrices in GL_2(7) with given (t, Δ)
private def countNS (t Δ : ZMod 7) : ℕ :=
  ∑ a : ZMod 7,
    if a * (t - a) - Δ = 0 then (if 2 * a = t then 12 else 13) else 6

private lemma card_ns_fiber (t : ZMod 7) (Δ : (ZMod 7)ˣ) :
    Nat.card {A : GL27 // A ∉ Subgroup.center GL27 ∧
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 + (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 = t ∧
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = (Δ : ZMod 7)} =
    countNS t Δ := by
  classical
  have e1 : {A : GL27 // A ∉ Subgroup.center GL27 ∧
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 + (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 = t ∧
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 -
      (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = (Δ : ZMod 7)} ≃
      Σ a : ZMod 7, {bc : ZMod 7 × ZMod 7 //
        bc.1 * bc.2 = a * (t - a) - (Δ : ZMod 7) ∧ ¬ (bc.1 = 0 ∧ bc.2 = 0 ∧ 2 * a = t)} :=
    { toFun := fun ⟨A, hns, ht, hΔ⟩ =>
        ⟨(A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0,
          ⟨((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1, (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0),
            by
              have hd : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 = t - (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 :=
                eq_sub_of_add_eq' ht
              rw [hd] at hΔ
              linear_combination -hΔ,
            by
              rintro ⟨h01, h10, h2a⟩
              apply hns
              rw [mem_center_GL27_iff]
              refine ⟨h01, h10, ?_⟩
              linear_combination h2a - ht⟩⟩
      invFun := fun ⟨a, ⟨⟨b, c⟩, hbc, hns⟩⟩ =>
        ⟨glOf a b c (t - a) (by
            have : a * (t - a) - b * c = (Δ : ZMod 7) := by linear_combination -hbc
            rw [this]; exact Δ.isUnit),
          by
            intro hc
            have ⟨h01, h10, h00⟩ := (mem_center_GL27_iff _).mp hc
            simp [glOf, matOf] at h01 h10 h00
            exact hns ⟨h01, h10, by linear_combination h00⟩,
          by simp [glOf, matOf],
          by
            simp [glOf, matOf]
            linear_combination -hbc⟩
      left_inv := fun ⟨A, _, ht, _⟩ => by
        ext i j
        have hd : (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 = t - (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 :=
          eq_sub_of_add_eq' ht
        fin_cases i <;> fin_cases j <;> simp [glOf, matOf, hd]
      right_inv := fun ⟨_, ⟨⟨_, _⟩, _, _⟩⟩ => rfl }
  rw [Nat.card_congr e1, Nat.card_eq_fintype_card, Fintype.card_sigma]
  unfold countNS
  apply Finset.sum_congr rfl
  intro a _
  set r := a * (t - a) - (Δ : ZMod 7)
  have h1 : ∀ (r : ZMod 7),
      Fintype.card {bc : ZMod 7 × ZMod 7 // bc.1 * bc.2 = r ∧ ¬ (bc.1 = 0 ∧ bc.2 = 0 ∧ 2 * a = t)} =
      if r = 0 then (if 2 * a = t then 12 else 13) else 6 := by
    intro r'
    by_cases h2a : 2 * a = t
    · simp only [h2a, and_true, ↓reduceIte]
      fin_cases r' <;> decide
    · simp only [h2a, and_false, not_false_eq_true, and_true, ↓reduceIte]
      fin_cases r' <;> decide
  exact h1 r

private def s7Formula (n : ℕ) : ℕ :=
  (6 + ∑ t : ZMod 7, ∑ Δ : (ZMod 7)ˣ, if (chUV t Δ n).1 = 0 then countNS t Δ else 0) / 6

private lemma L_S7_eq (n : ℕ) : 6 * L S7 n =
    6 + ∑ t : ZMod 7, ∑ Δ : (ZMod 7)ˣ, if (chUV t Δ n).1 = 0 then countNS t Δ else 0 := by
  classical
  have hfib := card_fiber_quotient (Subgroup.center GL27) {q : S7 | q ^ n = 1}
  rw [card_center_GL27] at hfib
  unfold L
  change 6 * Nat.card ↑{q : S7 | q ^ n = 1} = _
  rw [← hfib]
  have hsplit : Nat.card {A : GL27 // QuotientGroup.mk' (Subgroup.center GL27) A ∈ {q : S7 | q ^ n = 1}} =
      Nat.card (Subgroup.center GL27) +
      Nat.card {A : GL27 // A ∉ Subgroup.center GL27 ∧ A ^ n ∈ Subgroup.center GL27} := by
    have e : {A : GL27 // QuotientGroup.mk' (Subgroup.center GL27) A ∈ {q : S7 | q ^ n = 1}} ≃
        Subgroup.center GL27 ⊕ {A : GL27 // A ∉ Subgroup.center GL27 ∧ A ^ n ∈ Subgroup.center GL27} :=
      { toFun := fun ⟨A, hA⟩ =>
          if hc : isScalarMat A then Sum.inl ⟨A, (mem_center_GL27_iff A).mpr hc⟩
          else Sum.inr ⟨A, fun h => hc ((mem_center_GL27_iff A).mp h), by
            have h' : QuotientGroup.mk' (Subgroup.center GL27) (A ^ n) = 1 := by
              rw [map_pow]; exact hA
            exact (QuotientGroup.eq_one_iff _).mp h'⟩
        invFun := fun s => match s with
          | Sum.inl ⟨A, hc⟩ => ⟨A, by
              change QuotientGroup.mk' (Subgroup.center GL27) A ^ n = 1
              rw [← map_pow]
              change QuotientGroup.mk (A ^ n) = (1 : S7)
              rw [QuotientGroup.eq_one_iff]
              exact Subgroup.pow_mem _ hc n⟩
          | Sum.inr ⟨A, _, hAn⟩ => ⟨A, by
              change QuotientGroup.mk' (Subgroup.center GL27) A ^ n = 1
              rw [← map_pow]
              change QuotientGroup.mk (A ^ n) = (1 : S7)
              rw [QuotientGroup.eq_one_iff]
              exact hAn⟩
        left_inv := fun ⟨A, _⟩ => by
          apply Subtype.ext
          by_cases hc : isScalarMat A
          · simp only [hc, ↓reduceDIte]
          · simp only [hc, ↓reduceDIte]
        right_inv := fun s => by
          rcases s with ⟨A, hc⟩ | ⟨A, hc, _⟩
          · have hsc : isScalarMat A := (mem_center_GL27_iff A).mp hc
            simp only [hsc, ↓reduceDIte]
          · have hsc : ¬ isScalarMat A := fun h => hc ((mem_center_GL27_iff A).mpr h)
            simp only [hsc, ↓reduceDIte] }
    rw [Nat.card_congr e, Nat.card_sum]
  rw [hsplit, card_center_GL27]
  congr 1
  let P (p : ZMod 7 × (ZMod 7)ˣ) (A : GL27) : Prop :=
    A ∉ Subgroup.center GL27 ∧
    (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 + (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 = p.1 ∧
    (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 -
    (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = (p.2 : ZMod 7) ∧
    (chUV p.1 p.2 n).1 = 0
  have e2 : {A : GL27 // A ∉ Subgroup.center GL27 ∧ A ^ n ∈ Subgroup.center GL27} ≃
      Σ p : ZMod 7 × (ZMod 7)ˣ, {A : GL27 // P p A} :=
    { toFun := fun ⟨A, hns, hAn⟩ =>
        ⟨((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 + (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1,
          Units.mk0 ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 -
            (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0)
            (by simpa [Matrix.det_fin_two] using A.det.ne_zero)),
          ⟨A, hns, rfl, rfl, (pow_mem_center_iff_nonScalar A hns n).mp hAn⟩⟩
      invFun := fun ⟨⟨t, Δ⟩, ⟨A, hns, ht, hΔ, hu⟩⟩ =>
        ⟨A, hns, (pow_mem_center_iff_nonScalar A hns n).mpr (by rw [ht, hΔ]; exact hu)⟩
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨t, Δ⟩, ⟨A, hns, ht, hΔ, hu⟩⟩ => by
        have hp : ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 + (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1,
            Units.mk0 ((A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 -
              (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0)
              (by simpa [Matrix.det_fin_two] using A.det.ne_zero)) = (t, Δ) :=
          Prod.ext ht (Units.ext hΔ)
        refine Sigma.ext hp ?_
        exact (Subtype.heq_iff_coe_eq (fun B => by dsimp only; rw [hp])).mpr rfl }
  haveI : ∀ p : ZMod 7 × (ZMod 7)ˣ, Fintype {A : GL27 // P p A} := fun _ => Fintype.ofFinite _
  rw [Nat.card_congr e2, Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro Δ _
  split_ifs with hu
  · have : Fintype {A : GL27 // A ∉ Subgroup.center GL27 ∧
        (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 + (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 = t ∧
        (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 0 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 1 -
        (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 0 1 * (A : Matrix (Fin 2) (Fin 2) (ZMod 7)) 1 0 = (Δ : ZMod 7)} :=
      Fintype.ofFinite _
    rw [← card_ns_fiber t Δ, Nat.card_eq_fintype_card]
    refine Fintype.card_congr (Equiv.subtypeEquivRight fun A => by simp [P, hu])
  · rw [Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨_, _, _, _, h⟩ => hu h⟩

/-! ### Non-solvability of `S7 = PGL_2(7)` via 3-element commutator certificate -/

private def matA : GL27 := glOf 2 0 0 4 (by decide)
private def matB : GL27 := glOf 1 1 0 1 (by decide)
private def matC : GL27 := glOf 1 0 1 1 (by decide)

private lemma comm_AB5 : matA * matB ^ 5 * matA⁻¹ * (matB ^ 5)⁻¹ = matB := by
  have h : matA * matB ^ 5 = matB * matB ^ 5 * matA := by
    apply Units.ext
    change (matA : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (matB : Matrix (Fin 2) (Fin 2) (ZMod 7)) ^ 5 =
      (matB : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (matB : Matrix (Fin 2) (Fin 2) (ZMod 7)) ^ 5 *
      (matA : Matrix (Fin 2) (Fin 2) (ZMod 7))
    simp only [matA, matB, glOf, matOf, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  calc matA * matB ^ 5 * matA⁻¹ * (matB ^ 5)⁻¹
      = matB * matB ^ 5 * matA * matA⁻¹ * (matB ^ 5)⁻¹ := by rw [h]
    _ = matB := by group

private lemma comm_AiC5 : matA⁻¹ * matC ^ 5 * (matA⁻¹)⁻¹ * (matC ^ 5)⁻¹ = matC := by
  have h : matC ^ 5 * matA = matA * matC * matC ^ 5 := by
    apply Units.ext
    change (matC : Matrix (Fin 2) (Fin 2) (ZMod 7)) ^ 5 * (matA : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      (matA : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (matC : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
      (matC : Matrix (Fin 2) (Fin 2) (ZMod 7)) ^ 5
    simp only [matA, matC, glOf, matOf, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  calc matA⁻¹ * matC ^ 5 * (matA⁻¹)⁻¹ * (matC ^ 5)⁻¹
      = matA⁻¹ * (matC ^ 5 * matA) * (matC ^ 5)⁻¹ := by group
    _ = matA⁻¹ * (matA * matC * matC ^ 5) * (matC ^ 5)⁻¹ := by rw [h]
    _ = matC := by group

private lemma comm_AiB_CA :
    (matA⁻¹ * matB) * (matC * matA) * (matA⁻¹ * matB)⁻¹ * (matC * matA)⁻¹ = matA := by
  have h : matB * matC * matA = matA * matA * matC * matB := by
    apply Units.ext
    change (matB : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (matC : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
        (matA : Matrix (Fin 2) (Fin 2) (ZMod 7)) =
      (matA : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (matA : Matrix (Fin 2) (Fin 2) (ZMod 7)) *
        (matC : Matrix (Fin 2) (Fin 2) (ZMod 7)) * (matB : Matrix (Fin 2) (Fin 2) (ZMod 7))
    simp only [matA, matB, matC, glOf, matOf, Matrix.GeneralLinearGroup.val_mkOfDetNeZero]
    ext i j; fin_cases i <;> fin_cases j <;> decide
  calc (matA⁻¹ * matB) * (matC * matA) * (matA⁻¹ * matB)⁻¹ * (matC * matA)⁻¹
      = matA⁻¹ * (matB * matC * matA) * matB⁻¹ * matC⁻¹ := by group
    _ = matA⁻¹ * (matA * matA * matC * matB) * matB⁻¹ * matC⁻¹ := by rw [h]
    _ = matA := by group

private lemma matB_not_center : matB ∉ Subgroup.center GL27 := by
  rw [mem_center_GL27_iff]
  rintro ⟨h01, _, _⟩
  exact absurd h01 (by decide)

private lemma not_isSolvable_S7 : ¬ Group.IsSolvable S7 := by
  intro hsolv
  let π := QuotientGroup.mk' (Subgroup.center GL27)
  let a := π matA
  let b := π matB
  let c := π matC
  have hmem : ∀ m : ℕ, a ∈ derivedSeries S7 m ∧ b ∈ derivedSeries S7 m ∧ c ∈ derivedSeries S7 m := by
    intro m
    induction m with
    | zero => exact ⟨trivial, trivial, trivial⟩
    | succ m ih =>
      obtain ⟨ha, hb, hc⟩ := ih
      have hcomm : ∀ x y : S7, x ∈ derivedSeries S7 m → y ∈ derivedSeries S7 m →
          x * y * x⁻¹ * y⁻¹ ∈ derivedSeries S7 (m + 1) := by
        intro x y hx hy
        exact Subgroup.commutator_mem_commutator hx hy
      have hb' : b ∈ derivedSeries S7 (m + 1) := by
        have : a * b ^ 5 * a⁻¹ * (b ^ 5)⁻¹ = b := by
          simpa [a, b, map_mul, map_inv, map_pow] using congrArg π comm_AB5
        rw [← this]
        exact hcomm a (b ^ 5) ha (Subgroup.pow_mem _ hb 5)
      have hc' : c ∈ derivedSeries S7 (m + 1) := by
        have : a⁻¹ * c ^ 5 * (a⁻¹)⁻¹ * (c ^ 5)⁻¹ = c := by
          simpa [a, c, map_mul, map_inv, map_pow] using congrArg π comm_AiC5
        rw [← this]
        exact hcomm a⁻¹ (c ^ 5) (Subgroup.inv_mem _ ha) (Subgroup.pow_mem _ hc 5)
      have ha' : a ∈ derivedSeries S7 (m + 1) := by
        have : (a⁻¹ * b) * (c * a) * (a⁻¹ * b)⁻¹ * (c * a)⁻¹ = a := by
          simpa [a, b, c, map_mul, map_inv] using congrArg π comm_AiB_CA
        rw [← this]
        exact hcomm (a⁻¹ * b) (c * a)
          (Subgroup.mul_mem _ (Subgroup.inv_mem _ ha) hb)
          (Subgroup.mul_mem _ hc ha)
      exact ⟨ha', hb', hc'⟩
  obtain ⟨m, hm⟩ := hsolv
  have hb_bot : b ∈ (⊥ : Subgroup S7) := hm ▸ (hmem m).2.1
  rw [Subgroup.mem_bot] at hb_bot
  exact matB_not_center ((QuotientGroup.eq_one_iff _).mp hb_bot)

/-! ## Section 5: Assembling `G` and `H` and checking all 16 divisors of 168 -/

private abbrev G_cex : Type := S1 × S2 × S3
private abbrev H_cex : Type := S4 × S5 × S6 × S7

private instance : Group.IsSolvable G_cex := by
  haveI : Group.IsSolvable (S2 × S3) := isSolvable_prod
  exact isSolvable_prod

private lemma not_isSolvable_H_cex : ¬ Group.IsSolvable H_cex := by
  intro h
  haveI : Group.IsSolvable H_cex := h
  have hsurj : Function.Surjective
      ((MonoidHom.snd S6 S7).comp ((MonoidHom.snd S5 (S6 × S7)).comp
        (MonoidHom.snd S4 (S5 × S6 × S7)))) := fun s => ⟨(1, 1, 1, s), rfl⟩
  exact not_isSolvable_S7 (isSolvable_of_surjective_hom _ hsurj)

private lemma prod_pow_eq_one {A B : Type} [Group A] [Group B] {n : ℕ} {x : A × B}
    (h1 : x.1 ^ n = 1) (h2 : x.2 ^ n = 1) : x ^ n = 1 :=
  Prod.ext
    (by change (MonoidHom.fst A B) (x ^ n) = 1; rw [map_pow]; exact h1)
    (by change (MonoidHom.snd A B) (x ^ n) = 1; rw [map_pow]; exact h2)

private lemma exp_G_cex (x : G_cex) : x ^ 168 = 1 :=
  prod_pow_eq_one
    (by rw [show (168 : ℕ) = 42 * 4 from rfl, pow_mul, exp_S1, one_pow])
    (prod_pow_eq_one (exp_S2 x.2.1) (exp_S3 x.2.2))

private lemma exp_H_cex (x : H_cex) : x ^ 168 = 1 :=
  prod_pow_eq_one
    (by rw [show (168 : ℕ) = 21 * 8 from rfl, pow_mul, exp_S4, one_pow])
    (prod_pow_eq_one
      (by rw [show (168 : ℕ) = 12 * 14 from rfl, pow_mul, exp_S5, one_pow])
      (prod_pow_eq_one (exp_S6 x.2.2.1) (exp_S7 x.2.2.2)))

private def countNSFast (t Δ : ZMod 7) : ℕ :=
  let disc := t * t - 4 * Δ
  if disc = 0 then 48 else if disc = 1 ∨ disc = 2 ∨ disc = 4 then 56 else 42

private lemma countNS_eq_fast (t : ZMod 7) (Δ : (ZMod 7)ˣ) :
    countNS t Δ = countNSFast t Δ := by
  have h : ∀ (t : ZMod 7) (Δ : (ZMod 7)ˣ), countNS t Δ = countNSFast t Δ := by decide
  exact h t Δ

private def countNSNat (t Δ : ℕ) : ℕ :=
  let disc := (t * t + 3 * Δ) % 7
  if disc = 0 then 48 else if disc = 1 ∨ disc = 2 ∨ disc = 4 then 56 else 42

private lemma countNS_eq_nat (t : ZMod 7) (Δ : (ZMod 7)ˣ) :
    countNS t Δ = countNSNat t.val (Δ : ZMod 7).val := by
  rw [countNS_eq_fast]
  have h : ∀ (t : ZMod 7) (Δ : (ZMod 7)ˣ), countNSFast t Δ = countNSNat t.val (Δ : ZMod 7).val := by
    decide
  exact h t Δ

private def s7SumNat (n : ℕ) : ℕ :=
  ([0, 1, 2, 3, 4, 5, 6].map fun t =>
    ([1, 2, 3, 4, 5, 6].map fun Δ =>
      if (chUVFuelNat t Δ 8 n).1 = 0 then countNSNat t Δ else 0).sum).sum

private lemma s7Sum_1 : s7SumNat 1 = 0 := by decide
private lemma s7Sum_2 : s7SumNat 2 = 294 := by decide
private lemma s7Sum_3 : s7SumNat 3 = 336 := by decide
private lemma s7Sum_4 : s7SumNat 4 = 546 := by decide
private lemma s7Sum_6 : s7SumNat 6 = 966 := by decide
private lemma s7Sum_7 : s7SumNat 7 = 288 := by decide
private lemma s7Sum_8 : s7SumNat 8 = 1050 := by decide
private lemma s7Sum_12 : s7SumNat 12 = 1218 := by decide
private lemma s7Sum_14 : s7SumNat 14 = 582 := by decide
private lemma s7Sum_21 : s7SumNat 21 = 624 := by decide
private lemma s7Sum_24 : s7SumNat 24 = 1722 := by decide
private lemma s7Sum_28 : s7SumNat 28 = 834 := by decide
private lemma s7Sum_42 : s7SumNat 42 = 1254 := by decide
private lemma s7Sum_56 : s7SumNat 56 = 1338 := by decide
private lemma s7Sum_84 : s7SumNat 84 = 1506 := by decide
private lemma s7Sum_168 : s7SumNat 168 = 2010 := by decide

private lemma isSolvable_G_cex : Group.IsSolvable G_cex := by
  have : Group.IsSolvable (S2 × S3) := isSolvable_prod
  exact isSolvable_prod

private def fS1 (d : ℕ) : ℕ :=
  (if 2 ∣ d then 8 else 1) + 6 * (if 7 ∣ d then 8 else 0) +
    14 * (if 6 ∣ d then 8 else if 3 ∣ d then 4 else 0)

private def fM2 (d : ℕ) : ℕ :=
  if 3 ∣ d then 3 * (Nat.gcd d 8 + if 4 ∣ d then 8 else 0)
  else (Nat.gcd d 4 + if 4 ∣ d then 4 else 0) +
    3 * ((Nat.gcd d 8 + if 4 ∣ d then 8 else 0) - (Nat.gcd d 4 + if 4 ∣ d then 4 else 0))

private def fS2 (d : ℕ) : ℕ :=
  if 7 ∣ d then 7 * (Nat.gcd d 3 * fM2 d)
  else 7 * (Nat.gcd d 3 * fM2 d) - 6 * (Nat.gcd d 3 * (Nat.gcd d 4 + if 4 ∣ d then 4 else 0))

private def fK3 (d : ℕ) : ℕ :=
  ((if 6 ∣ d then (if 4 ∣ d then 24 else 18) else if 4 ∣ d then 8 else if 3 ∣ d then 9 else if 2 ∣ d then 2 else 1) *
   (if 4 ∣ d then 16 else if 2 ∣ d then 4 else 1) +
   (if d % 12 = 2 ∨ d % 12 = 10 then 6 else if d % 12 = 6 then 6 else if d % 12 = 3 ∨ d % 12 = 9 then 9
    else if d % 12 = 1 ∨ d % 12 = 5 ∨ d % 12 = 7 ∨ d % 12 = 11 then 1 else 0) *
   (if d % 4 = 2 then 8 else if d % 4 = 0 then 0 else 1)) / 2

private def fKer3 (d : ℕ) : ℕ :=
  ((Nat.gcd d 4 + if 4 ∣ d then 4 else 0) * (if 4 ∣ d then 8 else if 2 ∣ d then 4 else 1) +
   (if d % 4 = 2 then 6 else if d % 4 = 0 then 0 else 1) *
   (if d % 4 = 2 then 4 else if d % 4 = 0 then 0 else 1)) / 2

private def fS3 (d : ℕ) : ℕ :=
  if 7 ∣ d then 7 * fK3 d else 7 * fK3 d - 6 * fKer3 d

private def fS4 (d : ℕ) : ℕ :=
  if 7 ∣ d then 7 * Nat.gcd d 3 else 1 + 7 * (Nat.gcd d 3 - 1)

private def fS5 (d : ℕ) : ℕ :=
  Nat.gcd d 12 * (Nat.gcd d 4 + if 4 ∣ d then 4 else 0)

private def fS6 (d : ℕ) : ℕ :=
  if 7 ∣ d then 7 * (Nat.gcd d 4 * (1 + (if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 8 else 0)))
  else 7 * (Nat.gcd d 4 * (1 + (if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 8 else 0))) -
    6 * (Nat.gcd d 2 * (if 2 ∣ d then 4 else 1))

private lemma L_S2_eq_fS2 (d : ℕ) : L S2 d = fS2 d := by
  unfold fS2 fM2
  by_cases h7 : 7 ∣ d
  · rw [if_pos h7, L_S2_dvd h7, L_M2]
  · rw [if_neg h7]
    have h := L_S2_not_dvd h7
    rw [L_M2] at h
    omega

private lemma L_K3_eq_fK3 (d : ℕ) : L K3 d = fK3 d := by
  unfold fK3
  have h := L_K3_eq d
  rw [L_SL23_val, L_H16_val, N_SL23_val, N_H16_val] at h
  omega

private lemma L_ker3_eq_fKer3 (d : ℕ) : L psiK3To7.ker d = fKer3 d := by
  unfold fKer3
  have h := L_ker_psiK3To7_eq d
  rw [L_Q8, L_ker_psiH16To7_val, N_Q8_neg1, N_ker_psiH16To7_val] at h
  omega

private lemma L_S3_eq_fS3 (d : ℕ) : L S3 d = fS3 d := by
  unfold fS3
  by_cases h7 : 7 ∣ d
  · rw [if_pos h7, L_zmodSemidirect_dvd psiK3To7 h7, L_K3_eq_fK3]
  · rw [if_neg h7]
    have h : L S3 d + 6 * fKer3 d = 7 * fK3 d := by
      have h' := L_zmodSemidirect_not_dvd psiK3To7 h7
      rw [L_K3_eq_fK3, L_ker3_eq_fKer3] at h'
      exact h'
    omega

private lemma L_S6_eq_fS6 (d : ℕ) : L S6 d = fS6 d := by
  unfold fS6
  by_cases h7 : 7 ∣ d
  · rw [if_pos h7, L_zmodSemidirect_dvd psiK6To7 h7, L_prod, L_zmod, L_A4]
  · rw [if_neg h7]
    have h : L S6 d + 6 * (Nat.gcd d 2 * (if 2 ∣ d then 4 else 1)) =
        7 * (Nat.gcd d 4 * (1 + (if 2 ∣ d then 3 else 0) + (if 3 ∣ d then 8 else 0))) := by
      have h' := L_zmodSemidirect_not_dvd psiK6To7 h7
      rw [L_prod, L_zmod, L_A4, L_ker_psiK6To7] at h'
      exact h'
    omega

private lemma sum_zmod7_eq_list (f : ℕ → ℕ) :
    ∑ t : ZMod 7, f t.val = ([0, 1, 2, 3, 4, 5, 6].map f).sum := by
  change ∑ t : Fin 7, f t.val = _
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  rfl

private lemma sum_zmod7_units_eq_list (f : ℕ → ℕ) :
    ∑ Δ : (ZMod 7)ˣ, f (Δ : ZMod 7).val = ([1, 2, 3, 4, 5, 6].map f).sum := by
  let e : Fin 6 ≃ (ZMod 7)ˣ :=
    { toFun := fun i => Units.mk0 ((i.val + 1 : ℕ) : ZMod 7) (by fin_cases i <;> decide)
      invFun := fun u => ⟨(u : ZMod 7).val - 1, by
        have h1 := (u : ZMod 7).val_lt
        have h2 : (u : ZMod 7).val ≠ 0 := fun h => u.ne_zero ((ZMod.val_eq_zero _).mp h)
        omega⟩
      left_inv := fun i => by fin_cases i <;> decide
      right_inv := fun u => by
        apply Units.ext
        have h1 := (u : ZMod 7).val_lt
        have h2 : (u : ZMod 7).val ≠ 0 := fun h => u.ne_zero ((ZMod.val_eq_zero _).mp h)
        change (((u : ZMod 7).val - 1 + 1 : ℕ) : ZMod 7) = (u : ZMod 7)
        rw [Nat.sub_add_cancel (by omega), ZMod.natCast_zmod_val] }
  rw [← Fintype.sum_equiv e (fun i => f (e i : ZMod 7).val) (fun Δ => f (Δ : ZMod 7).val)
    (fun _ => rfl)]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
      Fin.sum_univ_succ, Fin.sum_univ_one]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  have hv : ∀ i : Fin 6, (e i : ZMod 7).val = i.val + 1 := fun i => by
    change (((i.val + 1 : ℕ) : ZMod 7)).val = i.val + 1
    exact ZMod.val_natCast_of_lt (by omega)
  simp only [hv]
  rfl

private lemma L_S7_eq_div {d : ℕ} (hd : d < 256) : L S7 d = (6 + s7SumNat d) / 6 := by
  have h := L_S7_eq d
  have hs : (∑ t : ZMod 7, ∑ Δ : (ZMod 7)ˣ, if (chUV t Δ d).1 = 0 then countNS t Δ else 0) =
      s7SumNat d := by
    have h1 : ∀ t : ZMod 7, ∀ Δ : (ZMod 7)ˣ,
        (if (chUV t Δ d).1 = 0 then countNS t Δ else 0) =
        (if (chUVFuelNat t.val (Δ : ZMod 7).val 8 d).1 = 0 then countNSNat t.val (Δ : ZMod 7).val else 0) := by
      intro t Δ
      rw [chUV_eq_fuel t Δ 8 d hd, countNS_eq_nat t Δ]
      have hf := congrArg Prod.fst (chUVFuel_val t Δ 8 d)
      dsimp only at hf
      have hiff : (chUVFuel t Δ 8 d).1 = 0 ↔ (chUVFuelNat t.val (Δ : ZMod 7).val 8 d).1 = 0 := by
        rw [← ZMod.val_eq_zero, hf]
      simp only [hiff]
    simp_rw [h1]
    unfold s7SumNat
    rw [← sum_zmod7_eq_list (fun t => ([1, 2, 3, 4, 5, 6].map fun Δ =>
      if (chUVFuelNat t Δ 8 d).1 = 0 then countNSNat t Δ else 0).sum)]
    apply Finset.sum_congr rfl; intro t _
    exact sum_zmod7_units_eq_list (fun Δ =>
      if (chUVFuelNat t.val Δ 8 d).1 = 0 then countNSNat t.val Δ else 0)
  rw [hs] at h
  omega

private lemma L_G_eq_L_H_on_div (d : ℕ)
    (hd : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨ d = 12 ∨
          d = 14 ∨ d = 21 ∨ d = 24 ∨ d = 28 ∨ d = 42 ∨ d = 56 ∨ d = 84 ∨ d = 168) :
    L G_cex d = L H_cex d := by
  have hlt : d < 256 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [L_prod, L_prod, L_prod, L_prod, L_prod, L_prod,
    L_S1, L_S2_eq_fS2, L_S3_eq_fS3, L_S4, L_zmod, L_Q8, L_S6_eq_fS6, L_S7_eq_div hlt]
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [s7Sum_1]; decide
  · rw [s7Sum_2]; decide
  · rw [s7Sum_3]; decide
  · rw [s7Sum_4]; decide
  · rw [s7Sum_6]; decide
  · rw [s7Sum_7]; decide
  · rw [s7Sum_8]; decide
  · rw [s7Sum_12]; decide
  · rw [s7Sum_14]; decide
  · rw [s7Sum_21]; decide
  · rw [s7Sum_24]; decide
  · rw [s7Sum_28]; decide
  · rw [s7Sum_42]; decide
  · rw [s7Sum_56]; decide
  · rw [s7Sum_84]; decide
  · rw [s7Sum_168]; decide

private lemma same_order_type :
    ∀ n : ℕ, Nat.card {g : G_cex // g ^ n = 1} = Nat.card {h : H_cex // h ^ n = 1} := by
  intro n
  change L G_cex n = L H_cex n
  rw [L_eq_gcd G_cex exp_G_cex n, L_eq_gcd H_cex exp_H_cex n]
  apply L_G_eq_L_H_on_div
  set d := Nat.gcd n 168
  have h1 : d ∣ 168 := Nat.gcd_dvd_right n 168
  set c := Nat.gcd d 7
  have hc : c = 1 ∨ c = 7 := by
    have hle : c ≤ 7 := Nat.le_of_dvd (by decide : 0 < 7) (Nat.gcd_dvd_right d 7)
    have hpos : 0 < c := Nat.gcd_pos_of_pos_right d (by decide : 0 < 7)
    have hmod : 7 % c = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right d 7)
    interval_cases c <;> omega
  set d1 := d / c
  have hd1_mul : d = d1 * c := (Nat.div_mul_cancel (Nat.gcd_dvd_left d 7)).symm
  have hd1_dvd : d1 ∣ 24 := by
    rcases hc with hc1 | hc7
    · have hcop : Nat.Coprime d 7 := hc1
      have hd1_eq : d1 = d := by rw [hd1_mul, hc1, mul_one]
      rw [hd1_eq]
      exact hcop.dvd_of_dvd_mul_right h1
    · rw [hd1_mul, hc7] at h1
      exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 7)).mp h1
  set b := Nat.gcd d1 3
  have hb : b = 1 ∨ b = 3 := by
    have hle : b ≤ 3 := Nat.le_of_dvd (by decide : 0 < 3) (Nat.gcd_dvd_right d1 3)
    have hpos : 0 < b := Nat.gcd_pos_of_pos_right d1 (by decide : 0 < 3)
    have hmod : 3 % b = 0 := Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right d1 3)
    interval_cases b <;> omega
  set a := d1 / b
  have ha_mul : d1 = a * b := (Nat.div_mul_cancel (Nat.gcd_dvd_left d1 3)).symm
  have ha_dvd : a ∣ 8 := by
    rcases hb with hb1 | hb3
    · have hcop : Nat.Coprime d1 3 := hb1
      have ha_eq : a = d1 := by rw [ha_mul, hb1, mul_one]
      rw [ha_eq]
      exact hcop.dvd_of_dvd_mul_right hd1_dvd
    · rw [ha_mul, hb3] at hd1_dvd
      exact (Nat.mul_dvd_mul_iff_right (by decide : 0 < 3)).mp hd1_dvd
  have ha : a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by
    have hle := Nat.le_of_dvd (by decide : 0 < 8) ha_dvd
    have hpos : 0 < a := Nat.pos_of_dvd_of_pos ha_dvd (by decide : 0 < 8)
    have hmod := Nat.mod_eq_zero_of_dvd ha_dvd
    interval_cases a <;> omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
    simp only [hd1_mul, ha_mul, ha, hb, hc] <;> decide

end OMA.S_mse_4551928_Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_4551928.main) := by
  intro hmain
  exact OMA.S_mse_4551928_Disproof.not_isSolvable_H_cex
    (hmain OMA.S_mse_4551928_Disproof.G_cex OMA.S_mse_4551928_Disproof.H_cex
      OMA.S_mse_4551928_Disproof.same_order_type OMA.S_mse_4551928_Disproof.isSolvable_G_cex)
