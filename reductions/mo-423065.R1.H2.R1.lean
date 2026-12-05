import OMAReductions.R_mo_423065_R1

-- Reduction mo-423065.R1.H2.R1 of step mo-423065.R1.H2
-- Credit: @dhruvpendharkar

/-!
# mo-423065, non-coprime case: a prime-order group and an elementary abelian group

Step `mo-423065.R1.H2` asks, for non-isomorphic finite groups `A` and `B` with
`gcd(|A|, |B|) > 1`, for a finite group `G` with exactly one conjugacy class of subgroups
isomorphic to `A` and exactly one isomorphic to `B`.

`main` proves a new case in full: **`|A| = p` is prime and `B` is a nontrivial elementary abelian
`p`-group** (or the same with `A` and `B` swapped). Write `|B| = p ^ n` and `F = 𝔽_{p^n}`. The
witness is the affine group `G = F ⋊ Fˣ`, where `Fˣ` acts on `(F, +)` by multiplication.
* `|Fˣ| = p ^ n - 1` is prime to `p`, so every subgroup of `p`-power order maps trivially to `Fˣ`:
  it lies in the translation subgroup `T ≅ (F, +)`.
* `T` has order `p ^ n = |B|` and is elementary abelian, so `T ≅ B` (both are `n`-dimensional
  `𝔽_p`-vector spaces), and `T` is the only subgroup of `G` isomorphic to `B`.
* A subgroup of order `p` is `{k v | k ∈ 𝔽_p}` for some `v ≠ 0` in `T`; conjugating by the unit `v`
  carries `{k · 1}` onto it. So all subgroups of order `p` are conjugate.

Experiments (GAP) suggest that the remaining cases are genuinely harder: no group of order at most
255 (orders 128 and 192 not searched) is a witness for `(C₈, C₄ × C₂)` or for `(C₄, C₂³)`.
Witnesses do exist: the simple groups `PSU(3,3)` (order 6048) and `Sz(8)` (order 29120).

* `H1` is the rest of the case where `A` and `B` are `p`-groups for one prime `p`.
* `H2` is the case where `A` and `B` are not `p`-groups for a common prime.
-/

namespace OMA.R_mo_423065_R1_H2_R1

open SemidirectProduct

/-- The remaining same-prime case: `A`, `B` nontrivial `p`-groups, not of the form
(prime order, elementary abelian) in either order. -/
def H1 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
    ∀ p : ℕ, p.Prime → IsPGroup p A → IsPGroup p B → 1 < Nat.card A → 1 < Nat.card B →
    ¬ (Nat.card A = p ∧ (∀ x y : B, x * y = y * x) ∧ ∀ x : B, x ^ p = 1) →
    ¬ (Nat.card B = p ∧ (∀ x y : A, x * y = y * x) ∧ ∀ x : A, x ^ p = 1) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        OMA.S_mo_423065.UniqueClass G A ∧ OMA.S_mo_423065.UniqueClass G B

/-- The mixed case: `gcd(|A|, |B|) > 1`, but `A` and `B` are not `p`-groups for a common prime. -/
def H2 : Prop :=
  ∀ (A B : Type) [Group A] [Group B] [Finite A] [Finite B], IsEmpty (A ≃* B) →
    ¬ Nat.Coprime (Nat.card A) (Nat.card B) →
    (¬ ∃ p : ℕ, p.Prime ∧ IsPGroup p A ∧ IsPGroup p B) →
      ∃ (G : Type) (_ : Group G) (_ : Finite G),
        OMA.S_mo_423065.UniqueClass G A ∧ OMA.S_mo_423065.UniqueClass G B

/-- A semidirect product of finite groups is finite. -/
lemma finite_sdp {N U : Type*} [Group N] [Group U] [Finite N] [Finite U] (φ : U →* MulAut N) :
    Finite (N ⋊[φ] U) :=
  Finite.of_injective (fun g : N ⋊[φ] U => (g.left, g.right)) (by
    intro a b h
    simp only [Prod.mk.injEq] at h
    exact SemidirectProduct.ext h.1 h.2)

/-- `p` is coprime to `p ^ n - 1` when `n ≠ 0`. -/
lemma coprime_prime_pow_sub_one {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    Nat.Coprime p (p ^ n - 1) := by
  rw [Nat.Prime.coprime_iff_not_dvd hp]
  intro h
  have h1 : p ∣ p ^ n := dvd_pow_self p hn
  have h0 : 1 ≤ p ^ n := Nat.one_le_pow _ _ hp.pos
  have : p ∣ p ^ n - (p ^ n - 1) := Nat.dvd_sub h1 h
  rw [Nat.sub_sub_self h0] at this
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

section Affine

variable {p n : ℕ} [hp : Fact p.Prime]

/-- In `F ⋊ Fˣ` (here `F = GaloisField p n`), every subgroup of `p`-power order lies in the
translation subgroup. -/
lemma le_range_inl (hn : n ≠ 0) (φ : (GaloisField p n)ˣ →* MulAut (Multiplicative (GaloisField p n)))
    (K : Subgroup (Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ)) (m : ℕ) (hK : Nat.card K = p ^ m) :
    K ≤ (inl : Multiplicative (GaloisField p n) →* Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ).range := by
  intro k hk
  rw [range_inl_eq_ker_rightHom, MonoidHom.mem_ker]
  have h1 : k ^ (p ^ m) = 1 := by
    have := orderOf_dvd_natCard (⟨k, hk⟩ : K)
    rw [hK] at this
    have h := orderOf_dvd_iff_pow_eq_one.mp this
    simpa using congrArg Subtype.val h
  have h2 : (rightHom k) ^ (p ^ n - 1) = 1 := by
    have h := pow_card_eq_one' (G := (GaloisField p n)ˣ) (x := rightHom k)
    rwa [Nat.card_units, GaloisField.card p n hn] at h
  have hcop : Nat.Coprime (p ^ m) (p ^ n - 1) :=
    Nat.Coprime.pow_left m (coprime_prime_pow_sub_one hp.out hn)
  have h3 : (rightHom k) ^ (p ^ m) = 1 := by rw [← map_pow, h1, map_one]
  have := pow_gcd_eq_one.mpr ⟨h3, h2⟩
  rwa [hcop, pow_one] at this

lemma card_mult_F (hn : n ≠ 0) : Nat.card (Multiplicative (GaloisField p n)) = p ^ n := by
  rw [Nat.card_congr Multiplicative.toAdd, GaloisField.card p n hn]

/-- A finite `ZMod p`-vector space with `p ^ n` elements is additively isomorphic to `F`. -/
lemma vs_equiv (hn : n ≠ 0) (V : Type) [AddCommGroup V] [Finite V] [Module (ZMod p) V]
    (hcard : Nat.card V = p ^ n) : Nonempty ((GaloisField p n) ≃+ V) := by
  have hrV : Module.finrank (ZMod p) V = n := by
    have h := Module.natCard_eq_pow_finrank (K := ZMod p) (V := V)
    rw [hcard, Nat.card_zmod] at h
    exact (Nat.pow_right_injective hp.out.two_le h).symm
  have hrF : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn
  exact ⟨(LinearEquiv.ofFinrankEq (GaloisField p n) V (hrF.trans hrV.symm)).toAddEquiv⟩

/-- An elementary abelian group of order `p ^ n` is isomorphic to the additive group of `F`. -/
lemma elemAb_equiv (hn : n ≠ 0) (B : Type) [Group B] [Finite B]
    (hcomm : ∀ x y : B, x * y = y * x) (hexp : ∀ x : B, x ^ p = 1) (hcard : Nat.card B = p ^ n) :
    Nonempty (Multiplicative (GaloisField p n) ≃* B) := by
  letI : CommGroup B := { (inferInstance : Group B) with mul_comm := hcomm }
  letI : Module (ZMod p) (Additive B) :=
    AddCommGroup.zmodModule (fun x => by
      have := hexp (Additive.toMul x)
      rw [← toMul_nsmul] at this
      exact this)
  haveI : Finite (Additive B) := Finite.of_equiv B Additive.ofMul
  obtain ⟨e⟩ := vs_equiv hn (Additive B) (by rw [Nat.card_congr Additive.toMul, hcard])
  exact ⟨AddEquiv.toMultiplicativeLeft e⟩

/-- In `F ⋊ Fˣ` the translation subgroup is the only subgroup isomorphic to `B`, when `B` is
isomorphic to the additive group of `F`. -/
lemma uniqueClass_translations (hn : n ≠ 0) (φ : (GaloisField p n)ˣ →* MulAut (Multiplicative (GaloisField p n)))
    (B : Type) [Group B] (eB : Multiplicative (GaloisField p n) ≃* B) :
    OMA.S_mo_423065.UniqueClass (Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) B := by
  have := finite_sdp φ
  have hinj :=
    (inl_injective : Function.Injective (inl : Multiplicative (GaloisField p n) →* Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ))
  refine ⟨(inl : Multiplicative (GaloisField p n) →* Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ).range,
    ⟨(MonoidHom.ofInjective hinj).symm.trans eB⟩, ?_⟩
  rintro K ⟨eK⟩
  have hrange : Nat.card (inl : Multiplicative (GaloisField p n) →* Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ).range = p ^ n := by
    rw [← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv, card_mult_F hn]
  have hK : Nat.card K = p ^ n := by
    rw [Nat.card_congr eK.toEquiv, ← Nat.card_congr eB.toEquiv, card_mult_F hn]
  have heq : K = (inl : Multiplicative (GaloisField p n) →* Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ).range :=
    Subgroup.eq_of_le_of_card_ge (le_range_inl hn φ K n hK) (by rw [hK, hrange])
  refine ⟨1, ?_⟩
  rw [heq]
  ext x
  simp

/-- In `F ⋊ Fˣ` the subgroups of order `p` form a single conjugacy class. -/
lemma uniqueClass_prime (hn : n ≠ 0) (φ : (GaloisField p n)ˣ →* MulAut (Multiplicative (GaloisField p n)))
    (hφ : ∀ u x, φ u x = Multiplicative.ofAdd ((u : (GaloisField p n)) * Multiplicative.toAdd x))
    (A : Type) [Group A] (hA : Nat.card A = p) :
    OMA.S_mo_423065.UniqueClass (Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) A := by
  have := finite_sdp φ
  have hinj :=
    (inl_injective : Function.Injective (inl : Multiplicative (GaloisField p n) →* Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ))
  set t : Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ := inl (Multiplicative.ofAdd (1 : (GaloisField p n))) with ht
  have hot : orderOf t = p := by
    rw [ht, orderOf_injective _ hinj, orderOf_ofAdd_eq_addOrderOf]
    exact CharP.eq (GaloisField p n) (CharP.addOrderOf_one (GaloisField p n)) inferInstance
  refine ⟨Subgroup.zpowers t, ⟨mulEquivOfPrimeCardEq (by rw [Nat.card_zpowers, hot]) hA⟩, ?_⟩
  rintro K ⟨eK⟩
  have hK : Nat.card K = p := by rw [Nat.card_congr eK.toEquiv, hA]
  have hle := le_range_inl hn φ K 1 (by rw [hK, pow_one])
  have hne : K ≠ ⊥ := by
    intro h
    rw [h, Subgroup.card_bot] at hK
    exact hp.out.one_lt.ne hK
  obtain ⟨⟨k, hk⟩, hk1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp hne
  have hk1' : k ≠ 1 := fun h => hk1 (Subtype.ext h)
  obtain ⟨x, rfl⟩ := hle hk
  -- `K` is generated by its nontrivial element `inl x`
  have hok : orderOf (inl x : Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) = p := by
    have hdvd : orderOf (inl x : Multiplicative (GaloisField p n) ⋊[φ] (GaloisField p n)ˣ) ∣ p := by
      have := orderOf_dvd_natCard (⟨inl x, hk⟩ : K)
      rwa [Subgroup.orderOf_mk, hK] at this
    rcases (Nat.dvd_prime hp.out).mp hdvd with h | h
    · exact absurd (orderOf_eq_one_iff.mp h) hk1'
    · exact h
  have hKz : K = Subgroup.zpowers (inl x) :=
    (Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hk)
      (by rw [Nat.card_zpowers, hok, hK])).symm
  -- conjugate `t = inl 1` by the unit `v = toAdd x`
  have hx1 : x ≠ 1 := fun h => hk1' (by rw [h, map_one])
  have hv : Multiplicative.toAdd x ≠ 0 := by
    intro h; apply hx1; rw [← ofAdd_toAdd x, h, ofAdd_zero]
  refine ⟨inr (Units.mk0 _ hv), ?_⟩
  rw [hKz, MonoidHom.map_zpowers]
  congr 1
  show inl x = inr (Units.mk0 _ hv) * t * (inr (Units.mk0 _ hv))⁻¹
  rw [← map_inv, ht, ← inl_aut, hφ]
  simp

end Affine

/-- **The new case.** If `A` has prime order `p` and `B` is a nontrivial elementary abelian
`p`-group, with `|B| = p ^ n`, then the affine group `𝔽_{p^n} ⋊ 𝔽_{p^n}ˣ` has exactly one conjugacy
class of subgroups isomorphic to `A` and exactly one isomorphic to `B`. -/
theorem prime_elemAb (A B : Type) [Group A] [Group B] [Finite A] [Finite B] (p : ℕ) (hp : p.Prime)
    (hA : Nat.card A = p) (hcomm : ∀ x y : B, x * y = y * x) (hexp : ∀ x : B, x ^ p = 1)
    (hB : 1 < Nat.card B) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G),
      OMA.S_mo_423065.UniqueClass G A ∧ OMA.S_mo_423065.UniqueClass G B := by
  have := Fact.mk hp
  have hpg : IsPGroup p B := fun g => ⟨1, by rw [pow_one]; exact hexp g⟩
  obtain ⟨n, hn⟩ := hpg.exists_card_eq
  have hn0 : n ≠ 0 := by rintro rfl; rw [hn, pow_zero] at hB; exact lt_irrefl _ hB
  obtain ⟨φ, hφ⟩ : ∃ φ : (GaloisField p n)ˣ →* MulAut (Multiplicative (GaloisField p n)),
      ∀ u x, φ u x = Multiplicative.ofAdd ((u : GaloisField p n) * Multiplicative.toAdd x) :=
    ⟨{ toFun := fun u => AddEquiv.toMultiplicative (DistribMulAction.toAddEquiv _ u)
       map_one' := by ext x; simp
       map_mul' := fun u v => by ext x; simp [mul_smul] }, fun _ _ => rfl⟩
  obtain ⟨eB⟩ := elemAb_equiv hn0 B hcomm hexp hn
  have := finite_sdp φ
  exact ⟨_, inferInstance, inferInstance, uniqueClass_prime hn0 φ hφ A hA,
    uniqueClass_translations hn0 φ B eB⟩

/-- If `|A|` is not coprime to some number, then `1 < |A|`. -/
lemma one_lt_card_of_not_coprime {A : Type} [Group A] [Finite A] {m : ℕ}
    (h : ¬ Nat.Coprime (Nat.card A) m) : 1 < Nat.card A := by
  rcases Nat.lt_or_ge 1 (Nat.card A) with h1 | h1
  · exact h1
  · have : Nat.card A = 1 := le_antisymm h1 Nat.card_pos
    rw [this] at h
    exact absurd (Nat.coprime_one_left m) h

theorem main : H1 → H2 → OMA.R_mo_423065_R1.H2 := by
  intro h1 h2 A B _ _ _ _ hAB hcop
  have hA1 : 1 < Nat.card A := one_lt_card_of_not_coprime hcop
  have hB1 : 1 < Nat.card B :=
    one_lt_card_of_not_coprime (fun h => hcop (Nat.Coprime.symm h))
  by_cases hpp : ∃ p : ℕ, p.Prime ∧ IsPGroup p A ∧ IsPGroup p B
  · obtain ⟨p, hp, hpA, hpB⟩ := hpp
    by_cases c1 : Nat.card A = p ∧ (∀ x y : B, x * y = y * x) ∧ ∀ x : B, x ^ p = 1
    · exact prime_elemAb A B p hp c1.1 c1.2.1 c1.2.2 hB1
    by_cases c2 : Nat.card B = p ∧ (∀ x y : A, x * y = y * x) ∧ ∀ x : A, x ^ p = 1
    · obtain ⟨G, iG, fG, hb, ha⟩ := prime_elemAb B A p hp c2.1 c2.2.1 c2.2.2 hA1
      exact ⟨G, iG, fG, ha, hb⟩
    · exact h1 A B hAB p hp hpA hpB hA1 hB1 c1 c2
  · exact h2 A B hAB hcop hpp

end OMA.R_mo_423065_R1_H2_R1
