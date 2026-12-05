import OMAStatements.S_mo_158934
import Mathlib

namespace MO158934

/-- The dyadic rationals, inside the multiplicative copy of the rationals. -/
def Dy : Subgroup (Multiplicative ℚ) where
  carrier := {x | ∃ k : ℕ, ∃ a : ℤ, Multiplicative.toAdd x = (a : ℚ) / 2 ^ k}
  mul_mem' := by
    rintro x y ⟨k, a, hx⟩ ⟨l, b, hy⟩
    refine ⟨k + l, a * 2 ^ l + b * 2 ^ k, ?_⟩
    simp only [toAdd_mul, hx, hy]
    push_cast
    field_simp
    ring
  one_mem' := ⟨0, 0, by simp⟩
  inv_mem' := by
    rintro x ⟨k, a, hx⟩
    refine ⟨k, -a, ?_⟩
    simp only [toAdd_inv, hx]
    push_cast
    ring

abbrev G := ↥Dy

def v (g : G) : ℚ := Multiplicative.toAdd (g : Multiplicative ℚ)

lemma v_mul (g h : G) : v (g * h) = v g + v h := rfl

lemma v_one : v 1 = 0 := rfl

lemma v_pow (g : G) (n : ℕ) : v (g ^ n) = n * v g := by
  simp [v, ← nsmul_eq_mul]

lemma v_zpow (g : G) (n : ℤ) : v (g ^ n) = n * v g := by
  simp [v, ← zsmul_eq_mul]

lemma v_inv (g : G) : v g⁻¹ = - v g := by
  show Multiplicative.toAdd ((g : Multiplicative ℚ)⁻¹) = _
  rw [toAdd_inv]
  rfl

lemma v_inj {g h : G} (e : v g = v h) : g = h := by
  apply Subtype.ext
  exact e

lemma v_mem (g : G) : ∃ k : ℕ, ∃ a : ℤ, v g = (a : ℚ) / 2 ^ k := g.2

def mk (q : ℚ) (hq : ∃ k : ℕ, ∃ a : ℤ, q = (a : ℚ) / 2 ^ k) : G :=
  ⟨Multiplicative.ofAdd q, hq⟩

lemma v_mk (q : ℚ) (hq) : v (mk q hq) = q := rfl

def mkInt (n : ℤ) : G := mk n ⟨0, n, by simp⟩

lemma v_mkInt (n : ℤ) : v (mkInt n) = n := rfl

lemma half (g : G) (e : ℕ) : ∃ h : G, h ^ (2 ^ e) = g := by
  obtain ⟨k, a, hk⟩ := v_mem g
  refine ⟨mk (v g / 2 ^ e) ⟨k + e, a, by rw [hk, pow_add]; field_simp⟩, ?_⟩
  apply v_inj
  rw [v_pow, v_mk]
  push_cast
  field_simp

/-- The subgroup of p-th powers. -/
def P (p : ℕ) : Subgroup G := (powMonoidHom p : G →* G).range

lemma pow_injective {p : ℕ} (hp : p ≠ 0) : Function.Injective (powMonoidHom p : G →* G) := by
  intro x y hxy
  apply v_inj
  have := congrArg v hxy
  simp only [powMonoidHom_apply, v_pow] at this
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  exact mul_left_cancel₀ hp' this

lemma P_iso {p : ℕ} (hp : p ≠ 0) : Nonempty (G ≃* P p) := ⟨MonoidHom.ofInjective (pow_injective hp)⟩

lemma P_index_le {p : ℕ} (hp : Odd p) : Finite (G ⧸ P p) ∧ (P p).index ≤ p := by
  have hp0 : 0 < p := hp.pos
  let f : Fin p → G ⧸ P p := fun i => ((mkInt (i : ℕ) : G) : G ⧸ P p)
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨k, a, hk⟩ := v_mem g
    have hc : IsCoprime ((2 : ℤ) ^ k) (p : ℤ) := by
      apply IsCoprime.pow_left
      have : IsCoprime ((2 : ℕ) : ℤ) (p : ℤ) := Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hp)
      exact_mod_cast this
    obtain ⟨u, w, huw⟩ := hc
    set n0 : ℤ := a * u with hn0
    have hr0 : 0 ≤ n0 % (p : ℤ) := Int.emod_nonneg _ (by exact_mod_cast hp0.ne')
    have hr1 : n0 % (p : ℤ) < p := Int.emod_lt_of_pos _ (by exact_mod_cast hp0)
    refine ⟨⟨(n0 % (p : ℤ)).toNat, by omega⟩, ?_⟩
    simp only [f]
    rw [QuotientGroup.eq]
    -- (mkInt r)⁻¹ * g = h ^ p
    let y : G := mk (a * w / 2 ^ k + (n0 / (p : ℤ) : ℤ))
      ⟨k, a * w + (n0 / (p : ℤ)) * 2 ^ k, by push_cast; field_simp⟩
    refine ⟨y, ?_⟩
    apply v_inj
    simp only [powMonoidHom_apply, v_pow, v_mul, v_mk, y]
    have hinv : v (mkInt ((n0 % (p : ℤ)).toNat : ℕ))⁻¹ = - ((n0 % (p : ℤ) : ℤ) : ℚ) := by
      rw [v_inv, v_mkInt]
      have h' : (((n0 % (p : ℤ)).toNat : ℕ) : ℚ) = ((n0 % (p : ℤ) : ℤ) : ℚ) := by
        exact_mod_cast Int.toNat_of_nonneg hr0
      push_cast
      rw [h']
    rw [hinv, hk]
    have hdiv : (n0 % (p : ℤ) : ℤ) = n0 - p * (n0 / (p : ℤ)) := by
      rw [Int.emod_def]
    rw [hdiv]
    have h2k : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    have huw' : (u : ℚ) * 2 ^ k + w * p = 1 := by exact_mod_cast huw
    rw [hn0]
    push_cast
    field_simp
    linear_combination (a : ℚ) * huw'
  have hfin : Finite (G ⧸ P p) := Finite.of_surjective f hf
  refine ⟨hfin, ?_⟩
  have := Nat.card_le_card_of_surjective f hf
  simpa [Subgroup.index] using this

lemma key (H : Subgroup G) (hH : H.FiniteIndex) : Nonempty (G ≃* H) := by
  have hm : H.index ≠ 0 := hH.index_ne_zero
  obtain ⟨e, p, hp, hep⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have hle : P p ≤ H := by
    rintro _ ⟨g, rfl⟩
    obtain ⟨h, rfl⟩ := half g e
    have := Subgroup.pow_index_mem H h
    rw [hep, pow_mul] at this
    simpa [← pow_mul] using this
  obtain ⟨hfin, hidx⟩ := P_index_le hp
  have hne : (P p).index ≠ 0 := Subgroup.index_ne_zero_of_finite
  have hdvd := Subgroup.index_dvd_of_le hle
  have h1 : H.index ≤ (P p).index := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  have h2 : p ≤ H.index := by
    rw [hep]; exact Nat.le_mul_of_pos_left p (by positivity)
  have heq : (P p).index = H.index := by omega
  have hrel := Subgroup.relIndex_mul_index hle
  rw [heq] at hrel
  have h3 : (P p).relIndex H = 1 := by
    have := (mul_eq_right₀ hm).mp hrel
    exact this
  have hHP : H ≤ P p := Subgroup.relIndex_eq_one.mp h3
  have : P p = H := le_antisymm hle hHP
  obtain ⟨φ⟩ := P_iso hp.pos.ne'
  exact ⟨φ.trans (MulEquiv.subgroupCongr this)⟩


lemma mkInt_one_ne : mkInt 1 ≠ 1 := by
  intro h
  have := congrArg v h
  rw [v_mkInt, v_one] at this
  norm_num at this

lemma G_infinite : Infinite G := by
  refine Infinite.of_injective (fun n : ℕ => mkInt n) ?_
  intro m n h
  have := congrArg v h
  simp only [v_mkInt] at this
  exact_mod_cast this

lemma mem_P {p : ℕ} (hp : Odd p) {c : ℤ} (h : mkInt c ∈ P p) : (p : ℤ) ∣ c := by
  obtain ⟨g, hg⟩ := h
  obtain ⟨k, a, hk⟩ := v_mem g
  have := congrArg v hg
  rw [powMonoidHom_apply, v_pow, v_mkInt, hk] at this
  have h2k : ((2 : ℚ) ^ k) ≠ 0 := by positivity
  have e1 : (p : ℚ) * a = c * 2 ^ k := by
    field_simp at this
    linarith
  have e2 : (p : ℤ) * a = c * 2 ^ k := by exact_mod_cast e1
  have hc : IsCoprime (p : ℤ) ((2 : ℤ) ^ k) := by
    apply IsCoprime.pow_right
    have : IsCoprime ((2 : ℕ) : ℤ) (p : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr (Nat.coprime_two_left.mpr hp)
    exact_mod_cast this.symm
  exact hc.dvd_of_dvd_mul_right ⟨a, e2.symm⟩

lemma pow_mem_P (p : ℕ) (g : G) : g ^ p ∈ P p := ⟨g, rfl⟩

lemma P_finiteIndex {p : ℕ} (hp : Odd p) : (P p).FiniteIndex := by
  obtain ⟨hfin, -⟩ := P_index_le hp
  exact ⟨Subgroup.index_ne_zero_of_finite⟩

lemma P_infinite {p : ℕ} (hp : Odd p) : Infinite (P p) := by
  obtain ⟨φ⟩ := P_iso hp.pos.ne'
  haveI := G_infinite
  exact Infinite.of_injective φ φ.injective

lemma not_free (ι : Type) (f : G ≃* Multiplicative (ι →₀ ℤ)) : False := by
  set x : ι →₀ ℤ := Multiplicative.toAdd (f (mkInt 1)) with hx
  have hx0 : x ≠ 0 := by
    intro h0
    apply mkInt_one_ne
    apply f.injective
    rw [map_one]
    exact congrArg Multiplicative.ofAdd h0
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 (Finsupp.ext hc)
  set k := (x i).natAbs
  obtain ⟨h, hh⟩ := half (mkInt 1) k
  have e1 : x = (2 ^ k : ℕ) • Multiplicative.toAdd (f h) := by
    rw [hx, ← hh, map_pow, toAdd_pow]
  have e2 : x i = 2 ^ k * (Multiplicative.toAdd (f h)) i := by
    rw [e1, Finsupp.smul_apply, nsmul_eq_mul]
    push_cast
    ring
  have hd : (2 ^ k : ℕ) ∣ (x i).natAbs := by
    rw [e2, Int.natAbs_mul]
    apply Dvd.dvd.mul_right
    simp [Int.natAbs_pow]
  have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hd
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  omega

lemma not_atMost (X : Type) [Group X] (f : G ≃* X)
    (hX : OMA.S_mo_158934.AtMostOneProperInfiniteFiniteIndex X) : False := by
  let L : ℕ → Subgroup X := fun p => (P p).comap f.symm.toMonoidHom
  have hsurj : Function.Surjective f.symm.toMonoidHom := f.symm.surjective
  have hne : ∀ p, Odd p → 3 ≤ p → L p ≠ ⊤ := by
    intro p hp h3 htop
    have hm : f (mkInt 1) ∈ L p := by rw [htop]; exact Subgroup.mem_top _
    have : mkInt 1 ∈ P p := by simpa [L] using hm
    have hd := mem_P hp this
    have : (p : ℤ) ≤ 1 := Int.le_of_dvd one_pos hd
    omega
  have hfi : ∀ p, Odd p → (L p).FiniteIndex := by
    intro p hp
    haveI := P_finiteIndex hp
    refine ⟨?_⟩
    rw [Subgroup.index_comap_of_surjective _ hsurj]
    exact Subgroup.FiniteIndex.index_ne_zero
  have hinf : ∀ p, Odd p → Infinite (L p) := by
    intro p hp
    haveI := P_infinite hp
    refine Infinite.of_injective (fun g : P p => (⟨f g, by simp [L]⟩ : L p)) ?_
    intro a b hab
    apply Subtype.ext
    apply f.injective
    exact congrArg Subtype.val hab
  have h3 : Odd 3 := by decide
  have h5 : Odd 5 := by decide
  have heq := hX (L 3) (L 5) (hne 3 h3 le_rfl) (hne 5 h5 (by norm_num)) (hfi 3 h3) (hfi 5 h5)
    (hinf 3 h3) (hinf 5 h5)
  have hPP : P 3 = P 5 := Subgroup.comap_injective hsurj heq
  have hm : mkInt 3 ∈ P 3 := by
    have : mkInt 3 = (mkInt 1) ^ 3 := by
      apply v_inj
      rw [v_pow, v_mkInt, v_mkInt]
      norm_num
    rw [this]
    exact pow_mem_P 3 _
  rw [hPP] at hm
  have := mem_P h5 hm
  omega

lemma common (z y : G) (hz : z ≠ 1) (hy : y ≠ 1) : ∃ a b : ℤ, z ^ a = y ^ b ∧ z ^ a ≠ 1 := by
  obtain ⟨k, a, hk⟩ := v_mem z
  obtain ⟨l, b, hl⟩ := v_mem y
  have ha : a ≠ 0 := by
    rintro rfl
    apply hz
    apply v_inj
    rw [hk, v_one]
    simp
  have hb : b ≠ 0 := by
    rintro rfl
    apply hy
    apply v_inj
    rw [hl, v_one]
    simp
  refine ⟨b * 2 ^ k, a * 2 ^ l, ?_, ?_⟩
  · apply v_inj
    rw [v_zpow, v_zpow, hk, hl]
    push_cast
    field_simp
  · intro h1
    have := congrArg v h1
    rw [v_zpow, hk, v_one] at this
    have h2k : ((2 : ℚ) ^ k) ≠ 0 := by positivity
    push_cast at this
    have : (b : ℚ) * a = 0 := by rw [← this]; field_simp
    have : b * a = 0 := by exact_mod_cast this
    rcases mul_eq_zero.mp this with h | h
    · exact hb h
    · exact ha h

lemma single_factor (I : Type) (H : I → Type) [∀ i, Group (H i)] (e : G ≃* ((i : I) → H i)) :
    ∃ i0 : I, Nonempty (G ≃* H i0) := by
  classical
  obtain ⟨i0, hi0⟩ : ∃ i0, e (mkInt 1) i0 ≠ 1 := by
    by_contra hc
    push Not at hc
    apply mkInt_one_ne
    apply e.injective
    rw [map_one]
    funext i
    exact hc i
  have htriv : ∀ j, j ≠ i0 → ∀ h : H j, h = 1 := by
    intro j hj h
    by_contra hh
    set c := e (mkInt 1) i0
    set z := e.symm (Pi.mulSingle i0 c) with hz
    set y := e.symm (Pi.mulSingle j h) with hy
    have hz1 : z ≠ 1 := by
      intro h1
      apply hi0
      have := congrArg e h1
      rw [hz, MulEquiv.apply_symm_apply, map_one] at this
      have := congrFun this i0
      simpa using this
    have hy1 : y ≠ 1 := by
      intro h1
      apply hh
      have := congrArg e h1
      rw [hy, MulEquiv.apply_symm_apply, map_one] at this
      have := congrFun this j
      simpa using this
    obtain ⟨a, b, hab, hne⟩ := common z y hz1 hy1
    have e1 := congrFun (congrArg e hab) i0
    rw [map_zpow, map_zpow, hz, hy, MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply] at e1
    rw [Pi.pow_apply, Pi.pow_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hj.symm,
      one_zpow] at e1
    apply hne
    apply e.injective
    rw [map_zpow, map_one, hz, MulEquiv.apply_symm_apply]
    funext i
    rw [Pi.pow_apply]
    by_cases hi : i = i0
    · subst hi
      rw [Pi.mulSingle_eq_same]
      exact e1
    · rw [Pi.mulSingle_eq_of_ne hi, one_zpow]
      rfl
  refine ⟨i0, ⟨MulEquiv.ofBijective ((Pi.evalMonoidHom H i0).comp e.toMonoidHom) ⟨?_, ?_⟩⟩⟩
  · rw [injective_iff_map_eq_one]
    intro g hg
    apply e.injective
    rw [map_one]
    funext j
    by_cases hj : j = i0
    · subst hj
      exact hg
    · exact htriv j hj _
  · intro h
    refine ⟨e.symm (Pi.mulSingle i0 h), ?_⟩
    simp

end MO158934

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158934.main) := by
  intro hmain
  haveI := MO158934.G_infinite
  have hprop : OMA.S_mo_158934.FiniteIndexSubgroupsIsomorphic MO158934.G := by
    intro H K _ _ hH hK
    obtain ⟨a⟩ := MO158934.key H hH
    obtain ⟨b⟩ := MO158934.key K hK
    exact ⟨a.symm.trans b⟩
  obtain ⟨I, H, inst, hcls, ⟨e⟩⟩ := hmain MO158934.G MO158934.G_infinite hprop
  obtain ⟨i0, ⟨φ⟩⟩ := MO158934.single_factor I H e
  rcases hcls i0 with ⟨ι, ⟨ψ⟩⟩ | hat
  · exact MO158934.not_free ι (φ.trans ψ)
  · exact MO158934.not_atMost (H i0) φ hat
