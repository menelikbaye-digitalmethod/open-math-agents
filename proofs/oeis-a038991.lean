import OMAStatements.S_oeis_a038991
import Mathlib

namespace OMA_a038991
open AddSubgroup ArithmeticFunction
open AddSubgroup

variable {A : Type*} [AddCommGroup A]

theorem index_formula (H : AddSubgroup (A × ℤ)) :
    H.index = (H.comap (AddMonoidHom.inl A ℤ)).index * (H.map (AddMonoidHom.snd A ℤ)).index := by
  have hk : (AddMonoidHom.inl A ℤ).range = (AddMonoidHom.snd A ℤ).ker := by
    ext ⟨a, m⟩
    simp [AddMonoidHom.mem_range, AddSubgroup.mem_prod, eq_comm]
  rw [AddSubgroup.index_comap, AddSubgroup.index_map,
    AddMonoidHom.range_eq_top_of_surjective (AddMonoidHom.snd A ℤ) Prod.snd_surjective, AddSubgroup.index_top, mul_one, hk,
    ← AddSubgroup.relIndex_sup_left (K := H) (H := (AddMonoidHom.snd A ℤ).ker)]
  exact (AddSubgroup.relIndex_mul_index le_sup_left).symm

theorem zsub (S : AddSubgroup ℤ) (e : ℕ) (h : S.index = e) :
    S = AddSubgroup.zmultiples (e : ℤ) := by
  obtain ⟨g, rfl⟩ := Int.subgroup_cyclic S
  rw [← AddSubgroup.zmultiples_eq_closure, Int.index_zmultiples] at h
  rw [← AddSubgroup.zmultiples_eq_closure, ← h, Int.zmultiples_natAbs]

theorem le_of (H' : AddSubgroup A) (e : ℤ) (H1 H2 : AddSubgroup (A × ℤ))
    (h1 : H1.comap (AddMonoidHom.inl A ℤ) = H')
    (h1' : H1.map (AddMonoidHom.snd A ℤ) = AddSubgroup.zmultiples e)
    (h2 : H2.comap (AddMonoidHom.inl A ℤ) = H') {v : A}
    (hv1 : (v, e) ∈ H1) (hv2 : (v, e) ∈ H2) : H1 ≤ H2 := by
  rintro ⟨a, m⟩ ham
  have hm : m ∈ AddSubgroup.zmultiples e := by
    rw [← h1']; exact ⟨(a, m), ham, rfl⟩
  obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hm
  have h3 : (a - j • v, (0 : ℤ)) ∈ H1 := by
    have := H1.sub_mem ham (H1.zsmul_mem hv1 j)
    simpa using this
  have h4 : a - j • v ∈ H' := by rw [← h1]; exact h3
  have h5 : (a - j • v, (0 : ℤ)) ∈ H2 := by rw [← h2] at h4; exact h4
  have := H2.add_mem h5 (H2.zsmul_mem hv2 j)
  simpa using this

theorem card_S (H' : AddSubgroup A) (e : ℤ) (he : e ≠ 0) :
    Nat.card {H : AddSubgroup (A × ℤ) // H.comap (AddMonoidHom.inl A ℤ) = H' ∧
      H.map (AddMonoidHom.snd A ℤ) = AddSubgroup.zmultiples e} = H'.index := by
  have ex : ∀ H : {H : AddSubgroup (A × ℤ) // H.comap (AddMonoidHom.inl A ℤ) = H' ∧
      H.map (AddMonoidHom.snd A ℤ) = AddSubgroup.zmultiples e}, ∃ v : A, (v, e) ∈ H.1 := by
    rintro ⟨H, h1, h2⟩
    have : e ∈ H.map (AddMonoidHom.snd A ℤ) := by
      rw [h2]; exact AddSubgroup.mem_zmultiples e
    obtain ⟨⟨v, m⟩, hx, rfl⟩ := this
    exact ⟨v, hx⟩
  have key : ∀ (H : AddSubgroup (A × ℤ)), H.comap (AddMonoidHom.inl A ℤ) = H' →
      ∀ v w : A, (v, e) ∈ H → (w, e) ∈ H → -v + w ∈ H' := by
    intro H h1 v w hv hw
    rw [← h1]
    have := H.sub_mem hw hv
    show ((-v + w, (0 : ℤ)) : A × ℤ) ∈ H
    simpa [sub_eq_neg_add] using this
  unfold AddSubgroup.index
  refine Nat.card_congr (Equiv.ofBijective
    (fun H => (QuotientAddGroup.mk (ex H).choose : A ⧸ H')) ⟨?_, ?_⟩)
  · rintro ⟨H1, h1, h1'⟩ ⟨H2, h2, h2'⟩ h
    have hv1 := (ex ⟨H1, h1, h1'⟩).choose_spec
    have hv2 := (ex ⟨H2, h2, h2'⟩).choose_spec
    set v1 := (ex ⟨H1, h1, h1'⟩).choose
    set v2 := (ex ⟨H2, h2, h2'⟩).choose
    have h' : -v1 + v2 ∈ H' := QuotientAddGroup.eq.mp h
    have hv21 : (v2, e) ∈ H1 := by
      have h5 : ((-v1 + v2, (0 : ℤ)) : A × ℤ) ∈ H1 := by rw [← h1] at h'; exact h'
      have := H1.add_mem hv1 h5
      simpa using this
    exact Subtype.ext (le_antisymm (le_of H' e H1 H2 h1 h1' h2 hv21 hv2)
      (le_of H' e H2 H1 h2 h2' h1 hv2 hv21))
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H v =>
      have hc : (H'.prod ⊥ ⊔ AddSubgroup.zmultiples ((v, e) : A × ℤ)).comap
          (AddMonoidHom.inl A ℤ) = H' := by
        ext a
        constructor
        · intro h
          have h : ((a, (0 : ℤ)) : A × ℤ) ∈ H'.prod ⊥ ⊔ AddSubgroup.zmultiples ((v, e) : A × ℤ) := h
          rw [AddSubgroup.mem_sup] at h
          obtain ⟨⟨y1, y2⟩, hy, z, hz, hyz⟩ := h
          obtain ⟨j, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
          rw [AddSubgroup.mem_prod] at hy
          obtain ⟨hy1, hy2⟩ := hy
          rw [AddSubgroup.mem_bot] at hy2
          simp only at hy1 hy2
          subst hy2
          simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk.injEq, zero_add, smul_eq_mul,
            mul_eq_zero] at hyz
          obtain ⟨h6, h7⟩ := hyz
          have hj : j = 0 := h7.resolve_right he
          subst hj
          rw [zero_smul, add_zero] at h6
          exact h6 ▸ hy1
        · intro h
          exact AddSubgroup.mem_sup_left (AddSubgroup.mem_prod.2 ⟨h, rfl⟩)
      have hm : (H'.prod ⊥ ⊔ AddSubgroup.zmultiples ((v, e) : A × ℤ)).map
          (AddMonoidHom.snd A ℤ) = AddSubgroup.zmultiples e := by
        apply le_antisymm
        · rw [AddSubgroup.map_le_iff_le_comap]
          refine sup_le ?_ ?_
          · rintro ⟨y1, y2⟩ hy
            rw [AddSubgroup.mem_prod] at hy
            have : y2 = 0 := hy.2
            subst this
            exact zero_mem (AddSubgroup.zmultiples e)
          · apply AddSubgroup.zmultiples_le_of_mem
            exact AddSubgroup.mem_zmultiples e
        · apply AddSubgroup.zmultiples_le_of_mem
          exact ⟨(v, e), AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _), rfl⟩
      refine ⟨⟨_, hc, hm⟩, ?_⟩
      have hw := (ex ⟨_, hc, hm⟩).choose_spec
      apply QuotientAddGroup.eq.mpr
      exact key _ hc _ _ hw (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))


theorem step (hfin : ∀ d : ℕ, 0 < d → Finite {H : AddSubgroup A // H.index = d})
    (n : ℕ) (hn : 0 < n) :
    Finite {H : AddSubgroup (A × ℤ) // H.index = n} ∧
    Nat.card {H : AddSubgroup (A × ℤ) // H.index = n} =
      ∑ d ∈ n.divisors, d * Nat.card {H : AddSubgroup A // H.index = d} := by
  let E : {H : AddSubgroup (A × ℤ) // H.index = n} ≃
      Σ d : n.divisors, Σ H' : {H' : AddSubgroup A // H'.index = (d : ℕ)},
        {H : AddSubgroup (A × ℤ) // H.comap (AddMonoidHom.inl A ℤ) = H'.1 ∧
          H.map (AddMonoidHom.snd A ℤ) = AddSubgroup.zmultiples (((n / (d : ℕ) : ℕ)) : ℤ)} :=
    { toFun := fun H => ⟨⟨(H.1.comap (AddMonoidHom.inl A ℤ)).index, by
          rw [Nat.mem_divisors]
          exact ⟨⟨_, H.2.symm.trans (index_formula H.1)⟩, hn.ne'⟩⟩,
        ⟨H.1.comap (AddMonoidHom.inl A ℤ), rfl⟩, ⟨H.1, rfl, by
          have h := index_formula H.1
          rw [H.2] at h
          apply zsub
          have hc : 0 < (H.1.comap (AddMonoidHom.inl A ℤ)).index := by
            rcases Nat.eq_zero_or_pos (H.1.comap (AddMonoidHom.inl A ℤ)).index with h0 | h0
            · rw [h0, zero_mul] at h; omega
            · exact h0
          exact (Nat.div_eq_of_eq_mul_right hc h).symm⟩⟩
      invFun := fun x => ⟨x.2.2.1, by
          have hd := Nat.dvd_of_mem_divisors x.1.2
          rw [index_formula, x.2.2.2.1, x.2.2.2.2, x.2.1.2, Int.index_zmultiples,
            Int.natAbs_natCast, Nat.mul_div_cancel' hd]⟩
      left_inv := fun H => rfl
      right_inv := by
        rintro ⟨⟨d, hd⟩, ⟨H', hH'⟩, ⟨H, h1, h2⟩⟩
        simp only at hH' h1 h2
        subst hH'
        subst h1
        rfl }
  have hS : ∀ (d : n.divisors) (H' : {H' : AddSubgroup A // H'.index = (d : ℕ)}),
      Nat.card {H : AddSubgroup (A × ℤ) // H.comap (AddMonoidHom.inl A ℤ) = H'.1 ∧
          H.map (AddMonoidHom.snd A ℤ) = AddSubgroup.zmultiples (((n / (d : ℕ) : ℕ)) : ℤ)}
        = (d : ℕ) := by
    intro d H'
    rw [card_S, H'.2]
    have hd := Nat.dvd_of_mem_divisors d.2
    have : 0 < n / (d : ℕ) := Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_dvd_of_pos hd hn)
    exact_mod_cast this.ne'
  have hdpos : ∀ d : n.divisors, 0 < (d : ℕ) := fun d =>
    Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors d.2) hn
  have : ∀ d : n.divisors, Finite {H' : AddSubgroup A // H'.index = (d : ℕ)} := fun d =>
    hfin d (hdpos d)
  have : ∀ (d : n.divisors) (H' : {H' : AddSubgroup A // H'.index = (d : ℕ)}),
      Finite {H : AddSubgroup (A × ℤ) // H.comap (AddMonoidHom.inl A ℤ) = H'.1 ∧
          H.map (AddMonoidHom.snd A ℤ) = AddSubgroup.zmultiples (((n / (d : ℕ) : ℕ)) : ℤ)} :=
    fun d H' => Nat.finite_of_card_ne_zero (by rw [hS]; exact (hdpos d).ne')
  refine ⟨Finite.of_equiv _ E.symm, ?_⟩
  rw [Nat.card_congr E, Nat.card_sigma, ← Finset.sum_coe_sort n.divisors
    (fun d => d * Nat.card {H : AddSubgroup A // H.index = d})]
  refine Finset.sum_congr rfl fun d _ => ?_
  have := Fintype.ofFinite {H' : AddSubgroup A // H'.index = (d : ℕ)}
  rw [Nat.card_sigma, Finset.sum_congr rfl (fun H' _ => hS d H'), Finset.sum_const,
    Finset.card_univ, Nat.card_eq_fintype_card, smul_eq_mul, mul_comm]

theorem base (n : ℕ) :
    Finite {H : AddSubgroup Unit // H.index = n} ∧
    Nat.card {H : AddSubgroup Unit // H.index = n} = if n = 1 then 1 else 0 := by
  have h1 : ∀ H : AddSubgroup Unit, H.index = 1 := by
    intro H
    rw [AddSubgroup.index_eq_one]
    ext x
    exact ⟨fun _ => trivial, fun _ => (Subsingleton.elim 0 x) ▸ H.zero_mem⟩
  have : Subsingleton {H : AddSubgroup Unit // H.index = n} :=
    ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
  refine ⟨inferInstance, ?_⟩
  split_ifs with h
  · subst h
    have : Nonempty {H : AddSubgroup Unit // H.index = 1} := ⟨⟨⊤, h1 _⟩⟩
    exact Nat.card_of_subsingleton ⟨⊤, h1 _⟩
  · have : IsEmpty {H : AddSubgroup Unit // H.index = n} := ⟨fun H => h (H.2.symm.trans (h1 _))⟩
    exact Nat.card_of_isEmpty

def e4 : (Fin 4 → ℤ) ≃+ ((((Unit × ℤ) × ℤ) × ℤ) × ℤ) where
  toFun f := ((((Unit.unit, f 0), f 1), f 2), f 3)
  invFun p := ![p.1.1.1.2, p.1.1.2, p.1.2, p.2]
  left_inv f := by ext i; fin_cases i <;> rfl
  right_inv p := rfl
  map_add' f g := rfl

theorem transfer {B C : Type*} [AddCommGroup B] [AddCommGroup C] (e : B ≃+ C) (n : ℕ) :
    Nat.card {H : AddSubgroup B // H.index = n} = Nat.card {H : AddSubgroup C // H.index = n} :=
  Nat.card_congr (Equiv.subtypeEquiv e.mapAddSubgroup.toEquiv (fun H => by
    show H.index = n ↔ (H.map (e : B →+ C)).index = n
    rw [AddSubgroup.index_map_equiv]))

open ArithmeticFunction in
theorem count4 (n : ℕ) (hn : 0 < n) :
    Nat.card {H : AddSubgroup (Fin 4 → ℤ) // H.index = n} =
      (zeta * pmul ArithmeticFunction.id (zeta * pmul ArithmeticFunction.id
        (zeta * pmul ArithmeticFunction.id (zeta * pmul ArithmeticFunction.id 1)))) n := by
  have conv : ∀ {B : Type} [AddCommGroup B] (F : ArithmeticFunction ℕ),
      (∀ d : ℕ, 0 < d → Finite {H : AddSubgroup B // H.index = d} ∧
        Nat.card {H : AddSubgroup B // H.index = d} = F d) →
      (∀ d : ℕ, 0 < d → Finite {H : AddSubgroup (B × ℤ) // H.index = d} ∧
        Nat.card {H : AddSubgroup (B × ℤ) // H.index = d} =
          (zeta * pmul ArithmeticFunction.id F) d) := by
    intro B _ F h d hd
    obtain ⟨h1, h2⟩ := step (fun d hd => (h d hd).1) d hd
    refine ⟨h1, ?_⟩
    rw [h2, zeta_mul_apply]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [pmul_apply, id_apply, (h x (Nat.pos_of_mem_divisors hx)).2]
  have h0 : ∀ d : ℕ, 0 < d → Finite {H : AddSubgroup Unit // H.index = d} ∧
        Nat.card {H : AddSubgroup Unit // H.index = d} = (1 : ArithmeticFunction ℕ) d := by
    intro d _
    refine ⟨(base d).1, ?_⟩
    rw [(base d).2, one_apply]
  rw [transfer e4 n]
  exact (conv _ (conv _ (conv _ (conv _ h0))) n hn).2


theorem pmul_id_mul (f g : ArithmeticFunction ℕ) :
    pmul ArithmeticFunction.id (f * g) =
      pmul ArithmeticFunction.id f * pmul ArithmeticFunction.id g := by
  ext n
  simp only [pmul_apply, mul_apply, id_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← (Nat.mem_divisorsAntidiagonal.1 hx).1]
  ring

theorem pmul_id_one : pmul ArithmeticFunction.id (1 : ArithmeticFunction ℕ) = 1 := by
  ext n
  simp only [pmul_apply, id_apply, one_apply]
  split_ifs with h
  · simp [h]
  · simp

theorem pmul_id_zeta : pmul ArithmeticFunction.id zeta = ArithmeticFunction.id := by
  ext n
  simp only [pmul_apply, id_apply, zeta_apply]
  split_ifs with h
  · simp [h]
  · simp

theorem pmul_id_id : pmul ArithmeticFunction.id ArithmeticFunction.id = pow 2 := by
  ext n
  simp [pmul_apply, id_apply, pow_apply, sq]

theorem pmul_id_pow2 : pmul ArithmeticFunction.id (pow 2) = pow 3 := by
  ext n
  simp [pmul_apply, id_apply, pow_apply]
  ring

theorem G4 : (zeta * pmul ArithmeticFunction.id (zeta * pmul ArithmeticFunction.id
        (zeta * pmul ArithmeticFunction.id (zeta * pmul ArithmeticFunction.id 1)))) =
    zeta * (ArithmeticFunction.id * (pow 2 * pow 3)) := by
  simp only [pmul_id_mul, pmul_id_one, pmul_id_zeta, pmul_id_id, pmul_id_pow2, mul_one]

theorem L3 (n : ℕ) (hn : 0 < n) :
    (zeta * (ArithmeticFunction.id * (pow 2 * pow 3))) n =
      ∑ t ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun t : ℕ × ℕ × ℕ => 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 * t.2.1 * t.2.2 ∣ n)),
        t.1 * t.2.1 ^ 2 * t.2.2 ^ 3 := by
  rw [zeta_mul_apply]
  simp only [mul_apply, id_apply, pow_apply, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => (x.1.2.1, x.2.1, x.2.2))
    (fun t => ⟨⟨t.1 * t.2.1 * t.2.2, (t.1, t.2.1 * t.2.2)⟩, (t.2.1, t.2.2)⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨⟨d, ⟨k, r⟩⟩, ⟨l, m⟩⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨⟨⟨hd, _⟩, hkr, hd0⟩, hlm, hr0⟩ := hx
    subst hlm
    subst hkr
    have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hd0)
    have hl : 0 < l := Nat.pos_of_ne_zero (by rintro rfl; simp at hr0)
    have hm : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hr0)
    have h1 : k ≤ n := Nat.le_of_dvd hn (dvd_trans ⟨l * m, rfl⟩ hd)
    have h2 : l ≤ n := Nat.le_of_dvd hn (dvd_trans ⟨k * m, by ring⟩ hd)
    have h3 : m ≤ n := Nat.le_of_dvd hn (dvd_trans ⟨k * l, by ring⟩ hd)
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega, by omega⟩, hk, hl, hm, ?_⟩
    rw [mul_assoc]; exact hd
  · rintro ⟨k, l, m⟩ ht
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at ht
    obtain ⟨_, hk, hl, hm, hd⟩ := ht
    simp only [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisorsAntidiagonal]
    refine ⟨⟨⟨hd, hn.ne'⟩, by ring, ?_⟩, trivial, ?_⟩
    · positivity
    · positivity
  · rintro ⟨⟨d, ⟨k, r⟩⟩, ⟨l, m⟩⟩ hx
    simp only [Finset.mem_sigma, Nat.mem_divisors, Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨⟨⟨hd, _⟩, hkr, hd0⟩, hlm, hr0⟩ := hx
    subst hlm
    subst hkr
    simp [mul_assoc]
  · rintro ⟨k, l, m⟩ ht
    rfl
  · rintro ⟨⟨d, ⟨k, r⟩⟩, ⟨l, m⟩⟩ hx
    simp
    ring

open PowerSeries in
theorem inv_geom (N : ℕ) (hN : 0 < N) :
    (1 - (PowerSeries.X : PowerSeries ℚ) ^ N)⁻¹ =
      PowerSeries.mk (fun j => if N ∣ j then (1 : ℚ) else 0) := by
  symm
  rw [PowerSeries.eq_inv_iff_mul_eq_one]
  · ext j
    rw [mul_sub, mul_one, map_sub, coeff_mk, coeff_mul_X_pow', coeff_one]
    by_cases hj : j = 0
    · subst hj
      simp [hN.ne']
    · rw [if_neg hj]
      by_cases hle : N ≤ j
      · have : N ∣ j - N ↔ N ∣ j := by
          constructor
          · intro h
            have := Nat.dvd_add h (dvd_refl N)
            rwa [Nat.sub_add_cancel hle] at this
          · intro h
            exact Nat.dvd_sub h (dvd_refl N)
        simp [hle, this]
      · have : ¬ N ∣ j := fun h => hle (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) h)
        simp [hle, this]
  · simp [hN.ne']

open PowerSeries in
theorem coeff_term (c : ℚ) (N n : ℕ) (hN : 0 < N) :
    coeff n (PowerSeries.C c * PowerSeries.X ^ N * (1 - PowerSeries.X ^ N)⁻¹ : PowerSeries ℚ) =
      if 0 < n ∧ N ∣ n then c else 0 := by
  rw [inv_geom N hN, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases hle : N ≤ n
  · have : N ∣ n - N ↔ N ∣ n := by
      constructor
      · intro h
        have := Nat.dvd_add h (dvd_refl N)
        rwa [Nat.sub_add_cancel hle] at this
      · intro h
        exact Nat.dvd_sub h (dvd_refl N)
    have hn : 0 < n := lt_of_lt_of_le hN hle
    simp [hle, this, hn]
  · have : ¬ (0 < n ∧ N ∣ n) := fun h => hle (Nat.le_of_dvd h.1 h.2)
    simp [hle, this]


theorem a_eq (n : ℕ) (hn : 0 < n) :
    OMA.S_oeis_a038991.a n =
      ∑ t ∈ ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
        (fun t : ℕ × ℕ × ℕ => 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 * t.2.1 * t.2.2 ∣ n)),
        t.1 * t.2.1 ^ 2 * t.2.2 ^ 3 := by
  unfold OMA.S_oeis_a038991.a
  rw [count4 n hn, G4, L3 n hn]

end OMA_a038991

open PowerSeries PowerSeries.WithPiTopology in
theorem OMA.solution : type_of% @OMA.S_oeis_a038991.main := by
  rw [PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff]
  intro n
  have hpos : ∀ t : ℕ+ × ℕ+ × ℕ+, 0 < (t.1 : ℕ) * (t.2.1 : ℕ) * (t.2.2 : ℕ) := fun t =>
    Nat.mul_pos (Nat.mul_pos t.1.pos t.2.1.pos) t.2.2.pos
  simp_rw [fun t : ℕ+ × ℕ+ × ℕ+ => OMA_a038991.coeff_term
    ((t.1 : ℚ) * (t.2.1 : ℚ) ^ 2 * (t.2.2 : ℚ) ^ 3) _ n (hpos t)]
  rw [PowerSeries.coeff_mk]
  by_cases hn : n = 0
  · subst hn
    simp only [lt_irrefl, false_and, if_false, if_true]
    exact hasSum_zero
  · have hn' : 0 < n := Nat.pos_of_ne_zero hn
    rw [if_neg hn]
    let f : ℕ × ℕ × ℕ → ℚ := fun t =>
      if 0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 * t.2.1 * t.2.2 ∣ n then
        (t.1 : ℚ) * (t.2.1 : ℚ) ^ 2 * (t.2.2 : ℚ) ^ 3 else 0
    let g : ℕ+ × ℕ+ × ℕ+ → ℕ × ℕ × ℕ := fun t => ((t.1 : ℕ), (t.2.1 : ℕ), (t.2.2 : ℕ))
    have hg : Function.Injective g := by
      rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
      simp only [g, Prod.mk.injEq, PNat.coe_inj] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
    have hfg : (fun t : ℕ+ × ℕ+ × ℕ+ =>
        if 0 < n ∧ (t.1 : ℕ) * (t.2.1 : ℕ) * (t.2.2 : ℕ) ∣ n then
          (t.1 : ℚ) * (t.2.1 : ℚ) ^ 2 * (t.2.2 : ℚ) ^ 3 else 0) = f ∘ g := by
      funext t
      simp [f, g, hn']
    rw [hfg, hg.hasSum_iff]
    · have hs : HasSum f (∑ b ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
          Finset.range (n + 1)).filter (fun t : ℕ × ℕ × ℕ =>
            0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 * t.2.1 * t.2.2 ∣ n), f b) :=
        hasSum_sum_of_ne_finset_zero (by
          rintro ⟨k, l, m⟩ hb
          simp only [f]
          rw [if_neg]
          rintro ⟨hk, hl, hm, hd⟩
          apply hb
          have h1 : k ≤ n := Nat.le_of_dvd hn' (dvd_trans ⟨l * m, by ring⟩ hd)
          have h2 : l ≤ n := Nat.le_of_dvd hn' (dvd_trans ⟨k * m, by ring⟩ hd)
          have h3 : m ≤ n := Nat.le_of_dvd hn' (dvd_trans ⟨k * l, by ring⟩ hd)
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
          exact ⟨⟨by omega, by omega, by omega⟩, hk, hl, hm, hd⟩)
      have key : ((OMA.S_oeis_a038991.a n : ℕ) : ℚ) =
          ∑ b ∈ (Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
          Finset.range (n + 1)).filter (fun t : ℕ × ℕ × ℕ =>
            0 < t.1 ∧ 0 < t.2.1 ∧ 0 < t.2.2 ∧ t.1 * t.2.1 * t.2.2 ∣ n), f b := by
        rw [OMA_a038991.a_eq n hn', Nat.cast_sum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_filter] at ht
        simp only [f]
        rw [if_pos ht.2]
        push_cast
        ring
      rw [key]
      exact hs
    · rintro ⟨k, l, m⟩ hx
      simp only [f]
      rw [if_neg]
      rintro ⟨hk, hl, hm, _⟩
      exact hx ⟨(⟨k, hk⟩, ⟨l, hl⟩, ⟨m, hm⟩), rfl⟩
