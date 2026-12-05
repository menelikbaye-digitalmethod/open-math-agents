import OMAStatements.S_mo_341846

open CategoryTheory
open scoped BigOperators

namespace OMA.S_mo_341846

/-- Taking a power coprime to the permutation's order preserves every cycle length. -/
private theorem coprime_pow_isConj {α : Type*} [Fintype α] [DecidableEq α]
    (g : Equiv.Perm α) (i : ℕ) (h : i.Coprime (orderOf g)) :
    IsConj g (g ^ i) := by
  rw [Equiv.Perm.isConj_iff_cycleType_eq]
  induction g using Equiv.Perm.cycle_induction_on with
  | base_one => simp
  | base_cycles g hg =>
      have hp := hg.pow_iff.mpr h
      rw [hg.cycleType, hp.cycleType, Equiv.Perm.support_pow_coprime h]
  | induction_disjoint g k hd _ hg hk =>
      rw [hd.orderOf] at h
      rw [hd.commute.mul_pow, hd.cycleType_mul, (hd.pow_disjoint_pow i i).cycleType_mul,
        hg (h.of_dvd_right (Nat.dvd_lcm_left _ _)), hk (h.of_dvd_right (Nat.dvd_lcm_right _ _))]

private theorem char_eq_of_isConj {G : Type*} [Group G] (V : FDRep ℂ G)
    {g k : G} (h : IsConj g k) : V.character g = V.character k := by
  obtain ⟨a, rfl⟩ := isConj_iff.mp h
  exact (V.char_conj g a).symm

/-- The character sum over a cyclic subgroup is its order times the fixed-space dimension. -/
private theorem sum_char_powers {n : ℕ} (V : FDRep ℂ (Equiv.Perm (Fin n)))
    (g : Equiv.Perm (Fin n)) :
    ∑ i ∈ Finset.range (orderOf g), V.character (g ^ i) =
      (orderOf g : ℂ) * cyclicFixedDim V g := by
  classical
  let H := Subgroup.zpowers g
  let σ : Representation ℂ H V := V.ρ.comp H.subtype
  have hcard : Nat.card H = orderOf g := Nat.card_zpowers g
  have hne : (Nat.card H : ℂ) ≠ 0 := by
    rw [hcard, Nat.cast_ne_zero]
    exact (orderOf_pos g).ne'
  let _ : Invertible (Nat.card H : ℂ) := invertibleOfNonzero hne
  have havg := Representation.card_inv_mul_sum_char_eq_finrank σ
  have hsum : ∑ a : H, σ.character a = (Nat.card H : ℂ) * cyclicFixedDim V g := by
    have heq := congrArg (fun z : ℂ => (Nat.card H : ℂ) * z) havg
    simpa only [← mul_assoc, mul_inv_cancel₀ hne, one_mul, cyclicFixedDim, σ, H] using heq
  let e : Fin (orderOf g) ≃ H := finEquivZPowers (isOfFinOrder_of_finite g)
  calc
    _ = ∑ i : Fin (orderOf g), V.character (g ^ (i : ℕ)) :=
      (Fin.sum_univ_eq_sum_range (fun i => V.character (g ^ i)) (orderOf g)).symm
    _ = ∑ a : H, σ.character a :=
      Fintype.sum_equiv e (fun i => V.character (g ^ (i : ℕ))) σ.character (fun _ => rfl)
    _ = _ := by rw [hsum, hcard]

/-- Vanishing cyclic sums force a class function to vanish, by induction on element order. -/
private theorem eq_zero_of_cyclic_sums {n : ℕ} (f : Equiv.Perm (Fin n) → ℂ)
    (hconj : ∀ {g k}, IsConj g k → f g = f k)
    (hsum : ∀ g, ∑ i ∈ Finset.range (orderOf g), f (g ^ i) = 0)
    (g : Equiv.Perm (Fin n)) : f g = 0 := by
  induction hm : orderOf g using Nat.strong_induction_on generalizing g with
  | h m ih =>
      have hmpos : 0 < m := hm ▸ orderOf_pos g
      let coprimeExponents := (Finset.range m).filter (fun i => i.Coprime m)
      have hnonempty : coprimeExponents.Nonempty := by
        by_cases h : m = 1
        · exact ⟨0, by simp [coprimeExponents, h]⟩
        · exact ⟨1, by simp [coprimeExponents, show 1 < m by omega]⟩
      have hterm (i : ℕ) : f (g ^ i) = if i.Coprime m then f g else 0 := by
        split_ifs with hi
        · exact (hconj (coprime_pow_isConj g i (hm.symm ▸ hi))).symm
        · have hd : 1 < m.gcd i := by
            have hp := Nat.gcd_pos_of_pos_left i hmpos
            have hn : m.gcd i ≠ 1 := by simpa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm] using hi
            omega
          exact ih (orderOf (g ^ i)) (by rw [orderOf_pow, hm]; exact Nat.div_lt_self hmpos hd) _ rfl
      have hz := hsum g
      rw [hm] at hz
      simp_rw [hterm, ← Finset.sum_filter] at hz
      change ∑ _i ∈ coprimeExponents, f g = 0 at hz
      rw [Finset.sum_const, nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (Nat.cast_ne_zero.mpr hnonempty.card_pos.ne')

end OMA.S_mo_341846

open OMA.S_mo_341846

theorem OMA.solution : type_of% @OMA.S_mo_341846.main := by
  classical
  intro n c hc V W _ hcyclic T _
  have hchar : V.character = W.character := by
    funext g
    apply sub_eq_zero.mp
    refine eq_zero_of_cyclic_sums (fun k => V.character k - W.character k)
      (fun h => by rw [char_eq_of_isConj V h, char_eq_of_isConj W h]) ?_ g
    intro k
    let C := ConjClasses.mk k
    have h : IsConj (c C) k := ConjClasses.mk_eq_mk_iff_isConj.mp (hc C)
    have horder : orderOf (c C) = orderOf k := by
      obtain ⟨a, ha⟩ := h
      exact SemiconjBy.orderOf_eq ↑a ha
    have sumAtRepresentative (X : FDRep ℂ (Equiv.Perm (Fin n))) :
        ∑ i ∈ Finset.range (orderOf k), X.character (k ^ i) =
          ∑ i ∈ Finset.range (orderOf (c C)), X.character (c C ^ i) := by
      rw [horder]
      exact Finset.sum_congr rfl (fun i _ =>
        (char_eq_of_isConj X (IsConj.pow i h)).symm)
    rw [Finset.sum_sub_distrib, sumAtRepresentative V, sumAtRepresentative W,
      sum_char_powers, sum_char_powers, hcyclic C, sub_self]
  have hne : (Nat.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  let _ : Invertible (Nat.card (Equiv.Perm (Fin n)) : ℂ) := invertibleOfNonzero hne
  exact Nat.cast_injective (R := ℂ) (by
    rw [← FDRep.scalar_product_char_eq_finrank_equivariant T V,
      ← FDRep.scalar_product_char_eq_finrank_equivariant T W, hchar])
