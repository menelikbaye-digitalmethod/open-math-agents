import OMAReductions.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1

/-!
# Reduced classes for affine residue conditions (Maier–Pomerance Erdős 687 step H2)

Take `Q = D ^ 2` and let `E ⊆ Finset.range (D ^ 2)` be the residues `u` such that `D ∣ A + B * u`
and `((A + B * u) / D : ZMod t) ≠ a t` for every `t ∈ D.primeFactors`.
Every `u ∈ E` is coprime to `D` (hence to `D ^ 2`) because `A` is a unit mod `D`.
Writing `u = u₀ + D * k` with `u₀ ≡ -B⁻¹ A (mod D)` and lifting `a t (mod t)` to a single `y₀` by
Chinese Remainder Theorem gives an explicit bijection between `E` and the `D.totient` residues
coprime to `D`, while `(D ^ 2).totient = D * D.totient`, yielding `E.card / Q.totient = 1 / D`.
-/

-- Credit: @Jakeybakeypants

namespace OMA.P_Erdos687_H4_R1_H2

open Finset

private lemma totient_sq {D : ℕ} : (D ^ 2).totient = D * D.totient := by
  have h1 := Nat.totient_eq_mul_prod_factors (D ^ 2)
  have h2 := Nat.totient_eq_mul_prod_factors D
  rw [Nat.primeFactors_pow D two_ne_zero] at h1
  have hq : ((D ^ 2).totient : ℚ) = ((D * D.totient : ℕ) : ℚ) := by
    rw [h1, Nat.cast_mul, h2]; push_cast; ring
  exact_mod_cast hq

private lemma exists_modEq_primes (s : Finset ℕ) (hs : ∀ t ∈ s, t.Prime) (a : ℕ → ℕ) :
    ∃ y : ℕ, ∀ t ∈ s, (y : ZMod t) = (a t : ZMod t) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert p s hp ih =>
    obtain ⟨y, hy⟩ := ih (fun t ht => hs t (Finset.mem_insert_of_mem ht))
    have hp_prime : p.Prime := hs p (Finset.mem_insert_self p s)
    have hcop : Nat.Coprime p (∏ t ∈ s, t) :=
      Nat.Coprime.prod_right fun t ht =>
        (Nat.coprime_primes hp_prime (hs t (Finset.mem_insert_of_mem ht))).mpr
          (fun h => hp (h ▸ ht))
    let z := (Nat.chineseRemainder hcop (a p) y).val
    have hz := (Nat.chineseRemainder hcop (a p) y).property
    refine ⟨z, fun t ht => ?_⟩
    rcases Finset.mem_insert.mp ht with htp | hts
    · subst htp
      exact (ZMod.natCast_eq_natCast_iff z (a t) t).mpr hz.1
    · have htdvd : t ∣ ∏ q ∈ s, q := Finset.dvd_prod_of_mem id hts
      have hmod : z ≡ y [MOD t] := hz.2.of_dvd htdvd
      rw [(ZMod.natCast_eq_natCast_iff z y t).mpr hmod, hy t hts]

theorem H2_proof :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  classical
  intro D A B a hD hA hB
  have : NeZero D := ⟨hD.ne'⟩
  have hDneZ : (D : ℤ) ≠ 0 := by positivity
  have hQpos : 0 < D ^ 2 := by positivity
  refine ⟨D ^ 2, hQpos, le_rfl,
    fun t ht => ⟨ht.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self D two_ne_zero)⟩, ?_⟩
  let P : ℕ → Prop := fun u =>
    (D : ℤ) ∣ A + B * (u : ℤ) ∧
    ∀ t ∈ D.primeFactors, (((A + B * (u : ℤ)) / (D : ℤ)) : ZMod t) ≠ (a t : ZMod t)
  let E : Finset ℕ := (Finset.range (D ^ 2)).filter P
  refine ⟨E, ?_, ?_, ?_⟩
  · intro u hu
    obtain ⟨hu_lt, hdiv, _⟩ := Finset.mem_filter.mp hu
    refine ⟨Finset.mem_range.mp hu_lt, ?_⟩
    have hzero : ((A + B * (u : ℤ) : ℤ) : ZMod D) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr hdiv
    push_cast at hzero
    have hbu : (B : ZMod D) * (u : ZMod D) = -(A : ZMod D) := eq_neg_of_add_eq_zero_right hzero
    have hunit : IsUnit (u : ZMod D) :=
      isUnit_of_mul_isUnit_right (hbu.symm ▸ hA.neg)
    exact ((ZMod.isUnit_iff_coprime u D).mp hunit).pow_right 2
  · obtain ⟨bUnit, hb⟩ := hB
    let u0 : ℕ := (-(bUnit⁻¹ : ZMod D) * (A : ZMod D)).val
    have hu0_lt : u0 < D := ZMod.val_lt _
    have hu0_cast : (u0 : ZMod D) = -(bUnit⁻¹ : ZMod D) * (A : ZMod D) := ZMod.natCast_zmod_val _
    have hdiv0 : (D : ℤ) ∣ A + B * (u0 : ℤ) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hu0_cast, ← hb]
      simp
    obtain ⟨q0, hq0⟩ := hdiv0
    obtain ⟨y0, hy0⟩ :=
      exists_modEq_primes D.primeFactors (fun t ht => Nat.prime_of_mem_primeFactors ht) a
    let S : Finset ℕ := (Finset.range D).filter (fun z => D.Coprime z)
    have hScard : S.card = D.totient := by
      rw [Nat.totient_eq_card_coprime]
    let kOf : ℕ → ℕ := fun z =>
      ((bUnit⁻¹ : ZMod D) * ((y0 : ZMod D) + (z : ZMod D) - (q0 : ZMod D))).val
    let f : ℕ → ℕ := fun z => u0 + D * kOf z
    have hcard : S.card = E.card := by
      refine Finset.card_bij (fun z _ => f z) ?_ ?_ ?_
      · intro z hz
        obtain ⟨_, hz_cop⟩ := Finset.mem_filter.mp hz
        have hk_lt : kOf z < D := ZMod.val_lt _
        have hf_lt : f z < D ^ 2 := by
          dsimp only [f]
          nlinarith
        have hlin : A + B * (f z : ℤ) = (D : ℤ) * (q0 + B * (kOf z : ℤ)) := by
          dsimp only [f]
          push_cast
          linarith
        refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hf_lt, ⟨q0 + B * (kOf z : ℤ), hlin⟩, ?_⟩
        intro t ht
        rw [hlin, Int.mul_ediv_cancel_left _ hDneZ]
        have htd : t ∣ D := Nat.dvd_of_mem_primeFactors ht
        have htprime : t.Prime := Nat.prime_of_mem_primeFactors ht
        have hmodD : ((q0 + B * (kOf z : ℤ) : ℤ) : ZMod D) = (y0 : ZMod D) + (z : ZMod D) := by
          push_cast
          rw [ZMod.natCast_zmod_val, ← hb]
          ring_nf
          simp
        have hmodt := congrArg (ZMod.castHom htd (ZMod t)) hmodD
        simp only [map_intCast, map_add, map_natCast] at hmodt
        rw [hmodt, hy0 t ht]
        intro hEq
        have hz0 : (z : ZMod t) = 0 := by linear_combination hEq
        have htz : t ∣ z := (ZMod.natCast_eq_zero_iff z t).mp hz0
        exact htprime.not_dvd_one (hz_cop.gcd_eq_one ▸ Nat.dvd_gcd htd htz)
      · intro z1 hz1 z2 hz2 heq
        have hz1_lt : z1 < D := Finset.mem_range.mp (Finset.mem_filter.mp hz1).1
        have hz2_lt : z2 < D := Finset.mem_range.mp (Finset.mem_filter.mp hz2).1
        dsimp only [f] at heq
        have hk_eq : kOf z1 = kOf z2 := by
          have : D * kOf z1 = D * kOf z2 := by omega
          exact Nat.eq_of_mul_eq_mul_left hD this
        have hcast : ((kOf z1 : ℕ) : ZMod D) = ((kOf z2 : ℕ) : ZMod D) := by rw [hk_eq]
        dsimp only [kOf] at hcast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at hcast
        have hmul := congrArg (fun x => (bUnit : ZMod D) * x) hcast
        simp only [← mul_assoc] at hmul
        rw [show (bUnit : ZMod D) * (bUnit⁻¹ : ZMod D) = 1 from by simp, one_mul] at hmul
        have hz_eq : (z1 : ZMod D) = (z2 : ZMod D) := by linear_combination hmul
        have hv := congrArg ZMod.val hz_eq
        rwa [ZMod.val_natCast_of_lt hz1_lt, ZMod.val_natCast_of_lt hz2_lt] at hv
      · intro u hu
        obtain ⟨hu_lt_mem, hdiv, hneq⟩ := Finset.mem_filter.mp hu
        have hu_lt : u < D ^ 2 := Finset.mem_range.mp hu_lt_mem
        have hu_modD : (u : ZMod D) = (u0 : ZMod D) := by
          have hzero : ((A + B * (u : ℤ) : ℤ) : ZMod D) = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd _ D).mpr hdiv
          push_cast at hzero
          rw [hu0_cast]
          have hbu : (bUnit : ZMod D) * (u : ZMod D) = -(A : ZMod D) := by
            rw [hb]
            exact eq_neg_of_add_eq_zero_right hzero
          have := congrArg (fun x => (bUnit⁻¹ : ZMod D) * x) hbu
          simpa [← mul_assoc] using this
        have hu_mod : u % D = u0 := by
          have hv := congrArg ZMod.val hu_modD
          rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hu0_lt] at hv
        let k : ℕ := u / D
        have hk_lt : k < D := by
          dsimp only [k]
          exact Nat.div_lt_of_lt_mul (by rwa [← sq])
        have hu_eq : u = u0 + D * k := by
          dsimp only [k]
          have := Nat.mod_add_div u D
          omega
        have hlin : A + B * (u : ℤ) = (D : ℤ) * (q0 + B * (k : ℤ)) := by
          rw [hu_eq]
          push_cast
          linarith
        let z : ℕ := ((q0 : ZMod D) + (B : ZMod D) * (k : ZMod D) - (y0 : ZMod D)).val
        have hz_lt : z < D := ZMod.val_lt _
        have hz_cast :
            (z : ZMod D) = (q0 : ZMod D) + (B : ZMod D) * (k : ZMod D) - (y0 : ZMod D) :=
          ZMod.natCast_zmod_val _
        have hk_rec : kOf z = k := by
          dsimp only [kOf]
          rw [hz_cast]
          have hsimp :
              (bUnit⁻¹ : ZMod D) *
                ((y0 : ZMod D) +
                  ((q0 : ZMod D) + (B : ZMod D) * (k : ZMod D) - (y0 : ZMod D)) -
                  (q0 : ZMod D)) = (k : ZMod D) := by
            rw [← hb]
            ring_nf
            simp
          rw [hsimp, ZMod.val_natCast_of_lt hk_lt]
        have hz_cop : D.Coprime z := by
          rw [Nat.coprime_iff_gcd_eq_one]
          by_contra hg
          obtain ⟨t, htprime, htg⟩ := Nat.exists_prime_and_dvd hg
          have htd : t ∣ D := htg.trans (Nat.gcd_dvd_left D z)
          have htz : t ∣ z := htg.trans (Nat.gcd_dvd_right D z)
          have htmem : t ∈ D.primeFactors := Nat.mem_primeFactors.mpr ⟨htprime, htd, hD.ne'⟩
          have hz0 : (z : ZMod t) = 0 := (ZMod.natCast_eq_zero_iff z t).mpr htz
          have hmodt := congrArg (ZMod.castHom htd (ZMod t)) hz_cast
          simp only [map_natCast, map_sub, map_add, map_mul, map_intCast] at hmodt
          rw [hz0, hy0 t htmem] at hmodt
          have hbad : (((A + B * (u : ℤ)) / (D : ℤ)) : ZMod t) = (a t : ZMod t) := by
            rw [hlin, Int.mul_ediv_cancel_left _ hDneZ]
            push_cast
            linear_combination -hmodt
          exact hneq t htmem hbad
        refine ⟨z, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hz_lt, hz_cop⟩, ?_⟩
        dsimp only [f]
        rw [hk_rec, hu_eq]
    have hEcard : E.card = D.totient := hcard.symm.trans hScard
    have hQtot : (D ^ 2).totient = D * D.totient := totient_sq
    have hDtot_pos : (0 : ℝ) < (D.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hD
    have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
    rw [hEcard, hQtot]
    push_cast
    field_simp
  · intro p
    have hp_mod : p % D ^ 2 < D ^ 2 := Nat.mod_lt p hQpos
    simp only [E, Finset.mem_filter, Finset.mem_range, hp_mod, true_and, P]
    have hp_eq :
        (p : ℤ) = ((p % D ^ 2 : ℕ) : ℤ) + (D : ℤ) * ((D : ℤ) * ((p / D ^ 2 : ℕ) : ℤ)) := by
      have h2 : (p : ℤ) = ((p % D ^ 2 : ℕ) : ℤ) + ((D ^ 2 : ℕ) : ℤ) * ((p / D ^ 2 : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mod_add_div p (D ^ 2)).symm
      rw [Nat.cast_pow] at h2
      linarith
    have hlin : A + B * (p : ℤ) =
        (A + B * ((p % D ^ 2 : ℕ) : ℤ)) + (D : ℤ) * (B * (D : ℤ) * ((p / D ^ 2 : ℕ) : ℤ)) := by
      rw [hp_eq]
      ring
    have hdiv_iff : (D : ℤ) ∣ A + B * ((p % D ^ 2 : ℕ) : ℤ) ↔ (D : ℤ) ∣ A + B * (p : ℤ) := by
      rw [hlin]
      exact (dvd_add_left (dvd_mul_right (D : ℤ) _)).symm
    have hquot : ∀ (hdiv : (D : ℤ) ∣ A + B * ((p % D ^ 2 : ℕ) : ℤ)) (t : ℕ), t ∈ D.primeFactors →
        (((A + B * (p : ℤ)) / (D : ℤ)) : ZMod t) =
          (((A + B * ((p % D ^ 2 : ℕ) : ℤ)) / (D : ℤ)) : ZMod t) := by
      intro hdiv t ht
      obtain ⟨q, hq⟩ := hdiv
      have hlin' : A + B * (p : ℤ) = (D : ℤ) * (q + B * (D : ℤ) * ((p / D ^ 2 : ℕ) : ℤ)) := by
        rw [hlin, hq]; ring
      have hDt : (D : ZMod t) = 0 :=
        (ZMod.natCast_eq_zero_iff D t).mpr (Nat.dvd_of_mem_primeFactors ht)
      rw [hlin', hq, Int.mul_ediv_cancel_left _ hDneZ, Int.mul_ediv_cancel_left _ hDneZ]
      push_cast
      rw [hDt]
      ring
    constructor
    · rintro ⟨hdiv, hneq⟩
      exact ⟨hdiv_iff.mp hdiv, fun t ht => by rw [hquot hdiv t ht]; exact hneq t ht⟩
    · rintro ⟨hdiv, hneq⟩
      have hdiv' := hdiv_iff.mpr hdiv
      exact ⟨hdiv', fun t ht => by rw [← hquot hdiv' t ht]; exact hneq t ht⟩

end OMA.P_Erdos687_H4_R1_H2

theorem OMA.solution :
    OMA.R_Erdos687_erdos_687_variants_maier_pomerance_R2_H1_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 :=
  OMA.P_Erdos687_H4_R1_H2.H2_proof
