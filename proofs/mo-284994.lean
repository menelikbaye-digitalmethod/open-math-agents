import OMAStatements.S_mo_284994
import Mathlib

-- Credit: @julianibarz

open Polynomial

private lemma frob_quot (p : ℕ) (hp : p.Prime) (f : ℤ[X]) :
    ∃ g : ℤ[X], f.comp (X ^ p) - f ^ p = C (p : ℤ) * g := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hF (F : (ZMod p)[X]) : F.comp (X ^ p) = F ^ p := by
    simpa only [ZMod.frobenius_zmod, map_id, expand_eq_comp_X_pow] using map_frobenius_expand p F
  have hm : (f.comp (X ^ p) - f ^ p).map (Int.castRingHom (ZMod p)) = 0 := by
    simp [Polynomial.map_sub, map_comp, Polynomial.map_pow, hF]
  refine (C_dvd_iff_dvd_coeff _ _).mpr fun i => (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ?_
  have hi := congrArg (·.coeff i) hm
  simpa only [coeff_map, Int.coe_castRingHom, coeff_zero] using hi

private lemma ev_rel (p : ℕ) (f g : ℤ[X]) (hfg : f.comp (X ^ p) - f ^ p = C (p : ℤ) * g) (z : ℂ) :
    aeval (z ^ p) f - (aeval z f) ^ p = (p : ℂ) * aeval z g := by
  simpa [map_sub, aeval_comp, map_pow, map_mul] using congrArg (aeval z) hfg

private lemma cong {z : ℂ} (hz : IsIntegral ℤ z) (p : ℕ) (hp : p.Prime) :
    ∀ e : ℕ, 1 ≤ e → ∀ f : ℤ[X], (∀ j : ℕ, ∃ a : ℤ, aeval (z ^ j) f = (a : ℂ)) →
    ∀ a b : ℤ, aeval (z ^ p ^ e) f = a → aeval (z ^ p ^ (e - 1)) f = b → (p : ℤ) ^ e ∣ a - b := by
  have hint {w : ℂ} (hw : IsIntegral ℤ w) (q : ℤ[X]) : IsIntegral ℤ (aeval w q) := by
    induction q using Polynomial.induction_on' with
    | add u v hu hv => simpa only [map_add] using hu.add hv
    | monomial k c => simpa only [aeval_monomial] using
        (isIntegral_algebraMap (R := ℤ) (A := ℂ) (x := c)).mul (hw.pow k)
  intro e; induction e with
  | zero => intro he; omega
  | succ e ih =>
    intro _ f hf a b ha hb
    have hb' : aeval (z ^ p ^ e) f = b := by simpa using hb
    obtain ⟨g, hfg⟩ := frob_quot p hp f
    have hg (j : ℕ) : ∃ c : ℤ, aeval (z ^ j) g = c := by
      obtain ⟨u, hu⟩ := hf (j * p); obtain ⟨v, hv⟩ := hf j
      have H := ev_rel p f g hfg (z ^ j)
      rw [← pow_mul, hu, hv] at H
      refine (hint (hz.pow j) g).exists_int_iff_exists_rat.mp ⟨((u : ℚ) - v ^ p) / p, ?_⟩
      push_cast; rw [eq_div_iff (Nat.cast_ne_zero.mpr hp.ne_zero)]; linear_combination -H
    obtain ⟨d, hd⟩ := hg (p ^ e)
    have hr := ev_rel p f g hfg (z ^ p ^ e)
    rw [← pow_mul, ← pow_succ, ha, hb', hd] at hr
    have hab : a - b ^ p = (p : ℤ) * d := by exact_mod_cast hr
    rcases eq_or_ne e 0 with rfl | he0
    · simp only [zero_add, pow_one]
      let _ : Fact p.Prime := ⟨hp⟩
      have hferm : (p : ℤ) ∣ b ^ p - b := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
        (by simp [ZMod.pow_card])
      rw [show a - b = (a - b ^ p) + (b ^ p - b) by ring]
      exact dvd_add ⟨d, hab⟩ hferm
    · have he' : 1 ≤ e := Nat.one_le_iff_ne_zero.mpr he0
      obtain ⟨c, hc⟩ := hf (p ^ (e - 1)); obtain ⟨t, ht⟩ := hg (p ^ (e - 1))
      have hfdiv := ih he' f hf b c hb' hc
      have hgdiv := ih he' g hg d t hd ht
      have hr' := ev_rel p f g hfg (z ^ p ^ (e - 1))
      rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel he', hb', hc, ht] at hr'
      have hbc : b - c ^ p = (p : ℤ) * t := by exact_mod_cast hr'
      have hpl : (p : ℤ) ^ (e + 1) ∣ b ^ p - c ^ p := by
        have hp1 : (p : ℤ) ∣ b - c := by simpa using (pow_dvd_pow (p : ℤ) he').trans hfdiv
        rw [pow_succ, ← geom_sum₂_mul]
        simpa only [mul_comm] using mul_dvd_mul (dvd_geom_sum₂_self hp1) hfdiv
      rw [show a - b = (b ^ p - c ^ p) + (p : ℤ) * (d - t) by linear_combination hab - hbc]
      exact dvd_add hpl (by simpa only [pow_succ, mul_comm] using mul_dvd_mul_left (p : ℤ) hgdiv)

theorem OMA.solution : type_of% @OMA.S_mo_284994.main := by
  intro n hn f hf p e hp he
  have hz : IsPrimitiveRoot (OMA.S_mo_284994.root n) n := Complex.isPrimitiveRoot_exp n hn.ne'
  have hvals (j : ℕ) : ∃ a : ℤ, aeval (OMA.S_mo_284994.root n ^ j) f = a := by
    rw [pow_eq_pow_mod j hz.pow_eq_one]
    by_cases hj : j % n = 0
    · simpa [hj, hz.pow_eq_one] using hf n hn le_rfl
    · exact hf (j % n) (Nat.one_le_iff_ne_zero.mpr hj) (Nat.mod_lt j hn).le
  obtain ⟨a, ha⟩ := hvals (p ^ e); obtain ⟨b, hb⟩ := hvals (p ^ (e - 1))
  exact ⟨a, b, ha, hb, Int.modEq_iff_dvd.mpr <| by
    simpa only [neg_sub] using (cong (hz.isIntegral hn) p hp e he f hvals a b ha hb).neg_right⟩
