import OMAReductions.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1
import Mathlib

-- Reduction Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.H3.R1.H2.R1 of step Erdos1162.erdos_1162.variants.roney_dougal_tracey.R1.H2.R2.H1.R1.H3.R1.H2
-- Credit: @pankovpv

namespace OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1

open scoped Classical

/-! ### Section 1: Convex exponent function `phi` and the `p >= 5` algebraic inequality -/

private noncomputable def phi (a d : ℝ) : ℝ :=
  if d ≤ a then (a + d) ^ 2 / 4 else a * d

private lemma phi_nonneg {a d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) : 0 ≤ phi a d := by
  unfold phi
  split_ifs <;> positivity

private lemma phi_quad_bound {a d k : ℝ} (hk0 : 0 ≤ k) :
    k * (a - k) + (a - k) * d ≤ phi a d := by
  unfold phi
  split_ifs with h
  · nlinarith only [sq_nonneg (a - d - 2 * k)]
  · nlinarith only [hk0, h]

private lemma phi_mono_left {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) :
    phi a d ≤ phi b d := by
  unfold phi
  split_ifs with h1 h2 h2 <;> nlinarith only [ha, hab, hd, h1, h2]

private lemma phi_superadd {a b d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) :
    phi a d + phi b d ≤ phi (a + b) d := by
  unfold phi
  split_ifs with h1 h2 h3 h3 h2 h3 h3 <;> nlinarith only [ha, hb, hd, h1, h2, h3]

private lemma phi_div_mono {a b d : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hd : 0 ≤ d) :
    b * phi a d ≤ a * phi b d := by
  unfold phi
  split_ifs with h1 h2 h2
  · have hdiff : a * ((b + d) ^ 2 / 4) - b * ((a + d) ^ 2 / 4) = (b - a) * (a * b - d ^ 2) / 4 := by ring
    have h1' : d ^ 2 ≤ a * b := by nlinarith only [ha, hab, hd, h1]
    nlinarith only [hdiff, hab, h1']
  · exfalso; linarith
  · nlinarith only [sq_nonneg (b - d), ha]
  · nlinarith only [ha, hab, hd]

private noncomputable def Bexp (r n0 d : ℝ) : ℝ :=
  if r / 2 ≤ n0 then phi n0 d + phi (r - n0) d else (r / n0) * phi n0 d

private lemma Bexp_mono_n0 {r a b d : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ r) (hd : 0 ≤ d) :
    Bexp r a d ≤ Bexp r b d := by
  unfold Bexp
  split_ifs with h1 h2 h2
  · unfold phi
    by_cases ha1 : d ≤ a <;> by_cases ha2 : d ≤ r - a <;>
      by_cases hb1 : d ≤ b <;> by_cases hb2 : d ≤ r - b <;>
      simp only [ha1, ha2, hb1, hb2, ↓reduceIte] <;>
      nlinarith only [ha, hab, hb, hd, h1, h2, ha1, ha2, hb1, hb2]
  · exfalso; linarith
  · have hr : 0 < r := by linarith
    have hr2 : 0 < r / 2 := by linarith
    have hmid : (r / a) * phi a d ≤ (r / (r / 2)) * phi (r / 2) d := by
      have hdm : (r / 2) * phi a d ≤ a * phi (r / 2) d := phi_div_mono ha.le (by linarith) hd
      have h1' : (r / a) * phi a d = (r * phi a d) / a := by ring
      have h2' : (r / (r / 2)) * phi (r / 2) d = (r * phi (r / 2) d) / (r / 2) := by ring
      rw [h1', h2', div_le_div_iff₀ ha hr2]
      nlinarith only [hr, hdm]
    have heq : (r / (r / 2)) * phi (r / 2) d = phi (r / 2) d + phi (r - r / 2) d := by
      rw [show r - r / 2 = r / 2 by ring]
      have hne : r ≠ 0 := hr.ne'
      field_simp [hne]
      ring
    have htop : phi (r / 2) d + phi (r - r / 2) d ≤ phi b d + phi (r - b) d := by
      rw [show r - r / 2 = r / 2 by ring]
      unfold phi
      split_ifs with h3 h4 h5 h5 h4 h5 h5 <;> nlinarith only [hr, hb, hd, h2, h3, h4, h5]
    linarith
  · have hr : 0 < r := by linarith
    have hbpos : 0 < b := lt_of_lt_of_le ha hab
    have hdm : b * phi a d ≤ a * phi b d := phi_div_mono ha.le hab hd
    have h1' : (r / a) * phi a d = (r * phi a d) / a := by ring
    have h2' : (r / b) * phi b d = (r * phi b d) / b := by ring
    rw [h1', h2', div_le_div_iff₀ ha hbpos]
    nlinarith only [hr, hdm]

private lemma main_algebraic_bound {p r u n0 d : ℝ}
    (hp : 5 ≤ p) (hr : 0 < r) (hu0 : 0 ≤ u) (hur : u ≤ r)
    (hd0 : 0 ≤ d) (hd : d ≤ u / p)
    (hn0pos : 0 < n0) (hn0 : n0 ≤ r - u * ((p - 1) / p) ^ 2) :
    Bexp r n0 d + u ^ 2 / (4 * p ^ 2) ≤ r ^ 2 / 4 := by
  have hp0 : 0 < p := by linarith
  have hp2 : 0 < p ^ 2 := by positivity
  have hphi_d : ∀ a : ℝ, 0 ≤ a → phi a d ≤ phi a (u / p) := by
    intro a ha
    unfold phi
    split_ifs with h1 h2 h2 <;> nlinarith only [ha, hd0, hd, h1, h2]
  have hB_d : Bexp r n0 d ≤ Bexp r n0 (u / p) := by
    unfold Bexp
    split_ifs with h
    · have h1 := hphi_d n0 hn0pos.le
      have h2 := hphi_d (r - n0) (by nlinarith only [hn0, hu0, sq_nonneg ((p - 1) / p)])
      linarith
    · have h1 := hphi_d n0 hn0pos.le
      have h2 : 0 ≤ r / n0 := div_nonneg hr.le hn0pos.le
      nlinarith only [h1, h2]
  set c : ℝ := ((p - 1) / p) ^ 2 with hc_def
  have hc_lt1 : c < 1 := by
    rw [hc_def, div_pow, div_lt_one hp2]
    nlinarith only [hp]
  have hc_ge : (16 : ℝ) / 25 ≤ c := by
    rw [hc_def, div_pow, le_div_iff₀ hp2]
    nlinarith only [hp]
  set n1 : ℝ := r - u * c with hn1_def
  have hn1_pos : 0 < n1 := by nlinarith only [hr, hu0, hur, hc_lt1, hc_ge, hn1_def]
  have hn1_le_r : n1 ≤ r := by nlinarith only [hu0, sq_nonneg ((p - 1) / p), hc_def, hn1_def]
  have hB_n : Bexp r n0 (u / p) ≤ Bexp r n1 (u / p) :=
    Bexp_mono_n0 hn0pos hn0 hn1_le_r (div_nonneg hu0 hp0.le)
  suffices hmain : Bexp r n1 (u / p) + u ^ 2 / (4 * p ^ 2) ≤ r ^ 2 / 4 by linarith
  have hcp : c * p ^ 2 = (p - 1) ^ 2 := by
    rw [hc_def, div_pow, div_mul_cancel₀ _ hp2.ne']
  unfold Bexp
  split_ifs with hhalf
  · have huc : u * c ≤ r / 2 := by linarith
    have hup_le_n1 : u / p ≤ n1 := by
      have : u / p ≤ r / 2 := by
        rw [div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 2)]
        nlinarith only [hp, hr, hu0, hur]
      linarith
    have hphi1 : phi n1 (u / p) = (n1 + u / p) ^ 2 / 4 := if_pos hup_le_n1
    rw [hphi1]
    have hsub : r - n1 = u * c := by linarith
    rw [hsub]
    unfold phi
    split_ifs with h2
    · have h1' : (n1 + u / p) ^ 2 + (u * c + u / p) ^ 2 + u ^ 2 / p ^ 2 - r ^ 2
          = u * (2 * r * (1 / p - c) + u * (2 * c ^ 2 + 3 / p ^ 2)) := by
        rw [hn1_def]; ring
      have huc2 : 2 * u * c ≤ r := by linarith
      have hneg : 1 / p - c < 0 := by
        have : 1 / p ≤ 1 / 5 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
        linarith
      have hstep : 2 * r * (1 / p - c) + u * (2 * c ^ 2 + 3 / p ^ 2)
          ≤ 2 * (2 * u * c) * (1 / p - c) + u * (2 * c ^ 2 + 3 / p ^ 2) := by
        nlinarith only [huc2, hneg]
      have hcoef : 4 * c * (1 / p - c) + (2 * c ^ 2 + 3 / p ^ 2) ≤ 0 := by
        have hp4 : 0 < p ^ 4 := by positivity
        rw [hc_def, div_pow]
        have heq : 4 * ((p - 1) ^ 2 / p ^ 2) * (1 / p - (p - 1) ^ 2 / p ^ 2) +
            (2 * ((p - 1) ^ 2 / p ^ 2) ^ 2 + 3 / p ^ 2)
            = (4 * (p - 1) ^ 2 * p - 2 * (p - 1) ^ 4 + 3 * p ^ 2) / p ^ 4 := by
          field_simp [hp0.ne']; ring
        rw [heq, div_nonpos_iff]
        right
        refine ⟨?_, hp4.le⟩
        have hpoly : 4 * (p - 1) ^ 2 * p - 2 * (p - 1) ^ 4 + 3 * p ^ 2
            = -(2 * (p - 5) ^ 4 + 28 * (p - 5) ^ 3 + 137 * (p - 5) ^ 2 + 258 * (p - 5) + 117) := by ring
        rw [hpoly]
        have hp5 : 0 ≤ p - 5 := by linarith
        have : 0 ≤ 2 * (p - 5) ^ 4 + 28 * (p - 5) ^ 3 + 137 * (p - 5) ^ 2 + 258 * (p - 5) + 117 := by
          positivity
        linarith
      have hfinal : 2 * (2 * u * c) * (1 / p - c) + u * (2 * c ^ 2 + 3 / p ^ 2) ≤ 0 := by
        have : 2 * (2 * u * c) * (1 / p - c) + u * (2 * c ^ 2 + 3 / p ^ 2) =
            u * (4 * c * (1 / p - c) + (2 * c ^ 2 + 3 / p ^ 2)) := by ring
        rw [this]
        exact mul_nonpos_of_nonneg_of_nonpos hu0 hcoef
      have hsum : (n1 + u / p) ^ 2 + (u * c + u / p) ^ 2 + u ^ 2 / p ^ 2 - r ^ 2 ≤ 0 := by
        rw [h1']
        exact mul_nonpos_of_nonneg_of_nonpos hu0 (le_trans hstep hfinal)
      have hdiv4 : u ^ 2 / (4 * p ^ 2) = (u ^ 2 / p ^ 2) / 4 := by ring
      linarith
    · have h1p : 1 / p ≤ 1 / 5 := by rw [div_le_div_iff₀ hp0 (by norm_num)]; linarith
      have hu_eq : u = 0 := by
        by_contra hne
        have hupos : 0 < u := lt_of_le_of_ne hu0 (Ne.symm hne)
        have : u / p = u * (1 / p) := by ring
        nlinarith only [hupos, hc_ge, h1p, h2, this]
      subst hu_eq
      simp [hn1_def]
  · unfold phi
    split_ifs with h2
    · rw [show (r / n1) * ((n1 + u / p) ^ 2 / 4) + u ^ 2 / (4 * p ^ 2)
          = (r * (p * n1 + u) ^ 2 + n1 * u ^ 2) / (4 * n1 * p ^ 2) by field_simp [hn1_pos.ne', hp0.ne']]
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 4)]
      have hsub1 : r * (p * n1 + u) ^ 2 + n1 * u ^ 2 - r ^ 2 * n1 * p ^ 2
          = u * (r * n1 * (2 * p - (p - 1) ^ 2) + (r + n1) * u) := by
        have hnr : n1 - r = -u * c := by linarith
        have hcp' : p ^ 2 * c = (p - 1) ^ 2 := by linarith
        calc r * (p * n1 + u) ^ 2 + n1 * u ^ 2 - r ^ 2 * n1 * p ^ 2
            = r * n1 * p ^ 2 * (n1 - r) + 2 * r * n1 * p * u + r * u ^ 2 + n1 * u ^ 2 := by ring
          _ = r * n1 * p ^ 2 * (-u * c) + 2 * r * n1 * p * u + r * u ^ 2 + n1 * u ^ 2 := by rw [hnr]
          _ = u * (r * n1 * (2 * p - p ^ 2 * c) + (r + n1) * u) := by ring
          _ = u * (r * n1 * (2 * p - (p - 1) ^ 2) + (r + n1) * u) := by rw [hcp']
      have hn1_lb : r * (2 * p - 1) / p ^ 2 ≤ n1 := by
        have h1mc : 1 - c = (2 * p - 1) / p ^ 2 := by
          rw [hc_def, div_pow]; field_simp [hp0.ne']; ring
        have h1' : r * (1 - c) ≤ n1 := by
          have : 0 ≤ c := by rw [hc_def]; positivity
          nlinarith only [hur, this, hn1_def]
        rw [h1mc, ← mul_div_assoc] at h1'
        exact h1'
      have hkey : (r + n1) * u ≤ r * n1 * ((p - 1) ^ 2 - 2 * p) := by
        have h1' : (r + n1) * u ≤ (r + n1) * r := by nlinarith only [hr, hn1_pos, hur]
        have hcoef : p ^ 2 ≤ (2 * p - 1) * ((p - 1) ^ 2 - 2 * p - 1) := by
          have hp5 : 0 ≤ p - 5 := by linarith
          have hpoly : (2 * p - 1) * ((p - 1) ^ 2 - 2 * p - 1) - p ^ 2
              = 2 * (p - 5) ^ 3 + 20 * (p - 5) ^ 2 + 54 * (p - 5) + 20 := by ring
          have : 0 ≤ 2 * (p - 5) ^ 3 + 20 * (p - 5) ^ 2 + 54 * (p - 5) + 20 := by positivity
          linarith
        have hmul : r * p ^ 2 ≤ r * ((2 * p - 1) * ((p - 1) ^ 2 - 2 * p - 1)) := by
          nlinarith only [hr, hcoef]
        have hdiv : r ≤ (r * (2 * p - 1) / p ^ 2) * ((p - 1) ^ 2 - 2 * p - 1) := by
          rw [show (r * (2 * p - 1) / p ^ 2) * ((p - 1) ^ 2 - 2 * p - 1)
              = r * ((2 * p - 1) * ((p - 1) ^ 2 - 2 * p - 1)) / p ^ 2 by ring]
          exact (le_div_iff₀ hp2).mpr hmul
        have hpos_c : 0 ≤ (p - 1) ^ 2 - 2 * p - 1 := by nlinarith only [hp]
        have h2' : r ≤ n1 * ((p - 1) ^ 2 - 2 * p - 1) := by nlinarith only [hn1_lb, hdiv, hpos_c]
        have h3' : r + n1 ≤ n1 * ((p - 1) ^ 2 - 2 * p) := by linarith
        nlinarith only [hr, h1', h3']
      have hfin : r * (p * n1 + u) ^ 2 + n1 * u ^ 2 - r ^ 2 * n1 * p ^ 2 ≤ 0 := by
        rw [hsub1]
        exact mul_nonpos_of_nonneg_of_nonpos hu0 (by linarith)
      linarith
    · have hsimp : (r / n1) * (n1 * (u / p)) = r * u / p := by
        field_simp [hn1_pos.ne']
      rw [hsimp]
      have h1 : r * u / p ≤ r ^ 2 / 5 := by
        rw [div_le_div_iff₀ hp0 (by norm_num : (0 : ℝ) < 5)]
        nlinarith only [hp, hr, hur]
      have h2' : u ^ 2 / (4 * p ^ 2) ≤ r ^ 2 / 100 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 100)]
        have hu2 : u ^ 2 ≤ r ^ 2 := by nlinarith only [hu0, hur]
        have hp2' : 25 ≤ p ^ 2 := by nlinarith only [hp]
        nlinarith only [hu2, hp2']
      nlinarith only [h1, h2', sq_nonneg r]

/-! ### Section 2: Sylow conjugacy reduction -/

private lemma card_pSubgroup_le_factorial_mul_sylow (p m : ℕ) [Fact p.Prime]
    (Q : Sylow p (Equiv.Perm (Fin m))) :
    Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} ≤
      m.factorial * Nat.card (Subgroup Q) := by
  let f : Equiv.Perm (Fin m) × Subgroup Q →
      {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} := fun x =>
    ⟨(x.2.map Q.toSubgroup.subtype).map (MulAut.conj x.1).toMonoidHom, by
      have h1 : IsPGroup p (x.2.map Q.toSubgroup.subtype) :=
        Q.isPGroup'.to_subgroup x.2 |>.map Q.toSubgroup.subtype
      exact h1.map (MulAut.conj x.1).toMonoidHom⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨P, hP⟩
    obtain ⟨S, hPS⟩ := hP.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin m)) Q S
    let P0 : Subgroup Q :=
      (P.comap (MulAut.conj g).toMonoidHom).comap Q.toSubgroup.subtype
    refine ⟨(g, P0), Subtype.ext ?_⟩
    ext x
    simp only [f, P0, Subgroup.mem_map, Subgroup.mem_comap, Subgroup.coe_subtype,
      MulAut.conj_apply, MulEquiv.coe_toMonoidHom]
    constructor
    · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
      simpa using hz
    · intro hx
      have hxS : x ∈ (S : Subgroup (Equiv.Perm (Fin m))) := hPS hx
      rw [← hg] at hxS
      have hmemQ : g⁻¹ * x * g ∈ (Q : Subgroup (Equiv.Perm (Fin m))) := by
        rcases hxS with ⟨q, hq, rfl⟩
        have hq' : q ∈ (Q : Subgroup (Equiv.Perm (Fin m))) := hq
        simpa [mul_assoc] using hq'
      refine ⟨g⁻¹ * x * g, ⟨⟨g⁻¹ * x * g, hmemQ⟩, ?_, rfl⟩, ?_⟩
      · simpa [mul_assoc] using hx
      · group
  have hle := Nat.card_le_card_of_surjective f hsurj
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m)),
    Fintype.card_perm, Fintype.card_fin] at hle
  exact hle

/-! ### Section 3: Explicit wreath Sylow p-subgroup Q_m = B_m \rtimes blockPerm(Q_r) -/

private def blockShiftFun (p m : ℕ) (hp : 0 < p) (c : Fin (m / p) → ZMod p) (x : Fin m) : Fin m :=
  if h : x.val < p * (m / p) then
    have hi : x.val / p < m / p := by
      have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) h
      rwa [Nat.mul_div_cancel_left (m / p) hp] at this
    ⟨p * (x.val / p) + (x.val % p + (c ⟨x.val / p, hi⟩).val) % p, by
      have h1 : (x.val % p + (c ⟨x.val / p, hi⟩).val) % p < p := Nat.mod_lt _ hp
      have h2 : p * (x.val / p) + p ≤ p * (m / p) := by
        have := Nat.mul_le_mul_left p hi
        simpa [Nat.mul_add] using this
      have h3 : p * (m / p) ≤ m := Nat.mul_div_le m p
      omega⟩
  else x

private lemma blockShiftFun_comp (p m : ℕ) [NeZero p] (c1 c2 : Fin (m / p) → ZMod p) (x : Fin m) :
    blockShiftFun p m (NeZero.pos p) c1 (blockShiftFun p m (NeZero.pos p) c2 x) =
      blockShiftFun p m (NeZero.pos p) (c1 + c2) x := by
  have hp : 0 < p := NeZero.pos p
  unfold blockShiftFun
  by_cases h : x.val < p * (m / p)
  · simp only [dif_pos h]
    have hi : x.val / p < m / p := by
      have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) h
      rwa [Nat.mul_div_cancel_left (m / p) hp] at this
    have hlt2 : p * (x.val / p) + (x.val % p + (c2 ⟨x.val / p, hi⟩).val) % p < p * (m / p) := by
      have h1 := Nat.mod_lt (x.val % p + (c2 ⟨x.val / p, hi⟩).val) hp
      have h2 : p * (x.val / p) + p ≤ p * (m / p) := by
        have := Nat.mul_le_mul_left p hi
        simpa [Nat.mul_add] using this
      omega
    simp only [dif_pos hlt2]
    ext
    dsimp only
    have hmod_lt : (x.val % p + (c2 ⟨x.val / p, hi⟩).val) % p < p := Nat.mod_lt _ hp
    have hdiv : (p * (x.val / p) + (x.val % p + (c2 ⟨x.val / p, hi⟩).val) % p) / p = x.val / p := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
    have hmod : (p * (x.val / p) + (x.val % p + (c2 ⟨x.val / p, hi⟩).val) % p) % p =
        (x.val % p + (c2 ⟨x.val / p, hi⟩).val) % p := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    have hidx : (⟨(p * (x.val / p) + (x.val % p + (c2 ⟨x.val / p, hi⟩).val) % p) / p,
        by
          have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) hlt2
          rwa [Nat.mul_div_cancel_left (m / p) hp] at this⟩ : Fin (m / p)) = ⟨x.val / p, hi⟩ := by
      ext; exact hdiv
    rw [hidx, hdiv, hmod]
    congr 1
    simp only [Pi.add_apply, ZMod.val_add]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc, Nat.add_comm (c2 _).val (c1 _).val]
  · simp [dif_neg h]

private lemma blockShiftFun_zero (p m : ℕ) [NeZero p] (x : Fin m) :
    blockShiftFun p m (NeZero.pos p) 0 x = x := by
  have hp : 0 < p := NeZero.pos p
  unfold blockShiftFun
  by_cases h : x.val < p * (m / p)
  · simp only [dif_pos h, Pi.zero_apply, ZMod.val_zero, Nat.add_zero, Nat.mod_mod]
    ext
    exact Nat.div_add_mod x.val p
  · simp [dif_neg h]

private def blockShift (p m : ℕ) [NeZero p] :
    Multiplicative (Fin (m / p) → ZMod p) →* Equiv.Perm (Fin m) where
  toFun c :=
    { toFun := blockShiftFun p m (NeZero.pos p) (Multiplicative.toAdd c)
      invFun := blockShiftFun p m (NeZero.pos p) (-Multiplicative.toAdd c)
      left_inv := fun x => by
        rw [blockShiftFun_comp, neg_add_cancel, blockShiftFun_zero]
      right_inv := fun x => by
        rw [blockShiftFun_comp, add_neg_cancel, blockShiftFun_zero] }
  map_one' := Equiv.ext fun x => blockShiftFun_zero p m x
  map_mul' c1 c2 := Equiv.ext fun x =>
    (blockShiftFun_comp p m (Multiplicative.toAdd c1) (Multiplicative.toAdd c2) x).symm

private lemma blockShift_injective (p m : ℕ) [NeZero p] :
    Function.Injective (blockShift p m) := by
  have hp : 0 < p := NeZero.pos p
  intro c1 c2 h
  apply Multiplicative.toAdd.injective
  funext i
  have hlt : p * i.val < p * (m / p) := Nat.mul_lt_mul_of_pos_left i.isLt hp
  have hltm : p * i.val < m := lt_of_lt_of_le hlt (Nat.mul_div_le m p)
  have hx := Equiv.Perm.congr_fun h ⟨p * i.val, hltm⟩
  have hx' : (blockShiftFun p m hp (Multiplicative.toAdd c1) ⟨p * i.val, hltm⟩).val =
      (blockShiftFun p m hp (Multiplicative.toAdd c2) ⟨p * i.val, hltm⟩).val := congrArg Fin.val hx
  simp only [blockShiftFun, dif_pos hlt] at hx'
  have hdiv : p * i.val / p = i.val := Nat.mul_div_cancel_left i.val hp
  have hmod : p * i.val % p = 0 := Nat.mul_mod_right p i.val
  have hfin : (⟨p * i.val / p, by
      have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) hlt
      rwa [Nat.mul_div_cancel_left (m / p) hp] at this⟩ : Fin (m / p)) = i := by
    ext; exact hdiv
  rw [hfin, hdiv, hmod, Nat.zero_add, Nat.zero_add] at hx'
  have hval : (Multiplicative.toAdd c1 i).val = (Multiplicative.toAdd c2 i).val := by
    rw [Nat.mod_eq_of_lt (ZMod.val_lt _), Nat.mod_eq_of_lt (ZMod.val_lt _)] at hx'
    omega
  exact ZMod.val_injective p hval

private def blockPermFun (p m : ℕ) (hp : 0 < p) (σ : Equiv.Perm (Fin (m / p))) (x : Fin m) : Fin m :=
  if h : x.val < p * (m / p) then
    have hi : x.val / p < m / p := by
      have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) h
      rwa [Nat.mul_div_cancel_left (m / p) hp] at this
    ⟨p * (σ ⟨x.val / p, hi⟩).val + x.val % p, by
      have h1 : x.val % p < p := Nat.mod_lt _ hp
      have h2 : p * (σ ⟨x.val / p, hi⟩).val + p ≤ p * (m / p) := by
        have := Nat.mul_le_mul_left p (σ ⟨x.val / p, hi⟩).isLt
        simpa [Nat.mul_add] using this
      have h3 : p * (m / p) ≤ m := Nat.mul_div_le m p
      omega⟩
  else x

private lemma blockPermFun_comp (p m : ℕ) (hp : 0 < p) (σ1 σ2 : Equiv.Perm (Fin (m / p))) (x : Fin m) :
    blockPermFun p m hp σ1 (blockPermFun p m hp σ2 x) = blockPermFun p m hp (σ1 * σ2) x := by
  unfold blockPermFun
  by_cases h : x.val < p * (m / p)
  · simp only [dif_pos h]
    have hi : x.val / p < m / p := by
      have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) h
      rwa [Nat.mul_div_cancel_left (m / p) hp] at this
    have hlt2 : p * (σ2 ⟨x.val / p, hi⟩).val + x.val % p < p * (m / p) := by
      have h1 := Nat.mod_lt x.val hp
      have h2 : p * (σ2 ⟨x.val / p, hi⟩).val + p ≤ p * (m / p) := by
        have := Nat.mul_le_mul_left p (σ2 ⟨x.val / p, hi⟩).isLt
        simpa [Nat.mul_add] using this
      omega
    simp only [dif_pos hlt2]
    ext
    dsimp only
    have hmod_lt : x.val % p < p := Nat.mod_lt _ hp
    have hdiv : (p * (σ2 ⟨x.val / p, hi⟩).val + x.val % p) / p = (σ2 ⟨x.val / p, hi⟩).val := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
    have hmod : (p * (σ2 ⟨x.val / p, hi⟩).val + x.val % p) % p = x.val % p := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    have hidx : (⟨(p * (σ2 ⟨x.val / p, hi⟩).val + x.val % p) / p, by
        have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) hlt2
        rwa [Nat.mul_div_cancel_left (m / p) hp] at this⟩ : Fin (m / p)) = σ2 ⟨x.val / p, hi⟩ := by
      ext; exact hdiv
    rw [hmod, hidx]
    rfl
  · simp [dif_neg h]

private lemma blockPermFun_one (p m : ℕ) (hp : 0 < p) (x : Fin m) :
    blockPermFun p m hp 1 x = x := by
  unfold blockPermFun
  by_cases h : x.val < p * (m / p)
  · simp only [dif_pos h, Equiv.Perm.coe_one, id_eq]
    ext
    exact Nat.div_add_mod x.val p
  · simp [dif_neg h]

private def blockPerm (p m : ℕ) [NeZero p] :
    Equiv.Perm (Fin (m / p)) →* Equiv.Perm (Fin m) where
  toFun σ :=
    { toFun := blockPermFun p m (NeZero.pos p) σ
      invFun := blockPermFun p m (NeZero.pos p) σ⁻¹
      left_inv := fun x => by rw [blockPermFun_comp, inv_mul_cancel, blockPermFun_one]
      right_inv := fun x => by rw [blockPermFun_comp, mul_inv_cancel, blockPermFun_one] }
  map_one' := Equiv.ext fun x => blockPermFun_one p m (NeZero.pos p) x
  map_mul' σ1 σ2 := Equiv.ext fun x => (blockPermFun_comp p m (NeZero.pos p) σ1 σ2 x).symm

private lemma blockPerm_injective (p m : ℕ) [NeZero p] :
    Function.Injective (blockPerm p m) := by
  have hp : 0 < p := NeZero.pos p
  intro σ1 σ2 h
  ext i
  have hlt : p * i.val < p * (m / p) := Nat.mul_lt_mul_of_pos_left i.isLt hp
  have hltm : p * i.val < m := lt_of_lt_of_le hlt (Nat.mul_div_le m p)
  have hx := congrArg Fin.val (Equiv.Perm.congr_fun h ⟨p * i.val, hltm⟩)
  simp only [blockPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk, blockPermFun,
    dif_pos hlt] at hx
  have hdiv : p * i.val / p = i.val := Nat.mul_div_cancel_left i.val hp
  have hmod : p * i.val % p = 0 := Nat.mul_mod_right p i.val
  have hfin : (⟨p * i.val / p, by
      have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) hlt
      rwa [Nat.mul_div_cancel_left (m / p) hp] at this⟩ : Fin (m / p)) = i := by
    ext; exact hdiv
  rw [hmod, hfin, Nat.add_zero, Nat.add_zero] at hx
  exact Nat.eq_of_mul_eq_mul_left hp hx

private lemma blockPerm_conj_blockShift (p m : ℕ) [NeZero p]
    (σ : Equiv.Perm (Fin (m / p))) (c : Multiplicative (Fin (m / p) → ZMod p)) :
    blockPerm p m σ * blockShift p m c * (blockPerm p m σ)⁻¹ =
      blockShift p m (Multiplicative.ofAdd (fun i => Multiplicative.toAdd c (σ⁻¹ i))) := by
  have hp : 0 < p := NeZero.pos p
  apply Equiv.ext
  intro x
  have hinv : (blockPerm p m σ)⁻¹ = blockPerm p m σ⁻¹ := (map_inv (blockPerm p m) σ).symm
  rw [hinv]
  change blockPermFun p m hp σ (blockShiftFun p m hp (Multiplicative.toAdd c)
    (blockPermFun p m hp σ⁻¹ x)) =
    blockShiftFun p m hp (fun i => Multiplicative.toAdd c (σ⁻¹ i)) x
  by_cases h : x.val < p * (m / p)
  · have hi : x.val / p < m / p := by
      have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) h
      rwa [Nat.mul_div_cancel_left (m / p) hp] at this
    have hmod_lt : x.val % p < p := Nat.mod_lt _ hp
    set i0 : Fin (m / p) := ⟨x.val / p, hi⟩
    have hlt1 : p * (σ⁻¹ i0).val + x.val % p < p * (m / p) := by
      have h2 : p * (σ⁻¹ i0).val + p ≤ p * (m / p) := by
        have := Nat.mul_le_mul_left p (σ⁻¹ i0).isLt
        simpa [Nat.mul_add] using this
      omega
    have hdiv1 : (p * (σ⁻¹ i0).val + x.val % p) / p = (σ⁻¹ i0).val := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hmod_lt, Nat.add_zero]
    have hmod1 : (p * (σ⁻¹ i0).val + x.val % p) % p = x.val % p := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hmod_lt]
    set j1 : ℕ := (x.val % p + (Multiplicative.toAdd c (σ⁻¹ i0)).val) % p
    have hj1_lt : j1 < p := Nat.mod_lt _ hp
    have hlt2 : p * (σ⁻¹ i0).val + j1 < p * (m / p) := by
      have h2 : p * (σ⁻¹ i0).val + p ≤ p * (m / p) := by
        have := Nat.mul_le_mul_left p (σ⁻¹ i0).isLt
        simpa [Nat.mul_add] using this
      omega
    have hdiv2 : (p * (σ⁻¹ i0).val + j1) / p = (σ⁻¹ i0).val := by
      rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hj1_lt, Nat.add_zero]
    have hmod2 : (p * (σ⁻¹ i0).val + j1) % p = j1 := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hj1_lt]
    have hstep1 : blockPermFun p m hp σ⁻¹ x = ⟨p * (σ⁻¹ i0).val + x.val % p, lt_of_lt_of_le hlt1 (Nat.mul_div_le m p)⟩ := by
      unfold blockPermFun
      simp only [dif_pos h]
      rfl
    rw [hstep1]
    have hstep2 : blockShiftFun p m hp (Multiplicative.toAdd c)
        ⟨p * (σ⁻¹ i0).val + x.val % p, lt_of_lt_of_le hlt1 (Nat.mul_div_le m p)⟩ =
        ⟨p * (σ⁻¹ i0).val + j1, lt_of_lt_of_le hlt2 (Nat.mul_div_le m p)⟩ := by
      unfold blockShiftFun
      simp only [dif_pos hlt1]
      ext
      dsimp only
      have hfin1 : (⟨(p * (σ⁻¹ i0).val + x.val % p) / p, by
          have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) hlt1
          rwa [Nat.mul_div_cancel_left (m / p) hp] at this⟩ : Fin (m / p)) = σ⁻¹ i0 := by
        ext; exact hdiv1
      rw [hfin1, hdiv1, hmod1]
    rw [hstep2]
    unfold blockPermFun blockShiftFun
    simp only [dif_pos hlt2, dif_pos h]
    ext
    dsimp only
    have hfin2 : (⟨(p * (σ⁻¹ i0).val + j1) / p, by
        have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) hlt2
        rwa [Nat.mul_div_cancel_left (m / p) hp] at this⟩ : Fin (m / p)) = σ⁻¹ i0 := by
      ext; exact hdiv2
    rw [hfin2, hmod2]
    have hss : σ (σ⁻¹ i0) = i0 := by simp
    rw [hss]
  · simp [blockPermFun, blockShiftFun, dif_neg h]

private lemma blockShift_eq_blockPerm_iff (p m : ℕ) [NeZero p]
    (c : Multiplicative (Fin (m / p) → ZMod p)) (σ : Equiv.Perm (Fin (m / p))) :
    blockShift p m c = blockPerm p m σ → c = 1 ∧ σ = 1 := by
  have hp : 0 < p := NeZero.pos p
  intro h
  have hσ : σ = 1 := by
    ext i
    have hlt : p * i.val < p * (m / p) := Nat.mul_lt_mul_of_pos_left i.isLt hp
    have hltm : p * i.val < m := lt_of_lt_of_le hlt (Nat.mul_div_le m p)
    have hx := congrArg Fin.val (Equiv.Perm.congr_fun h ⟨p * i.val, hltm⟩)
    simp only [blockShift, blockPerm, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.coe_fn_mk,
      blockShiftFun, blockPermFun, dif_pos hlt] at hx
    have hdiv : p * i.val / p = i.val := Nat.mul_div_cancel_left i.val hp
    have hmod : p * i.val % p = 0 := Nat.mul_mod_right p i.val
    have hfin : (⟨p * i.val / p, by
        have := Nat.div_lt_div_of_lt_of_dvd (Nat.dvd_mul_right p (m / p)) hlt
        rwa [Nat.mul_div_cancel_left (m / p) hp] at this⟩ : Fin (m / p)) = i := by
      ext; exact hdiv
    rw [hfin, hdiv, hmod, Nat.zero_add, Nat.add_zero] at hx
    have hval_lt : (Multiplicative.toAdd c i).val % p < p := Nat.mod_lt _ hp
    have hdiv_eq := congrArg (· / p) hx
    rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hval_lt, Nat.add_zero, Nat.mul_div_cancel_left _ hp] at hdiv_eq
    exact hdiv_eq.symm
  subst hσ
  rw [map_one] at h
  exact ⟨blockShift_injective p m (h.trans (map_one _).symm), rfl⟩

private lemma padicValNat_factorial_rec (p m : ℕ) [hp : Fact p.Prime] :
    (m.factorial).factorization p = m / p + ((m / p).factorial).factorization p := by
  rw [Nat.factorization_def _ hp.out, Nat.factorization_def _ hp.out]
  let b := Nat.log p m + 2
  have hb1 : Nat.log p m < b := by omega
  have hb2 : Nat.log p (m / p) < b - 1 := by
    by_cases hm : m < p
    · rw [Nat.div_eq_of_lt hm]; simp [b]
    · have : Nat.log p (m / p) + 1 = Nat.log p m := by
        rw [Nat.log_div_base]
        have : 1 ≤ Nat.log p m := Nat.le_log_of_pow_le hp.out.one_lt (by simpa using (not_lt.mp hm))
        omega
      omega
  rw [padicValNat_factorial hb1, padicValNat_factorial hb2]
  have hsplit : Finset.Ico 1 b = insert 1 (Finset.Ico 2 b) := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
  rw [hsplit, Finset.sum_insert (by simp), pow_one]
  congr 1
  let f : ℕ ↪ ℕ := ⟨fun k => k + 1, fun _ _ h => Nat.add_right_cancel h⟩
  have hshift : Finset.Ico 2 b = (Finset.Ico 1 (b - 1)).map f := by
    ext k; simp only [Finset.mem_Ico, Finset.mem_map]
    constructor
    · intro ⟨h1, h2⟩; exact ⟨k - 1, ⟨by omega, by omega⟩, by change k - 1 + 1 = k; omega⟩
    · rintro ⟨j, ⟨h1, h2⟩, rfl⟩; change 2 ≤ j + 1 ∧ j + 1 < b; omega
  rw [hshift, Finset.sum_map]
  refine Finset.sum_congr rfl fun j _ => ?_
  change m / p ^ (j + 1) = (m / p) / p ^ j
  rw [pow_succ', Nat.div_div_eq_div_mul]

private def wreathSylow (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) : Sylow p (Equiv.Perm (Fin m)) :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  let Bm : Subgroup (Equiv.Perm (Fin m)) := (blockShift p m).range
  let Qm : Subgroup (Equiv.Perm (Fin m)) := Bm ⊔ Qr.toSubgroup.map (blockPerm p m)
  Sylow.ofCard Qm (by
    -- Bijection (Fin (m/p) -> ZMod p) x Qr -> Qm sending (c, q) -> blockShift c * blockPerm q
    let e : Multiplicative (Fin (m / p) → ZMod p) × Qr → Qm := fun x =>
      ⟨blockShift p m x.1 * blockPerm p m x.2.1,
        Subgroup.mul_mem _ (Subgroup.mem_sup_left ⟨x.1, rfl⟩)
          (Subgroup.mem_sup_right ⟨x.2.1, x.2.2, rfl⟩)⟩
    have hinj : Function.Injective e := by
      rintro ⟨c1, q1⟩ ⟨c2, q2⟩ h
      have h' : blockShift p m c1 * blockPerm p m q1.1 =
          blockShift p m c2 * blockPerm p m q2.1 := congrArg Subtype.val h
      have heq : blockShift p m (c2⁻¹ * c1) = blockPerm p m (q2.1 * q1.1⁻¹) := by
        rw [map_mul, map_inv, map_mul, map_inv]
        have : (blockShift p m c2)⁻¹ * (blockShift p m c1 * blockPerm p m q1.1) * (blockPerm p m q1.1)⁻¹
            = (blockShift p m c2)⁻¹ * (blockShift p m c2 * blockPerm p m q2.1) * (blockPerm p m q1.1)⁻¹ := by
          rw [h']
        simpa [mul_assoc] using this
      obtain ⟨hc, hq⟩ := blockShift_eq_blockPerm_iff p m _ _ heq
      have hc' : c1 = c2 := by
        have := congrArg (c2 * ·) hc; simpa [mul_assoc] using this
      have hq' : q1 = q2 := Subtype.ext (by
        have := congrArg (· * q1.1) hq; simpa [mul_assoc] using this.symm)
      exact Prod.ext hc' hq'
    have hsurj : Function.Surjective e := by
      rintro ⟨g, hg⟩
      -- Show that the set of products b * q is a subgroup containing Bm and Qr.map blockPerm
      let S : Subgroup (Equiv.Perm (Fin m)) :=
        { carrier := {x | ∃ (c : Multiplicative (Fin (m / p) → ZMod p)) (q : Qr),
            x = blockShift p m c * blockPerm p m q.1}
          one_mem' := ⟨1, 1, by simp⟩
          mul_mem' := by
            rintro _ _ ⟨c1, q1, rfl⟩ ⟨c2, q2, rfl⟩
            refine ⟨c1 * Multiplicative.ofAdd (fun i => Multiplicative.toAdd c2 (q1.1⁻¹ i)),
              q1 * q2, ?_⟩
            rw [map_mul, Subgroup.coe_mul, map_mul, ← blockPerm_conj_blockShift p m q1.1 c2]
            group
          inv_mem' := by
            rintro _ ⟨c, q, rfl⟩
            refine ⟨Multiplicative.ofAdd (fun i => Multiplicative.toAdd c⁻¹ (q.1 i)), q⁻¹, ?_⟩
            have hconj := blockPerm_conj_blockShift p m q.1⁻¹ c⁻¹
            simp only [inv_inv] at hconj
            rw [← hconj, Subgroup.coe_inv]
            simp only [map_inv]
            group }
      have hQm_le : Qm ≤ S := sup_le
        (by rintro _ ⟨c, rfl⟩; exact ⟨c, 1, by simp⟩)
        (by rintro _ ⟨q, hq, rfl⟩; exact ⟨1, ⟨q, hq⟩, by simp⟩)
      obtain ⟨c, q, hcq⟩ := hQm_le hg
      exact ⟨(c, q), Subtype.ext hcq.symm⟩
    have hcard : Nat.card Qm = Nat.card (Multiplicative (Fin (m / p) → ZMod p) × Qr) :=
      (Nat.card_congr (Equiv.ofBijective e ⟨hinj, hsurj⟩)).symm
    rw [hcard, Nat.card_prod]
    have hB : Nat.card (Multiplicative (Fin (m / p) → ZMod p)) = p ^ (m / p) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr Multiplicative.toAdd]
      simp [ZMod.card]
    have hQ : Nat.card Qr = p ^ ((m / p).factorial).factorization p := by
      have h1 := Qr.card_eq_multiplicity
      rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin (m / p))), Fintype.card_perm, Fintype.card_fin] at h1
      exact h1
    rw [hB, hQ, ← pow_add, ← padicValNat_factorial_rec p m]
    congr 2
    rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m)), Fintype.card_perm, Fintype.card_fin])

/-! ### Section 4: Gaussian subspace bound, nilpotent T-invariant subspaces, and Burnside averaging -/

private lemma phi_zero_left {d : ℝ} (hd : 0 ≤ d) : phi 0 d = 0 := by
  unfold phi
  split_ifs with h
  · have : d = 0 := le_antisymm h hd
    subst this; norm_num
  · simp

private lemma Bexp_rec_le {r n0 n1 d : ℝ}
    (hn1 : 0 < n1) (hn10 : n1 ≤ n0) (hn1r : n1 ≤ r - n0) (hd : 0 ≤ d) :
    Bexp (r - n0) n1 d + phi n0 d ≤ Bexp r n0 d := by
  have hn0 : 0 < n0 := lt_of_lt_of_le hn1 hn10
  have hrn0 : 0 < r - n0 := lt_of_lt_of_le hn1 hn1r
  by_cases h : r / 2 ≤ n0
  · have hB1 : Bexp (r - n0) n1 d ≤ Bexp (r - n0) (r - n0) d :=
      Bexp_mono_n0 hn1 hn1r le_rfl hd
    have hB2 : Bexp (r - n0) (r - n0) d = phi (r - n0) d := by
      unfold Bexp
      rw [if_pos (by linarith), sub_self, phi_zero_left hd, add_zero]
    have hB3 : Bexp r n0 d = phi n0 d + phi (r - n0) d := by
      unfold Bexp; exact if_pos h
    linarith
  · have hB1 : Bexp (r - n0) n1 d ≤ Bexp (r - n0) n0 d :=
      Bexp_mono_n0 hn1 hn10 (by linarith) hd
    have hB3 : Bexp r n0 d = (r / n0) * phi n0 d := by
      unfold Bexp; exact if_neg h
    rw [hB3]
    suffices hstep : Bexp (r - n0) n0 d + phi n0 d ≤ (r / n0) * phi n0 d by linarith
    unfold Bexp
    split_ifs with h2
    · set rem : ℝ := r - n0 - n0
      have hrem0 : 0 ≤ rem := by linarith
      have hrem_le : rem ≤ n0 := by linarith
      have hdm : n0 * phi rem d ≤ rem * phi n0 d := phi_div_mono hrem0 hrem_le hd
      have hdiv : phi rem d ≤ (rem / n0) * phi n0 d := by
        rw [show (rem / n0) * phi n0 d = (rem * phi n0 d) / n0 by ring, le_div_iff₀ hn0]
        linarith
      have hsum : phi n0 d + (rem / n0) * phi n0 d + phi n0 d = (r / n0) * phi n0 d := by
        have hrem_eq : rem = r - 2 * n0 := by ring
        rw [hrem_eq]; field_simp [hn0.ne']; ring
      linarith
    · have hsum : (r - n0) / n0 * phi n0 d + phi n0 d = (r / n0) * phi n0 d := by
        field_simp [hn0.ne']; ring
      linarith

private lemma finite_submodule {p : ℕ} [Fact p.Prime]
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Finite (Submodule (ZMod p) V) :=
  Finite.of_injective (fun L : Submodule (ZMod p) V => (L : Set V)) SetLike.coe_injective

private lemma summable_of_finite {α : Type*} [Finite α] (f : α → ℝ) : Summable f := by
  letI := Fintype.ofFinite α
  exact (hasSum_fintype f).summable

private lemma card_zmod_module {p : ℕ} [hp : Fact p.Prime]
    (V : Type*) [AddCommGroup V] [Module (ZMod p) V] [Finite V] :
    Nat.card V = p ^ Module.finrank (ZMod p) V := by
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  let b := Module.finBasis (ZMod p) V
  rw [Nat.card_congr b.equivFun.toEquiv, Nat.card_eq_fintype_card]
  simp [ZMod.card]

private lemma two_pow_mul_card_linIndep_ge {p : ℕ} [hp : Fact p.Prime]
    {W : Type*} [AddCommGroup W] [Module (ZMod p) W] [Finite W] :
    ∀ j : ℕ, j ≤ Module.finrank (ZMod p) W →
      (p ^ Module.finrank (ZMod p) W) ^ j ≤
        2 ^ j * Nat.card {f : Fin j → W // LinearIndependent (ZMod p) f} := by
  intro j
  induction j with
  | zero =>
    intro _
    simp only [pow_zero, one_mul]
    haveI : Nonempty {f : Fin 0 → W // LinearIndependent (ZMod p) f} :=
      ⟨⟨Fin.elim0, linearIndependent_empty_type⟩⟩
    exact Nat.card_pos
  | succ j ih =>
    intro hj
    have ih' := ih (Nat.le_of_succ_le hj)
    set n := Module.finrank (ZMod p) W
    let A := {f : Fin j → W // LinearIndependent (ZMod p) f}
    let B (f : A) := {v : W // v ∉ Submodule.span (ZMod p) (Set.range f.1)}
    let φ : (Σ f : A, B f) → {g : Fin (j + 1) → W // LinearIndependent (ZMod p) g} := fun x =>
      ⟨Fin.snoc x.1.1 x.2.1, by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        rw [Fin.sum_univ_castSucc] at hc
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
        have hlast : c (Fin.last j) = 0 := by
          by_contra hne
          have hmem : x.2.1 ∈ Submodule.span (ZMod p) (Set.range x.1.1) := by
            have h1 : c (Fin.last j) • x.2.1 = -(∑ i : Fin j, c i.castSucc • x.1.1 i) :=
              eq_neg_of_add_eq_zero_right hc
            have h2 : x.2.1 = (c (Fin.last j))⁻¹ • (-(∑ i : Fin j, c i.castSucc • x.1.1 i)) := by
              rw [← h1, inv_smul_smul₀ hne]
            rw [h2]
            refine Submodule.smul_mem _ _ (Submodule.neg_mem _ (Submodule.sum_mem _ fun i _ => ?_))
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
          exact x.2.2 hmem
        rw [hlast, zero_smul, add_zero] at hc
        have hcast := Fintype.linearIndependent_iff.mp x.1.2 (fun i => c i.castSucc) hc
        intro i
        refine Fin.lastCases hlast (fun k => hcast k) i⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨f1, v1⟩ ⟨f2, v2⟩ h
      have hfun : (Fin.snoc f1.1 v1.1 : Fin (j + 1) → W) = Fin.snoc f2.1 v2.1 := by
        simpa [φ] using congrArg Subtype.val h
      have hf : f1 = f2 := Subtype.ext (funext fun i => by
        have := congrFun hfun i.castSucc
        simpa using this)
      subst hf
      have hv : v1 = v2 := Subtype.ext (by
        have := congrFun hfun (Fin.last j)
        simpa using this)
      rw [hv]
    have hcard_B : ∀ f : A, p ^ n ≤ 2 * Nat.card (B f) := by
      intro f
      set S := Submodule.span (ZMod p) (Set.range f.1)
      have hS_finrank : Module.finrank (ZMod p) S = j := by
        rw [finrank_span_eq_card f.2, Fintype.card_fin]
      have hS_card : Nat.card S = p ^ j := by
        rw [card_zmod_module (p := p) S, hS_finrank]
      have hW_card : Nat.card W = p ^ n := card_zmod_module (p := p) W
      have hsum : Nat.card S + Nat.card (B f) = Nat.card W := by
        let _ := Fintype.ofFinite W
        rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
        have hcompl := Fintype.card_subtype_compl (fun v : W => v ∈ S)
        have hle := Fintype.card_subtype_le (fun v : W => v ∈ S)
        change Fintype.card {v : W // v ∈ S} + Fintype.card {v : W // v ∉ S} = Fintype.card W
        omega
      have hpow : 2 * p ^ j ≤ p ^ n := by
        calc 2 * p ^ j ≤ p * p ^ j := Nat.mul_le_mul_right _ hp.out.two_le
          _ = p ^ (j + 1) := (pow_succ' p j).symm
          _ ≤ p ^ n := Nat.pow_le_pow_right hp.out.pos hj
      omega
    have hcard_sigma : Nat.card (Σ f : A, B f) ≤
        Nat.card {g : Fin (j + 1) → W // LinearIndependent (ZMod p) g} :=
      Nat.card_le_card_of_injective φ hφ_inj
    have h2sigma : Nat.card A * p ^ n ≤ 2 * Nat.card (Σ f : A, B f) := by
      letI := Fintype.ofFinite A
      haveI : ∀ f : A, Fintype (B f) := fun f => Fintype.ofFinite (B f)
      rw [Nat.card_eq_fintype_card (α := A), Nat.card_eq_fintype_card (α := Σ f : A, B f),
        Fintype.card_sigma, Finset.mul_sum]
      calc Fintype.card A * p ^ n = ∑ _f : A, p ^ n := by simp
        _ ≤ ∑ f : A, 2 * Fintype.card (B f) := Finset.sum_le_sum fun f _ => by
            simpa [Nat.card_eq_fintype_card] using hcard_B f
    calc (p ^ n) ^ (j + 1) = (p ^ n) ^ j * p ^ n := pow_succ _ j
      _ ≤ (2 ^ j * Nat.card A) * p ^ n := Nat.mul_le_mul_right _ ih'
      _ = 2 ^ j * (Nat.card A * p ^ n) := by ring
      _ ≤ 2 ^ j * (2 * Nat.card (Σ f : A, B f)) := Nat.mul_le_mul_left _ h2sigma
      _ ≤ 2 ^ j * (2 * Nat.card {g : Fin (j + 1) → W // LinearIndependent (ZMod p) g}) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hcard_sigma)
      _ = 2 ^ (j + 1) * Nat.card {g : Fin (j + 1) → W // LinearIndependent (ZMod p) g} := by ring

private lemma card_submodules_finrank_le {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (k : ℕ) (hk : k ≤ Module.finrank (ZMod p) V) :
    Nat.card {L : Submodule (ZMod p) V // Module.finrank (ZMod p) L = k} ≤
      2 ^ k * p ^ (k * (Module.finrank (ZMod p) V - k)) := by
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  haveI : Finite (Submodule (ZMod p) V) := finite_submodule V
  set a := Module.finrank (ZMod p) V
  let Sk := {L : Submodule (ZMod p) V // Module.finrank (ZMod p) L = k}
  let LI (L : Sk) := {f : Fin k → L.1 // LinearIndependent (ZMod p) f}
  let ψ : (Σ L : Sk, LI L) → (Fin k → V) := fun x i => (x.2.1 i).1
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨⟨L1, hL1⟩, ⟨f1, hf1⟩⟩ ⟨⟨L2, hL2⟩, ⟨f2, hf2⟩⟩ h
    haveI : Module.Finite (ZMod p) L1 := Module.Finite.of_finite
    haveI : Module.Finite (ZMod p) L2 := Module.Finite.of_finite
    have hspan1 : Submodule.span (ZMod p) (Set.range (fun i => (f1 i).1)) = L1 := by
      have htop : Submodule.span (ZMod p) (Set.range f1) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hf1, Fintype.card_fin, hL1])
      have hmap : (Submodule.span (ZMod p) (Set.range f1)).map L1.subtype =
          Submodule.span (ZMod p) (Set.range (fun i => (f1 i).1)) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap, htop, Submodule.map_top, Submodule.range_subtype]
    have hspan2 : Submodule.span (ZMod p) (Set.range (fun i => (f2 i).1)) = L2 := by
      have htop : Submodule.span (ZMod p) (Set.range f2) = ⊤ :=
        Submodule.eq_top_of_finrank_eq (by rw [finrank_span_eq_card hf2, Fintype.card_fin, hL2])
      have hmap : (Submodule.span (ZMod p) (Set.range f2)).map L2.subtype =
          Submodule.span (ZMod p) (Set.range (fun i => (f2 i).1)) := by
        rw [Submodule.map_span, ← Set.range_comp]; rfl
      rw [← hmap, htop, Submodule.map_top, Submodule.range_subtype]
    have hL : L1 = L2 := by
      dsimp [ψ] at h
      rw [← hspan1, ← hspan2, h]
    subst hL
    have hf : f1 = f2 := funext fun i => Subtype.ext (congrFun h i)
    subst hf
    rfl
  have hcard_le : Nat.card (Σ L : Sk, LI L) ≤ Nat.card (Fin k → V) :=
    Nat.card_le_card_of_injective ψ hψ_inj
  have hcard_fun : Nat.card (Fin k → V) = p ^ (a * k) := by
    let _ := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      card_zmod_module (p := p) V, ← pow_mul]
  have hlb : Nat.card Sk * (p ^ k) ^ k ≤ 2 ^ k * Nat.card (Σ L : Sk, LI L) := by
    letI := Fintype.ofFinite Sk
    haveI : ∀ L : Sk, Fintype (LI L) := fun L => Fintype.ofFinite (LI L)
    rw [Nat.card_eq_fintype_card (α := Sk), Nat.card_eq_fintype_card (α := Σ L : Sk, LI L),
      Fintype.card_sigma, Finset.mul_sum]
    calc Fintype.card Sk * (p ^ k) ^ k = ∑ _L : Sk, (p ^ k) ^ k := by simp
      _ ≤ ∑ L : Sk, 2 ^ k * Fintype.card (LI L) := Finset.sum_le_sum fun L _ => by
          have h := two_pow_mul_card_linIndep_ge (W := L.1) k (by rw [L.2])
          rw [L.2, Nat.card_eq_fintype_card] at h
          exact h
  have hmul : Nat.card Sk * p ^ (k * k) ≤ (2 ^ k * p ^ (k * (a - k))) * p ^ (k * k) := by
    calc Nat.card Sk * p ^ (k * k) = Nat.card Sk * (p ^ k) ^ k := by rw [pow_mul]
      _ ≤ 2 ^ k * Nat.card (Σ L : Sk, LI L) := hlb
      _ ≤ 2 ^ k * p ^ (a * k) := by rw [← hcard_fun]; exact Nat.mul_le_mul_left _ hcard_le
      _ = 2 ^ k * (p ^ (k * (a - k)) * p ^ (k * k)) := by
          rw [← pow_add]
          congr 2
          have : k * (a - k) + k * k = a * k := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hk, Nat.mul_comm]
          rw [this]
      _ = (2 ^ k * p ^ (k * (a - k))) * p ^ (k * k) := by ring
  exact Nat.le_of_mul_le_mul_right hmul (pow_pos hp.out.pos (k * k))

private lemma sum_two_pow_le_four_pow (a : ℕ) :
    (∑ k ∈ Finset.range (a + 1), (2 : ℝ) ^ k) ≤ (4 : ℝ) ^ a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ]
    have hpow : (2 : ℝ) ^ a ≤ (4 : ℝ) ^ a := pow_le_pow_left₀ (by norm_num) (by norm_num) a
    have h4pos : (0 : ℝ) ≤ (4 : ℝ) ^ a := by positivity
    have h2 : (2 : ℝ) ^ (a + 1) = 2 * (2 : ℝ) ^ a := by ring
    have h4 : (4 : ℝ) ^ (a + 1) = 4 * (4 : ℝ) ^ a := by ring
    linarith

private lemma sum_submodules_weighted_le {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (d : ℝ) (hd : 0 ≤ d) :
    ∑' L : Submodule (ZMod p) V,
      (p : ℝ) ^ (((Module.finrank (ZMod p) V - Module.finrank (ZMod p) L : ℕ) : ℝ) * d) ≤
      (4 : ℝ) ^ Module.finrank (ZMod p) V * (p : ℝ) ^ phi (Module.finrank (ZMod p) V : ℝ) d := by
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  haveI : Finite (Submodule (ZMod p) V) := finite_submodule V
  letI := Fintype.ofFinite (Submodule (ZMod p) V)
  set a := Module.finrank (ZMod p) V
  rw [tsum_fintype]
  have hmaps : ∀ L ∈ (Finset.univ : Finset (Submodule (ZMod p) V)),
      Module.finrank (ZMod p) L ∈ Finset.range (a + 1) := fun L _ =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Submodule.finrank_le L))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have h1p : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.one_lt.le
  have hterm : ∀ k ∈ Finset.range (a + 1),
      (∑ L ∈ Finset.univ.filter (fun L : Submodule (ZMod p) V => Module.finrank (ZMod p) L = k),
        (p : ℝ) ^ (((a - Module.finrank (ZMod p) L : ℕ) : ℝ) * d)) ≤
        (2 : ℝ) ^ k * (p : ℝ) ^ phi (a : ℝ) d := by
    intro k hk
    have hk_le : k ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcongr : (∑ L ∈ Finset.univ.filter (fun L : Submodule (ZMod p) V => Module.finrank (ZMod p) L = k),
        (p : ℝ) ^ (((a - Module.finrank (ZMod p) L : ℕ) : ℝ) * d)) =
        ((Finset.univ.filter (fun L : Submodule (ZMod p) V => Module.finrank (ZMod p) L = k)).card : ℝ) *
          (p : ℝ) ^ (((a - k : ℕ) : ℝ) * d) := by
      rw [Finset.sum_congr rfl (fun L hL => by
        rw [(Finset.mem_filter.mp hL).2]), Finset.sum_const, nsmul_eq_mul]
    rw [hcongr]
    have hcard_eq : (Finset.univ.filter (fun L : Submodule (ZMod p) V => Module.finrank (ZMod p) L = k)).card =
        Nat.card {L : Submodule (ZMod p) V // Module.finrank (ZMod p) L = k} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hcard_le : ((Finset.univ.filter (fun L : Submodule (ZMod p) V => Module.finrank (ZMod p) L = k)).card : ℝ) ≤
        (2 : ℝ) ^ k * (p : ℝ) ^ (k * (a - k)) := by
      rw [hcard_eq]
      exact_mod_cast card_submodules_finrank_le (V := V) k hk_le
    have hpos : (0 : ℝ) ≤ (p : ℝ) ^ (((a - k : ℕ) : ℝ) * d) := Real.rpow_nonneg (by positivity) _
    calc ((Finset.univ.filter _).card : ℝ) * (p : ℝ) ^ (((a - k : ℕ) : ℝ) * d)
        ≤ ((2 : ℝ) ^ k * (p : ℝ) ^ (k * (a - k))) * (p : ℝ) ^ (((a - k : ℕ) : ℝ) * d) :=
          mul_le_mul_of_nonneg_right hcard_le hpos
      _ = (2 : ℝ) ^ k * ((p : ℝ) ^ ((k * (a - k) : ℕ) : ℝ) * (p : ℝ) ^ (((a - k : ℕ) : ℝ) * d)) := by
          rw [Real.rpow_natCast]; ring
      _ = (2 : ℝ) ^ k * (p : ℝ) ^ (((k * (a - k) : ℕ) : ℝ) + ((a - k : ℕ) : ℝ) * d) := by
          rw [← Real.rpow_add (by exact_mod_cast hp.out.pos)]
      _ ≤ (2 : ℝ) ^ k * (p : ℝ) ^ phi (a : ℝ) d := by
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le h1p ?_) (by positivity)
          have hcast : (((k * (a - k) : ℕ) : ℝ) + ((a - k : ℕ) : ℝ) * d) =
              (k : ℝ) * ((a : ℝ) - (k : ℝ)) + ((a : ℝ) - (k : ℝ)) * d := by
            push_cast [Nat.cast_sub hk_le]; ring
          rw [hcast]
          exact phi_quad_bound (Nat.cast_nonneg k)
  calc ∑ k ∈ Finset.range (a + 1),
        ∑ L ∈ Finset.univ.filter (fun L : Submodule (ZMod p) V => Module.finrank (ZMod p) L = k),
          (p : ℝ) ^ (((a - Module.finrank (ZMod p) L : ℕ) : ℝ) * d)
      ≤ ∑ k ∈ Finset.range (a + 1), (2 : ℝ) ^ k * (p : ℝ) ^ phi (a : ℝ) d :=
        Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (a + 1), (2 : ℝ) ^ k) * (p : ℝ) ^ phi (a : ℝ) d :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (4 : ℝ) ^ a * (p : ℝ) ^ phi (a : ℝ) d :=
        mul_le_mul_of_nonneg_right (sum_two_pow_le_four_pow a) (Real.rpow_nonneg (by positivity) _)

private lemma finrank_ker_pos_of_nilpotent {p : ℕ} [Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Finite V]
    (T : V →ₗ[ZMod p] V) (hT : ∃ N : ℕ, T ^ N = 0)
    (hr : 0 < Module.finrank (ZMod p) V) :
    0 < Module.finrank (ZMod p) (LinearMap.ker T) := by
  haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
  obtain ⟨N, hTN⟩ := hT
  by_contra h0
  have hker0 : Module.finrank (ZMod p) (LinearMap.ker T) = 0 := Nat.eq_zero_of_not_pos h0
  have hker_bot : LinearMap.ker T = ⊥ := Submodule.finrank_eq_zero.mp hker0
  have hinj : Function.Injective T := LinearMap.ker_eq_bot.mp hker_bot
  have hinj_pow : ∀ k : ℕ, Function.Injective (T ^ k) := by
    intro k
    induction k with
    | zero => exact Function.injective_id
    | succ k ih =>
      rw [pow_succ']
      exact hinj.comp ih
  have hN_inj := hinj_pow N
  rw [hTN] at hN_inj
  have hsub : Subsingleton V := ⟨fun x y => hN_inj (by simp)⟩
  have hr0 : Module.finrank (ZMod p) V = 0 := Module.finrank_zero_of_subsingleton
  omega

private lemma sum_T_invariant_weighted_le {p : ℕ} [hp : Fact p.Prime] :
    ∀ (r : ℕ) (V : Type) [AddCommGroup V] [Module (ZMod p) V] [Finite V],
      Module.finrank (ZMod p) V = r → 0 < r →
      ∀ (T : V →ₗ[ZMod p] V), (∃ N : ℕ, T ^ N = 0) →
      ∀ (d : ℝ), 0 ≤ d →
      ∑' K : {K : Submodule (ZMod p) V // K.map T ≤ K},
        (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * d) ≤
        (4 : ℝ) ^ r *
          (p : ℝ) ^ Bexp (r : ℝ) (Module.finrank (ZMod p) (LinearMap.ker T) : ℝ) d := by
  intro r
  induction r using Nat.strong_induction_on with
  | h r ih =>
    intro V _ _ _ hr_eq hr_pos T hT d hd
    haveI : Module.Finite (ZMod p) V := Module.Finite.of_finite
    haveI : Finite (Submodule (ZMod p) V) := finite_submodule V
    set W : Submodule (ZMod p) V := LinearMap.range T
    set r1 := Module.finrank (ZMod p) W
    set n0 := Module.finrank (ZMod p) (LinearMap.ker T)
    have hrn : r1 + n0 = r := by
      rw [← hr_eq]
      exact LinearMap.finrank_range_add_finrank_ker T
    have hn0_pos : 0 < n0 := finrank_ker_pos_of_nilpotent T hT (by omega)
    by_cases hr1 : r1 = 0
    · have hn0_eq : n0 = r := by omega
      rw [hn0_eq]
      have hB : Bexp (r : ℝ) (r : ℝ) d = phi (r : ℝ) d := by
        unfold Bexp
        rw [if_pos (by linarith), sub_self, phi_zero_left hd, add_zero]
      rw [hB]
      have hle : (∑' K : {K : Submodule (ZMod p) V // K.map T ≤ K},
            (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * d)) ≤
          ∑' L : Submodule (ZMod p) V,
            (p : ℝ) ^ (((r - Module.finrank (ZMod p) L : ℕ) : ℝ) * d) := by
        let _ := Fintype.ofFinite (Submodule (ZMod p) V)
        rw [tsum_fintype, tsum_fintype]
        calc ∑ K : {K : Submodule (ZMod p) V // K.map T ≤ K},
              (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * d)
            = ∑ L ∈ Finset.univ.filter (fun L : Submodule (ZMod p) V => L.map T ≤ L),
                (p : ℝ) ^ (((r - Module.finrank (ZMod p) L : ℕ) : ℝ) * d) :=
              (Finset.sum_subtype (Finset.univ.filter (fun L : Submodule (ZMod p) V => L.map T ≤ L))
                (fun L => by simp)
                (fun L => (p : ℝ) ^ (((r - Module.finrank (ZMod p) L : ℕ) : ℝ) * d))).symm
          _ ≤ ∑ L ∈ (Finset.univ : Finset (Submodule (ZMod p) V)),
                (p : ℝ) ^ (((r - Module.finrank (ZMod p) L : ℕ) : ℝ) * d) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                fun _ _ _ => Real.rpow_nonneg (by positivity) _
      have hsub := sum_submodules_weighted_le (p := p) (V := V) d hd
      rw [hr_eq] at hsub
      exact le_trans hle hsub
    · have hr1_pos : 0 < r1 := Nat.pos_of_ne_zero hr1
      have hr1_lt : r1 < r := by omega
      let T1 : W →ₗ[ZMod p] W :=
        { toFun := fun w => ⟨T w.1, ⟨w.1, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
      have hT1_pow : ∀ k : ℕ, ∀ w : W, ((T1 ^ k) w).1 = (T ^ k) w.1 := by
        intro k
        induction k with
        | zero => intro w; rfl
        | succ k ihk =>
          intro w
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          exact congrArg T (ihk w)
      have hT1_nilp : ∃ N : ℕ, T1 ^ N = 0 := by
        obtain ⟨N, hTN⟩ := hT
        refine ⟨N, LinearMap.ext fun w => Subtype.ext ?_⟩
        rw [hT1_pow N w, hTN]
        rfl
      set n1 := Module.finrank (ZMod p) (LinearMap.ker T1)
      have hn1_pos : 0 < n1 := finrank_ker_pos_of_nilpotent T1 hT1_nilp hr1_pos
      have hn1_le_n0 : n1 ≤ n0 := by
        let ι : LinearMap.ker T1 →ₗ[ZMod p] LinearMap.ker T :=
          { toFun := fun x => ⟨x.1.1, by
              change T x.1.1 = 0
              have hx := congrArg Subtype.val x.2
              exact hx⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hι_inj : Function.Injective ι := fun x y h => by
          dsimp [ι] at h
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
        exact LinearMap.finrank_le_finrank_of_injective hι_inj
      have hn1_le_r1 : n1 ≤ r1 := Submodule.finrank_le _
      let InvT := {K : Submodule (ZMod p) V // K.map T ≤ K}
      let InvT1 := {K1 : Submodule (ZMod p) W // K1.map T1 ≤ K1}
      let U (K1 : InvT1) : Submodule (ZMod p) V := K1.1.map W.subtype
      let M (K1 : InvT1) : Submodule (ZMod p) V := (U K1).comap T
      let U0 (K1 : InvT1) : Submodule (ZMod p) (M K1) := (U K1).comap (M K1).subtype
      let Q (K1 : InvT1) := (M K1) ⧸ (U0 K1)
      have hU_le_M : ∀ K1 : InvT1, U K1 ≤ M K1 := by
        intro K1 x hx
        rcases hx with ⟨w, hw, rfl⟩
        change T w.1 ∈ U K1
        exact ⟨T1 w, K1.2 ⟨w, hw, rfl⟩, rfl⟩
      have hfinrank_U : ∀ K1 : InvT1, Module.finrank (ZMod p) (U K1) = Module.finrank (ZMod p) K1.1 :=
        fun K1 => (Submodule.equivMapOfInjective W.subtype Subtype.val_injective K1.1).finrank_eq.symm
      have hfinrank_U0 : ∀ K1 : InvT1, Module.finrank (ZMod p) (U0 K1) = Module.finrank (ZMod p) K1.1 := by
        intro K1
        rw [← hfinrank_U K1]
        have hmap : (U0 K1).map (M K1).subtype = U K1 := by
          rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hU_le_M K1)]
        rw [← hmap]
        exact (Submodule.equivMapOfInjective (M K1).subtype Subtype.val_injective (U0 K1)).finrank_eq
      have hfinrank_Q : ∀ K1 : InvT1, Module.finrank (ZMod p) (Q K1) = n0 := by
        intro K1
        let φ : M K1 →ₗ[ZMod p] U K1 :=
          { toFun := fun x => ⟨T x.1, x.2⟩
            map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
            map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
        have hφ_surj : Function.Surjective φ := by
          rintro ⟨u, hu⟩
          rcases hu with ⟨⟨w, ⟨v, rfl⟩⟩, hw, rfl⟩
          refine ⟨⟨v, ⟨⟨T v, ⟨v, rfl⟩⟩, hw, rfl⟩⟩, rfl⟩
        have hrange : Module.finrank (ZMod p) (LinearMap.range φ) = Module.finrank (ZMod p) (U K1) := by
          rw [LinearMap.range_eq_top.mpr hφ_surj, finrank_top]
        have hker : Module.finrank (ZMod p) (LinearMap.ker φ) = n0 := by
          let e : LinearMap.ker φ ≃ₗ[ZMod p] LinearMap.ker T :=
            { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
              invFun := fun x => ⟨⟨x.1, by
                change T x.1 ∈ U K1
                rw [LinearMap.mem_ker.mp x.2]
                exact Submodule.zero_mem _⟩, Subtype.ext x.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          exact e.finrank_eq
        have hM : Module.finrank (ZMod p) (M K1) = Module.finrank (ZMod p) (U K1) + n0 := by
          have := LinearMap.finrank_range_add_finrank_ker φ
          omega
        have hQ := Submodule.finrank_quotient_add_finrank (U0 K1)
        have hU0 := hfinrank_U0 K1
        have hU := hfinrank_U K1
        change Module.finrank (ZMod p) ((M K1) ⧸ (U0 K1)) = n0
        omega
      let toK1 (K : InvT) : InvT1 :=
        ⟨K.1.comap W.subtype, by
          rintro _ ⟨w, hw, rfl⟩
          exact K.2 ⟨w.1, hw, rfl⟩⟩
      have hU_le_K : ∀ K : InvT, U (toK1 K) ≤ K.1 := by
        intro K x hx
        rcases hx with ⟨w, hw, rfl⟩
        exact hw
      have hK_le_M : ∀ K : InvT, K.1 ≤ M (toK1 K) := by
        intro K x hx
        change T x ∈ U (toK1 K)
        exact ⟨⟨T x, ⟨x, rfl⟩⟩, K.2 ⟨x, hx, rfl⟩, rfl⟩
      let ψ : InvT → (Σ K1 : InvT1, Submodule (ZMod p) (Q K1)) := fun K =>
        ⟨toK1 K, (K.1.comap (M (toK1 K)).subtype).map (U0 (toK1 K)).mkQ⟩
      have hψ_inj : Function.Injective ψ := by
        intro K K' h
        have h1 : toK1 K = toK1 K' := congrArg Sigma.fst h
        have h2 : ∀ (K1 K1' : InvT1) (A : Submodule (ZMod p) (Q K1)) (B : Submodule (ZMod p) (Q K1')),
            (⟨K1, A⟩ : Σ c : InvT1, Submodule (ZMod p) (Q c)) = ⟨K1', B⟩ →
            ∀ (heq : K1 = K1'), A = heq ▸ B := by
          intro K1 K1' A B hpair heq
          subst heq
          exact eq_of_heq (Sigma.mk.inj_iff.mp hpair).2
        have hmap_eq : (K.1.comap (M (toK1 K)).subtype).map (U0 (toK1 K)).mkQ =
            h1 ▸ ((K'.1.comap (M (toK1 K')).subtype).map (U0 (toK1 K')).mkQ) :=
          h2 _ _ _ _ h h1
        have hrec : ∀ (K1 K1' : InvT1) (heq : K1 = K1'),
            (heq ▸ ((K'.1.comap (M K1').subtype).map (U0 K1').mkQ) : Submodule (ZMod p) (Q K1)) =
              (K'.1.comap (M K1).subtype).map (U0 K1).mkQ := by
          intro K1 K1' heq; subst heq; rfl
        rw [hrec _ _ h1] at hmap_eq
        have hU0_le_K : U0 (toK1 K) ≤ K.1.comap (M (toK1 K)).subtype := fun x hx =>
          hU_le_K K hx
        have hU0_le_K' : U0 (toK1 K) ≤ K'.1.comap (M (toK1 K)).subtype := fun x hx => by
          set v : V := x.1
          have hv : v ∈ U (toK1 K) := hx
          rw [h1] at hv
          exact hU_le_K K' hv
        have hcomap_eq : K.1.comap (M (toK1 K)).subtype = K'.1.comap (M (toK1 K)).subtype := by
          have hA := congrArg (Submodule.comap (U0 (toK1 K)).mkQ) hmap_eq
          rw [Submodule.comap_map_eq, Submodule.comap_map_eq, Submodule.ker_mkQ,
            sup_eq_left.mpr hU0_le_K, sup_eq_left.mpr hU0_le_K'] at hA
          exact hA
        apply Subtype.ext
        have hK'_le_M : K'.1 ≤ M (toK1 K) := by rw [h1]; exact hK_le_M K'
        have hA := congrArg (Submodule.map (M (toK1 K)).subtype) hcomap_eq
        rw [Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype,
          inf_eq_right.mpr (hK_le_M K), inf_eq_right.mpr hK'_le_M] at hA
        exact hA
      have hdim_K : ∀ K : InvT,
          Module.finrank (ZMod p) K.1 =
            Module.finrank (ZMod p) (toK1 K).1 + Module.finrank (ZMod p) (ψ K).2 := by
        intro K
        set K1 := toK1 K
        set K0 : Submodule (ZMod p) (M K1) := K.1.comap (M K1).subtype
        have hK0_dim : Module.finrank (ZMod p) K0 = Module.finrank (ZMod p) K.1 := by
          have hmap : K0.map (M K1).subtype = K.1 := by
            rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right.mpr (hK_le_M K)]
          rw [← hmap]
          exact (Submodule.equivMapOfInjective (M K1).subtype Subtype.val_injective K0).finrank_eq
        let g : K0 →ₗ[ZMod p] Q K1 := (U0 K1).mkQ.comp K0.subtype
        have hrange_g : LinearMap.range g = (ψ K).2 := by
          rw [LinearMap.range_comp, Submodule.range_subtype]
        have hker_g : Module.finrank (ZMod p) (LinearMap.ker g) = Module.finrank (ZMod p) K1.1 := by
          have hU0_le : U0 K1 ≤ K0 := fun x hx => hU_le_K K hx
          let e : LinearMap.ker g ≃ₗ[ZMod p] U0 K1 :=
            { toFun := fun x => ⟨x.1.1, by
                have hx : (U0 K1).mkQ x.1.1 = 0 := x.2
                exact (Submodule.Quotient.mk_eq_zero _).mp hx⟩
              invFun := fun u => ⟨⟨u.1, hU0_le u.2⟩, by
                change (U0 K1).mkQ u.1 = 0
                exact (Submodule.Quotient.mk_eq_zero _).mpr u.2⟩
              left_inv := fun _ => rfl
              right_inv := fun _ => rfl
              map_add' := fun _ _ => rfl
              map_smul' := fun _ _ => rfl }
          rw [e.finrank_eq, hfinrank_U0 K1]
        have hrn_g := LinearMap.finrank_range_add_finrank_ker g
        rw [hrange_g, hker_g, hK0_dim, add_comm] at hrn_g
        exact hrn_g.symm
      have : Finite InvT := Subtype.finite
      have : Finite InvT1 := Subtype.finite
      have hfinQ : ∀ K1 : InvT1, Finite (Q K1) := fun K1 =>
        Finite.of_surjective _ (Submodule.Quotient.mk_surjective (U0 K1))
      have : ∀ K1 : InvT1, Finite (Submodule (ZMod p) (Q K1)) := fun K1 =>
        @finite_submodule p hp (Q K1) _ _ (hfinQ K1)
      have : Finite (Σ K1 : InvT1, Submodule (ZMod p) (Q K1)) := Finite.instSigma
      have hterm_eq : ∀ K : InvT,
          (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * d) =
            (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) (ψ K).1.1 : ℕ) : ℝ) * d) *
              (p : ℝ) ^ (((n0 - Module.finrank (ZMod p) (ψ K).2 : ℕ) : ℝ) * d) := by
        intro K
        rw [← Real.rpow_add (by exact_mod_cast hp.out.pos)]
        congr 1
        have h1 : Module.finrank (ZMod p) (ψ K).1.1 ≤ r1 := Submodule.finrank_le _
        have h2 : Module.finrank (ZMod p) (ψ K).2 ≤ n0 := by
          rw [← hfinrank_Q (ψ K).1]; exact Submodule.finrank_le _
        have h3 : Module.finrank (ZMod p) K.1 =
            Module.finrank (ZMod p) (ψ K).1.1 + Module.finrank (ZMod p) (ψ K).2 := hdim_K K
        have hsub_eq : r - Module.finrank (ZMod p) K.1 =
            (r1 - Module.finrank (ZMod p) (ψ K).1.1) + (n0 - Module.finrank (ZMod p) (ψ K).2) := by
          omega
        rw [hsub_eq, Nat.cast_add, add_mul]
      let _ := Fintype.ofFinite InvT
      let _ := Fintype.ofFinite InvT1
      have hFT_sub : ∀ K1 : InvT1, Fintype (Submodule (ZMod p) (Q K1)) := fun K1 =>
        Fintype.ofFinite (Submodule (ZMod p) (Q K1))
      let _ := hFT_sub
      have hsum_le : (∑' K : InvT, (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * d)) ≤
          ∑ K1 : InvT1,
            (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) K1.1 : ℕ) : ℝ) * d) *
              (∑ L : Submodule (ZMod p) (Q K1),
                (p : ℝ) ^ (((n0 - Module.finrank (ZMod p) L : ℕ) : ℝ) * d)) := by
        rw [tsum_fintype]
        let F : (Σ K1 : InvT1, Submodule (ZMod p) (Q K1)) → ℝ := fun x =>
          (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) x.1.1 : ℕ) : ℝ) * d) *
            (p : ℝ) ^ (((n0 - Module.finrank (ZMod p) x.2 : ℕ) : ℝ) * d)
        calc ∑ K : InvT, (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * d)
            = ∑ K : InvT, F (ψ K) :=
              Finset.sum_congr rfl fun K _ => hterm_eq K
          _ = ∑ x ∈ Finset.univ.image ψ, F x :=
              (Finset.sum_image (f := F) (fun _ _ _ _ h => hψ_inj h)).symm
          _ ≤ ∑ x : (Σ K1 : InvT1, Submodule (ZMod p) (Q K1)), F x :=
              Finset.sum_le_univ_sum_of_nonneg fun _ =>
                mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (by positivity) _)
          _ = ∑ K1 : InvT1, ∑ L : Submodule (ZMod p) (Q K1), F ⟨K1, L⟩ :=
              Fintype.sum_sigma _
          _ = ∑ K1 : InvT1,
                (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) K1.1 : ℕ) : ℝ) * d) *
                  (∑ L : Submodule (ZMod p) (Q K1),
                    (p : ℝ) ^ (((n0 - Module.finrank (ZMod p) L : ℕ) : ℝ) * d)) :=
              Finset.sum_congr rfl fun K1 _ => by
                dsimp only [F]
                rw [Finset.mul_sum]
      have hinner : ∀ K1 : InvT1,
          (∑ L : Submodule (ZMod p) (Q K1),
            (p : ℝ) ^ (((n0 - Module.finrank (ZMod p) L : ℕ) : ℝ) * d)) ≤
            (4 : ℝ) ^ n0 * (p : ℝ) ^ phi (n0 : ℝ) d := by
        intro K1
        have h := @sum_submodules_weighted_le p hp (Q K1) _ _ (hfinQ K1) d hd
        rw [tsum_fintype, hfinrank_Q K1] at h
        exact h
      have houter : (∑ K1 : InvT1,
            (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) K1.1 : ℕ) : ℝ) * d)) ≤
          (4 : ℝ) ^ r1 * (p : ℝ) ^ Bexp (r1 : ℝ) (n1 : ℝ) d := by
        have h := ih r1 hr1_lt W rfl hr1_pos T1 hT1_nilp d hd
        rwa [tsum_fintype] at h
      have hstep : (∑ K1 : InvT1,
            (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) K1.1 : ℕ) : ℝ) * d) *
              (∑ L : Submodule (ZMod p) (Q K1),
                (p : ℝ) ^ (((n0 - Module.finrank (ZMod p) L : ℕ) : ℝ) * d))) ≤
          ((4 : ℝ) ^ r1 * (p : ℝ) ^ Bexp (r1 : ℝ) (n1 : ℝ) d) *
            ((4 : ℝ) ^ n0 * (p : ℝ) ^ phi (n0 : ℝ) d) := by
        calc ∑ K1 : InvT1,
              (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) K1.1 : ℕ) : ℝ) * d) *
                (∑ L : Submodule (ZMod p) (Q K1),
                  (p : ℝ) ^ (((n0 - Module.finrank (ZMod p) L : ℕ) : ℝ) * d))
            ≤ ∑ K1 : InvT1,
                (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) K1.1 : ℕ) : ℝ) * d) *
                  ((4 : ℝ) ^ n0 * (p : ℝ) ^ phi (n0 : ℝ) d) :=
              Finset.sum_le_sum fun K1 _ => mul_le_mul_of_nonneg_left (hinner K1)
                (Real.rpow_nonneg (by positivity) _)
          _ = (∑ K1 : InvT1,
                (p : ℝ) ^ (((r1 - Module.finrank (ZMod p) K1.1 : ℕ) : ℝ) * d)) *
                ((4 : ℝ) ^ n0 * (p : ℝ) ^ phi (n0 : ℝ) d) := (Finset.sum_mul _ _ _).symm
          _ ≤ ((4 : ℝ) ^ r1 * (p : ℝ) ^ Bexp (r1 : ℝ) (n1 : ℝ) d) *
                ((4 : ℝ) ^ n0 * (p : ℝ) ^ phi (n0 : ℝ) d) :=
              mul_le_mul_of_nonneg_right houter (by positivity)
      have hfinal : ((4 : ℝ) ^ r1 * (p : ℝ) ^ Bexp (r1 : ℝ) (n1 : ℝ) d) *
            ((4 : ℝ) ^ n0 * (p : ℝ) ^ phi (n0 : ℝ) d) ≤
          (4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ) (n0 : ℝ) d := by
        have h4 : (4 : ℝ) ^ r1 * (4 : ℝ) ^ n0 = (4 : ℝ) ^ r := by
          rw [← pow_add, hrn]
        have hp_mul : (p : ℝ) ^ Bexp (r1 : ℝ) (n1 : ℝ) d * (p : ℝ) ^ phi (n0 : ℝ) d =
            (p : ℝ) ^ (Bexp (r1 : ℝ) (n1 : ℝ) d + phi (n0 : ℝ) d) :=
          (Real.rpow_add (by exact_mod_cast hp.out.pos) _ _).symm
        calc ((4 : ℝ) ^ r1 * (p : ℝ) ^ Bexp (r1 : ℝ) (n1 : ℝ) d) *
              ((4 : ℝ) ^ n0 * (p : ℝ) ^ phi (n0 : ℝ) d)
            = ((4 : ℝ) ^ r1 * (4 : ℝ) ^ n0) *
                ((p : ℝ) ^ Bexp (r1 : ℝ) (n1 : ℝ) d * (p : ℝ) ^ phi (n0 : ℝ) d) := by ring
          _ = (4 : ℝ) ^ r * (p : ℝ) ^ (Bexp (r1 : ℝ) (n1 : ℝ) d + phi (n0 : ℝ) d) := by
              rw [h4, hp_mul]
          _ ≤ (4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ) (n0 : ℝ) d := by
              refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
                (by exact_mod_cast hp.out.one_lt.le) ?_) (by positivity)
              have hr1_cast : (r1 : ℝ) = (r : ℝ) - (n0 : ℝ) := by
                have : (r1 : ℝ) + (n0 : ℝ) = (r : ℝ) := by exact_mod_cast hrn
                linarith
              rw [hr1_cast]
              exact Bexp_rec_le (by exact_mod_cast hn1_pos) (by exact_mod_cast hn1_le_n0)
                (by rw [← hr1_cast]; exact_mod_cast hn1_le_r1) hd
      exact le_trans (le_trans hsum_le hstep) hfinal

/-! ### Section 4B: Permutation endomorphism and Burnside averaging -/

private def permEnd (p r : ℕ) (σ : Equiv.Perm (Fin r)) :
    (Fin r → ZMod p) →ₗ[ZMod p] (Fin r → ZMod p) where
  toFun v i := v (σ⁻¹ i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma permEnd_one (p r : ℕ) : permEnd p r 1 = 1 := by
  ext v i; rfl

private lemma permEnd_mul (p r : ℕ) (σ τ : Equiv.Perm (Fin r)) :
    permEnd p r (σ * τ) = permEnd p r σ * permEnd p r τ := by
  refine LinearMap.ext fun v => funext fun i => ?_
  change v ((σ * τ)⁻¹ i) = v (τ⁻¹ (σ⁻¹ i))
  simp [mul_inv_rev]

private lemma permEnd_pow (p r : ℕ) (σ : Equiv.Perm (Fin r)) (k : ℕ) :
    permEnd p r (σ ^ k) = (permEnd p r σ) ^ k := by
  induction k with
  | zero => simp [permEnd_one]
  | succ k ih => rw [pow_succ, permEnd_mul, ih, pow_succ]

private lemma end_sub_one_pow_prime {p : ℕ} [hp : Fact p.Prime]
    {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (A : Module.End (ZMod p) V) :
    (A - 1) ^ p = A ^ p - 1 := by
  have hcomm : Commute A (-1 : Module.End (ZMod p) V) := Commute.neg_right (Commute.one_right A)
  rw [sub_eq_add_neg, hcomm.add_pow]
  have hzero : ∀ j ∈ Finset.Ioo 0 p,
      A ^ j * (-1 : Module.End (ZMod p) V) ^ (p - j) * (Nat.choose p j : Module.End (ZMod p) V) = 0 := by
    intro j hj
    have hdvd : p ∣ Nat.choose p j :=
      hp.out.dvd_choose_self (Finset.mem_Ioo.mp hj).1.ne' (Finset.mem_Ioo.mp hj).2
    have hcast : (Nat.choose p j : Module.End (ZMod p) V) = 0 := by
      ext v
      change (Nat.choose p j : ℕ) • v = 0
      rw [← Nat.cast_smul_eq_nsmul (ZMod p), (ZMod.natCast_eq_zero_iff _ _).mpr hdvd, zero_smul]
    rw [hcast, mul_zero]
  have hsplit : Finset.range (p + 1) = insert 0 (insert p (Finset.Ioo 0 p)) := by
    ext j; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]
    have := hp.out.pos; omega
  rw [hsplit, Finset.sum_insert (by simp [hp.out.ne_zero.symm]),
    Finset.sum_insert (by simp), Finset.sum_eq_zero hzero, add_zero]
  simp only [pow_zero, one_mul, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Nat.sub_self, Nat.choose_self]
  by_cases hp2 : p = 2
  · subst hp2
    have hneg : (-1 : Module.End (ZMod 2) V) = 1 := by
      refine LinearMap.ext fun w => ?_
      change -w = w
      rw [← neg_one_smul (ZMod 2) w]
      have h1 : (-1 : ZMod 2) = 1 := rfl
      rw [h1, one_smul]
    rw [show (-1 : Module.End (ZMod 2) V) ^ 2 = 1 by rw [hneg, one_pow]]
    rw [sub_eq_add_neg, hneg, add_comm]
  · have hodd : Odd p := hp.out.odd_of_ne_two hp2
    rw [hodd.neg_one_pow, add_comm, sub_eq_add_neg]

private lemma permEnd_sub_one_nilpotent {p r : ℕ} [hp : Fact p.Prime]
    (σ : Equiv.Perm (Fin r)) (k : ℕ) (hσ : σ ^ (p ^ k) = 1) :
    (permEnd p r σ - 1) ^ (p ^ k) = 0 := by
  have hpow : ∀ m : ℕ, ∀ A : Module.End (ZMod p) (Fin r → ZMod p),
      (A - 1) ^ (p ^ m) = A ^ (p ^ m) - 1 := by
    intro m
    induction m with
    | zero => intro A; simp
    | succ m ihm =>
      intro A
      rw [pow_succ, pow_mul, ihm A, end_sub_one_pow_prime, ← pow_mul, ← pow_succ]
  rw [hpow k, ← permEnd_pow, hσ, permEnd_one, sub_self]

private lemma finrank_ker_permEnd_sub_one {p r : ℕ} [Fact p.Prime]
    (σ : Equiv.Perm (Fin r)) :
    Module.finrank (ZMod p) (LinearMap.ker (permEnd p r σ - 1)) =
      Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers σ) (Fin r)) := by
  let G := Subgroup.zpowers σ
  let Ω := MulAction.orbitRel.Quotient G (Fin r)
  have hconst : ∀ v ∈ LinearMap.ker (permEnd p r σ - 1),
      ∀ (g : G) (i : Fin r), v (g • i) = v i := by
    intro v hv g i
    have hstep : ∀ j : Fin r, v (σ j) = v j := by
      intro j
      have h0 := congrFun (LinearMap.mem_ker.mp hv) (σ j)
      change v (σ⁻¹ (σ j)) - v (σ j) = 0 at h0
      have hinv_self : σ⁻¹ (σ j) = j := by simp
      rw [hinv_self, sub_eq_zero] at h0
      exact h0.symm
    have hinv : ∀ j : Fin r, v (σ⁻¹ j) = v j := by
      intro j
      have := hstep (σ⁻¹ j)
      simpa using this.symm
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp g.2
    have hact : g • i = (σ ^ k) i := by
      change g.1 i = (σ ^ k) i
      rw [← hk]
    rw [hact]
    clear hk hact
    induction k using Int.induction_on with
    | zero => simp
    | succ n ih =>
      rw [show (n : ℤ) + 1 = 1 + n by omega, zpow_add, zpow_one, Equiv.Perm.mul_apply, hstep, ih]
    | pred n ih =>
      rw [show -(n : ℤ) - 1 = -1 + -(n : ℤ) by omega, zpow_add, zpow_neg_one, Equiv.Perm.mul_apply, hinv, ih]
  let e : LinearMap.ker (permEnd p r σ - 1) ≃ₗ[ZMod p] (Ω → ZMod p) :=
    { toFun := fun v q => Quotient.liftOn' q v.1 (fun i j hij => by
        rcases hij with ⟨g, rfl⟩
        exact hconst v.1 v.2 g j)
      invFun := fun f => ⟨fun i => f (Quotient.mk'' i), by
        rw [LinearMap.mem_ker]
        ext i
        change f (Quotient.mk'' (σ⁻¹ i)) - f (Quotient.mk'' i) = 0
        have heq : (Quotient.mk'' (σ⁻¹ i) : Ω) = Quotient.mk'' i := by
          apply Quotient.sound'
          refine ⟨⟨σ⁻¹, inv_mem (Subgroup.mem_zpowers σ)⟩, rfl⟩
        rw [heq, sub_self]⟩
      left_inv := fun v => by ext i; rfl
      right_inv := fun f => by
        funext q
        refine Quotient.inductionOn' q fun i => rfl
      map_add' := fun u v => by
        funext q
        refine Quotient.inductionOn' q fun i => rfl
      map_smul' := fun c v => by
        funext q
        refine Quotient.inductionOn' q fun i => rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  exact (Nat.card_eq_fintype_card (α := Ω)).symm

private lemma p_mul_card_orbits_le {p r : ℕ} [hp : Fact p.Prime]
    (G : Subgroup (Equiv.Perm (Fin r))) (hG : IsPGroup p G) :
    p * Nat.card (MulAction.orbitRel.Quotient G (Fin r)) +
      (p - 1) * (Finset.univ.filter fun i : Fin r => ∃ g ∈ G, g i ≠ i).card ≤ p * r := by
  let Ω := MulAction.orbitRel.Quotient G (Fin r)
  letI : Fintype Ω := Fintype.ofFinite Ω
  let supp : Finset (Fin r) := Finset.univ.filter fun i : Fin r => ∃ g ∈ G, g i ≠ i
  let fib (q : Ω) : Finset (Fin r) := Finset.univ.filter fun i : Fin r => Quotient.mk'' i = q
  have hfib_sum : ∑ q : Ω, (fib q).card = r := by
    have h1 := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin r)))
      (t := (Finset.univ : Finset Ω)) (f := fun i : Fin r => (Quotient.mk'' i : Ω))
      (fun _ _ => Finset.mem_univ _)
    simpa [fib] using h1.symm
  let Ωfix : Finset Ω := Finset.univ.filter fun q : Ω => (fib q).card = 1
  let Ωmov : Finset Ω := Finset.univ.filter fun q : Ω => 1 < (fib q).card
  have hfib_pos : ∀ q : Ω, 1 ≤ (fib q).card := by
    intro q
    refine Quotient.inductionOn' q fun i => ?_
    exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hΩ_card : Fintype.card Ω = Ωfix.card + Ωmov.card := by
    have hdisj : Disjoint Ωfix Ωmov := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : Ωfix ∪ Ωmov = Finset.univ := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Ωfix, Ωmov]
      have := hfib_pos q; omega
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hfib_card_eq_orbit : ∀ i : Fin r, (fib (Quotient.mk'' i)).card = Nat.card (MulAction.orbit G i) := by
    intro i
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib]
    constructor
    · intro h
      have hrel : MulAction.orbitRel G (Fin r) j i := Quotient.exact' h
      rcases hrel with ⟨g, hg⟩
      exact ⟨g, hg⟩
    · rintro ⟨g, rfl⟩
      exact Quotient.sound' ⟨g, rfl⟩
  have hmov_ge_p : ∀ q ∈ Ωmov, p ≤ (fib q).card := by
    intro q hq
    have hgt : 1 < (fib q).card := (Finset.mem_filter.mp hq).2
    refine Quotient.inductionOn' q (fun i hgt => ?_) hgt
    rw [hfib_card_eq_orbit i] at hgt ⊢
    obtain ⟨k, hk⟩ := hG.card_orbit i
    rw [hk] at hgt ⊢
    have hk_pos : 1 ≤ k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hgt
      omega
    exact le_trans (by simp) (Nat.pow_le_pow_right hp.out.pos hk_pos)
  have hsupp_eq : supp = Finset.univ.filter (fun i : Fin r => (Quotient.mk'' i : Ω) ∈ Ωmov) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, supp, Ωmov]
    constructor
    · rintro ⟨g, hg, hne⟩
      refine Finset.one_lt_card.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩,
        g i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Quotient.sound' ⟨⟨g, hg⟩, rfl⟩⟩, hne.symm⟩
    · intro hgt
      obtain ⟨j, hj, hji⟩ := Finset.exists_mem_ne hgt i
      have hrel : MulAction.orbitRel G (Fin r) j i := Quotient.exact' (Finset.mem_filter.mp hj).2
      rcases hrel with ⟨g, hg⟩
      exact ⟨g.1, g.2, fun hfix => hji (by change g.1 i = j at hg; rw [← hg, hfix])⟩
  have hsupp_sum : supp.card = ∑ q ∈ Ωmov, (fib q).card := by
    rw [hsupp_eq]
    have h1 := Finset.card_eq_sum_card_fiberwise
      (s := Finset.univ.filter (fun i : Fin r => (Quotient.mk'' i : Ω) ∈ Ωmov))
      (t := Ωmov) (f := fun i : Fin r => (Quotient.mk'' i : Ω))
      (fun i hi => (Finset.mem_filter.mp hi).2)
    rw [h1]
    refine Finset.sum_congr rfl fun q hq => ?_
    congr 1; ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, fib]
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hq, h⟩⟩
  have hfix_sum : Ωfix.card = r - supp.card := by
    have hdisj : Disjoint Ωfix Ωmov := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
    have hunion : Ωfix ∪ Ωmov = Finset.univ := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, Ωfix, Ωmov]
      have := hfib_pos q; omega
    have htot : r = (∑ q ∈ Ωfix, (fib q).card) + (∑ q ∈ Ωmov, (fib q).card) := by
      rw [← Finset.sum_union hdisj, hunion, hfib_sum]
    have h1 : ∑ q ∈ Ωfix, (fib q).card = Ωfix.card := by
      rw [Finset.sum_congr rfl (fun q hq => (Finset.mem_filter.mp hq).2), Finset.sum_const, smul_eq_mul, mul_one]
    omega
  have hmov_bound : p * Ωmov.card ≤ supp.card := by
    rw [hsupp_sum]
    calc p * Ωmov.card = ∑ _q ∈ Ωmov, p := by simp [mul_comm]
      _ ≤ ∑ q ∈ Ωmov, (fib q).card := Finset.sum_le_sum hmov_ge_p
  have hcard_nat : Nat.card Ω = Fintype.card Ω := Nat.card_eq_fintype_card
  have hsupp_le_r : supp.card ≤ r := by
    simpa using Finset.card_le_univ supp
  change p * Nat.card Ω + (p - 1) * supp.card ≤ p * r
  rw [hcard_nat, hΩ_card, hfix_sum]
  have hp1 : 1 ≤ p := hp.out.pos
  have hmul_sub : p * (r - supp.card) + p * supp.card = p * r := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hsupp_le_r]
  have hmul_p1 : (p - 1) * supp.card + supp.card = p * supp.card := by
    have : (p - 1 + 1) * supp.card = p * supp.card := by rw [Nat.sub_add_cancel hp1]
    linarith
  have hmul_dist : p * (r - supp.card + Ωmov.card) = p * (r - supp.card) + p * Ωmov.card :=
    Nat.mul_add p _ _
  omega

private lemma exists_perm_ker_le {p r : ℕ} [hp : Fact p.Prime]
    (H : Subgroup (Equiv.Perm (Fin r))) (hH : IsPGroup p H) :
    ∃ h ∈ H, (∃ N : ℕ, (permEnd p r h - 1) ^ N = 0) ∧
      p ^ 2 * Module.finrank (ZMod p) (LinearMap.ker (permEnd p r h - 1)) +
        (p - 1) ^ 2 * (Finset.univ.filter fun i : Fin r => ∃ g ∈ H, g i ≠ i).card ≤ p ^ 2 * r := by
  letI : Fintype H := Fintype.ofFinite H
  let Ω := MulAction.orbitRel.Quotient H (Fin r)
  letI : Fintype Ω := Fintype.ofFinite Ω
  have hburn := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group H (Fin r)
  have hne : (Finset.univ : Finset H).Nonempty := ⟨1, Finset.mem_univ _⟩
  obtain ⟨h, -, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset H)
    (fun g : H => Fintype.card (MulAction.fixedBy (Fin r) g)) hne
  have hfix_le_orb : Fintype.card (MulAction.fixedBy (Fin r) h) ≤ Fintype.card Ω := by
    have hsum_ge : Fintype.card (MulAction.fixedBy (Fin r) h) * Fintype.card H ≤
        ∑ g : H, Fintype.card (MulAction.fixedBy (Fin r) g) := by
      calc Fintype.card (MulAction.fixedBy (Fin r) h) * Fintype.card H
          = ∑ _g : H, Fintype.card (MulAction.fixedBy (Fin r) h) := by simp [mul_comm]
        _ ≤ ∑ g : H, Fintype.card (MulAction.fixedBy (Fin r) g) :=
            Finset.sum_le_sum fun g _ => hmin g (Finset.mem_univ g)
    rw [hburn] at hsum_ge
    have hcard_eq : Fintype.card (Quotient (MulAction.orbitRel H (Fin r))) = Fintype.card Ω :=
      Fintype.card_congr (Equiv.refl _)
    rw [hcard_eq] at hsum_ge
    exact Nat.le_of_mul_le_mul_right hsum_ge Fintype.card_pos
  have hH_orb := p_mul_card_orbits_le H hH
  rw [Nat.card_eq_fintype_card (α := Ω)] at hH_orb
  let Z : Subgroup (Equiv.Perm (Fin r)) := Subgroup.zpowers h.1
  have hZ_le : Z ≤ H := Subgroup.zpowers_le.mpr h.2
  have hZ_pg : IsPGroup p Z := by
    intro ⟨x, hx⟩
    obtain ⟨k, hk⟩ := hH ⟨x, hZ_le hx⟩
    exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
  have hZ_orb := p_mul_card_orbits_le Z hZ_pg
  have hsupp_Z : (Finset.univ.filter fun i : Fin r => ∃ g ∈ Z, g i ≠ i).card =
      r - Fintype.card (MulAction.fixedBy (Fin r) h) := by
    have hcompl : (Finset.univ.filter fun i : Fin r => ∃ g ∈ Z, g i ≠ i) =
        (Finset.univ.filter fun i : Fin r => h.1 i = i)ᶜ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨g, hg, hne⟩ hfix
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hinv_fix : h.1⁻¹ i = i := by
          have := congrArg (fun x => h.1⁻¹ x) hfix
          simpa using this.symm
        have hkfix : (h.1 ^ k) i = i := by
          clear hg hne
          induction k using Int.induction_on with
          | zero => simp
          | succ n ih => rw [zpow_add_one, Equiv.Perm.mul_apply, hfix, ih]
          | pred n ih => rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv_fix, ih]
        exact hne hkfix
      · intro hne
        exact ⟨h.1, Subgroup.mem_zpowers h.1, hne⟩
    rw [hcompl, Finset.card_compl, Fintype.card_fin]
    congr 1
    rw [Fintype.card_subtype]
    rfl
  rw [hsupp_Z, ← finrank_ker_permEnd_sub_one (p := p) h.1] at hZ_orb
  obtain ⟨k, hk⟩ := hH h
  have hpow1 : h.1 ^ (p ^ k) = 1 := by simpa using congrArg Subtype.val hk
  refine ⟨h.1, h.2, ⟨p ^ k, permEnd_sub_one_nilpotent h.1 k hpow1⟩, ?_⟩
  set c := Module.finrank (ZMod p) (LinearMap.ker (permEnd p r h.1 - 1))
  set u := (Finset.univ.filter fun i : Fin r => ∃ g ∈ H, g i ≠ i).card
  set f := Fintype.card (MulAction.fixedBy (Fin r) h)
  set o := Fintype.card Ω
  have hf_le_r : f ≤ r := by
    change Fintype.card {i : Fin r // h • i = i} ≤ r
    simpa using Fintype.card_subtype_le (fun i : Fin r => h • i = i)
  have hp1 : 1 ≤ p := hp.out.pos
  -- From hZ_orb: p * c + (p - 1) * (r - f) ≤ p * r, i.e. p * c ≤ r + (p - 1) * f
  have h1 : p * c ≤ r + (p - 1) * f := by
    have hmul : (p - 1) * (r - f) + (p - 1) * f = (p - 1) * r := by
      rw [← Nat.mul_add, Nat.sub_add_cancel hf_le_r]
    have hpr : (p - 1) * r + r = p * r := by
      have : (p - 1 + 1) * r = p * r := by rw [Nat.sub_add_cancel hp1]
      linarith
    omega
  -- Multiply by p and substitute p * f ≤ p * o ≤ p * r - (p - 1) * u
  have h2 : p * (p * c) ≤ p * r + (p - 1) * (p * o) := by
    calc p * (p * c) ≤ p * (r + (p - 1) * f) := Nat.mul_le_mul_left p h1
      _ = p * r + (p - 1) * (p * f) := by ring
      _ ≤ p * r + (p - 1) * (p * o) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left (p - 1) (Nat.mul_le_mul_left p hfix_le_orb)) _
  have h3 : (p - 1) * (p * o) + (p - 1) * ((p - 1) * u) ≤ (p - 1) * (p * r) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left (p - 1) hH_orb
  have h4 : p * r + (p - 1) * (p * r) = p ^ 2 * r := by
    have : (1 + (p - 1)) * (p * r) = p * (p * r) := by rw [Nat.add_sub_of_le hp1]
    nlinarith
  have h5 : p * (p * c) = p ^ 2 * c := by ring
  have h6 : (p - 1) * ((p - 1) * u) = (p - 1) ^ 2 * u := by ring
  omega

/-! ### Section 5: Wreath decomposition, minimal generator bound, and main `p >= 5` induction -/

private lemma wreathSylow_mem_shift (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (v : Fin (m / p) → ZMod p) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    blockShift p m (Multiplicative.ofAdd v) ∈ (wreathSylow p m Qr : Subgroup (Equiv.Perm (Fin m))) :=
  Subgroup.mem_sup_left ⟨Multiplicative.ofAdd v, rfl⟩

private lemma wreathSylow_mem_perm (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (q : Qr) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    blockPerm p m q.1 ∈ (wreathSylow p m Qr : Subgroup (Equiv.Perm (Fin m))) :=
  Subgroup.mem_sup_right ⟨q.1, q.2, rfl⟩

private lemma wreathSylow_decomp (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (g : wreathSylow p m Qr) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    ∃! x : (Fin (m / p) → ZMod p) × Qr,
      g.1 = blockShift p m (Multiplicative.ofAdd x.1) * blockPerm p m x.2.1 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  let S : Subgroup (Equiv.Perm (Fin m)) :=
    { carrier := {x | ∃ (v : Fin (m / p) → ZMod p) (q : Qr),
        x = blockShift p m (Multiplicative.ofAdd v) * blockPerm p m q.1}
      one_mem' := ⟨0, 1, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨v1, q1, rfl⟩ ⟨v2, q2, rfl⟩
        refine ⟨v1 + permEnd p (m / p) q1.1 v2, q1 * q2, ?_⟩
        have hconj := blockPerm_conj_blockShift p m q1.1 (Multiplicative.ofAdd v2)
        have hadd : blockShift p m (Multiplicative.ofAdd (v1 + permEnd p (m / p) q1.1 v2)) =
            blockShift p m (Multiplicative.ofAdd v1) *
              blockShift p m (Multiplicative.ofAdd (permEnd p (m / p) q1.1 v2)) := by
          rw [ofAdd_add, map_mul]
        rw [hadd, Subgroup.coe_mul, map_mul]
        have hconj' : blockPerm p m q1.1 * blockShift p m (Multiplicative.ofAdd v2) *
            (blockPerm p m q1.1)⁻¹ =
            blockShift p m (Multiplicative.ofAdd (permEnd p (m / p) q1.1 v2)) := hconj
        rw [← hconj']
        group
      inv_mem' := by
        rintro _ ⟨v, q, rfl⟩
        refine ⟨permEnd p (m / p) q.1⁻¹ (-v), q⁻¹, ?_⟩
        have hconj := blockPerm_conj_blockShift p m q.1⁻¹ (Multiplicative.ofAdd (-v))
        have hconj' : blockPerm p m q.1⁻¹ * blockShift p m (Multiplicative.ofAdd (-v)) *
            (blockPerm p m q.1⁻¹)⁻¹ =
            blockShift p m (Multiplicative.ofAdd (permEnd p (m / p) q.1⁻¹ (-v))) := hconj
        rw [← hconj', Subgroup.coe_inv]
        have hneg : Multiplicative.ofAdd (-v) = (Multiplicative.ofAdd v)⁻¹ := ofAdd_neg v
        rw [hneg, map_inv, map_inv]
        group }
  have hle : (wreathSylow p m Qr : Subgroup (Equiv.Perm (Fin m))) ≤ S := sup_le
    (by rintro _ ⟨c, rfl⟩; exact ⟨Multiplicative.toAdd c, 1, by simp⟩)
    (by rintro _ ⟨q, hq, rfl⟩; exact ⟨0, ⟨q, hq⟩, by simp⟩)
  obtain ⟨v, q, hvq⟩ := hle g.2
  refine ⟨(v, q), hvq, ?_⟩
  rintro ⟨v', q'⟩ hvq'
  have heq : blockShift p m (Multiplicative.ofAdd (v' - v)) = blockPerm p m (q.1 * q'.1⁻¹) := by
    have h1 : blockShift p m (Multiplicative.ofAdd v') * blockPerm p m q'.1 =
        blockShift p m (Multiplicative.ofAdd v) * blockPerm p m q.1 := hvq'.symm.trans hvq
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, map_mul, map_inv]
    have h2 : (blockShift p m (Multiplicative.ofAdd v')) *
        (blockShift p m (Multiplicative.ofAdd v))⁻¹ =
        (blockShift p m (Multiplicative.ofAdd v))⁻¹ *
        (blockShift p m (Multiplicative.ofAdd v')) := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm]
    rw [h2]
    have h3 : (blockShift p m (Multiplicative.ofAdd v))⁻¹ *
        (blockShift p m (Multiplicative.ofAdd v') * blockPerm p m q'.1) *
        (blockPerm p m q'.1)⁻¹ =
        (blockShift p m (Multiplicative.ofAdd v))⁻¹ *
        (blockShift p m (Multiplicative.ofAdd v) * blockPerm p m q.1) *
        (blockPerm p m q'.1)⁻¹ := by rw [h1]
    simpa [mul_assoc] using h3
  obtain ⟨hc, hq⟩ := blockShift_eq_blockPerm_iff p m _ _ heq
  have hv_eq : v' = v := by
    have : v' - v = 0 := Multiplicative.ofAdd.injective (by simpa using hc)
    exact sub_eq_zero.mp this
  have hq_eq : q' = q := Subtype.ext (by
    have := congrArg (· * q'.1) hq
    simpa [mul_assoc] using this.symm)
  exact Prod.ext hv_eq hq_eq

private noncomputable def wreathShift (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (g : wreathSylow p m Qr) : Fin (m / p) → ZMod p :=
  (Classical.choose (wreathSylow_decomp p m Qr g)).1

private noncomputable def wreathProjFun (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (g : wreathSylow p m Qr) : Qr :=
  (Classical.choose (wreathSylow_decomp p m Qr g)).2

private lemma wreathSylow_eq_mul (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (g : wreathSylow p m Qr) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    g.1 = blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g)) *
      blockPerm p m (wreathProjFun p m Qr g).1 :=
  (Classical.choose_spec (wreathSylow_decomp p m Qr g)).1

private lemma wreathSylow_decomp_unique (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (g : wreathSylow p m Qr)
    (v : Fin (m / p) → ZMod p) (q : Qr)
    (h : haveI : NeZero p := ⟨hp.out.ne_zero⟩;
      g.1 = blockShift p m (Multiplicative.ofAdd v) * blockPerm p m q.1) :
    wreathShift p m Qr g = v ∧ wreathProjFun p m Qr g = q := by
  have huniq := (Classical.choose_spec (wreathSylow_decomp p m Qr g)).2 (v, q) h
  exact ⟨(congrArg Prod.fst huniq).symm, (congrArg Prod.snd huniq).symm⟩

private noncomputable def wreathProj (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) : wreathSylow p m Qr →* Qr where
  toFun := wreathProjFun p m Qr
  map_one' := by
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    exact (wreathSylow_decomp_unique p m Qr 1 0 1 (by simp)).2
  map_mul' g1 g2 := by
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    have h1 := wreathSylow_eq_mul p m Qr g1
    have h2 := wreathSylow_eq_mul p m Qr g2
    have hmul : (g1 * g2).1 =
        blockShift p m (Multiplicative.ofAdd
          (wreathShift p m Qr g1 + permEnd p (m / p) (wreathProjFun p m Qr g1).1 (wreathShift p m Qr g2))) *
        blockPerm p m (wreathProjFun p m Qr g1 * wreathProjFun p m Qr g2).1 := by
      rw [Subgroup.coe_mul, h1, h2, ofAdd_add, map_mul, Subgroup.coe_mul, map_mul]
      have hconj : blockPerm p m (wreathProjFun p m Qr g1).1 *
          blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g2)) *
          (blockPerm p m (wreathProjFun p m Qr g1).1)⁻¹ =
          blockShift p m (Multiplicative.ofAdd
            (permEnd p (m / p) (wreathProjFun p m Qr g1).1 (wreathShift p m Qr g2))) :=
        blockPerm_conj_blockShift p m (wreathProjFun p m Qr g1).1 _
      rw [← hconj]
      group
    exact (wreathSylow_decomp_unique p m Qr (g1 * g2) _ _ hmul).2

private lemma wreathShift_mul_inv_of_same_proj (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (g1 g2 : wreathSylow p m Qr)
    (h : wreathProj p m Qr g1 = wreathProj p m Qr g2) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    (g1 * g2⁻¹).1 =
      blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g1 - wreathShift p m Qr g2)) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 := wreathSylow_eq_mul p m Qr g1
  have h2 := wreathSylow_eq_mul p m Qr g2
  have hp_eq : wreathProjFun p m Qr g1 = wreathProjFun p m Qr g2 := h
  rw [Subgroup.coe_mul, Subgroup.coe_inv, h1, h2, hp_eq, sub_eq_add_neg, ofAdd_add, ofAdd_neg,
    map_mul, map_inv]
  group

private lemma wreathConj_blockShift (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (g : wreathSylow p m Qr)
    (v : Fin (m / p) → ZMod p) :
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    g.1 * blockShift p m (Multiplicative.ofAdd v) * g.1⁻¹ =
      blockShift p m (Multiplicative.ofAdd (permEnd p (m / p) (wreathProj p m Qr g).1 v)) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have hg := wreathSylow_eq_mul p m Qr g
  rw [hg]
  have hconj : blockPerm p m (wreathProjFun p m Qr g).1 *
      blockShift p m (Multiplicative.ofAdd v) *
      (blockPerm p m (wreathProjFun p m Qr g).1)⁻¹ =
      blockShift p m (Multiplicative.ofAdd (permEnd p (m / p) (wreathProj p m Qr g).1 v)) :=
    blockPerm_conj_blockShift p m (wreathProjFun p m Qr g).1 (Multiplicative.ofAdd v)
  calc blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g)) *
        blockPerm p m (wreathProjFun p m Qr g).1 *
        blockShift p m (Multiplicative.ofAdd v) *
        (blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g)) *
          blockPerm p m (wreathProjFun p m Qr g).1)⁻¹
      = blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g)) *
        (blockPerm p m (wreathProjFun p m Qr g).1 *
          blockShift p m (Multiplicative.ofAdd v) *
          (blockPerm p m (wreathProjFun p m Qr g).1)⁻¹) *
        (blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g)))⁻¹ := by group
    _ = blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g)) *
        blockShift p m (Multiplicative.ofAdd (permEnd p (m / p) (wreathProj p m Qr g).1 v)) *
        (blockShift p m (Multiplicative.ofAdd (wreathShift p m Qr g)))⁻¹ := by rw [hconj]
    _ = blockShift p m (Multiplicative.ofAdd (permEnd p (m / p) (wreathProj p m Qr g).1 v)) := by
        rw [← map_mul, mul_comm (Multiplicative.ofAdd (wreathShift p m Qr g)), map_mul]
        group

private def shiftElem (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (v : Fin (m / p) → ZMod p) : wreathSylow p m Qr :=
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  ⟨blockShift p m (Multiplicative.ofAdd v), wreathSylow_mem_shift p m Qr v⟩

private lemma shiftElem_zero (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) :
    shiftElem p m Qr 0 = 1 := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  exact Subtype.ext (by change blockShift p m (Multiplicative.ofAdd 0) = 1; simp)

private lemma shiftElem_add (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (u v : Fin (m / p) → ZMod p) :
    shiftElem p m Qr (u + v) = shiftElem p m Qr u * shiftElem p m Qr v := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  exact Subtype.ext (by
    change blockShift p m (Multiplicative.ofAdd (u + v)) =
      blockShift p m (Multiplicative.ofAdd u) * blockShift p m (Multiplicative.ofAdd v)
    rw [ofAdd_add, map_mul])

private lemma shiftElem_nsmul (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (n : ℕ) (v : Fin (m / p) → ZMod p) :
    shiftElem p m Qr (n • v) = (shiftElem p m Qr v) ^ n := by
  induction n with
  | zero => simp [shiftElem_zero]
  | succ n ih => rw [succ_nsmul, shiftElem_add, ih, pow_succ]

private lemma shiftElem_smul (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (c : ZMod p) (v : Fin (m / p) → ZMod p) :
    shiftElem p m Qr (c • v) = (shiftElem p m Qr v) ^ c.val := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h1 : c • v = c.val • v := by
    rw [← Nat.cast_smul_eq_nsmul (ZMod p), ZMod.natCast_zmod_val]
  rw [h1, shiftElem_nsmul]

private def baseSubspace (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (P : Subgroup (wreathSylow p m Qr)) :
    Submodule (ZMod p) (Fin (m / p) → ZMod p) where
  carrier := {v | shiftElem p m Qr v ∈ P}
  zero_mem' := by change shiftElem p m Qr 0 ∈ P; rw [shiftElem_zero]; exact P.one_mem
  add_mem' {u v} hu hv := by
    change shiftElem p m Qr (u + v) ∈ P
    rw [shiftElem_add]
    exact P.mul_mem hu hv
  smul_mem' c v hv := by
    change shiftElem p m Qr (c • v) ∈ P
    rw [shiftElem_smul]
    exact P.pow_mem hv c.val

private lemma baseSubspace_invariant (p m : ℕ) [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p)))) (P : Subgroup (wreathSylow p m Qr))
    (g : wreathSylow p m Qr) (hg : g ∈ P) :
    (baseSubspace p m Qr P).map (permEnd p (m / p) (wreathProj p m Qr g).1 - 1) ≤
      baseSubspace p m Qr P := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  rintro _ ⟨v, hv, rfl⟩
  have hconj_mem : shiftElem p m Qr (permEnd p (m / p) (wreathProj p m Qr g).1 v) ∈ P := by
    have heq : shiftElem p m Qr (permEnd p (m / p) (wreathProj p m Qr g).1 v) =
        g * shiftElem p m Qr v * g⁻¹ :=
      Subtype.ext (wreathConj_blockShift p m Qr g v).symm
    rw [heq]
    exact P.mul_mem (P.mul_mem hg hv) (P.inv_mem hg)
  exact (baseSubspace p m Qr P).sub_mem hconj_mem hv

/-! ### Section 5B: Restricting permutations to support `U` -/

private noncomputable def restrictPermHom {r : ℕ}
    (H : Subgroup (Equiv.Perm (Fin r))) (U : Finset (Fin r))
    (hU : ∀ h ∈ H, ∀ i ∉ U, h i = i) : H →* Equiv.Perm (Fin U.card) :=
  let e : {i : Fin r // i ∈ U} ≃ Fin U.card := U.equivFin
  have hmem : ∀ (h : H) (i : {i : Fin r // i ∈ U}), h.1 i.1 ∈ U := by
    intro h i
    by_contra hnot
    have hfix := hU h.1⁻¹ (inv_mem h.2) (h.1 i.1) hnot
    have hinv : h.1⁻¹ (h.1 i.1) = i.1 := by simp
    rw [hinv] at hfix
    exact hnot (hfix ▸ i.2)
  { toFun := fun h =>
      { toFun := fun j => e ⟨h.1 (e.symm j).1, hmem h (e.symm j)⟩
        invFun := fun j => e ⟨h.1⁻¹ (e.symm j).1, hmem h⁻¹ (e.symm j)⟩
        left_inv := fun j => by
          simp only [Equiv.symm_apply_apply]
          have : (⟨h.1⁻¹ (h.1 (e.symm j).1), hmem h⁻¹ ⟨h.1 (e.symm j).1, hmem h (e.symm j)⟩⟩ :
              {i : Fin r // i ∈ U}) = e.symm j := Subtype.ext (by simp)
          rw [this, Equiv.apply_symm_apply]
        right_inv := fun j => by
          simp only [Equiv.symm_apply_apply]
          have : (⟨h.1 (h.1⁻¹ (e.symm j).1), hmem h ⟨h.1⁻¹ (e.symm j).1, hmem h⁻¹ (e.symm j)⟩⟩ :
              {i : Fin r // i ∈ U}) = e.symm j := Subtype.ext (by simp)
          rw [this, Equiv.apply_symm_apply] }
    map_one' := Equiv.ext fun j => by
      change e ⟨(1 : Equiv.Perm (Fin r)) (e.symm j).1, _⟩ = j
      simp
    map_mul' := fun h1 h2 => Equiv.ext fun j => by
      change e ⟨(h1.1 * h2.1) (e.symm j).1, _⟩ =
        e ⟨h1.1 (e.symm (e ⟨h2.1 (e.symm j).1, _⟩)).1, _⟩
      simp [Equiv.Perm.mul_apply] }

private lemma restrictPermHom_injective {r : ℕ}
    (H : Subgroup (Equiv.Perm (Fin r))) (U : Finset (Fin r))
    (hU : ∀ h ∈ H, ∀ i ∉ U, h i = i) :
    Function.Injective (restrictPermHom H U hU) := by
  intro h1 h2 heq
  apply Subtype.ext
  apply Equiv.ext
  intro i
  by_cases hi : i ∈ U
  · let e : {x : Fin r // x ∈ U} ≃ Fin U.card := U.equivFin
    have hj := Equiv.Perm.congr_fun heq (e ⟨i, hi⟩)
    dsimp [restrictPermHom] at hj
    have hinj := e.injective hj
    have hval := congrArg Subtype.val hinj
    simpa [e] using hval
  · rw [hU h1.1 h1.2 i hi, hU h2.1 h2.2 i hi]

private lemma isPGroup_range_of_isPGroup {p : ℕ} {G H : Type*} [Group G] [Group H]
    (hG : IsPGroup p G) (f : G →* H) : IsPGroup p f.range := by
  rintro ⟨_, g, rfl⟩
  obtain ⟨k, hk⟩ := hG g
  exact ⟨k, Subtype.ext (by simp [← map_pow, hk])⟩

/-! ### Section 5C: Minimal generator bound `d(H) <= m / p` for odd prime `p >= 3` -/

private lemma exists_generators_le_div {p : ℕ} [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    ∀ (m : ℕ) (H : Subgroup (Equiv.Perm (Fin m))), IsPGroup p H →
      ∃ S : Finset H, S.card ≤ m / p ∧ Subgroup.closure (S : Set H) = ⊤ := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro H hH
    haveI : NeZero p := ⟨hp.out.ne_zero⟩
    by_cases hm : m < p
    · have hcard1 : Nat.card H = 1 := by
        obtain ⟨k, hk⟩ := hH.exists_card_eq
        have hdvd : Nat.card H ∣ Nat.card (Equiv.Perm (Fin m)) := Subgroup.card_subgroup_dvd_card H
        rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m)), Fintype.card_perm, Fintype.card_fin, hk] at hdvd
        have hk0 : k = 0 := by
          by_contra hne
          have hp_dvd : p ∣ m.factorial := dvd_trans (dvd_pow_self p hne) hdvd
          have hp_le : p ≤ m := hp.out.dvd_factorial.mp hp_dvd
          omega
        rw [hk, hk0, pow_zero]
      have hsub : Subsingleton H := (Nat.card_eq_one_iff_unique.mp hcard1).1
      refine ⟨∅, by simp, eq_top_iff.mpr fun x _ => ?_⟩
      have hx1 : x = 1 := Subsingleton.elim x 1
      rw [hx1]
      exact Subgroup.one_mem _
    · have hmp : p ≤ m := not_lt.mp hm
      let Qr : Sylow p (Equiv.Perm (Fin (m / p))) := Classical.arbitrary _
      let Qm : Sylow p (Equiv.Perm (Fin m)) := wreathSylow p m Qr
      obtain ⟨S0, hHS0⟩ := hH.exists_le_sylow
      obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin m)) Qm S0
      have hconj_le : H.map (MulAut.conj g⁻¹).toMonoidHom ≤ Qm.toSubgroup := by
        rintro _ ⟨h, hh, rfl⟩
        have hhS : h ∈ (S0 : Subgroup (Equiv.Perm (Fin m))) := hHS0 hh
        rw [← hg] at hhS
        rcases hhS with ⟨q, hq, rfl⟩
        have hq' : q ∈ Qm.toSubgroup := hq
        simpa [MulAut.conj_apply, mul_assoc] using hq'
      let P : Subgroup Qm := (H.map (MulAut.conj g⁻¹).toMonoidHom).subgroupOf Qm.toSubgroup
      let eHP : H ≃* P :=
        { toFun := fun h => ⟨⟨g⁻¹ * h.1 * g, hconj_le ⟨h.1, h.2, rfl⟩⟩, ⟨h.1, h.2, rfl⟩⟩
          invFun := fun x => ⟨g * x.1.1 * g⁻¹, by
            rcases x.2 with ⟨h, hh, hx⟩
            have hx' : g⁻¹ * h * g = x.1.1 := hx
            have : g * x.1.1 * g⁻¹ = h := by rw [← hx']; group
            rw [this]; exact hh⟩
          left_inv := fun h => Subtype.ext (by group)
          right_inv := fun x => Subtype.ext (Subtype.ext (by group))
          map_mul' := fun h1 h2 => Subtype.ext (Subtype.ext (by
            simp only [Subgroup.coe_mul]; group)) }
      suffices hP : ∃ S : Finset P, S.card ≤ m / p ∧ Subgroup.closure (S : Set P) = ⊤ by
        obtain ⟨S, hScard, hSgen⟩ := hP
        refine ⟨S.image eHP.symm, le_trans Finset.card_image_le hScard, ?_⟩
        rw [eq_top_iff]
        intro h _
        have hmem : eHP h ∈ Subgroup.closure (S : Set P) := hSgen ▸ Subgroup.mem_top _
        have hmap := Subgroup.mem_map_of_mem eHP.symm.toMonoidHom hmem
        rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom] at hmap
        have hset : (S.image eHP.symm : Set H) = eHP.symm '' (S : Set P) := Finset.coe_image
        rw [hset]
        simpa using hmap
      let π := wreathProj p m Qr
      let H1 : Subgroup (Equiv.Perm (Fin (m / p))) := (P.map π).map Qr.toSubgroup.subtype
      have hH1_pg : IsPGroup p H1 := by
        intro ⟨x, hx⟩
        rcases hx with ⟨q, -, rfl⟩
        obtain ⟨k, hk⟩ := Qr.isPGroup' q
        exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
      let U1 : Finset (Fin (m / p)) := Finset.univ.filter fun i => ∃ h ∈ H1, h i ≠ i
      have hU1_fix : ∀ h ∈ H1, ∀ i ∉ U1, h i = i := by
        intro h hh i hi
        by_contra hne
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hne⟩)
      have hu1_lt : U1.card < m := by
        have hle1 : U1.card ≤ m / p := by simpa using Finset.card_le_univ U1
        have hdiv_lt : m / p < m := Nat.div_lt_self (by omega) hp.out.one_lt
        omega
      let φ1 := restrictPermHom H1 U1 hU1_fix
      have hφ1_inj := restrictPermHom_injective H1 U1 hU1_fix
      have hH1'_pg : IsPGroup p φ1.range := isPGroup_range_of_isPGroup hH1_pg φ1
      obtain ⟨S1', hS1'_card, hS1'_gen⟩ := ih U1.card hu1_lt φ1.range hH1'_pg
      -- Lift each element of S1' to H1, then to P
      have hlift : ∀ x : φ1.range, ∃ y : P, (π y.1).1 = (Classical.choose x.2).1 := by
        intro x
        have hmemH1 : (Classical.choose x.2).1 ∈ H1 := (Classical.choose x.2).2
        rcases hmemH1 with ⟨q, ⟨y, hyP, hyq⟩, hq_eq⟩
        exact ⟨⟨y, hyP⟩, by rw [hyq]; exact hq_eq⟩
      let liftFun : φ1.range → P := fun x => Classical.choose (hlift x)
      let T1 : Finset P := S1'.image liftFun
      have hT1_card : T1.card ≤ U1.card / p := le_trans Finset.card_image_le hS1'_card
      have hT1_proj : ∀ x : P, ∃ y ∈ Subgroup.closure (T1 : Set P), π y.1 = π x.1 := by
        intro x
        let toH1 (y : P) : H1 := ⟨(π y.1).1, ⟨π y.1, ⟨y.1, y.2, rfl⟩, rfl⟩⟩
        let hxH1 : H1 := toH1 x
        let hx' : φ1.range := ⟨φ1 hxH1, ⟨hxH1, rfl⟩⟩
        have hmem_cl : hx' ∈ Subgroup.closure (S1' : Set φ1.range) := hS1'_gen ▸ Subgroup.mem_top _
        -- Show the subgroup of φ1.range whose elements admit lifts in closure T1 contains S1'
        let L : Subgroup φ1.range :=
          { carrier := {z | ∃ y ∈ Subgroup.closure (T1 : Set P), φ1 (toH1 y) = z.1}
            one_mem' := ⟨1, Subgroup.one_mem _, by
              have h1 : toH1 1 = 1 := Subtype.ext (by simp [toH1])
              rw [h1, map_one]; rfl⟩
            mul_mem' := by
              rintro z1 z2 ⟨y1, hy1, hz1⟩ ⟨y2, hy2, hz2⟩
              refine ⟨y1 * y2, Subgroup.mul_mem _ hy1 hy2, ?_⟩
              have hmul : toH1 (y1 * y2) = toH1 y1 * toH1 y2 := Subtype.ext (by simp [toH1])
              rw [hmul, map_mul, hz1, hz2]; rfl
            inv_mem' := by
              rintro z ⟨y, hy, hz⟩
              refine ⟨y⁻¹, Subgroup.inv_mem _ hy, ?_⟩
              have hinv : toH1 y⁻¹ = (toH1 y)⁻¹ := Subtype.ext (by simp [toH1])
              rw [hinv, map_inv, hz]; rfl }
        have hS1'_le : (S1' : Set φ1.range) ⊆ L := by
          intro z hz
          refine ⟨liftFun z, Subgroup.subset_closure (Finset.mem_image_of_mem liftFun hz), ?_⟩
          have hspec : (π (liftFun z).1).1 = (Classical.choose z.2).1 := Classical.choose_spec (hlift z)
          have hH1_eq : toH1 (liftFun z) = Classical.choose z.2 := Subtype.ext hspec
          rw [hH1_eq]
          exact Classical.choose_spec z.2
        have hL : hx' ∈ L := (Subgroup.closure_le L).mpr hS1'_le hmem_cl
        rcases hL with ⟨y, hy, hφy⟩
        have heqH1 : toH1 y = hxH1 := hφ1_inj hφy
        exact ⟨y, hy, Subtype.ext (congrArg (fun a : H1 => a.1) heqH1)⟩
      -- Burnside averaging on H1
      obtain ⟨σ, hσH1, ⟨N, hTN⟩, hburn⟩ := exists_perm_ker_le H1 hH1_pg
      let T : (Fin (m / p) → ZMod p) →ₗ[ZMod p] (Fin (m / p) → ZMod p) := permEnd p (m / p) σ - 1
      obtain ⟨qσ, ⟨gσ, hgσP, hgσ_proj⟩, hqσ_eq⟩ := hσH1
      let K : Submodule (ZMod p) (Fin (m / p) → ZMod p) := baseSubspace p m Qr P
      have hK_inv : K.map T ≤ K := by
        have hinv := baseSubspace_invariant p m Qr P gσ hgσP
        have hσ_eq : (π gσ).1 = σ := by rw [hgσ_proj]; exact hqσ_eq
        simpa [K, T, π, hσ_eq] using hinv
      let TK : K →ₗ[ZMod p] K :=
        { toFun := fun v => ⟨T v.1, hK_inv ⟨v.1, v.2, rfl⟩⟩
          map_add' := fun x y => Subtype.ext (map_add T x.1 y.1)
          map_smul' := fun c x => Subtype.ext (map_smul T c x.1) }
      have hTK_pow : ∀ k : ℕ, ∀ v : K, ((TK ^ k) v).1 = (T ^ k) v.1 := by
        intro k
        induction k with
        | zero => intro v; rfl
        | succ k ihk =>
          intro v
          rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply]
          exact congrArg T (ihk v)
      have hTK_nilp : TK ^ N = 0 := by
        refine LinearMap.ext fun v => Subtype.ext ?_
        rw [hTK_pow N v, hTN]
        rfl
      have : Module.Finite (ZMod p) K := Module.Finite.of_finite
      have : Module.Finite (ZMod p) (K ⧸ LinearMap.range TK) := Module.Finite.of_finite
      set k0 := Module.finrank (ZMod p) (K ⧸ LinearMap.range TK)
      have hk0_le : k0 ≤ Module.finrank (ZMod p) (LinearMap.ker T) := by
        have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.range TK)
        have h2 := LinearMap.finrank_range_add_finrank_ker TK
        have hker_eq : k0 = Module.finrank (ZMod p) (LinearMap.ker TK) := by omega
        rw [hker_eq]
        let ι : LinearMap.ker TK →ₗ[ZMod p] LinearMap.ker T :=
          { toFun := fun x => ⟨x.1.1, congrArg Subtype.val x.2⟩
            map_add' := fun _ _ => rfl
            map_smul' := fun _ _ => rfl }
        have hι_inj : Function.Injective ι := fun x y h => by
          dsimp [ι] at h
          exact Subtype.ext (Subtype.ext (Subtype.mk.inj h))
        exact LinearMap.finrank_le_finrank_of_injective hι_inj
      let b := Module.finBasis (ZMod p) (K ⧸ LinearMap.range TK)
      let w : Fin k0 → K := fun i => Classical.choose (Submodule.Quotient.mk_surjective _ (b i))
      have hw_mk : ∀ i : Fin k0, (LinearMap.range TK).mkQ (w i) = b i :=
        fun i => Classical.choose_spec (Submodule.Quotient.mk_surjective _ (b i))
      let T0 : Finset P := Finset.univ.image fun i : Fin k0 => ⟨shiftElem p m Qr (w i).1, (w i).2⟩
      have hT0_card : T0.card ≤ k0 := by
        simpa using Finset.card_image_le (f := fun i : Fin k0 => (⟨shiftElem p m Qr (w i).1, (w i).2⟩ : P))
          (s := (Finset.univ : Finset (Fin k0)))
      let S : Finset P := T1 ∪ T0
      refine ⟨S, ?_, ?_⟩
      · have hScard : S.card ≤ U1.card / p + Module.finrank (ZMod p) (LinearMap.ker T) :=
          le_trans (Finset.card_union_le T1 T0) (Nat.add_le_add hT1_card (le_trans hT0_card hk0_le))
        have hp_le_sq : p ≤ (p - 1) ^ 2 := by
          have : (p - 1) ^ 2 + 2 * p = p ^ 2 + 1 := by
            have : (p - 1) + 1 = p := Nat.sub_add_cancel hp.out.pos
            nlinarith
          nlinarith
        have hmul1 : p ^ 2 * S.card ≤ p ^ 2 * (U1.card / p) + p ^ 2 * Module.finrank (ZMod p) (LinearMap.ker T) := by
          rw [← Nat.mul_add]; exact Nat.mul_le_mul_left (p ^ 2) hScard
        have hmul2 : p ^ 2 * (U1.card / p) ≤ p * U1.card := by
          calc p ^ 2 * (U1.card / p) = p * (p * (U1.card / p)) := by ring
            _ ≤ p * U1.card := Nat.mul_le_mul_left p (Nat.mul_div_le U1.card p)
        have hmul3 : p * U1.card ≤ (p - 1) ^ 2 * U1.card := Nat.mul_le_mul_right U1.card hp_le_sq
        have hburn' : p ^ 2 * Module.finrank (ZMod p) (LinearMap.ker T) + (p - 1) ^ 2 * U1.card ≤ p ^ 2 * (m / p) := hburn
        have htot : p ^ 2 * S.card ≤ p ^ 2 * (m / p) := by omega
        exact Nat.le_of_mul_le_mul_left htot (pow_pos hp.out.pos 2)
      · let G : Subgroup P := Subgroup.closure (S : Set P)
        have hT1_le_G : Subgroup.closure (T1 : Set P) ≤ G :=
          Subgroup.closure_mono (Finset.coe_subset.mpr Finset.subset_union_left)
        -- Find gσ' ∈ G with same projection as gσ
        obtain ⟨gσ', hgσ'_cl, hgσ'_proj⟩ := hT1_proj ⟨gσ, hgσP⟩
        have hgσ'_G : gσ' ∈ G := hT1_le_G hgσ'_cl
        have hgσ'_σ : (π gσ'.1).1 = σ := by rw [hgσ'_proj, hgσ_proj]; exact hqσ_eq
        -- Submodule M of K consisting of elements whose shiftElem lies in G
        let M : Submodule (ZMod p) K :=
          { carrier := {v | ⟨shiftElem p m Qr v.1, v.2⟩ ∈ G}
            zero_mem' := by
              change (⟨shiftElem p m Qr 0, _⟩ : P) ∈ G
              have : (⟨shiftElem p m Qr 0, (0 : K).2⟩ : P) = 1 := Subtype.ext (shiftElem_zero p m Qr)
              rw [this]; exact G.one_mem
            add_mem' := fun {u v} hu hv => by
              change (⟨shiftElem p m Qr (u.1 + v.1), _⟩ : P) ∈ G
              have : (⟨shiftElem p m Qr (u.1 + v.1), (u + v).2⟩ : P) =
                  ⟨shiftElem p m Qr u.1, u.2⟩ * ⟨shiftElem p m Qr v.1, v.2⟩ :=
                Subtype.ext (shiftElem_add p m Qr u.1 v.1)
              rw [this]; exact G.mul_mem hu hv
            smul_mem' := fun c v hv => by
              change (⟨shiftElem p m Qr (c • v.1), _⟩ : P) ∈ G
              have : (⟨shiftElem p m Qr (c • v.1), (c • v).2⟩ : P) =
                  ⟨shiftElem p m Qr v.1, v.2⟩ ^ c.val :=
                Subtype.ext (shiftElem_smul p m Qr c v.1)
              rw [this]; exact G.pow_mem hv c.val }
        have hM_inv : M.map TK ≤ M := by
          rintro _ ⟨v, hv, rfl⟩
          change (⟨shiftElem p m Qr (T v.1), _⟩ : P) ∈ G
          have hT_eq : (⟨shiftElem p m Qr (T v.1), (TK v).2⟩ : P) =
              gσ' * ⟨shiftElem p m Qr v.1, v.2⟩ * gσ'⁻¹ * (⟨shiftElem p m Qr v.1, v.2⟩)⁻¹ := by
            apply Subtype.ext; apply Subtype.ext
            change blockShift p m (Multiplicative.ofAdd (permEnd p (m / p) σ v.1 - v.1)) =
              gσ'.1.1 * blockShift p m (Multiplicative.ofAdd v.1) * gσ'.1.1⁻¹ *
                (blockShift p m (Multiplicative.ofAdd v.1))⁻¹
            rw [← hgσ'_σ, wreathConj_blockShift p m Qr gσ'.1 v.1, sub_eq_add_neg, ofAdd_add,
              ofAdd_neg, map_mul, map_inv]
          rw [hT_eq]
          exact G.mul_mem (G.mul_mem (G.mul_mem hgσ'_G hv) (G.inv_mem hgσ'_G)) (G.inv_mem hv)
        have hM_sup : M ⊔ LinearMap.range TK = ⊤ := by
          rw [eq_top_iff]
          intro v _
          have hmap_top : M.map (LinearMap.range TK).mkQ = ⊤ := by
            rw [eq_top_iff]
            have hspan : Submodule.span (ZMod p) (Set.range b) = ⊤ := b.span_eq
            rw [← hspan, Submodule.span_le]
            rintro _ ⟨i, rfl⟩
            exact ⟨w i, Subgroup.subset_closure (Finset.mem_union_right T1
              (Finset.mem_image_of_mem _ (Finset.mem_univ i))), hw_mk i⟩
          have hvq : (LinearMap.range TK).mkQ v ∈ M.map (LinearMap.range TK).mkQ := hmap_top ▸ trivial
          rcases hvq with ⟨m0, hm0, hqeq⟩
          have hdiff : v - m0 ∈ LinearMap.range TK := (Submodule.Quotient.eq _).mp hqeq.symm
          have hsum : v = m0 + (v - m0) := by abel
          rw [hsum]
          exact Submodule.add_mem_sup hm0 hdiff
        have hM_pow : ∀ n : ℕ, M ⊔ LinearMap.range (TK ^ n) = ⊤ := by
          intro n
          induction n with
          | zero =>
            rw [pow_zero, eq_top_iff]
            intro v _
            exact Submodule.mem_sup_right ⟨v, rfl⟩
          | succ n ihn =>
            rw [eq_top_iff]
            intro x _
            have hx1 : x ∈ M ⊔ LinearMap.range TK := hM_sup ▸ trivial
            rcases Submodule.mem_sup.mp hx1 with ⟨m1, hm1, _, ⟨y, rfl⟩, rfl⟩
            have hy1 : y ∈ M ⊔ LinearMap.range (TK ^ n) := ihn ▸ trivial
            rcases Submodule.mem_sup.mp hy1 with ⟨m2, hm2, _, ⟨z, rfl⟩, rfl⟩
            rw [map_add, ← add_assoc]
            refine Submodule.add_mem_sup (M.add_mem hm1 (hM_inv ⟨m2, hm2, rfl⟩)) ?_
            exact ⟨z, by rw [pow_succ', Module.End.mul_apply]⟩
        have hM_top : M = ⊤ := by
          have hN := hM_pow N
          rw [hTK_nilp, LinearMap.range_zero, sup_bot_eq] at hN
          exact hN
        rw [eq_top_iff]
        intro x _
        obtain ⟨y, hy_cl, hy_proj⟩ := hT1_proj x
        have hy_G : y ∈ G := hT1_le_G hy_cl
        have hxy_shift := wreathShift_mul_inv_of_same_proj p m Qr x.1 y.1 hy_proj.symm
        set v : Fin (m / p) → ZMod p := wreathShift p m Qr x.1 - wreathShift p m Qr y.1
        have hvK : v ∈ K := by
          change shiftElem p m Qr v ∈ P
          have heq : shiftElem p m Qr v = x.1 * y.1⁻¹ := Subtype.ext hxy_shift.symm
          rw [heq]
          exact P.mul_mem x.2 (P.inv_mem y.2)
        have hvG : (⟨shiftElem p m Qr v, hvK⟩ : P) ∈ G := by
          have : (⟨v, hvK⟩ : K) ∈ M := by rw [hM_top]; trivial
          exact this
        have hxy_eq : x * y⁻¹ = ⟨shiftElem p m Qr v, hvK⟩ :=
          Subtype.ext (Subtype.ext hxy_shift)
        have hxy_G : x * y⁻¹ ∈ G := hxy_eq ▸ hvG
        have hx_eq : x = (x * y⁻¹) * y := by group
        rw [hx_eq]
        exact G.mul_mem hxy_G hy_G

/-! ### Section 5D: Fiber bound, support-restricted subgroup count, and main `p >= 5` theorem -/

private lemma card_fiber_le {p m : ℕ} [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin (m / p))))
    (H : Subgroup Qr) (K : Submodule (ZMod p) (Fin (m / p) → ZMod p))
    (S : Finset H) (hS : Subgroup.closure (S : Set H) = ⊤) :
    Nat.card {P : Subgroup (wreathSylow p m Qr) //
        P.map (wreathProj p m Qr) = H ∧ baseSubspace p m Qr P = K} ≤
      p ^ ((m / p - Module.finrank (ZMod p) K) * S.card) := by
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  let Qm := wreathSylow p m Qr
  let π := wreathProj p m Qr
  let Fib := {P : Subgroup Qm // P.map π = H ∧ baseSubspace p m Qr P = K}
  let V := Fin (m / p) → ZMod p
  have hlift_ex : ∀ (P : Fib) (s : S), ∃ g ∈ P.1, π g = s.1.1 := by
    intro P s
    have : s.1.1 ∈ P.1.map π := by rw [P.2.1]; exact s.1.2
    exact this
  let liftVal (P : Fib) (s : S) : Qm := Classical.choose (hlift_ex P s)
  have hlift_mem : ∀ (P : Fib) (s : S), liftVal P s ∈ P.1 :=
    fun P s => (Classical.choose_spec (hlift_ex P s)).1
  have hlift_proj : ∀ (P : Fib) (s : S), π (liftVal P s) = s.1.1 :=
    fun P s => (Classical.choose_spec (hlift_ex P s)).2
  let ψ : Fib → (S → V ⧸ K) := fun P s => K.mkQ (wreathShift p m Qr (liftVal P s))
  have hψ_inj : Function.Injective ψ := by
    intro P1 P2 heq
    have hle : ∀ (A B : Fib), (∀ s : S, K.mkQ (wreathShift p m Qr (liftVal A s)) =
        K.mkQ (wreathShift p m Qr (liftVal B s))) → A.1 ≤ B.1 := by
      intro A B hcos
      have hgen_in_B : ∀ s : S, liftVal A s ∈ B.1 := by
        intro s
        have hdiff : wreathShift p m Qr (liftVal A s) - wreathShift p m Qr (liftVal B s) ∈ K :=
          (Submodule.Quotient.eq K).mp (hcos s)
        have hsame : π (liftVal A s) = π (liftVal B s) := by rw [hlift_proj, hlift_proj]
        have hshift := wreathShift_mul_inv_of_same_proj p m Qr (liftVal A s) (liftVal B s) hsame
        have hmem_diff : liftVal A s * (liftVal B s)⁻¹ ∈ B.1 := by
          have hmemK : shiftElem p m Qr (wreathShift p m Qr (liftVal A s) - wreathShift p m Qr (liftVal B s)) ∈ B.1 := by
            change wreathShift p m Qr (liftVal A s) - wreathShift p m Qr (liftVal B s) ∈ baseSubspace p m Qr B.1
            rw [B.2.2]
            exact hdiff
          have hsub_eq : liftVal A s * (liftVal B s)⁻¹ =
              shiftElem p m Qr (wreathShift p m Qr (liftVal A s) - wreathShift p m Qr (liftVal B s)) :=
            Subtype.ext hshift
          rwa [hsub_eq]
        have heq_mul : liftVal A s = (liftVal A s * (liftVal B s)⁻¹) * liftVal B s := by group
        rw [heq_mul]
        exact B.1.mul_mem hmem_diff (hlift_mem B s)
      intro x hxA
      have hxH : π x ∈ H := by rw [← A.2.1]; exact ⟨x, hxA, rfl⟩
      -- Find y ∈ A.1 ⊓ B.1 with π y = π x
      let L : Subgroup H :=
        { carrier := {h | ∃ y ∈ A.1 ⊓ B.1, π y = h.1}
          one_mem' := ⟨1, ⟨A.1.one_mem, B.1.one_mem⟩, map_one π⟩
          mul_mem' := by
            rintro _ _ ⟨y1, hy1, h1⟩ ⟨y2, hy2, h2⟩
            exact ⟨y1 * y2, ⟨A.1.mul_mem hy1.1 hy2.1, B.1.mul_mem hy1.2 hy2.2⟩, by rw [map_mul, h1, h2]; rfl⟩
          inv_mem' := by
            rintro _ ⟨y, hy, h1⟩
            exact ⟨y⁻¹, ⟨A.1.inv_mem hy.1, B.1.inv_mem hy.2⟩, by rw [map_inv, h1]; rfl⟩ }
      have hS_le_L : (S : Set H) ⊆ L := fun s hs =>
        ⟨liftVal A ⟨s, hs⟩, ⟨hlift_mem A ⟨s, hs⟩, hgen_in_B ⟨s, hs⟩⟩, hlift_proj A ⟨s, hs⟩⟩
      have hL_top : L = ⊤ := top_unique (hS ▸ (Subgroup.closure_le L).mpr hS_le_L)
      have hmemL : (⟨π x, hxH⟩ : H) ∈ L := by rw [hL_top]; exact Subgroup.mem_top _
      obtain ⟨y, ⟨hyA, hyB⟩, hy_proj⟩ := hmemL
      have hshift := wreathShift_mul_inv_of_same_proj p m Qr x y hy_proj.symm
      have hvA : wreathShift p m Qr x - wreathShift p m Qr y ∈ K := by
        rw [← A.2.2]
        change shiftElem p m Qr (wreathShift p m Qr x - wreathShift p m Qr y) ∈ A.1
        have : shiftElem p m Qr (wreathShift p m Qr x - wreathShift p m Qr y) = x * y⁻¹ :=
          Subtype.ext hshift.symm
        rw [this]
        exact A.1.mul_mem hxA (A.1.inv_mem hyA)
      have hxyB : x * y⁻¹ ∈ B.1 := by
        have hmem : shiftElem p m Qr (wreathShift p m Qr x - wreathShift p m Qr y) ∈ B.1 := by
          change wreathShift p m Qr x - wreathShift p m Qr y ∈ baseSubspace p m Qr B.1
          rw [B.2.2]
          exact hvA
        have : x * y⁻¹ = shiftElem p m Qr (wreathShift p m Qr x - wreathShift p m Qr y) :=
          Subtype.ext hshift
        rwa [this]
      have hx_eq : x = (x * y⁻¹) * y := by group
      rw [hx_eq]
      exact B.1.mul_mem hxyB hyB
    exact Subtype.ext (le_antisymm
      (hle P1 P2 (fun s => congrFun heq s))
      (hle P2 P1 (fun s => (congrFun heq s).symm)))
  have hle_card : Nat.card Fib ≤ Nat.card (S → V ⧸ K) := Nat.card_le_card_of_injective ψ hψ_inj
  have hfinQ : Finite (V ⧸ K) := Finite.of_surjective _ (Submodule.Quotient.mk_surjective K)
  have hcard_Q : Nat.card (V ⧸ K) = p ^ (m / p - Module.finrank (ZMod p) K) := by
    rw [@card_zmod_module p hp (V ⧸ K) _ _ hfinQ]
    congr 1
    have h1 := Submodule.finrank_quotient_add_finrank K
    have h2 : Module.finrank (ZMod p) (Fin (m / p) → ZMod p) = m / p := by simp
    change Module.finrank (ZMod p) ((Fin (m / p) → ZMod p) ⧸ K) = m / p - Module.finrank (ZMod p) K
    omega
  have hcard_fun : Nat.card (S → V ⧸ K) = p ^ ((m / p - Module.finrank (ZMod p) K) * S.card) := by
    let _ := Fintype.ofFinite (V ⧸ K)
    rw [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_coe, ← Nat.card_eq_fintype_card,
      hcard_Q, ← pow_mul]
  exact hcard_fun ▸ hle_card

private lemma card_subgroups_with_supp_le {p r : ℕ} [hp : Fact p.Prime]
    (Qr : Sylow p (Equiv.Perm (Fin r))) (U : Finset (Fin r)) :
    ∃ Q_U : Sylow p (Equiv.Perm (Fin U.card)),
      Nat.card {H : Subgroup Qr //
          (Finset.univ.filter fun i : Fin r => ∃ h ∈ H, h.1 i ≠ i) = U} ≤
        Nat.card (Subgroup Q_U) := by
  let QrU : Subgroup (Equiv.Perm (Fin r)) :=
    { carrier := {σ | σ ∈ Qr.toSubgroup ∧ ∀ i ∉ U, σ i = i}
      one_mem' := ⟨Qr.toSubgroup.one_mem, fun _ _ => rfl⟩
      mul_mem' := fun {a b} ha hb => ⟨Qr.toSubgroup.mul_mem ha.1 hb.1, fun i hi => by
        rw [Equiv.Perm.mul_apply, hb.2 i hi, ha.2 i hi]⟩
      inv_mem' := fun {a} ha => ⟨Qr.toSubgroup.inv_mem ha.1, fun i hi => by
        have := congrArg (fun x => a⁻¹ x) (ha.2 i hi)
        simpa using this.symm⟩ }
  have hQrU_pg : IsPGroup p QrU := by
    intro ⟨σ, hσ⟩
    obtain ⟨k, hk⟩ := Qr.isPGroup' ⟨σ, hσ.1⟩
    exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
  let φ := restrictPermHom QrU U (fun _ hσ => hσ.2)
  have hφ_inj := restrictPermHom_injective QrU U (fun _ hσ => hσ.2)
  obtain ⟨Q_U, hQU⟩ := (isPGroup_range_of_isPGroup hQrU_pg φ).exists_le_sylow
  refine ⟨Q_U, ?_⟩
  let Dom := {H : Subgroup Qr // (Finset.univ.filter fun i : Fin r => ∃ h ∈ H, h.1 i ≠ i) = U}
  let ι : Dom → Subgroup Q_U := fun H =>
    (((H.1.map Qr.toSubgroup.subtype).subgroupOf QrU).map φ).subgroupOf Q_U.toSubgroup
  have hι_inj : Function.Injective ι := by
    intro H1 H2 heq
    have hmap_eq : (((H1.1.map Qr.toSubgroup.subtype).subgroupOf QrU).map φ) =
        (((H2.1.map Qr.toSubgroup.subtype).subgroupOf QrU).map φ) := by
      have h1 : (((H1.1.map Qr.toSubgroup.subtype).subgroupOf QrU).map φ) ≤ Q_U.toSubgroup :=
        le_trans (Subgroup.map_mono le_top) (by rw [← MonoidHom.range_eq_map]; exact hQU)
      have h2 : (((H2.1.map Qr.toSubgroup.subtype).subgroupOf QrU).map φ) ≤ Q_U.toSubgroup :=
        le_trans (Subgroup.map_mono le_top) (by rw [← MonoidHom.range_eq_map]; exact hQU)
      have hA := congrArg (Subgroup.map Q_U.toSubgroup.subtype) heq
      simpa [ι, Subgroup.map_subgroupOf_eq_of_le h1, Subgroup.map_subgroupOf_eq_of_le h2] using hA
    have hsub_eq : (H1.1.map Qr.toSubgroup.subtype).subgroupOf QrU =
        (H2.1.map Qr.toSubgroup.subtype).subgroupOf QrU := by
      ext ⟨σ, hσ⟩
      have hmem1 : φ ⟨σ, hσ⟩ ∈ (((H1.1.map Qr.toSubgroup.subtype).subgroupOf QrU).map φ) ↔
          ⟨σ, hσ⟩ ∈ (H1.1.map Qr.toSubgroup.subtype).subgroupOf QrU :=
        ⟨fun ⟨y, hy, hyφ⟩ => hφ_inj hyφ ▸ hy, fun hy => ⟨⟨σ, hσ⟩, hy, rfl⟩⟩
      have hmem2 : φ ⟨σ, hσ⟩ ∈ (((H2.1.map Qr.toSubgroup.subtype).subgroupOf QrU).map φ) ↔
          ⟨σ, hσ⟩ ∈ (H2.1.map Qr.toSubgroup.subtype).subgroupOf QrU :=
        ⟨fun ⟨y, hy, hyφ⟩ => hφ_inj hyφ ▸ hy, fun hy => ⟨⟨σ, hσ⟩, hy, rfl⟩⟩
      rw [← hmem1, hmap_eq, hmem2]
    have hH_le_QrU : ∀ H : Dom, H.1.map Qr.toSubgroup.subtype ≤ QrU := by
      intro H
      rintro _ ⟨q, hq, rfl⟩
      refine ⟨q.2, fun i hi => ?_⟩
      by_contra hne
      have hiU : i ∈ U := by
        rw [← H.2]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, hne⟩
      exact hi hiU
    have hmapQ_eq : H1.1.map Qr.toSubgroup.subtype = H2.1.map Qr.toSubgroup.subtype := by
      have hA := congrArg (Subgroup.map QrU.subtype) hsub_eq
      simpa [Subgroup.map_subgroupOf_eq_of_le (hH_le_QrU H1),
        Subgroup.map_subgroupOf_eq_of_le (hH_le_QrU H2)] using hA
    apply Subtype.ext
    ext q
    have h1 : q.1 ∈ H1.1.map Qr.toSubgroup.subtype ↔ q ∈ H1.1 :=
      ⟨fun ⟨y, hy, hyq⟩ => (Subtype.ext hyq) ▸ hy, fun hy => ⟨q, hy, rfl⟩⟩
    have h2 : q.1 ∈ H2.1.map Qr.toSubgroup.subtype ↔ q ∈ H2.1 :=
      ⟨fun ⟨y, hy, hyq⟩ => (Subtype.ext hyq) ▸ hy, fun hy => ⟨q, hy, rfl⟩⟩
    rw [← h1, hmapQ_eq, h2]
  exact Nat.card_le_card_of_injective ι hι_inj

private lemma card_subgroup_sylow_eq {p m : ℕ} [Fact p.Prime]
    (Q1 Q2 : Sylow p (Equiv.Perm (Fin m))) :
    Nat.card (Subgroup Q1) = Nat.card (Subgroup Q2) := by
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (Equiv.Perm (Fin m)) Q1 Q2
  let e : Q1 ≃* Q2 :=
    { toFun := fun x => ⟨g * x.1 * g⁻¹, by
        rw [← hg]; exact ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨g⁻¹ * y.1 * g, by
        have hy : y.1 ∈ (g • Q1 : Sylow p (Equiv.Perm (Fin m))) := hg ▸ y.2
        rcases hy with ⟨q, hq, hqy⟩
        have hq' : q ∈ (Q1 : Subgroup (Equiv.Perm (Fin m))) := hq
        have hqy' : g * q * g⁻¹ = y.1 := hqy
        rw [← hqy']
        simpa [mul_assoc] using hq'⟩
      left_inv := fun x => Subtype.ext (by group)
      right_inv := fun y => Subtype.ext (by group)
      map_mul' := fun x y => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  let eSub : Subgroup Q1 ≃ Subgroup Q2 :=
    { toFun := fun H => H.map e.toMonoidHom
      invFun := fun H => H.map e.symm.toMonoidHom
      left_inv := fun H => by
        ext x
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzx⟩ => by
          have : z = x := by simpa [e.symm_apply_apply] using hzx
          exact this ▸ hz,
          fun hx => ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun H => by
        ext y
        simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom]
        exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hzy⟩ => by
          have : z = y := by simpa [e.apply_symm_apply] using hzy
          exact this ▸ hz,
          fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩ }
  exact Nat.card_congr eSub

private lemma sylow_subgroup_bound_of_five_le (p : ℕ) [hp : Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ (m : ℕ) (Q : Sylow p (Equiv.Perm (Fin m))),
      (Nat.card (Subgroup Q) : ℝ) ≤
        (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ) * Real.logb 2 (max (m : ℝ) 2)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro Q
    have hp_real : (5 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp5
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (max (m : ℝ) 2) := by
      have h2 : (2 : ℝ) ≤ max (m : ℝ) 2 := le_max_right _ _
      calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (max (m : ℝ) 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by norm_num) h2
    by_cases hm : m < p
    · have hcardQ : Nat.card Q = 1 := by
        obtain ⟨k, hk⟩ := Q.isPGroup'.exists_card_eq
        have hdvd : Nat.card Q ∣ Nat.card (Equiv.Perm (Fin m)) := Subgroup.card_subgroup_dvd_card Q.toSubgroup
        rw [Nat.card_eq_fintype_card (α := Equiv.Perm (Fin m)), Fintype.card_perm, Fintype.card_fin, hk] at hdvd
        have hk0 : k = 0 := by
          by_contra hne
          have hp_dvd : p ∣ m.factorial := dvd_trans (dvd_pow_self p hne) hdvd
          have hp_le : p ≤ m := hp.out.dvd_factorial.mp hp_dvd
          omega
        rw [hk, hk0, pow_zero]
      have hsubQ : Subsingleton Q := (Nat.card_eq_one_iff_unique.mp hcardQ).1
      have hcardSub : Nat.card (Subgroup Q) = 1 := by
        have hsubSub : Subsingleton (Subgroup Q) := ⟨fun A B => by
          ext x
          have hx1 : x = 1 := Subsingleton.elim x 1
          rw [hx1]
          simp⟩
        exact Nat.card_unique
      rw [hcardSub, Nat.cast_one]
      have h1 : (1 : ℝ) ≤ (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) :=
        Real.one_le_rpow hp1 (by positivity)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ) * Real.logb 2 (max (m : ℝ) 2)) :=
        Real.one_le_rpow (by norm_num) (by
          have : (0 : ℝ) ≤ Real.logb 2 (max (m : ℝ) 2) := by linarith
          positivity)
      nlinarith
    · have hmp : p ≤ m := not_lt.mp hm
      set r := m / p
      have hr_pos : 0 < r := Nat.div_pos hmp hp.out.pos
      have hr_le_mp : (r : ℝ) ≤ (m : ℝ) / (p : ℝ) := by
        rw [le_div_iff₀ hp_pos]
        exact_mod_cast Nat.div_mul_le_self m p
      let Qr : Sylow p (Equiv.Perm (Fin r)) := Classical.arbitrary _
      let Qm : Sylow p (Equiv.Perm (Fin m)) := wreathSylow p m Qr
      rw [card_subgroup_sylow_eq Q Qm]
      let π := wreathProj p m Qr
      have hfinQm : Finite (Subgroup Qm) := Finite.of_injective (fun P : Subgroup Qm => (P : Set Qm)) SetLike.coe_injective
      have hfinQr : Finite (Subgroup Qr) := Finite.of_injective (fun H : Subgroup Qr => (H : Set Qr)) SetLike.coe_injective
      let _ := Fintype.ofFinite (Subgroup Qm)
      let _ := Fintype.ofFinite (Subgroup Qr)
      let suppH (H : Subgroup Qr) : Finset (Fin r) :=
        Finset.univ.filter fun i : Fin r => ∃ h ∈ H, h.1 i ≠ i
      -- Group P : Subgroup Qm by H = P.map π, then group H by U = suppH H
      have hstep1 : (Nat.card (Subgroup Qm) : ℝ) =
          ∑ U : Finset (Fin r),
            ∑ H ∈ Finset.univ.filter (fun H : Subgroup Qr => suppH H = U),
              ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H)).card : ℝ) := by
        rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
        have h1 := Finset.card_eq_sum_card_fiberwise
          (s := (Finset.univ : Finset (Subgroup Qm)))
          (t := (Finset.univ : Finset (Subgroup Qr)))
          (f := fun P : Subgroup Qm => P.map π) (fun _ _ => Finset.mem_univ _)
        rw [h1]
        have h2 := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset (Subgroup Qr)))
          (t := (Finset.univ : Finset (Finset (Fin r))))
          (g := suppH) (fun _ _ => Finset.mem_univ _)
          (fun H : Subgroup Qr => ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H)).card : ℝ))
        push_cast
        exact h2.symm
      -- Bound inner count for each fixed H with suppH H = U
      have hinner_H : ∀ (U : Finset (Fin r)) (H : Subgroup Qr), suppH H = U →
          ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H)).card : ℝ) ≤
            (4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ)
              ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ)) := by
        intro U H hHU
        let Hperm : Subgroup (Equiv.Perm (Fin r)) := H.map Qr.toSubgroup.subtype
        have hHperm_pg : IsPGroup p Hperm := by
          intro ⟨x, hx⟩
          rcases hx with ⟨q, -, rfl⟩
          obtain ⟨k, hk⟩ := Qr.isPGroup' q
          exact ⟨k, Subtype.ext (by simpa using congrArg Subtype.val hk)⟩
        have hsupp_eq : (Finset.univ.filter fun i : Fin r => ∃ g ∈ Hperm, g i ≠ i) = U := by
          rw [← hHU]
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, suppH, Hperm, Subgroup.mem_map,
            Subgroup.coe_subtype]
          exact ⟨fun ⟨g, ⟨q, hq, hqg⟩, hne⟩ => ⟨q, hq, hqg ▸ hne⟩, fun ⟨q, hq, hne⟩ => ⟨q.1, ⟨q, hq, rfl⟩, hne⟩⟩
        -- 1. Generator bound d(H) ≤ U.card / p
        have hU_fix : ∀ h ∈ Hperm, ∀ i ∉ U, h i = i := by
          intro h hh i hi
          by_contra hne
          exact hi (hsupp_eq ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hne⟩)
        let φH := restrictPermHom Hperm U hU_fix
        have hφH_inj := restrictPermHom_injective Hperm U hU_fix
        obtain ⟨S', hS'_card, hS'_gen⟩ := exists_generators_le_div (p := p) (by omega) U.card φH.range
          (isPGroup_range_of_isPGroup hHperm_pg φH)
        have hinv_ex : ∀ z : φH.range, ∃ q : H, φH ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩ = z.1 := by
          intro z
          obtain ⟨y, hy⟩ := z.2
          rcases y.2 with ⟨q, hqH, hqy⟩
          refine ⟨⟨q, hqH⟩, ?_⟩
          have heq : (⟨q.1, ⟨q, hqH, rfl⟩⟩ : Hperm) = y := Subtype.ext hqy
          rw [heq, hy]
        let eH : H ≃* φH.range :=
          { toFun := fun q => ⟨φH ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩, ⟨⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩, rfl⟩⟩
            invFun := fun z => Classical.choose (hinv_ex z)
            left_inv := fun q => by
              have hspec := Classical.choose_spec (hinv_ex ⟨φH ⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩, ⟨⟨q.1.1, ⟨q.1, q.2, rfl⟩⟩, rfl⟩⟩)
              have hinj := hφH_inj hspec
              exact Subtype.ext (Subtype.ext (Subtype.mk.inj hinj))
            right_inv := fun z => Subtype.ext (Classical.choose_spec (hinv_ex z))
            map_mul' := fun q1 q2 => by
              apply Subtype.ext
              have hmul : (⟨(q1 * q2).1.1, ⟨(q1 * q2).1, (q1 * q2).2, rfl⟩⟩ : Hperm) =
                  ⟨q1.1.1, ⟨q1.1, q1.2, rfl⟩⟩ * ⟨q2.1.1, ⟨q2.1, q2.2, rfl⟩⟩ :=
                Subtype.ext rfl
              change φH ⟨(q1 * q2).1.1, _⟩ = φH ⟨q1.1.1, _⟩ * φH ⟨q2.1.1, _⟩
              rw [hmul, map_mul] }
        let S : Finset H := S'.image eH.symm
        have hS_card : S.card ≤ U.card / p := le_trans Finset.card_image_le hS'_card
        have hS_gen : Subgroup.closure (S : Set H) = ⊤ := by
          rw [eq_top_iff]
          intro q _
          have hmem : eH q ∈ Subgroup.closure (S' : Set φH.range) := hS'_gen ▸ Subgroup.mem_top _
          have hmap := Subgroup.mem_map_of_mem eH.symm.toMonoidHom hmem
          rw [MonoidHom.map_closure, MulEquiv.coe_toMonoidHom] at hmap
          have hset : (S : Set H) = eH.symm '' (S' : Set φH.range) := Finset.coe_image
          rw [hset]
          simpa using hmap
        -- 2. Burnside averaging element h ∈ Hperm
        obtain ⟨σ, hσHperm, hT_nilp, hburn⟩ := exists_perm_ker_le Hperm hHperm_pg
        rw [hsupp_eq] at hburn
        let T := permEnd p r σ - 1
        rcases hσHperm with ⟨qσ, hqσH, hqσ_eq⟩
        -- 3. Every P with P.map π = H has T-invariant baseSubspace
        have hP_inv : ∀ P : Subgroup Qm, P.map π = H → (baseSubspace p m Qr P).map T ≤ baseSubspace p m Qr P := by
          intro P hP
          have hmem : qσ ∈ P.map π := hP.symm ▸ hqσH
          rcases hmem with ⟨g, hgP, hgq⟩
          have hinv := baseSubspace_invariant p m Qr P g hgP
          have hσ_eq : (π g).1 = σ := by rw [hgq]; exact hqσ_eq
          simpa [T, π, hσ_eq] using hinv
        -- 4. Sum fiber bounds over all T-invariant K
        let V := Fin r → ZMod p
        have : Finite (Submodule (ZMod p) V) := finite_submodule V
        let InvT := {K : Submodule (ZMod p) V // K.map T ≤ K}
        let _ := Fintype.ofFinite InvT
        have hsplit_P : ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H)).card : ℝ) =
            ∑ K : InvT,
              ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H ∧ baseSubspace p m Qr P = K.1)).card : ℝ) := by
          have hfib := Finset.card_eq_sum_card_fiberwise
            (s := Finset.univ.filter (fun P : Subgroup Qm => P.map π = H))
            (t := (Finset.univ : Finset InvT))
            (f := fun P : Subgroup Qm => if hP : P.map π = H then
              (⟨baseSubspace p m Qr P, hP_inv P hP⟩ : InvT) else ⟨⊥, by simp⟩)
            (fun _ _ => Finset.mem_univ _)
          rw [hfib]
          push_cast
          refine Finset.sum_congr rfl fun K _ => ?_
          congr 2
          ext P
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨hP, hK⟩
            rw [dif_pos hP] at hK
            exact ⟨hP, congrArg Subtype.val hK⟩
          · rintro ⟨hP, hK⟩
            refine ⟨hP, ?_⟩
            rw [dif_pos hP]
            exact Subtype.ext hK
        rw [hsplit_P]
        have hfib_le : ∀ K : InvT,
            ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H ∧ baseSubspace p m Qr P = K.1)).card : ℝ) ≤
              (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * (S.card : ℝ)) := by
          intro K
          have hcard_eq : (Finset.univ.filter (fun P : Subgroup Qm => P.map π = H ∧ baseSubspace p m Qr P = K.1)).card =
              Nat.card {P : Subgroup Qm // P.map π = H ∧ baseSubspace p m Qr P = K.1} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hcard_eq]
          have hnat := card_fiber_le Qr H K.1 S hS_gen
          have hreal : (Nat.card {P : Subgroup Qm // P.map π = H ∧ baseSubspace p m Qr P = K.1} : ℝ) ≤
              ((p ^ ((r - Module.finrank (ZMod p) K.1) * S.card) : ℕ) : ℝ) := by exact_mod_cast hnat
          calc (Nat.card {P : Subgroup Qm // P.map π = H ∧ baseSubspace p m Qr P = K.1} : ℝ)
              ≤ ((p ^ ((r - Module.finrank (ZMod p) K.1) * S.card) : ℕ) : ℝ) := hreal
            _ = (p : ℝ) ^ ((r - Module.finrank (ZMod p) K.1) * S.card) := by push_cast; rfl
            _ = (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * (S.card : ℝ)) := by
                rw [← Real.rpow_natCast, Nat.cast_mul]
        have hsum_K : (∑ K : InvT, (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * (S.card : ℝ))) ≤
            (4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ) (Module.finrank (ZMod p) (LinearMap.ker T) : ℝ) (S.card : ℝ) := by
          have hV_dim : Module.finrank (ZMod p) V = r := by simp [V, Module.finrank_pi_fintype]
          have hTinv := sum_T_invariant_weighted_le (p := p) r V hV_dim hr_pos T hT_nilp (S.card : ℝ) (Nat.cast_nonneg _)
          rwa [tsum_fintype] at hTinv
        -- 5. Monotonicity of Bexp in n0 and d
        have hn0_pos : (0 : ℝ) < (Module.finrank (ZMod p) (LinearMap.ker T) : ℝ) := by
          have hV_dim : Module.finrank (ZMod p) V = r := by simp [V]
          exact_mod_cast finrank_ker_pos_of_nilpotent T hT_nilp (by rw [hV_dim]; exact hr_pos)
        have hn0_le : (Module.finrank (ZMod p) (LinearMap.ker T) : ℝ) ≤
            (r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2 := by
          have hburn_r : (p : ℝ) ^ 2 * (Module.finrank (ZMod p) (LinearMap.ker T) : ℝ) +
              ((p : ℝ) - 1) ^ 2 * (U.card : ℝ) ≤ (p : ℝ) ^ 2 * (r : ℝ) := by
            have h1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
              rw [Nat.cast_sub hp.out.pos, Nat.cast_one]
            have h2 : (p ^ 2 * Module.finrank (ZMod p) (LinearMap.ker T) +
                (p - 1) ^ 2 * U.card : ℕ) ≤ p ^ 2 * r := hburn
            have h3 : ((p ^ 2 * Module.finrank (ZMod p) (LinearMap.ker T) +
                (p - 1) ^ 2 * U.card : ℕ) : ℝ) ≤ ((p ^ 2 * r : ℕ) : ℝ) := by exact_mod_cast h2
            push_cast at h3
            rw [h1] at h3
            linarith
          have hp2_pos : (0 : ℝ) < (p : ℝ) ^ 2 := by positivity
          rw [div_pow]
          have hmul : (p : ℝ) ^ 2 * ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) ^ 2 / (p : ℝ) ^ 2)) =
              (p : ℝ) ^ 2 * (r : ℝ) - ((p : ℝ) - 1) ^ 2 * (U.card : ℝ) := by
            field_simp [hp_pos.ne']
          nlinarith
        have hn1_le_r : (r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2 ≤ (r : ℝ) := by
          have : 0 ≤ (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2 := by positivity
          linarith
        have hd_le : (S.card : ℝ) ≤ (U.card : ℝ) / (p : ℝ) := by
          rw [le_div_iff₀ hp_pos]
          have : S.card * p ≤ U.card := le_trans (Nat.mul_le_mul_right p hS_card) (Nat.div_mul_le_self U.card p)
          exact_mod_cast this
        have hB_mono1 : Bexp (r : ℝ) (Module.finrank (ZMod p) (LinearMap.ker T) : ℝ) (S.card : ℝ) ≤
            Bexp (r : ℝ) ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) (S.card : ℝ) :=
          Bexp_mono_n0 hn0_pos hn0_le hn1_le_r (Nat.cast_nonneg _)
        have hB_mono2 : Bexp (r : ℝ) ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) (S.card : ℝ) ≤
            Bexp (r : ℝ) ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ)) := by
          have hphi_d : ∀ a : ℝ, 0 ≤ a → phi a (S.card : ℝ) ≤ phi a ((U.card : ℝ) / (p : ℝ)) := by
            intro a ha
            unfold phi
            split_ifs with h1 h2 h2 <;> nlinarith only [ha, Nat.cast_nonneg (α := ℝ) S.card, hd_le, h1, h2]
          have hn1_pos : 0 < (r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2 :=
            lt_of_lt_of_le hn0_pos hn0_le
          unfold Bexp
          split_ifs with h
          · have h1 := hphi_d ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) hn1_pos.le
            have h2 := hphi_d ((r : ℝ) - ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2)) (by linarith)
            linarith
          · have h1 := hphi_d ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) hn1_pos.le
            have h2 : 0 ≤ (r : ℝ) / ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) :=
              div_nonneg (Nat.cast_nonneg _) hn1_pos.le
            nlinarith only [h1, h2]
        calc ∑ K : InvT,
              ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H ∧ baseSubspace p m Qr P = K.1)).card : ℝ)
            ≤ ∑ K : InvT, (p : ℝ) ^ (((r - Module.finrank (ZMod p) K.1 : ℕ) : ℝ) * (S.card : ℝ)) :=
              Finset.sum_le_sum fun K _ => hfib_le K
          _ ≤ (4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ) (Module.finrank (ZMod p) (LinearMap.ker T) : ℝ) (S.card : ℝ) := hsum_K
          _ ≤ (4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ)
                ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ)) :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hp1 (le_trans hB_mono1 hB_mono2)) (by positivity)
      -- Now bound each U-term using IH on U.card ≤ r < m + main_algebraic_bound
      have hU_term : ∀ U : Finset (Fin r),
          (∑ H ∈ Finset.univ.filter (fun H : Subgroup Qr => suppH H = U),
            ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H)).card : ℝ)) ≤
            (4 : ℝ) ^ r * (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ) * Real.logb 2 (max (m : ℝ) 2)) := by
        intro U
        obtain ⟨Q_U, hQU_card⟩ := card_subgroups_with_supp_le Qr U
        have hu_le_r : U.card ≤ r := by simpa using Finset.card_le_univ U
        have hu_lt_m : U.card < m := lt_of_le_of_lt hu_le_r (Nat.div_lt_self (by omega) hp.out.one_lt)
        have hIH_U := ih U.card hu_lt_m Q_U
        have hcount_H : ((Finset.univ.filter (fun H : Subgroup Qr => suppH H = U)).card : ℝ) ≤
            (Nat.card (Subgroup Q_U) : ℝ) := by
          have hcard_eq : (Finset.univ.filter (fun H : Subgroup Qr => suppH H = U)).card =
              Nat.card {H : Subgroup Qr // suppH H = U} := by
            rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
          rw [hcard_eq]
          exact_mod_cast hQU_card
        have hB_alg : Bexp (r : ℝ) ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2)
            ((U.card : ℝ) / (p : ℝ)) + (U.card : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) ≤
            (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) := by
          have hn1_pos : (0 : ℝ) < (r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2 := by
            have hc_lt1 : (((p : ℝ) - 1) / (p : ℝ)) ^ 2 < 1 := by
              rw [div_pow, div_lt_one (by positivity)]; nlinarith only [hp_real]
            have hc_nn : 0 ≤ (((p : ℝ) - 1) / (p : ℝ)) ^ 2 := by positivity
            have hur : (U.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hu_le_r
            have hrp : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr_pos
            nlinarith only [hrp, hur, hc_lt1, hc_nn]
          have h1 := main_algebraic_bound hp_real (by exact_mod_cast hr_pos) (Nat.cast_nonneg _)
            (by exact_mod_cast hu_le_r) (by positivity) le_rfl hn1_pos le_rfl
          have h2 : (r : ℝ) ^ 2 / 4 ≤ (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) := by
            have hr2 : (r : ℝ) ^ 2 ≤ ((m : ℝ) / (p : ℝ)) ^ 2 := by
              nlinarith only [hr_le_mp, Nat.cast_nonneg (α := ℝ) r]
            rw [div_pow] at hr2
            have heq : ((m : ℝ) ^ 2 / (p : ℝ) ^ 2) / 4 = (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) := by ring
            linarith
          linarith
        have h2_mono : (2 : ℝ) ^ ((1 / 2 : ℝ) * (U.card : ℝ) * Real.logb 2 (max (U.card : ℝ) 2)) ≤
            (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ) * Real.logb 2 (max (m : ℝ) 2)) := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have hlog_le : Real.logb 2 (max (U.card : ℝ) 2) ≤ Real.logb 2 (max (m : ℝ) 2) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) (max_le_max_right 2 (by exact_mod_cast hu_lt_m.le))
          have hlog_nn : 0 ≤ Real.logb 2 (max (U.card : ℝ) 2) := by
            have : (1 : ℝ) ≤ max (U.card : ℝ) 2 := le_trans (by norm_num) (le_max_right _ _)
            exact Real.logb_nonneg (by norm_num) this
          have hur : (U.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hu_le_r
          nlinarith
        calc ∑ H ∈ Finset.univ.filter (fun H : Subgroup Qr => suppH H = U),
              ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H)).card : ℝ)
            ≤ ∑ _H ∈ Finset.univ.filter (fun H : Subgroup Qr => suppH H = U),
                (4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ)
                  ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ)) :=
              Finset.sum_le_sum fun H hH => hinner_H U H (Finset.mem_filter.mp hH).2
          _ = ((Finset.univ.filter (fun H : Subgroup Qr => suppH H = U)).card : ℝ) *
                ((4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ)
                  ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((p : ℝ) ^ ((U.card : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
                (2 : ℝ) ^ ((1 / 2 : ℝ) * (U.card : ℝ) * Real.logb 2 (max (U.card : ℝ) 2))) *
                ((4 : ℝ) ^ r * (p : ℝ) ^ Bexp (r : ℝ)
                  ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ))) :=
              mul_le_mul_of_nonneg_right (le_trans hcount_H hIH_U) (by positivity)
          _ = (4 : ℝ) ^ r *
                ((p : ℝ) ^ Bexp (r : ℝ)
                  ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ)) *
                  (p : ℝ) ^ ((U.card : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2))) *
                (2 : ℝ) ^ ((1 / 2 : ℝ) * (U.card : ℝ) * Real.logb 2 (max (U.card : ℝ) 2)) := by ring
          _ = (4 : ℝ) ^ r *
                (p : ℝ) ^ (Bexp (r : ℝ)
                  ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ)) +
                  (U.card : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
                (2 : ℝ) ^ ((1 / 2 : ℝ) * (U.card : ℝ) * Real.logb 2 (max (U.card : ℝ) 2)) := by
              rw [← Real.rpow_add hp_pos]
          _ ≤ (4 : ℝ) ^ r * (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
                (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ) * Real.logb 2 (max (m : ℝ) 2)) := by
              have hA : (p : ℝ) ^ (Bexp (r : ℝ)
                  ((r : ℝ) - (U.card : ℝ) * (((p : ℝ) - 1) / (p : ℝ)) ^ 2) ((U.card : ℝ) / (p : ℝ)) +
                  (U.card : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) ≤
                  (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) :=
                Real.rpow_le_rpow_of_exponent_le hp1 hB_alg
              have hB := h2_mono
              have h4nn : (0 : ℝ) ≤ (4 : ℝ) ^ r := by positivity
              have hpnn : (0 : ℝ) ≤ (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := Real.rpow_nonneg hp_pos.le _
              have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ ((1 / 2 : ℝ) * (U.card : ℝ) * Real.logb 2 (max (U.card : ℝ) 2)) :=
                Real.rpow_nonneg (by norm_num) _
              calc (4 : ℝ) ^ r * _ * _ ≤ (4 : ℝ) ^ r * (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
                    (2 : ℝ) ^ ((1 / 2 : ℝ) * (U.card : ℝ) * Real.logb 2 (max (U.card : ℝ) 2)) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA h4nn) h2nn
                _ ≤ (4 : ℝ) ^ r * (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
                    (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ) * Real.logb 2 (max (m : ℝ) 2)) :=
                  mul_le_mul_of_nonneg_left hB (mul_nonneg h4nn hpnn)
      -- Sum over all 2^r subsets U : Finset (Fin r)
      have hcard_finset : ((Finset.univ : Finset (Finset (Fin r))).card : ℝ) = (2 : ℝ) ^ r := by
        rw [Finset.card_univ, Fintype.card_finset, Fintype.card_fin]
        push_cast; rfl
      have h2_combine : (2 : ℝ) ^ r * (4 : ℝ) ^ r * (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ) * Real.logb 2 (max (m : ℝ) 2)) ≤
          (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ) * Real.logb 2 (max (m : ℝ) 2)) := by
        have h4 : (4 : ℝ) ^ r = (2 : ℝ) ^ (2 * r) := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul]
        rw [h4, ← pow_add, show r + 2 * r = 3 * r by ring, ← Real.rpow_natCast,
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have hlog2 : (2 : ℝ) ≤ Real.logb 2 (max (m : ℝ) 2) := by
          have hm4 : (4 : ℝ) ≤ max (m : ℝ) 2 := le_trans (by exact_mod_cast (show 4 ≤ m by omega)) (le_max_left _ _)
          have hlog4 : Real.logb 2 4 = 2 := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
              Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)]
            norm_num
          calc (2 : ℝ) = Real.logb 2 4 := hlog4.symm
            _ ≤ Real.logb 2 (max (m : ℝ) 2) :=
                Real.logb_le_logb_of_le (by norm_num) (by norm_num) hm4
        have hr5 : (5 : ℝ) * (r : ℝ) ≤ (m : ℝ) := by
          have : 5 * r ≤ m := le_trans (Nat.mul_le_mul_right r hp5) (Nat.mul_div_le m p)
          exact_mod_cast this
        push_cast
        nlinarith only [hlog2, hr5, Nat.cast_nonneg (α := ℝ) r]
      calc (Nat.card (Subgroup Qm) : ℝ)
          = ∑ U : Finset (Fin r),
              ∑ H ∈ Finset.univ.filter (fun H : Subgroup Qr => suppH H = U),
                ((Finset.univ.filter (fun P : Subgroup Qm => P.map π = H)).card : ℝ) := hstep1
        _ ≤ ∑ _U : Finset (Fin r),
              (4 : ℝ) ^ r * (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
                (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ) * Real.logb 2 (max (m : ℝ) 2)) :=
            Finset.sum_le_sum fun U _ => hU_term U
        _ = (2 : ℝ) ^ r * ((4 : ℝ) ^ r * (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ) * Real.logb 2 (max (m : ℝ) 2))) := by
            rw [Finset.sum_const, nsmul_eq_mul, hcard_finset]
        _ = (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
              ((2 : ℝ) ^ r * (4 : ℝ) ^ r * (2 : ℝ) ^ ((1 / 2 : ℝ) * (r : ℝ) * Real.logb 2 (max (m : ℝ) 2))) := by ring
        _ ≤ (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
              (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ) * Real.logb 2 (max (m : ℝ) 2)) :=
            mul_le_mul_of_nonneg_left h2_combine (Real.rpow_nonneg hp_pos.le _)

private lemma factorial_le_two_rpow {m : ℕ} (hm : 2 ≤ m) :
    (m.factorial : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hfac : (m.factorial : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have hm_eq : (2 : ℝ) ^ Real.logb 2 (m : ℝ) = (m : ℝ) :=
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hm_pos
  have hpow : (m : ℝ) ^ m = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by
    calc (m : ℝ) ^ m = (m : ℝ) ^ (m : ℝ) := (Real.rpow_natCast (m : ℝ) m).symm
      _ = ((2 : ℝ) ^ Real.logb 2 (m : ℝ)) ^ (m : ℝ) := by rw [hm_eq]
      _ = (2 : ℝ) ^ (Real.logb 2 (m : ℝ) * (m : ℝ)) := (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) := by rw [mul_comm]
  exact hpow ▸ hfac

private lemma pSubgroup_bound_of_five_le (p m : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (hpm : p ≤ m) :
    (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ) ≤
      (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) +
        (3 / 2 : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
  have : Fact p.Prime := ⟨hp⟩
  let Q : Sylow p (Equiv.Perm (Fin m)) := Classical.arbitrary _
  have h1 : (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ) ≤
      (m.factorial : ℝ) * (Nat.card (Subgroup Q) : ℝ) := by
    exact_mod_cast card_pSubgroup_le_factorial_mul_sylow p m Q
  have h2 := sylow_subgroup_bound_of_five_le p hp5 m Q
  have hm2 : 2 ≤ m := by omega
  have hfac := factorial_le_two_rpow hm2
  have hmax : max (m : ℝ) 2 = (m : ℝ) := max_eq_left (by exact_mod_cast hm2)
  rw [hmax] at h2
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_eq : (2 : ℝ) ^ Real.logb 2 (p : ℝ) = (p : ℝ) :=
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) hp_pos
  have hp_rpow : (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) =
      (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
    calc (p : ℝ) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2))
        = ((2 : ℝ) ^ Real.logb 2 (p : ℝ)) ^ ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by rw [hp_eq]
      _ = (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * ((m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2))) :=
          (Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2) _ _).symm
      _ = (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) := by
          congr 1; ring
  rw [hp_rpow] at h2
  calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup p P} : ℝ)
      ≤ (m.factorial : ℝ) * (Nat.card (Subgroup Q) : ℝ) := h1
    _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) *
          ((2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2)) *
            (2 : ℝ) ^ ((1 / 2 : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ))) :=
        mul_le_mul hfac h2 (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
    _ = (2 : ℝ) ^ (Real.logb 2 (p : ℝ) * (m : ℝ) ^ 2 / (4 * (p : ℝ) ^ 2) +
          (3 / 2 : ℝ) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
        congr 1; ring


private lemma small_prime_lt_11 {p : ℕ} (hp : p.Prime) (h : p < 11) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have hsmall : ∀ n : Fin 11, n.val.Prime →
      n.val = 2 ∨ n.val = 3 ∨ n.val = 5 ∨ n.val = 7 := by decide
  exact hsmall ⟨p, h⟩ hp

def H1 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ m : ℕ, 2 ≤ m → ∀ Q : Sylow 2 (Equiv.Perm (Fin m)),
    (Nat.card (Subgroup Q) : ℝ) ≤
      (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ))

def H2 : Prop :=
  ∃ γ : ℝ, 0 ≤ γ ∧ ∀ m : ℕ, 3 ≤ m → ∀ Q : Sylow 3 (Equiv.Perm (Fin m)),
    (Nat.card (Subgroup Q) : ℝ) ≤
      (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / 36 + γ * (m : ℝ) * Real.logb 2 (m : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1.H2 := by
  intro hH1 hH2 p hp hp11
  rcases small_prime_lt_11 hp hp11 with rfl | rfl | rfl | rfl
  · obtain ⟨γ, hγ, hbound⟩ := hH1
    refine ⟨γ + 1, by linarith, fun m hm => ?_⟩
    have : Fact (Nat.Prime 2) := ⟨hp⟩
    let Q : Sylow 2 (Equiv.Perm (Fin m)) := Classical.arbitrary _
    have h1 : (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 2 P} : ℝ) ≤
        (m.factorial : ℝ) * (Nat.card (Subgroup Q) : ℝ) := by
      exact_mod_cast card_pSubgroup_le_factorial_mul_sylow 2 m Q
    have hfac := factorial_le_two_rpow hm
    have h2 := hbound m hm Q
    have hlog2 : Real.logb 2 (2 : ℝ) = 1 := Real.logb_self_eq_one (b := (2 : ℝ)) (by norm_num)
    calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 2 P} : ℝ)
        ≤ (m.factorial : ℝ) * (Nat.card (Subgroup Q) : ℝ) := h1
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) *
            (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + γ * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
          mul_le_mul hfac h2 (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (Real.logb 2 (2 : ℝ) * (m : ℝ) ^ 2 / (4 * (2 : ℝ) ^ 2) +
            (γ + 1) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), hlog2]
          congr 1; ring
  · obtain ⟨γ, hγ, hbound⟩ := hH2
    refine ⟨γ + 1, by linarith, fun m hm => ?_⟩
    have : Fact (Nat.Prime 3) := ⟨hp⟩
    let Q : Sylow 3 (Equiv.Perm (Fin m)) := Classical.arbitrary _
    have h1 : (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ) ≤
        (m.factorial : ℝ) * (Nat.card (Subgroup Q) : ℝ) := by
      exact_mod_cast card_pSubgroup_le_factorial_mul_sylow 3 m Q
    have hfac := factorial_le_two_rpow (m := m) (by omega)
    have h2 := hbound m hm Q
    calc (Nat.card {P : Subgroup (Equiv.Perm (Fin m)) // IsPGroup 3 P} : ℝ)
        ≤ (m.factorial : ℝ) * (Nat.card (Subgroup Q) : ℝ) := h1
      _ ≤ (2 : ℝ) ^ ((m : ℝ) * Real.logb 2 (m : ℝ)) *
            (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / 36 + γ * (m : ℝ) * Real.logb 2 (m : ℝ)) :=
          mul_le_mul hfac h2 (Nat.cast_nonneg _) (Real.rpow_nonneg (by norm_num) _)
      _ = (2 : ℝ) ^ (Real.logb 2 (3 : ℝ) * (m : ℝ) ^ 2 / (4 * (3 : ℝ) ^ 2) +
            (γ + 1) * (m : ℝ) * Real.logb 2 (m : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          congr 1; ring
  · exact ⟨3 / 2, by norm_num, fun m hm => pSubgroup_bound_of_five_le 5 m hp (by decide) hm⟩
  · exact ⟨3 / 2, by norm_num, fun m hm => pSubgroup_bound_of_five_le 7 m hp (by decide) hm⟩

end OMA.R_Erdos1162_erdos_1162_variants_roney_dougal_tracey_R1_H2_R2_H1_R1_H3_R1_H2_R1
