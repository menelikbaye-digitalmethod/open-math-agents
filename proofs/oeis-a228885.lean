import OMAStatements.S_oeis_a228885
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Tactic

namespace OMA.P_oeis_a228885

open OMA.S_oeis_a228885

private abbrev μ := ArithmeticFunction.moebius

/-- Primitive `n`-th root of unity `ζ_n = exp(2πi / n)`. -/
private noncomputable def zeta (n : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (n : ℂ))

private lemma zeta_pow (n k : ℕ) : zeta n ^ k = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (n : ℂ)) := by
  dsimp [zeta]
  rw [← Complex.exp_nat_mul]
  congr 1; ring

private lemma zeta_pow_n (n : ℕ) (hn : 1 ≤ n) : zeta n ^ n = 1 := by
  rw [zeta_pow]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h : 2 * Real.pi * Complex.I * (n : ℂ) / (n : ℂ) = (1 : ℤ) * (2 * Real.pi * Complex.I) := by
    field_simp [hn0]; ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma zeta_pow_mod (n a : ℕ) (hn : 1 ≤ n) : zeta n ^ (a % n) = zeta n ^ a := by
  have hdiv : a = n * (a / n) + a % n := (Nat.div_add_mod a n).symm
  conv_rhs => rw [hdiv, pow_add, pow_mul, zeta_pow_n n hn, one_pow, one_mul]

private lemma zeta_pow_eq_one_iff (n k : ℕ) (hn : 1 ≤ n) : zeta n ^ k = 1 ↔ n ∣ k := by
  rw [zeta_pow, Complex.exp_eq_one_iff]
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
    exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  constructor
  · rintro ⟨m, hm⟩
    have hm' : (k : ℂ) = (m : ℂ) * (n : ℂ) := by
      have h1 : 2 * Real.pi * Complex.I * (k : ℂ) = (m : ℂ) * (2 * Real.pi * Complex.I) * (n : ℂ) := by
        have := congr_arg (fun z => z * (n : ℂ)) hm
        rwa [div_mul_cancel₀ _ hn0] at this
      have h2 : 2 * Real.pi * Complex.I * ((k : ℂ) - (m : ℂ) * (n : ℂ)) = 0 := by linear_combination h1
      have h3 := (mul_eq_zero.mp h2).resolve_left hpi
      linear_combination h3
    have hint : (k : ℤ) = m * (n : ℤ) := by exact_mod_cast hm'
    have hdvd : (n : ℤ) ∣ (k : ℤ) := ⟨m, by linarith⟩
    exact_mod_cast hdvd
  · rintro ⟨m, rfl⟩
    refine ⟨(m : ℤ), ?_⟩
    push_cast
    field_simp [hn0]

/-- Geometric sum over `Fin n`: `∑ j : Fin n, (zeta n ^ k) ^ j.val = if n ∣ k then n else 0`. -/
private lemma sum_zeta_pow (n k : ℕ) (hn : 1 ≤ n) :
    ∑ j : Fin n, zeta n ^ (k * j.val) = if n ∣ k then (n : ℂ) else 0 := by
  have hpow : ∑ j : Fin n, zeta n ^ (k * j.val) = ∑ j ∈ Finset.range n, (zeta n ^ k) ^ j := by
    rw [Fin.sum_univ_eq_sum_range (fun j => zeta n ^ (k * j))]
    refine Finset.sum_congr rfl (fun j _ => by rw [pow_mul])
  rw [hpow]
  by_cases hnk : n ∣ k
  · rw [if_pos hnk]
    have h1 : zeta n ^ k = 1 := (zeta_pow_eq_one_iff n k hn).mpr hnk
    simp [h1]
  · rw [if_neg hnk]
    have hne : zeta n ^ k ≠ 1 := fun h => hnk ((zeta_pow_eq_one_iff n k hn).mp h)
    have hgeom := geom_sum_mul (zeta n ^ k) n
    have hpow_n : (zeta n ^ k) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, zeta_pow_n n hn, one_pow]
    rw [hpow_n, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hne)

/-- Ramanujan sum `c_n(k) = ∑_{r ∈ (ZMod n)ˣ} ζ_n^{k * r}`. -/
private noncomputable def ramanujan (n k : ℕ) : ℂ :=
  ∑ r ∈ (Finset.range n).filter (fun r => Nat.Coprime r n), zeta n ^ (k * r)

private lemma ramanujan_prime (p : ℕ) (hp : p.Prime) (k : ℕ) :
    ramanujan p k = if p ∣ k then ((p - 1 : ℕ) : ℂ) else -1 := by
  have hp1 : 1 ≤ p := hp.one_le
  have hfilt : (Finset.range p).filter (fun r => Nat.Coprime r p) = (Finset.range p).erase 0 := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hrp, hcop⟩
      refine ⟨?_, hrp⟩
      rintro rfl
      rw [Nat.coprime_zero_left] at hcop
      exact hp.ne_one hcop
    · rintro ⟨hr0, hrp⟩
      refine ⟨hrp, (hp.coprime_iff_not_dvd.mpr ?_).symm⟩
      intro hd
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hd
      omega
  dsimp [ramanujan]
  rw [hfilt]
  have hsum : ∑ r ∈ Finset.range p, zeta p ^ (k * r) =
      zeta p ^ (k * 0) + ∑ r ∈ (Finset.range p).erase 0, zeta p ^ (k * r) :=
    (Finset.add_sum_erase (Finset.range p) (fun r => zeta p ^ (k * r)) (Finset.mem_range.mpr hp.pos)).symm
  have hfull : ∑ r ∈ Finset.range p, zeta p ^ (k * r) = if p ∣ k then (p : ℂ) else 0 := by
    rw [← Fin.sum_univ_eq_sum_range (fun r => zeta p ^ (k * r))]
    exact sum_zeta_pow p k hp1
  rw [mul_zero, pow_zero] at hsum
  by_cases hpk : p ∣ k
  · rw [if_pos hpk] at hfull ⊢
    have hp_cast : ((p - 1 : ℕ) : ℂ) = (p : ℂ) - 1 := by
      have : (p - 1 : ℕ) + 1 = p := Nat.sub_add_cancel hp1
      have h' : ((p - 1 : ℕ) : ℂ) + 1 = (p : ℂ) := by exact_mod_cast this
      linear_combination h'
    rw [hp_cast]
    linear_combination hfull - hsum
  · rw [if_neg hpk] at hfull ⊢
    linear_combination hfull - hsum

/-- Multiplicativity of Ramanujan sums on coprime moduli `a, b`. -/
private lemma ramanujan_mul {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hcop : Nat.Coprime a b) (k : ℕ) :
    ramanujan (a * b) k = ramanujan a k * ramanujan b k := by
  have : NeZero a := ⟨by omega⟩
  have : NeZero b := ⟨by omega⟩
  have : NeZero (a * b) := ⟨by positivity⟩
  have hab : 1 ≤ a * b := by nlinarith
  -- Use `r = (b * r₁ + a * r₂) % (a * b)` as `(r₁, r₂)` runs over coprime residues mod `a` and `b`!
  -- Notice `ζ_{ab}^{k*(b*r₁ + a*r₂)} = ζ_a^{k*r₁} * ζ_b^{k*r₂}`!
  have hzeta_split : ∀ r₁ r₂ : ℕ,
      zeta (a * b) ^ (k * (b * r₁ + a * r₂)) = zeta a ^ (k * r₁) * zeta b ^ (k * r₂) := by
    intro r₁ r₂
    rw [zeta_pow, zeta_pow, zeta_pow, ← Complex.exp_add]
    congr 1
    have ha0 : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hb0 : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp [ha0, hb0]
  dsimp [ramanujan]
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  set SA := (Finset.range a).filter (fun r => Nat.Coprime r a)
  set SB := (Finset.range b).filter (fun r => Nat.Coprime r b)
  set SAB := (Finset.range (a * b)).filter (fun r => Nat.Coprime r (a * b))
  refine (Finset.sum_bij (fun x : ℕ × ℕ => fun _ => (b * x.1 + a * x.2) % (a * b)) ?_ ?_ ?_ ?_).symm
  · rintro ⟨r₁, r₂⟩ hx
    simp only [Finset.mem_product, SA, SB, SAB, Finset.mem_filter, Finset.mem_range] at hx ⊢
    refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
    have hcop_mod : Nat.Coprime ((b * r₁ + a * r₂) % (a * b)) (a * b) ↔ Nat.Coprime (b * r₁ + a * r₂) (a * b) := by
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
      conv_rhs => rw [Nat.gcd_comm, Nat.gcd_rec]
    rw [hcop_mod, Nat.coprime_mul_iff_right]
    constructor
    · have h1 : Nat.gcd (b * r₁ + a * r₂) a = Nat.gcd (b * r₁) a := by
        rw [Nat.gcd_add_mul_left_left]
      rw [Nat.coprime_iff_gcd_eq_one, h1]
      exact (hcop.symm.mul_left hx.1.2)
    · have h2 : Nat.gcd (b * r₁ + a * r₂) b = Nat.gcd (a * r₂) b := by
        rw [add_comm, Nat.gcd_add_mul_left_left]
      rw [Nat.coprime_iff_gcd_eq_one, h2]
      exact (hcop.mul_left hx.2.2)
  · rintro ⟨r₁, r₂⟩ h1 ⟨s₁, s₂⟩ h2 heq
    simp only [Finset.mem_product, SA, SB, Finset.mem_filter, Finset.mem_range] at h1 h2
    have hmoda : (b * r₁ + a * r₂) % a = (b * s₁ + a * s₂) % a := by
      have h := congr_arg (· % a) heq
      rwa [Nat.mod_mul_right_mod, Nat.mod_mul_right_mod] at h
    have hmodb : (b * r₁ + a * r₂) % b = (b * s₁ + a * s₂) % b := by
      have h := congr_arg (· % b) heq
      rwa [Nat.mod_mul_left_mod, Nat.mod_mul_left_mod] at h
    have hr1s1 : r₁ = s₁ := by
      have hza : ((b : ZMod a) * (r₁ : ZMod a)) = (b : ZMod a) * (s₁ : ZMod a) := by
        have h1' : (b * r₁) % a = (b * s₁) % a := by simpa [Nat.add_mul_mod_self_left] using hmoda
        have h2' := (ZMod.natCast_eq_natCast_iff' (b * r₁) (b * s₁) a).mpr h1'
        simpa using h2'
      have hb_u : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
      have heq_z : (r₁ : ZMod a) = (s₁ : ZMod a) := hb_u.mul_left_cancel hza
      have hval := congr_arg ZMod.val heq_z
      rwa [ZMod.val_natCast_of_lt h1.1.1, ZMod.val_natCast_of_lt h2.1.1] at hval
    have hr2s2 : r₂ = s₂ := by
      have hzb : ((a : ZMod b) * (r₂ : ZMod b)) = (a : ZMod b) * (s₂ : ZMod b) := by
        have h1' : (a * r₂) % b = (a * s₂) % b := by
          simpa [add_comm, Nat.add_mul_mod_self_left] using hmodb
        have h2' := (ZMod.natCast_eq_natCast_iff' (a * r₂) (a * s₂) b).mpr h1'
        simpa using h2'
      have ha_u : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hcop
      have heq_z : (r₂ : ZMod b) = (s₂ : ZMod b) := ha_u.mul_left_cancel hzb
      have hval := congr_arg ZMod.val heq_z
      rwa [ZMod.val_natCast_of_lt h1.2.1, ZMod.val_natCast_of_lt h2.2.1] at hval
    exact Prod.ext hr1s1 hr2s2
  · intro r hr
    simp only [SAB, Finset.mem_filter, Finset.mem_range] at hr
    obtain ⟨hrlt, hrcop⟩ := hr
    have hb_u : IsUnit (b : ZMod a) := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
    have ha_u : IsUnit (a : ZMod b) := (ZMod.isUnit_iff_coprime a b).mpr hcop
    set r₁ := (hb_u.unit⁻¹.val * (r : ZMod a)).val
    set r₂ := (ha_u.unit⁻¹.val * (r : ZMod b)).val
    have hr1_lt : r₁ < a := ZMod.val_lt _
    have hr2_lt : r₂ < b := ZMod.val_lt _
    have hbr1 : (b : ZMod a) * (r₁ : ZMod a) = (r : ZMod a) := by
      dsimp [r₁]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have h1 : (b : ZMod a) * ↑(hb_u.unit⁻¹) = 1 := by
        calc (b : ZMod a) * ↑(hb_u.unit⁻¹) = ↑hb_u.unit * ↑(hb_u.unit⁻¹) := by rw [hb_u.unit_spec]
          _ = 1 := Units.mul_inv _
      rw [h1, one_mul]
    have har2 : (a : ZMod b) * (r₂ : ZMod b) = (r : ZMod b) := by
      dsimp [r₂]; rw [ZMod.natCast_zmod_val, ← mul_assoc]
      have h1 : (a : ZMod b) * ↑(ha_u.unit⁻¹) = 1 := by
        calc (a : ZMod b) * ↑(ha_u.unit⁻¹) = ↑ha_u.unit * ↑(ha_u.unit⁻¹) := by rw [ha_u.unit_spec]
          _ = 1 := Units.mul_inv _
      rw [h1, one_mul]
    have hr1_cop : Nat.Coprime r₁ a := by
      have hu : IsUnit (r : ZMod a) := (ZMod.isUnit_iff_coprime r a).mpr (Nat.coprime_mul_iff_right.mp hrcop).1
      have hprod : IsUnit ((b : ZMod a) * (r₁ : ZMod a)) := by rw [hbr1]; exact hu
      exact (ZMod.isUnit_iff_coprime r₁ a).mp (isUnit_of_mul_isUnit_right hprod)
    have hr2_cop : Nat.Coprime r₂ b := by
      have hu : IsUnit (r : ZMod b) := (ZMod.isUnit_iff_coprime r b).mpr (Nat.coprime_mul_iff_right.mp hrcop).2
      have hprod : IsUnit ((a : ZMod b) * (r₂ : ZMod b)) := by rw [har2]; exact hu
      exact (ZMod.isUnit_iff_coprime r₂ b).mp (isUnit_of_mul_isUnit_right hprod)
    refine ⟨(r₁, r₂), ?_, ?_⟩
    · simp only [Finset.mem_product, SA, SB, Finset.mem_filter, Finset.mem_range]
      exact ⟨⟨hr1_lt, hr1_cop⟩, ⟨hr2_lt, hr2_cop⟩⟩
    · have hma : b * r₁ + a * r₂ ≡ r [MOD a] := by
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast; simp [hbr1]
      have hmb : b * r₁ + a * r₂ ≡ r [MOD b] := by
        rw [← ZMod.natCast_eq_natCast_iff]; push_cast; simp [har2]
      have hmab : b * r₁ + a * r₂ ≡ r [MOD a * b] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hma, hmb⟩
      change (b * r₁ + a * r₂) % (a * b) = r
      rw [hmab, Nat.mod_eq_of_lt hrlt]
  · rintro ⟨r₁, r₂⟩ _
    rw [← zeta_pow_mod (a * b) (k * ((b * r₁ + a * r₂) % (a * b))) hab]
    have hmod_mul : (k * ((b * r₁ + a * r₂) % (a * b))) % (a * b) = (k * (b * r₁ + a * r₂)) % (a * b) := by
      rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [hmod_mul, zeta_pow_mod (a * b) _ hab, hzeta_split]

/-- For squarefree `n ≥ 1`, `ramanujan n k = μ(n / gcd(n, k)) * φ(gcd(n, k))`. -/
private lemma ramanujan_squarefree {n : ℕ} (hn : 1 ≤ n) (hsq : Squarefree n) (k : ℕ) :
    ramanujan n k = ((μ (n / Nat.gcd n k) : ℤ) : ℂ) * (Nat.totient (Nat.gcd n k) : ℂ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn1 : n = 1
    · subst hn1
      simp [ramanujan, μ]
    · obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn1
      obtain ⟨m, rfl⟩ := hpd
      have hm1 : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with rfl | h
        · simp at hn
        · exact h
      have hnotp : ¬ p ∣ m := by
        intro hpm
        have hpp : p * p ∣ p * m := mul_dvd_mul_left p hpm
        exact hp.not_isUnit (hsq p hpp)
      have hcop : Nat.Coprime p m := hp.coprime_iff_not_dvd.mpr hnotp
      have hsqm : Squarefree m := hsq.of_mul_right
      have hmlt : m < p * m := lt_mul_of_one_lt_left (by omega) hp.one_lt
      rw [ramanujan_mul hp.one_le hm1 hcop k, ramanujan_prime p hp k, ih m hmlt hm1 hsqm]
      -- Split `gcd (p * m) k = gcd p k * gcd m k` and `(p * m) / gcd = (p / gcd p k) * (m / gcd m k)`!
      have hgcd_mul : Nat.gcd (p * m) k = Nat.gcd p k * Nat.gcd m k := by
        rw [Nat.gcd_comm, Nat.Coprime.gcd_mul k hcop, Nat.gcd_comm k p, Nat.gcd_comm k m]
      have hcop_g : Nat.Coprime (Nat.gcd p k) (Nat.gcd m k) :=
        (hcop.coprime_dvd_left (Nat.gcd_dvd_left p k)).coprime_dvd_right (Nat.gcd_dvd_left m k)
      have hdiv_mul : p * m / Nat.gcd (p * m) k = (p / Nat.gcd p k) * (m / Nat.gcd m k) := by
        rw [hgcd_mul]
        have h1 : Nat.gcd p k ∣ p := Nat.gcd_dvd_left p k
        have h2 : Nat.gcd m k ∣ m := Nat.gcd_dvd_left m k
        obtain ⟨q1, hq1⟩ := h1
        obtain ⟨q2, hq2⟩ := h2
        have hg1 : 0 < Nat.gcd p k := Nat.gcd_pos_of_pos_left k hp.pos
        have hg2 : 0 < Nat.gcd m k := Nat.gcd_pos_of_pos_left k (by omega)
        calc p * m / (Nat.gcd p k * Nat.gcd m k)
            = (Nat.gcd p k * q1) * (Nat.gcd m k * q2) / (Nat.gcd p k * Nat.gcd m k) := by
                congr 1; rw [← hq1, ← hq2]
          _ = (Nat.gcd p k * Nat.gcd m k) * (q1 * q2) / (Nat.gcd p k * Nat.gcd m k) := by ring_nf
          _ = q1 * q2 := Nat.mul_div_cancel_left _ (Nat.mul_pos hg1 hg2)
          _ = (p / Nat.gcd p k) * (m / Nat.gcd m k) := by
                have hpq1 : p / Nat.gcd p k = q1 := by
                  have h := congr_arg (· / Nat.gcd p k) hq1
                  rwa [Nat.mul_div_cancel_left q1 hg1] at h
                have hmq2 : m / Nat.gcd m k = q2 := by
                  have h := congr_arg (· / Nat.gcd m k) hq2
                  rwa [Nat.mul_div_cancel_left q2 hg2] at h
                rw [hpq1, hmq2]
      have hcop_q : Nat.Coprime (p / Nat.gcd p k) (m / Nat.gcd m k) :=
        (hcop.coprime_dvd_left (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left p k))).coprime_dvd_right
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left m k))
      rw [hdiv_mul, hgcd_mul, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop_q,
        Nat.totient_mul hcop_g]
      push_cast
      have hp_part : (if p ∣ k then ((p - 1 : ℕ) : ℂ) else -1) =
          ((μ (p / Nat.gcd p k) : ℤ) : ℂ) * (Nat.totient (Nat.gcd p k) : ℂ) := by
        by_cases hpk : p ∣ k
        · rw [if_pos hpk, Nat.gcd_eq_left hpk, Nat.div_self hp.pos,
            ArithmeticFunction.moebius_apply_one, Nat.totient_prime hp]
          simp
        · rw [if_neg hpk, (hp.coprime_iff_not_dvd.mpr hpk).gcd_eq_one, Nat.div_one,
            ArithmeticFunction.moebius_apply_prime hp, Nat.totient_one]
          simp
      rw [hp_part]; ring

/-- Sign of the negation permutation `τ i = (n - i) % n` on `Fin n` is `(-1)^((n - 1) / 2)`. -/
private def negPerm (n : ℕ) : Equiv.Perm (Fin n) where
  toFun i := ⟨(n - i.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩
  invFun i := ⟨(n - i.val) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i))⟩
  left_inv i := by
    apply Fin.ext
    dsimp
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : n - i.val < n := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.sub_sub_self (le_of_lt i.isLt), Nat.mod_eq_of_lt i.isLt]
  right_inv i := by
    apply Fin.ext
    dsimp
    by_cases h0 : i.val = 0
    · simp [h0]
    · have h1 : n - i.val < n := by omega
      rw [Nat.mod_eq_of_lt h1, Nat.sub_sub_self (le_of_lt i.isLt), Nat.mod_eq_of_lt i.isLt]

private lemma sign_negPerm (n : ℕ) (hn : 1 ≤ n) :
    (Equiv.Perm.sign (negPerm n) : ℤ) = (-1 : ℤ) ^ ((n - 1) / 2) := by
  -- Express `negPerm n` as the product of swaps `Equiv.swap ⟨k, _⟩ ⟨n - k, _⟩` for `k ∈ range ((n - 1) / 2)` (with `k+1`)!
  set m := (n - 1) / 2
  let sw : ℕ → Equiv.Perm (Fin n) := fun k =>
    if h : k + 1 < n ∧ n - (k + 1) < n then
      Equiv.swap ⟨k + 1, h.1⟩ ⟨n - (k + 1), h.2⟩
    else 1
  have hprod_apply : ∀ t ≤ m, ∀ i : Fin n,
      ((List.range t).map sw).prod i =
        if 1 ≤ i.val ∧ i.val ≤ t ∨ n - t ≤ i.val then negPerm n i else i := by
    intro t
    induction t with
    | zero =>
      intro _ i
      simp only [List.range_zero, List.map_nil, List.prod_nil, Equiv.Perm.coe_one, id_eq]
      have hcond : ¬ (1 ≤ i.val ∧ i.val ≤ 0 ∨ n - 0 ≤ i.val) := by omega
      rw [if_neg hcond]
    | succ t iht =>
      intro htm i
      rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append, List.prod_singleton,
        Equiv.Perm.coe_mul, Function.comp_apply]
      have hlt1 : t + 1 < n := by omega
      have hlt2 : n - (t + 1) < n := by omega
      have hsw : sw t = Equiv.swap ⟨t + 1, hlt1⟩ ⟨n - (t + 1), hlt2⟩ := by
        dsimp [sw]; rw [dif_pos ⟨hlt1, hlt2⟩]
      rw [hsw]
      have hne : (⟨t + 1, hlt1⟩ : Fin n) ≠ ⟨n - (t + 1), hlt2⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      by_cases hi1 : i = ⟨t + 1, hlt1⟩
      · subst hi1
        rw [Equiv.swap_apply_left, iht (by omega)]
        dsimp only
        have hnot : ¬ (1 ≤ n - (t + 1) ∧ n - (t + 1) ≤ t ∨ n - t ≤ n - (t + 1)) := by omega
        rw [if_neg hnot, if_pos (Or.inl ⟨by omega, le_rfl⟩)]
        apply Fin.ext; dsimp [negPerm]; rw [Nat.mod_eq_of_lt (by omega)]
      · by_cases hi2 : i = ⟨n - (t + 1), hlt2⟩
        · subst hi2
          rw [Equiv.swap_apply_right, iht (by omega)]
          have hnot : ¬ (1 ≤ t + 1 ∧ t + 1 ≤ t ∨ n - t ≤ t + 1) := by omega
          have hyes : 1 ≤ n - (t + 1) ∧ n - (t + 1) ≤ t + 1 ∨ n - (t + 1) ≤ n - (t + 1) := Or.inr le_rfl
          rw [if_neg hnot, if_pos hyes]
          apply Fin.ext; dsimp [negPerm]
          rw [Nat.sub_sub_self (by omega), Nat.mod_eq_of_lt hlt1]
        · rw [Equiv.swap_apply_of_ne_of_ne hi1 hi2, iht (by omega)]
          have hval1 : i.val ≠ t + 1 := fun h => hi1 (Fin.ext h)
          have hval2 : i.val ≠ n - (t + 1) := fun h => hi2 (Fin.ext h)
          have hiff : (1 ≤ i.val ∧ i.val ≤ t ∨ n - t ≤ i.val) ↔
              (1 ≤ i.val ∧ i.val ≤ t + 1 ∨ n - (t + 1) ≤ i.val) := by omega
          exact if_congr hiff rfl rfl
  have hperm_eq : negPerm n = ((List.range m).map sw).prod := by
    ext i
    rw [hprod_apply m le_rfl i]
    by_cases hc : 1 ≤ i.val ∧ i.val ≤ m ∨ n - m ≤ i.val
    · rw [if_pos hc]
    · rw [if_neg hc]
      -- The only remaining elements are `i = 0` or (when `n` even) `i = n / 2`, both fixed by `negPerm n`!
      have hfix : i.val = 0 ∨ 2 * i.val = n := by omega
      rcases hfix with h0 | hhalf
      · dsimp [negPerm]; simp [h0]
      · dsimp [negPerm]
        have : n - i.val = i.val := by omega
        rw [this, Nat.mod_eq_of_lt i.isLt]
  rw [hperm_eq, map_list_prod]
  have hlist : (((List.range m).map sw).map Equiv.Perm.sign) = List.replicate m (-1 : ℤˣ) := by
    rw [List.map_map]
    refine List.ext_getElem ?_ (fun j hj1 hj2 => ?_)
    · simp
    · simp only [List.getElem_map, List.getElem_range, Function.comp_apply, List.getElem_replicate]
      have hlt1 : j + 1 < n := by simp at hj1; omega
      have hlt2 : n - (j + 1) < n := by omega
      have hsw : sw j = Equiv.swap ⟨j + 1, hlt1⟩ ⟨n - (j + 1), hlt2⟩ := by
        dsimp [sw]; rw [dif_pos ⟨hlt1, hlt2⟩]
      rw [hsw, Equiv.Perm.sign_swap]
      intro h; have := congr_arg Fin.val h; dsimp at this; simp at hj1; omega
  rw [hlist, List.prod_replicate]
  simp

/-- Product of `μ(n / gcd(n, k))` over `k : Fin n` for squarefree `n ≥ 1` equals `if Even n then -1 else 1`. -/
private lemma prod_moebius_gcd {n : ℕ} (hn : 1 ≤ n) (hsq : Squarefree n) :
    ∏ k : Fin n, (μ (n / Nat.gcd n k.val) : ℤ) = if Even n then -1 else 1 := by
  have hpair : ∀ k : Fin n,
      μ (n / Nat.gcd n (negPerm n k).val) = μ (n / Nat.gcd n k.val) := by
    intro k
    congr 2
    by_cases h0 : k.val = 0
    · dsimp [negPerm]; simp [h0]
    · dsimp [negPerm]
      rw [Nat.mod_eq_of_lt (by omega : n - k.val < n)]
      set kv := k.val
      have h : n = (n - kv) + kv := by omega
      calc Nat.gcd n (n - kv) = Nat.gcd (kv + (n - kv)) (n - kv) := by rw [add_comm, ← h]
        _ = Nat.gcd kv (n - kv) := Nat.gcd_add_self_left _ _
        _ = Nat.gcd (n - kv) kv := Nat.gcd_comm _ _
        _ = Nat.gcd ((n - kv) + kv) kv := (Nat.gcd_add_self_left _ _).symm
        _ = Nat.gcd n kv := by rw [← h]
  -- Pair `k` with `negPerm n k`: every paired orbit `{k, negPerm n k}` contributes `(±1)^2 = 1`!
  set m := (n - 1) / 2
  have hsq_val : ∀ k : Fin n, (μ (n / Nat.gcd n k.val) : ℤ) ^ 2 = 1 := by
    intro k
    have hdvd : n / Nat.gcd n k.val ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k.val)
    have hsqd : Squarefree (n / Nat.gcd n k.val) := hsq.squarefree_of_dvd hdvd
    rw [ArithmeticFunction.moebius_apply_of_squarefree hsqd]
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  -- Split `Fin n` into `0`, optionally `n/2` (if `Even n`), and pairs `(j+1, n - (j+1))` for `j < m`!
  have hsplit : ∏ k : Fin n, (μ (n / Nat.gcd n k.val) : ℤ) =
      (μ (n / Nat.gcd n 0) : ℤ) *
      (if h : Even n then (μ (n / Nat.gcd n (n / 2)) : ℤ) else 1) *
      (∏ j ∈ Finset.range m, (μ (n / Nat.gcd n (j + 1)) : ℤ) * (μ (n / Nat.gcd n (n - (j + 1))) : ℤ)) := by
    have hfin : ∏ k : Fin n, (μ (n / Nat.gcd n k.val) : ℤ) =
        ∏ k ∈ Finset.range n, (μ (n / Nat.gcd n k) : ℤ) :=
      Finset.prod_bij (fun k _ => k.val) (fun k _ => Finset.mem_range.mpr k.isLt)
        (fun _ _ _ _ h => Fin.ext h) (fun k hk => ⟨⟨k, Finset.mem_range.mp hk⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl)
    rw [hfin]
    have hpair_prod : ∏ j ∈ Finset.range m, (μ (n / Nat.gcd n (j + 1)) : ℤ) * (μ (n / Nat.gcd n (n - (j + 1))) : ℤ) =
        (∏ k ∈ Finset.Icc 1 m, (μ (n / Nat.gcd n k) : ℤ)) *
        (∏ k ∈ Finset.Icc (n - m) (n - 1), (μ (n / Nat.gcd n k) : ℤ)) := by
      rw [Finset.prod_mul_distrib]
      congr 1
      · refine Finset.prod_bij (fun j _ => j + 1) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
        · intro _ _ _ _ h; omega
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; exact ⟨k - 1, by omega, by omega⟩
        · intro _ _; rfl
      · refine Finset.prod_bij (fun j _ => n - (j + 1)) ?_ ?_ ?_ ?_
        · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
        · intro j1 h1 j2 h2 h; simp only [Finset.mem_range] at h1 h2; omega
        · intro k hk; simp only [Finset.mem_Icc, Finset.mem_range] at hk ⊢; exact ⟨n - 1 - k, by omega, by omega⟩
        · intro _ _; rfl
    rw [hpair_prod]
    by_cases he : Even n
    · rw [dif_pos he]
      have hset : Finset.range n = insert 0 (insert (n / 2) (Finset.Icc 1 m ∪ Finset.Icc (n - m) (n - 1))) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
        obtain ⟨r, hr⟩ := he; omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (n - m) (n - 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc] at h1 h2; obtain ⟨r, hr⟩ := he; omega
      rw [hset, Finset.prod_insert, Finset.prod_insert, Finset.prod_union hdisj, mul_assoc]
      · simp only [Finset.mem_union, Finset.mem_Icc]; obtain ⟨r, hr⟩ := he; omega
      · simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]; obtain ⟨r, hr⟩ := he; omega
    · rw [dif_neg he, mul_one]
      have hset : Finset.range n = insert 0 (Finset.Icc 1 m ∪ Finset.Icc (n - m) (n - 1)) := by
        ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
        have hodd := Nat.not_even_iff_odd.mp he; obtain ⟨r, hr⟩ := hodd; omega
      have hdisj : Disjoint (Finset.Icc 1 m) (Finset.Icc (n - m) (n - 1)) := by
        rw [Finset.disjoint_left]; intro k h1 h2
        simp only [Finset.mem_Icc] at h1 h2
        have hodd := Nat.not_even_iff_odd.mp he; obtain ⟨r, hr⟩ := hodd; omega
      rw [hset, Finset.prod_insert, Finset.prod_union hdisj]
      · simp only [Finset.mem_union, Finset.mem_Icc]; omega
  rw [hsplit]
  have h0 : (μ (n / Nat.gcd n 0) : ℤ) = 1 := by
    rw [Nat.gcd_zero_right, Nat.div_self (by omega), ArithmeticFunction.moebius_apply_one]
  have hpairs1 : ∏ j ∈ Finset.range m, (μ (n / Nat.gcd n (j + 1)) : ℤ) * (μ (n / Nat.gcd n (n - (j + 1))) : ℤ) = 1 := by
    refine Finset.prod_eq_one (fun j hj => ?_)
    have hlt : j + 1 < n := by have := Finset.mem_range.mp hj; omega
    have h1 := hpair ⟨j + 1, hlt⟩
    dsimp [negPerm] at h1
    rw [Nat.mod_eq_of_lt (by omega : n - (j + 1) < n)] at h1
    rw [h1, ← sq]
    exact hsq_val ⟨j + 1, hlt⟩
  rw [h0, one_mul, hpairs1, mul_one]
  by_cases he : Even n
  · rw [dif_pos he, if_pos he]
    obtain ⟨r, hr⟩ := he
    have hr1 : 1 ≤ r := by omega
    have hhalf : n / 2 = r := by omega
    have hgcd : Nat.gcd n (n / 2) = r := by
      rw [hhalf, hr, show r + r = 2 * r by omega]
      exact Nat.gcd_eq_right (dvd_mul_left r 2)
    rw [hgcd, hr, show r + r = 2 * r by omega, Nat.mul_div_cancel _ (by omega),
      ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  · rw [dif_neg he, if_neg he]

/-- Main proof for OEIS A228885! -/
private lemma prove_a228885 (n : ℕ) (hn : 1 ≤ n) :
    (coprimeMatrix n).det =
      (-1 : ℤ) ^ (n / 2) *
        (if Squarefree n then ∏ k ∈ Finset.Icc 1 n, (Nat.totient (Nat.gcd n k) : ℤ) else 0) ∧
    (Squarefree n → 0 < (-1 : ℤ) ^ (n * (n - 1) / 2) * (coprimeMatrix n).det) := by
  -- Step 1: Shift `(i + 1) + (j + 1)` to `i + j` via a cyclic permutation on BOTH rows and columns!
  let M0 : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i j => if Nat.Coprime (i.val + j.val) n then 1 else 0
  let shiftPerm : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
      invFun := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩
      left_inv := fun i => by
        apply Fin.ext; dsimp
        have h1 : ((i.val + n - 1) % n + 1) % n = (i.val + n) % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega)]
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
      right_inv := fun i => by
        apply Fin.ext; dsimp
        have h1 : ((i.val + 1) % n + n - 1) % n = i.val % n := by
          have : (i.val + 1) % n + n - 1 = (i.val + 1) % n + (n - 1) := by omega
          rw [this, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
            show i.val + 1 + (n - 1) = i.val + n by omega, Nat.add_mod_right]
        rw [h1, Nat.mod_eq_of_lt i.isLt] }
  have hM0_eq : M0 = (coprimeMatrix n).submatrix shiftPerm shiftPerm := by
    ext i j
    simp only [M0, coprimeMatrix, Matrix.submatrix_apply, Matrix.of_apply, shiftPerm, Equiv.coe_fn_mk]
    have hcop_iff : Nat.Coprime (i.val + j.val) n ↔
        Nat.Coprime (((i.val + n - 1) % n + 1) + ((j.val + n - 1) % n + 1)) n := by
      have hmod : (((i.val + n - 1) % n + 1) + ((j.val + n - 1) % n + 1)) % n = (i.val + j.val) % n := by
        have hi : ((i.val + n - 1) % n + 1) % n = i.val % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]
        have hj : ((j.val + n - 1) % n + 1) % n = j.val % n := by
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.sub_add_cancel (by omega), Nat.add_mod_right]
        rw [Nat.add_mod, hi, hj, ← Nat.add_mod]
      rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one,
        Nat.gcd_comm (i.val + j.val) n, Nat.gcd_rec n (i.val + j.val),
        Nat.gcd_comm (((i.val + n - 1) % n + 1) + ((j.val + n - 1) % n + 1)) n,
        Nat.gcd_rec n (((i.val + n - 1) % n + 1) + ((j.val + n - 1) % n + 1)), hmod]
    simp [hcop_iff]
  have hdet_shift : (coprimeMatrix n).det = M0.det := by
    rw [hM0_eq, Matrix.det_submatrix_equiv_self]
  -- Step 2: Compute `M0.det`!
  have hdet_formula : M0.det =
      (-1 : ℤ) ^ (n / 2) *
        (if Squarefree n then ∏ k ∈ Finset.Icc 1 n, (Nat.totient (Nat.gcd n k) : ℤ) else 0) := by
    by_cases hsq : Squarefree n
    · rw [if_pos hsq]
      -- Negate rows via `negPerm n` to get the circulant matrix `C_{i, j} = [Coprime (j - i) n]`!
      let C : Matrix (Fin n) (Fin n) ℤ := M0.submatrix (negPerm n) (Equiv.refl (Fin n))
      have hdetC : C.det = (Equiv.Perm.sign (negPerm n) : ℤ) * M0.det := by
        dsimp [C]
        exact Matrix.det_permute (negPerm n) M0
      -- Diagonalize `C` over `ℂ` via DFT matrix `F_{j, k} = ζ_n^{j * k}`!
      let C_c : Matrix (Fin n) (Fin n) ℂ := C.map (Int.castRingHom ℂ)
      let F : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun j k => zeta n ^ (j.val * k.val)
      let Fbar : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun k j => zeta n ^ ((n - (k.val * j.val) % n) % n)
      -- First prove `F * Fbar = n • 1`, so `F.det ≠ 0`!
      have hFFbar : F * Fbar = (n : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
        ext i j
        simp only [Matrix.mul_apply, F, Fbar, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        have hterm : ∀ k : Fin n,
            zeta n ^ (i.val * k.val) * zeta n ^ ((n - (k.val * j.val) % n) % n) =
            zeta n ^ ((i.val + (n - j.val)) * k.val) := by
          intro k
          rw [← pow_add, ← zeta_pow_mod n _ hn, ← zeta_pow_mod n ((i.val + (n - j.val)) * k.val) hn]
          congr 1
          have h1 : (i.val * k.val + (n - k.val * j.val % n) % n) % n =
              (i.val * k.val + (n - k.val * j.val % n)) % n := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          rw [h1]
          have h2 : (i.val * k.val + (n - k.val * j.val % n)) % n =
              ((i.val + (n - j.val)) * k.val) % n := by
            have hle : k.val * j.val % n ≤ n := le_of_lt (Nat.mod_lt _ (by omega))
            have hsub : (i.val * k.val + (n - k.val * j.val % n)) + k.val * j.val % n = i.val * k.val + n := by omega
            have hmod_add : ((i.val * k.val + (n - k.val * j.val % n)) + k.val * j.val) % n =
                (i.val * k.val) % n := by
              calc ((i.val * k.val + (n - k.val * j.val % n)) + k.val * j.val) % n
                  = ((i.val * k.val + (n - k.val * j.val % n)) % n + k.val * j.val % n) % n := Nat.add_mod _ _ _
                _ = ((i.val * k.val + (n - k.val * j.val % n)) + k.val * j.val % n) % n := by
                      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
                _ = (i.val * k.val + n) % n := by rw [hsub]
                _ = (i.val * k.val) % n := Nat.add_mod_right _ _
            have hmod_add2 : (((i.val + (n - j.val)) * k.val) + k.val * j.val) % n = (i.val * k.val) % n := by
              have : (i.val + (n - j.val)) * k.val + k.val * j.val = i.val * k.val + n * k.val := by
                have := Nat.sub_add_cancel (le_of_lt j.isLt)
                calc (i.val + (n - j.val)) * k.val + k.val * j.val
                    = i.val * k.val + ((n - j.val) + j.val) * k.val := by ring
                  _ = i.val * k.val + n * k.val := by rw [this]
              rw [this, Nat.add_mul_mod_self_left]
            have : NeZero n := ⟨by omega⟩
            have hz1 : ((i.val * k.val + (n - k.val * j.val % n) : ℕ) : ZMod n) + ((k.val * j.val : ℕ) : ZMod n) =
                ((i.val * k.val : ℕ) : ZMod n) := by
              rw [← Nat.cast_add]; exact (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hmod_add
            have hz2 : (((i.val + (n - j.val)) * k.val : ℕ) : ZMod n) + ((k.val * j.val : ℕ) : ZMod n) =
                ((i.val * k.val : ℕ) : ZMod n) := by
              rw [← Nat.cast_add]; exact (ZMod.natCast_eq_natCast_iff' _ _ n).mpr hmod_add2
            have hzeq : ((i.val * k.val + (n - k.val * j.val % n) : ℕ) : ZMod n) =
                (((i.val + (n - j.val)) * k.val : ℕ) : ZMod n) := add_right_cancel (hz1.trans hz2.symm)
            exact (ZMod.natCast_eq_natCast_iff' _ _ n).mp hzeq
          exact h2
        rw [Finset.sum_congr rfl (fun k _ => hterm k), sum_zeta_pow n (i.val + (n - j.val)) hn]
        have hiff : n ∣ i.val + (n - j.val) ↔ i = j := by
          constructor
          · intro hd
            obtain ⟨q, hq⟩ := hd
            have : i.val = j.val := by
              have h1 : i.val + (n - j.val) < 2 * n := by omega
              have h2 : 0 < i.val + (n - j.val) := by omega
              have hq1 : q = 1 := by
                have : n * q = i.val + (n - j.val) := hq.symm
                nlinarith
              subst hq1
              omega
            exact Fin.ext this
          · rintro rfl; rw [add_comm, Nat.sub_add_cancel (le_of_lt i.isLt)]
        by_cases hij : i = j
        · rw [if_pos (hiff.mpr hij), if_pos hij, mul_one]
        · rw [if_neg (mt hiff.mp hij), if_neg hij, mul_zero]
      have hFdet_ne : F.det ≠ 0 := by
        intro h0
        have h := congr_arg Matrix.det hFFbar
        rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h
        have hne : ((n : ℂ) ^ n) ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega))
        exact hne h.symm
      -- Now prove `C_c * F = F * diagonal (fun k => ramanujan n k.val)`!
      have hCF : C_c * F = F * Matrix.diagonal (fun k : Fin n => ramanujan n k.val) := by
        ext i k
        simp only [Matrix.mul_apply, C_c, C, M0, F, Matrix.map_apply,
          Matrix.submatrix_apply, Matrix.of_apply, Int.coe_castRingHom, Equiv.refl_apply,
          Matrix.diagonal_apply, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        have hsum_filt : ∑ j : Fin n,
            ((if Nat.Coprime ((negPerm n i).val + j.val) n then (1 : ℤ) else (0 : ℤ)) : ℂ) * zeta n ^ (j.val * k.val) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => Nat.Coprime ((negPerm n i).val + j.val) n),
              zeta n ^ (j.val * k.val) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
        trans (∑ j ∈ Finset.univ.filter (fun j : Fin n => Nat.Coprime ((negPerm n i).val + j.val) n),
            zeta n ^ (j.val * k.val))
        · rw [← hsum_filt]
          refine Finset.sum_congr rfl (fun j _ => by split_ifs <;> simp)
        rw [ramanujan, Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => ((negPerm n i).val + j.val) % n) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hj ⊢
          refine ⟨Nat.mod_lt _ (by omega), ?_⟩
          rw [Nat.coprime_iff_gcd_eq_one, ← Nat.gcd_rec, Nat.gcd_comm]
          exact hj
        · intro j1 _ j2 _ heq
          have : NeZero n := ⟨by omega⟩
          have hz := (ZMod.natCast_eq_natCast_iff' _ _ n).mpr heq
          push_cast at hz
          have hjz : (j1.val : ZMod n) = (j2.val : ZMod n) := add_left_cancel hz
          have hv := congr_arg ZMod.val hjz
          rw [ZMod.val_natCast_of_lt j1.isLt, ZMod.val_natCast_of_lt j2.isLt] at hv
          exact Fin.ext hv
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_range] at hr
          set jv := (r + i.val) % n
          refine ⟨⟨jv, Nat.mod_lt _ (by omega)⟩, ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hmod : ((negPerm n i).val + jv) % n = r := by
              have : NeZero n := ⟨by omega⟩
              have hni : ((negPerm n i).val : ZMod n) = -(i.val : ZMod n) := by
                dsimp [negPerm]
                by_cases h0 : i.val = 0
                · simp [h0]
                · rw [Nat.mod_eq_of_lt (by omega : n - i.val < n)]
                  have : ((n - i.val : ℕ) : ZMod n) + (i.val : ZMod n) = 0 := by
                    rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt i.isLt), ZMod.natCast_self]
                  linear_combination this
              have hz : (((negPerm n i).val + jv : ℕ) : ZMod n) = (r : ZMod n) := by
                dsimp [jv]; push_cast; rw [hni]; simp
              have hv := congr_arg ZMod.val hz
              rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr.1] at hv
            rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, hmod]
            exact hr.2
          · have : NeZero n := ⟨by omega⟩
            have hni : ((negPerm n i).val : ZMod n) = -(i.val : ZMod n) := by
              dsimp [negPerm]
              by_cases h0 : i.val = 0
              · simp [h0]
              · rw [Nat.mod_eq_of_lt (by omega : n - i.val < n)]
                have : ((n - i.val : ℕ) : ZMod n) + (i.val : ZMod n) = 0 := by
                  rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt i.isLt), ZMod.natCast_self]
                linear_combination this
            have hz : (((negPerm n i).val + jv : ℕ) : ZMod n) = (r : ZMod n) := by
              dsimp [jv]; push_cast; rw [hni]; simp
            have hv := congr_arg ZMod.val hz
            rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hr.1] at hv
        · intro j _
          rw [← pow_add, ← zeta_pow_mod n (j.val * k.val) hn,
            ← zeta_pow_mod n (i.val * k.val + k.val * (((negPerm n i).val + j.val) % n)) hn]
          congr 1
          have : NeZero n := ⟨by omega⟩
          have hni : ((negPerm n i).val : ZMod n) = -(i.val : ZMod n) := by
            dsimp [negPerm]
            by_cases h0 : i.val = 0
            · simp [h0]
            · rw [Nat.mod_eq_of_lt (by omega : n - i.val < n)]
              have : ((n - i.val : ℕ) : ZMod n) + (i.val : ZMod n) = 0 := by
                rw [← Nat.cast_add, Nat.sub_add_cancel (le_of_lt i.isLt), ZMod.natCast_self]
              linear_combination this
          have hz : ((j.val * k.val : ℕ) : ZMod n) =
              ((i.val * k.val + k.val * (((negPerm n i).val + j.val) % n) : ℕ) : ZMod n) := by
            push_cast
            have hmodz : ((((negPerm n i).val + j.val) % n : ℕ) : ZMod n) =
                ((negPerm n i).val : ZMod n) + (j.val : ZMod n) := by
              rw [ZMod.natCast_mod, Nat.cast_add]
            rw [hmodz, hni]; ring
          exact (ZMod.natCast_eq_natCast_iff' _ _ n).mp hz
      -- Take determinants of `C_c * F = F * diag(ramanujan n)` and cancel `F.det ≠ 0`!
      have hdetC_c : (C.det : ℂ) = ∏ k : Fin n, ramanujan n k.val := by
        have h := congr_arg Matrix.det hCF
        rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at h
        have hc_eq : C_c.det = (C.det : ℂ) :=
          (RingHom.map_det (Int.castRingHom ℂ) C).symm
        rw [hc_eq] at h
        exact mul_right_cancel₀ hFdet_ne (by rw [h, mul_comm])
      -- Evaluate `∏ k : Fin n, ramanujan n k.val`!
      have hprod_ram : ∏ k : Fin n, ramanujan n k.val =
          (((if Even n then (-1 : ℤ) else 1) * ∏ k ∈ Finset.Icc 1 n, (Nat.totient (Nat.gcd n k) : ℤ) : ℤ) : ℂ) := by
        have h1 : ∏ k : Fin n, ramanujan n k.val =
            (∏ k : Fin n, ((μ (n / Nat.gcd n k.val) : ℤ) : ℂ)) *
            (∏ k : Fin n, (Nat.totient (Nat.gcd n k.val) : ℂ)) := by
          rw [← Finset.prod_mul_distrib]
          exact Finset.prod_congr rfl (fun k _ => ramanujan_squarefree hn hsq k.val)
        rw [h1, ← Int.cast_prod, prod_moebius_gcd hn hsq]
        have hphi_eq : ∏ k : Fin n, (Nat.totient (Nat.gcd n k.val) : ℂ) =
            ((∏ k ∈ Finset.Icc 1 n, (Nat.totient (Nat.gcd n k) : ℤ) : ℤ) : ℂ) := by
          push_cast
          refine Finset.prod_bij (fun k : Fin n => fun _ => if k.val = 0 then n else k.val) ?_ ?_ ?_ ?_
          · intro k _; simp only [Finset.mem_Icc]; split_ifs <;> omega
          · intro k1 _ k2 _ h
            split_ifs at h with h1 h2
            · exact Fin.ext (by omega)
            · exfalso; have := k2.isLt; omega
            · exfalso; have := k1.isLt; omega
            · exact Fin.ext h
          · intro k hk
            simp only [Finset.mem_Icc] at hk
            by_cases hkn : k = n
            · subst hkn; exact ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp⟩
            · exact ⟨⟨k, by omega⟩, Finset.mem_univ _, by simp [show k ≠ 0 by omega]⟩
          · intro k _
            split_ifs with h0
            · simp [h0]
            · rfl
        rw [hphi_eq]; push_cast; rfl
      have hdetC_int : C.det =
          (if Even n then (-1 : ℤ) else 1) * ∏ k ∈ Finset.Icc 1 n, (Nat.totient (Nat.gcd n k) : ℤ) := by
        exact_mod_cast hdetC_c.trans hprod_ram
      rw [hdetC_int, sign_negPerm n hn] at hdetC
      have hsign_mul : (-1 : ℤ) ^ ((n - 1) / 2) * (if Even n then (-1 : ℤ) else 1) = (-1 : ℤ) ^ (n / 2) := by
        rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
        · rw [if_pos ⟨r, hr⟩, show (n - 1) / 2 = r - 1 by omega, show n / 2 = r by omega]
          have : r = (r - 1) + 1 := by omega
          conv_rhs => rw [this, pow_succ]
        · rw [if_neg (Nat.not_even_iff_odd.mpr ⟨r, hr⟩), mul_one,
            show (n - 1) / 2 = r by omega, show n / 2 = r by omega]
      -- Multiply `hdetC` by `(-1)^((n-1)/2)`!
      have hinv : (-1 : ℤ) ^ ((n - 1) / 2) * (-1 : ℤ) ^ ((n - 1) / 2) = 1 := by
        rw [← pow_add, show (n - 1) / 2 + (n - 1) / 2 = 2 * ((n - 1) / 2) by omega, pow_mul]; norm_num
      calc M0.det = 1 * M0.det := (one_mul _).symm
        _ = (-1 : ℤ) ^ ((n - 1) / 2) * ((-1 : ℤ) ^ ((n - 1) / 2) * M0.det) := by rw [← mul_assoc, hinv]
        _ = (-1 : ℤ) ^ ((n - 1) / 2) * ((if Even n then (-1 : ℤ) else 1) *
              ∏ k ∈ Finset.Icc 1 n, (Nat.totient (Nat.gcd n k) : ℤ)) := by rw [← hdetC]
        _ = (-1 : ℤ) ^ (n / 2) * ∏ k ∈ Finset.Icc 1 n, (Nat.totient (Nat.gcd n k) : ℤ) := by
              rw [← mul_assoc, hsign_mul]
    · -- `¬ Squarefree n`: `∃ p` prime with `p * p ∣ n`, so rows `0` and `n / p` of `M0` are equal!
      rw [if_neg hsq, mul_zero]
      rw [Nat.squarefree_iff_prime_squarefree] at hsq
      push Not at hsq
      obtain ⟨p, hp, hpp⟩ := hsq
      set d := n / p
      have hd_pos : 0 < d := Nat.div_pos (le_trans (by nlinarith [hp.two_le]) (Nat.le_of_dvd (by omega) hpp)) hp.pos
      have hd_lt : d < n := Nat.div_lt_self (by omega) hp.one_lt
      have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨d, hd_lt⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      refine Matrix.det_zero_of_row_eq hne ?_
      ext j
      simp only [M0, Matrix.of_apply, zero_add]
      -- Show `Nat.Coprime j.val n ↔ Nat.Coprime (d + j.val) n` because every prime `q ∣ n` divides `d`!
      have hprime_dvd_d : ∀ q : ℕ, q.Prime → q ∣ n → q ∣ d := by
        intro q hq hqn
        by_cases hqp : q = p
        · rw [hqp]
          obtain ⟨t, ht⟩ := hpp
          have hd_eq : d = p * t := by
            dsimp [d]; rw [ht, mul_assoc, Nat.mul_div_cancel_left _ hp.pos]
          rw [hd_eq]; exact dvd_mul_right p t
        · have hnd : p * d = n := Nat.mul_div_cancel' (dvd_trans (dvd_mul_left p p) hpp)
          rw [← hnd] at hqn
          rcases hq.dvd_mul.mp hqn with h | h
          · exfalso; exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
          · exact h
      have hiff : Nat.Coprime j.val n ↔ Nat.Coprime (d + j.val) n := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.coprime_iff_gcd_eq_one]
        constructor <;> intro hg
        · by_contra hne1
          obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne1
          have hq1 : q ∣ d + j.val := dvd_trans hqg (Nat.gcd_dvd_left _ _)
          have hqn : q ∣ n := dvd_trans hqg (Nat.gcd_dvd_right _ _)
          have hqd : q ∣ d := hprime_dvd_d q hq hqn
          have hqj : q ∣ j.val := (Nat.dvd_add_right hqd).mp hq1
          have hqg0 : q ∣ Nat.gcd j.val n := Nat.dvd_gcd hqj hqn
          rw [hg] at hqg0
          exact hq.not_dvd_one hqg0
        · by_contra hne1
          obtain ⟨q, hq, hqg⟩ := Nat.exists_prime_and_dvd hne1
          have hqj : q ∣ j.val := dvd_trans hqg (Nat.gcd_dvd_left _ _)
          have hqn : q ∣ n := dvd_trans hqg (Nat.gcd_dvd_right _ _)
          have hqd : q ∣ d := hprime_dvd_d q hq hqn
          have hqg0 : q ∣ Nat.gcd (d + j.val) n := Nat.dvd_gcd (dvd_add hqd hqj) hqn
          rw [hg] at hqg0
          exact hq.not_dvd_one hqg0
      simp [hiff]
  rw [hdet_shift, hdet_formula]
  refine ⟨rfl, fun hsq => ?_⟩
  rw [if_pos hsq]
  -- `(-1)^(n * (n - 1) / 2) * (-1)^(n / 2) = 1`!
  have hsign1 : (-1 : ℤ) ^ (n * (n - 1) / 2) * (-1 : ℤ) ^ (n / 2) = 1 := by
    rw [← pow_add]
    have heven : Even (n * (n - 1) / 2 + n / 2) := by
      rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h1 : n * (n - 1) / 2 = r * (2 * r - 1) := by
          rw [hr, show r + r = 2 * r by omega, mul_assoc, Nat.mul_div_cancel_left _ (by norm_num)]
        have h2 : n / 2 = r := by omega
        rw [h1, h2]
        refine ⟨r * r, ?_⟩
        have hr1 : 1 ≤ 2 * r := by omega
        zify [hr1]; ring
      · have h1 : n * (n - 1) / 2 = (2 * r + 1) * r := by
          rw [hr, show 2 * r + 1 - 1 = 2 * r by omega, show (2 * r + 1) * (2 * r) = 2 * ((2 * r + 1) * r) by ring,
            Nat.mul_div_cancel_left _ (by norm_num)]
        have h2 : n / 2 = r := by omega
        rw [h1, h2]
        exact ⟨r * r + r, by ring⟩
    obtain ⟨t, ht⟩ := heven
    rw [ht, show t + t = 2 * t by omega, pow_mul]; norm_num
  rw [← mul_assoc, hsign1, one_mul]
  refine Finset.prod_pos (fun k hk => ?_)
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  exact_mod_cast Nat.totient_pos.mpr (Nat.gcd_pos_of_pos_left k (by omega))

end OMA.P_oeis_a228885

theorem OMA.solution : type_of% @OMA.S_oeis_a228885.main :=
  OMA.P_oeis_a228885.prove_a228885
