import OMAReductions.R_oeis_a319882_R1

-- Step oeis-a319882.R1.H2: Dirichlet's quadratic-excess class-number identity for p ≡ 7 mod 8.
-- Credit: @Rickxscz

namespace OMA.P_oeis_a319882_R1_H2

open Finset Filter Topology Complex Real MeasureTheory
open scoped Matrix DirectSum

/-! ## Section 1: Elementary quadratic character identities for p ≡ 7 (mod 8) -/

private def chiZ (p : ℕ) (n : ℤ) : ℤ := jacobiSym n p

private lemma chiZ_mod (p : ℕ) (n : ℤ) : chiZ p (n % p) = chiZ p n := by
  simp [chiZ, jacobiSym.mod_left]

private lemma chiZ_add_mul (p : ℕ) (n k : ℤ) : chiZ p (n + k * p) = chiZ p n := by
  rw [← chiZ_mod, Int.add_mul_emod_self_right, chiZ_mod]

private lemma chiZ_mul (p : ℕ) (a b : ℤ) : chiZ p (a * b) = chiZ p a * chiZ p b :=
  jacobiSym.mul_left a b p

private lemma chiZ_zero (p : ℕ) (hp : p.Prime) : chiZ p 0 = 0 := by
  simp [chiZ, jacobiSym.zero_left hp.one_lt]

private lemma chiZ_one (p : ℕ) : chiZ p 1 = 1 :=
  jacobiSym.one_left p

private lemma chiZ_neg_one (p : ℕ) (hp8 : p % 8 = 7) : chiZ p (-1) = -1 := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [chiZ, jacobiSym.at_neg_one hodd, ZMod.χ₄_nat_three_mod_four (by omega)]

private lemma chiZ_neg (p : ℕ) (hp8 : p % 8 = 7) (a : ℤ) : chiZ p (-a) = -chiZ p a := by
  rw [show -a = (-1) * a by ring, chiZ_mul, chiZ_neg_one p hp8, neg_one_mul]

private lemma chiZ_two (p : ℕ) (hp8 : p % 8 = 7) : chiZ p 2 = 1 := by
  have hodd : Odd p := Nat.odd_iff.mpr (by omega)
  rw [chiZ, jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  have h2 : p % 2 ≠ 0 := by omega
  simp [h2, hp8]

private lemma chiZ_eq_quadraticChar (p : ℕ) [Fact p.Prime] (n : ℤ) :
    chiZ p n = quadraticChar (ZMod p) (n : ZMod p) := by
  rw [chiZ, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]

private lemma chiZ_sq_eq_one (p : ℕ) [Fact p.Prime] {a : ℤ} (ha : ¬ (p : ℤ) ∣ a) :
    chiZ p a ^ 2 = 1 := by
  rw [chiZ_eq_quadraticChar]
  have hne : (a : ZMod p) ≠ 0 := by
    intro h
    exact ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h)
  rcases quadraticChar_dichotomy hne with h | h <;> simp [h]

private lemma abs_chiZ_le_one (p : ℕ) (n : ℤ) : |chiZ p n| ≤ 1 := by
  rcases jacobiSym.trichotomy n p with h | h | h <;> simp [chiZ, h]

private lemma sum_chiZ_range (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) :
    ∑ a ∈ range p, chiZ p a = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h0 : chiZ p 0 = 0 := chiZ_zero p hp
  have hsplit : ∑ a ∈ range p, chiZ p a = ∑ a ∈ Ico 1 p, chiZ p a := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_range.mpr hp.pos), Nat.cast_zero, h0, add_zero]
    congr 1
    ext x
    simp only [mem_erase, mem_range, mem_Ico]
    omega
  rw [hsplit]
  have hrev : ∑ a ∈ Ico 1 p, chiZ p a = ∑ a ∈ Ico 1 p, chiZ p (p - a : ℕ) := by
    refine Finset.sum_nbij (fun a => p - a) ?_ ?_ ?_ ?_
    · intro a ha
      simp only [mem_Ico] at ha ⊢
      omega
    · intro a ha b hb hab
      simp only [mem_coe, mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro b hb
      simp only [mem_coe, mem_Ico] at hb
      exact ⟨p - b, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
    · intro a ha
      simp only [mem_Ico] at ha
      congr 2
      omega
  have hneg : ∑ a ∈ Ico 1 p, chiZ p (p - a : ℕ) = - ∑ a ∈ Ico 1 p, chiZ p a := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a ha => ?_
    simp only [mem_Ico] at ha
    rw [Nat.cast_sub ha.2.le, show (p : ℤ) - a = -a + 1 * p by ring, chiZ_add_mul, chiZ_neg p hp8]
  omega

/-- For `p ≡ 7 (mod 8)`, `∑_{a=1}^{p-1} a χ(a) = -p ∑_{x=1}^{(p-1)/2} χ(x)`. -/
private lemma weighted_sum_chiZ (p : ℕ) (_hp : p.Prime) (hp8 : p % 8 = 7) :
    ∑ a ∈ Ico 1 p, (a : ℤ) * chiZ p a = -(p : ℤ) * ∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x := by
  let m := (p - 1) / 2
  have hp2 : p = 2 * m + 1 := by dsimp [m]; omega
  set S : ℤ := ∑ a ∈ Ico 1 p, (a : ℤ) * chiZ p a
  set A : ℤ := ∑ x ∈ Icc 1 m, (x : ℤ) * chiZ p x
  set B : ℤ := ∑ x ∈ Icc 1 m, chiZ p x
  have hS1 : S = 2 * A - (p : ℤ) * B := by
    have hunion : Ico 1 p = Icc 1 m ∪ Ico (m + 1) p := by
      ext x
      simp only [mem_Ico, mem_union, mem_Icc]
      omega
    have hdisj : Disjoint (Icc 1 m) (Ico (m + 1) p) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [mem_Icc, mem_Ico] at hx1 hx2
      omega
    have hsecond : ∑ a ∈ Ico (m + 1) p, (a : ℤ) * chiZ p a =
        ∑ x ∈ Icc 1 m, ((p : ℤ) - x) * (-chiZ p x) := by
      refine Finset.sum_nbij (fun a => p - a) ?_ ?_ ?_ ?_
      · intro a ha
        simp only [mem_Ico, mem_Icc] at ha ⊢
        omega
      · intro a ha b hb hab
        simp only [mem_coe, mem_Ico] at ha hb
        dsimp only at hab
        omega
      · intro x hx
        simp only [mem_coe, mem_Icc] at hx
        exact ⟨p - x, mem_coe.mpr (mem_Ico.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro a ha
        simp only [mem_Ico] at ha
        have hsub : ((p - a : ℕ) : ℤ) = (p : ℤ) - a := Nat.cast_sub ha.2.le
        rw [hsub]
        have hchi : chiZ p ((p : ℤ) - a) = -chiZ p a := by
          rw [show (p : ℤ) - a = -(a : ℤ) + 1 * p by ring, chiZ_add_mul, chiZ_neg p hp8]
        rw [hchi]
        ring
    calc
      S = (∑ a ∈ Icc 1 m, (a : ℤ) * chiZ p a) + ∑ a ∈ Ico (m + 1) p, (a : ℤ) * chiZ p a := by
        dsimp only [S]
        rw [hunion, Finset.sum_union hdisj]
      _ = A + ∑ x ∈ Icc 1 m, ((x : ℤ) * chiZ p x - (p : ℤ) * chiZ p x) := by
        rw [hsecond]
        congr 1
        refine Finset.sum_congr rfl fun x _ => by ring
      _ = 2 * A - (p : ℤ) * B := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
        dsimp [A, B]
        ring
  have hS2 : S = 4 * A - (p : ℤ) * B := by
    let E := (Ico 1 p).filter (fun a => a % 2 = 0)
    let O := (Ico 1 p).filter (fun a => a % 2 ≠ 0)
    have hsplit := Finset.sum_filter_add_sum_filter_not (s := Ico 1 p)
      (fun a : ℕ => a % 2 = 0) (fun a => (a : ℤ) * chiZ p a)
    have hE : ∑ a ∈ E, (a : ℤ) * chiZ p a = 2 * A := by
      rw [show (2 : ℤ) * A = ∑ x ∈ Icc 1 m, (2 * (x : ℤ)) * chiZ p x by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring]
      symm
      refine Finset.sum_nbij (fun x => 2 * x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [mem_Icc, E, mem_filter, mem_Ico] at hx ⊢
        omega
      · intro x _ y _ hxy
        dsimp only at hxy
        omega
      · intro a ha
        simp only [mem_coe, E, mem_filter, mem_Ico] at ha
        exact ⟨a / 2, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
      · intro x _
        rw [Nat.cast_mul, Nat.cast_ofNat, chiZ_mul, chiZ_two p hp8, one_mul]
    have hO : ∑ a ∈ O, (a : ℤ) * chiZ p a = 2 * A - (p : ℤ) * B := by
      have hOeq : ∑ a ∈ O, (a : ℤ) * chiZ p a =
          ∑ x ∈ Icc 1 m, (2 * (x : ℤ) * chiZ p x - (p : ℤ) * chiZ p x) := by
        symm
        refine Finset.sum_nbij (fun x => p - 2 * x) ?_ ?_ ?_ ?_
        · intro x hx
          simp only [mem_Icc, O, mem_filter, mem_Ico] at hx ⊢
          omega
        · intro x hx y hy hxy
          simp only [mem_coe, mem_Icc] at hx hy
          dsimp only at hxy
          omega
        · intro a ha
          simp only [mem_coe, O, mem_filter, mem_Ico] at ha
          exact ⟨(p - a) / 2, mem_coe.mpr (mem_Icc.mpr ⟨by omega, by omega⟩), by dsimp only; omega⟩
        · intro x hx
          simp only [mem_Icc] at hx
          rw [Nat.cast_sub (by omega : 2 * x ≤ p), Nat.cast_mul, Nat.cast_ofNat]
          have hchi : chiZ p ((p : ℤ) - 2 * x) = -chiZ p x := by
            rw [show (p : ℤ) - 2 * x = -(2 * (x : ℤ)) + 1 * p by ring, chiZ_add_mul,
              chiZ_neg p hp8, chiZ_mul, chiZ_two p hp8, one_mul]
          rw [hchi]
          ring
      rw [hOeq, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have h2A : ∑ x ∈ Icc 1 m, 2 * (x : ℤ) * chiZ p x = 2 * A := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
      rw [h2A]
    change ∑ a ∈ E, (a : ℤ) * chiZ p a + ∑ a ∈ O, (a : ℤ) * chiZ p a = S at hsplit
    rw [hE, hO] at hsplit
    linarith
  linarith

/-! ## Section 2: Sign of the quadratic Gauss sum via Waterhouse's Vandermonde proof -/

private noncomputable def zeta (p : ℕ) : ℂ := Complex.exp (2 * Real.pi * I / p)

private noncomputable def gaussS (p : ℕ) : ℂ := ∑ a ∈ range p, (chiZ p a : ℂ) * zeta p ^ a

private lemma zeta_pow (p : ℕ) (k : ℕ) :
    zeta p ^ k = Complex.exp (2 * Real.pi * I * k / p) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  ring

private lemma zeta_pow_p (p : ℕ) (hp : 0 < p) : zeta p ^ p = 1 := by
  rw [zeta_pow]
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  rw [mul_div_cancel_right₀ _ hp0]
  exact Complex.exp_two_pi_mul_I

private lemma zeta_pow_mod (p : ℕ) (hp : 0 < p) (k : ℕ) : zeta p ^ (k % p) = zeta p ^ k := by
  conv_rhs => rw [← Nat.div_add_mod k p, pow_add, pow_mul, zeta_pow_p p hp, one_pow, one_mul]

private lemma zeta_pow_ne_one (p : ℕ) (hp : 0 < p) {k : ℕ} (hk0 : 0 < k) (hkp : k < p) :
    zeta p ^ k ≠ 1 := by
  intro h
  rw [zeta_pow, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have heq : (k : ℂ) = m * p := by
    field_simp [hp0, hpi, I_ne_zero] at hm
    linear_combination hm
  have hZ : (k : ℤ) = m * (p : ℤ) := by exact_mod_cast heq
  have hdiv : (p : ℤ) ∣ (k : ℤ) := ⟨m, by linarith⟩
  have hdivN : p ∣ k := Int.natCast_dvd_natCast.mp hdiv
  have := Nat.le_of_dvd hk0 hdivN
  omega

private lemma sum_zeta_pow (p : ℕ) (hp : 0 < p) (r : ℕ) :
    ∑ k ∈ range p, zeta p ^ (r * k) = if p ∣ r then (p : ℂ) else 0 := by
  split_ifs with h
  · obtain ⟨q, rfl⟩ := h
    have h1 : ∀ k ∈ range p, zeta p ^ (p * q * k) = 1 := fun k _ => by
      rw [mul_assoc, pow_mul, zeta_pow_p p hp, one_pow]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  · have hrmod : 0 < r % p ∧ r % p < p :=
      ⟨Nat.pos_of_ne_zero (fun h0 => h (Nat.dvd_of_mod_eq_zero h0)), Nat.mod_lt r hp⟩
    have hne : zeta p ^ r ≠ 1 := by
      rw [← zeta_pow_mod p hp]
      exact zeta_pow_ne_one p hp hrmod.1 hrmod.2
    have hgeom : ∑ k ∈ range p, (zeta p ^ r) ^ k = ((zeta p ^ r) ^ p - 1) / (zeta p ^ r - 1) :=
      geom_sum_eq hne p
    have htop : (zeta p ^ r) ^ p = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, zeta_pow_p p hp, one_pow]
    have hrew : ∑ k ∈ range p, zeta p ^ (r * k) = ∑ k ∈ range p, (zeta p ^ r) ^ k :=
      Finset.sum_congr rfl fun k _ => pow_mul (zeta p) r k
    rw [hrew, hgeom, htop, sub_self, zero_div]

private lemma gaussS_eq_sum_sq (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) :
    gaussS p = ∑ k ∈ range p, zeta p ^ (k ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hfib : ∑ k ∈ range p, zeta p ^ (k ^ 2) =
      ∑ r ∈ range p, (((range p).filter (fun k => k ^ 2 % p = r)).card : ℂ) * zeta p ^ r := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun k => k ^ 2 % p)
      (fun k _ => mem_range.mpr (Nat.mod_lt _ hp.pos))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_congr rfl (fun k hk => by
      rw [← zeta_pow_mod p hp.pos (k ^ 2), (mem_filter.mp hk).2])]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfib]
  have hcount : ∀ r ∈ range p,
      (((range p).filter (fun k => k ^ 2 % p = r)).card : ℂ) = 1 + (chiZ p r : ℂ) := by
    intro r hr
    rw [mem_range] at hr
    by_cases hr0 : r = 0
    · subst hr0
      rw [Nat.cast_zero, chiZ_zero p hp, Int.cast_zero, add_zero]
      have hset : (range p).filter (fun k => k ^ 2 % p = 0) = {0} := by
        ext k
        simp only [mem_filter, mem_range, mem_singleton]
        constructor
        · rintro ⟨hk, hmod⟩
          have hd : p ∣ k ^ 2 := Nat.dvd_of_mod_eq_zero hmod
          have hdk : p ∣ k := hp.dvd_of_dvd_pow hd
          by_contra hk0
          have := Nat.le_of_dvd (Nat.pos_of_ne_zero hk0) hdk
          omega
        · rintro rfl
          exact ⟨hp.pos, by simp⟩
      rw [hset, card_singleton, Nat.cast_one]
    · have hrz : (r : ZMod p) ≠ 0 := by
        intro h
        have hd := (ZMod.natCast_eq_zero_iff r p).mp h
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero hr0) hd
        omega
      have hchi : chiZ p r = quadraticChar (ZMod p) (r : ZMod p) := by
        simpa using chiZ_eq_quadraticChar p (r : ℤ)
      have hcardZ : ((range p).filter (fun k => k ^ 2 % p = r)).card =
          (Finset.univ.filter (fun x : ZMod p => x ^ 2 = (r : ZMod p))).card := by
        refine Finset.card_nbij (fun k => (k : ZMod p)) ?_ ?_ ?_
        · intro k hk
          simp only [mem_coe, mem_filter, mem_range, mem_univ, true_and] at hk ⊢
          rw [← Nat.cast_pow, ZMod.natCast_eq_natCast_iff', hk.2, Nat.mod_eq_of_lt hr]
        · intro a ha b hb hab
          simp only [mem_coe, mem_filter, mem_range] at ha hb
          have := congrArg ZMod.val hab
          rw [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at this
          exact this
        · intro x hx
          simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
          refine ⟨x.val, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr x.val_lt, ?_⟩),
            ZMod.natCast_zmod_val x⟩
          have h1 : ((x.val ^ 2 : ℕ) : ZMod p) = (r : ZMod p) := by
            rw [Nat.cast_pow, ZMod.natCast_zmod_val, hx]
          rw [ZMod.natCast_eq_natCast_iff'] at h1
          rwa [Nat.mod_eq_of_lt hr] at h1
      rw [hcardZ, hchi]
      rcases quadraticChar_dichotomy hrz with hq | hq
      · rw [hq, Int.cast_one]
        obtain ⟨u, hu⟩ := (quadraticChar_one_iff_isSquare hrz).mp hq
        have hu2 : u ^ 2 = (r : ZMod p) := by rw [sq, ← hu]
        have hu0 : u ≠ 0 := by rintro rfl; simp at hu2; exact hrz hu2.symm
        have hne : u ≠ -u := by
          intro h
          have h2u : (2 : ZMod p) * u = 0 := by linear_combination h
          rcases mul_eq_zero.mp h2u with h2 | hu'
          · have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2)
            have := Nat.le_of_dvd (by decide : 0 < 2) hd
            omega
          · exact hu0 hu'
        have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 = (r : ZMod p)) = {u, -u} := by
          ext x
          simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← hu2,
            sq_eq_sq_iff_eq_or_eq_neg]
        rw [hset, Finset.card_pair hne]
        norm_num
      · rw [hq, Int.cast_neg, Int.cast_one, add_neg_cancel]
        have hnsq : ¬ IsSquare (r : ZMod p) := quadraticChar_neg_one_iff_not_isSquare.mp hq
        have hset : Finset.univ.filter (fun x : ZMod p => x ^ 2 = (r : ZMod p)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro x _ hx
          exact hnsq ⟨x, by rw [← sq, hx]⟩
        rw [hset, card_empty, Nat.cast_zero]
  rw [Finset.sum_congr rfl (fun r hr => by rw [hcount r hr])]
  simp_rw [add_mul, one_mul, Finset.sum_add_distrib]
  have hzero : ∑ r ∈ range p, zeta p ^ r = 0 := by
    have := sum_zeta_pow p hp.pos 1
    simp only [one_mul] at this
    rw [this, if_neg (fun hd => by have := Nat.le_of_dvd (by decide : 0 < 1) hd; omega)]
  rw [hzero, zero_add]
  rfl

private lemma gaussS_mul_chiZ (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) (n : ℕ) :
    (chiZ p n : ℂ) * gaussS p = ∑ a ∈ range p, (chiZ p a : ℂ) * zeta p ^ (a * n) := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases hpn : p ∣ n
  · have h0 : chiZ p n = 0 := by
      rw [← chiZ_mod]
      have hmod : (n : ℤ) % p = 0 := Int.emod_eq_zero_of_dvd (by exact_mod_cast hpn)
      rw [hmod, chiZ_zero p hp]
    rw [h0, Int.cast_zero, zero_mul]
    obtain ⟨q, rfl⟩ := hpn
    have h1 : ∀ a ∈ range p, (chiZ p a : ℂ) * zeta p ^ (a * (p * q)) = (chiZ p a : ℂ) := by
      intro a _
      rw [show a * (p * q) = p * (a * q) by ring, pow_mul, zeta_pow_p p hp.pos, one_pow, mul_one]
    rw [Finset.sum_congr rfl h1]
    have hs : (∑ a ∈ range p, chiZ p a : ℤ) = 0 := sum_chiZ_range p hp hp8
    exact_mod_cast hs.symm
  · rw [gaussS, Finset.mul_sum]
    have hbij : ∑ a ∈ range p, (chiZ p a : ℂ) * zeta p ^ (a * n) =
        ∑ b ∈ range p, (chiZ p n : ℂ) * ((chiZ p b : ℂ) * zeta p ^ b) := by
      refine Finset.sum_nbij (fun a => (a * n) % p) ?_ ?_ ?_ ?_
      · intro a _
        exact mem_range.mpr (Nat.mod_lt _ hp.pos)
      · intro a ha b hb hab
        simp only [mem_coe, mem_range] at ha hb
        dsimp only at hab
        have h1 : (a : ZMod p) * n = (b : ZMod p) * n := by
          rw [← Nat.cast_mul, ← Nat.cast_mul, ZMod.natCast_eq_natCast_iff']
          exact hab
        have hnz : (n : ZMod p) ≠ 0 := by
          intro h
          exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
        have h2 := mul_right_cancel₀ hnz h1
        have h3 := congrArg ZMod.val h2
        rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at h3
      · intro b hb
        simp only [mem_coe, mem_range] at hb
        have hnz : (n : ZMod p) ≠ 0 := by
          intro h
          exact hpn ((ZMod.natCast_eq_zero_iff n p).mp h)
        let a := ((b : ZMod p) * (n : ZMod p)⁻¹).val
        refine ⟨a, mem_coe.mpr (mem_range.mpr (ZMod.val_lt _)), ?_⟩
        dsimp only
        have h1 : ((a * n : ℕ) : ZMod p) = (b : ZMod p) := by
          rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hnz, mul_one]
        rw [ZMod.natCast_eq_natCast_iff'] at h1
        rwa [Nat.mod_eq_of_lt hb] at h1
      · intro a _
        rw [zeta_pow_mod p hp.pos (a * n)]
        have hmod : chiZ p ((a * n) % p : ℕ) = chiZ p a * chiZ p n := by
          rw [Int.natCast_emod, chiZ_mod, Nat.cast_mul, chiZ_mul]
        rw [hmod]
        have hsq : chiZ p n ^ 2 = 1 := chiZ_sq_eq_one p (by exact_mod_cast hpn)
        have hsqC : (chiZ p n : ℂ) * (chiZ p n : ℂ) = 1 := by
          have : ((chiZ p n ^ 2 : ℤ) : ℂ) = 1 := by exact_mod_cast hsq
          push_cast at this
          linear_combination this
        push_cast
        calc
          (chiZ p a : ℂ) * zeta p ^ (a * n)
              = ((chiZ p n : ℂ) * (chiZ p n : ℂ)) * ((chiZ p a : ℂ) * zeta p ^ (a * n)) := by
                rw [hsqC, one_mul]
          _ = (chiZ p n : ℂ) * ((chiZ p a : ℂ) * (chiZ p n : ℂ) * zeta p ^ (a * n)) := by ring
    exact hbij.symm

private lemma gaussS_sq (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) :
    gaussS p ^ 2 = -(p : ℂ) := by
  have : Fact p.Prime := ⟨hp⟩
  calc
    gaussS p ^ 2 = ∑ n ∈ range p, ((chiZ p n : ℂ) * zeta p ^ n) * gaussS p := by
      rw [sq, gaussS, Finset.sum_mul]
    _ = ∑ n ∈ range p, zeta p ^ n * ((chiZ p n : ℂ) * gaussS p) := by
      refine Finset.sum_congr rfl fun n _ => by ring
    _ = ∑ n ∈ range p, zeta p ^ n * (∑ a ∈ range p, (chiZ p a : ℂ) * zeta p ^ (a * n)) := by
      refine Finset.sum_congr rfl fun n _ => by rw [gaussS_mul_chiZ p hp hp8 n]
    _ = ∑ n ∈ range p, ∑ a ∈ range p, (chiZ p a : ℂ) * zeta p ^ ((a + 1) * n) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [show (a + 1) * n = a * n + n by ring, pow_add]
      ring
    _ = ∑ a ∈ range p, (chiZ p a : ℂ) * ∑ n ∈ range p, zeta p ^ ((a + 1) * n) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]
    _ = (chiZ p (p - 1 : ℕ) : ℂ) * (p : ℂ) := by
      have hterm : ∀ a ∈ range p,
          (chiZ p a : ℂ) * ∑ n ∈ range p, zeta p ^ ((a + 1) * n) =
            if a = p - 1 then (chiZ p (p - 1 : ℕ) : ℂ) * (p : ℂ) else 0 := by
        intro a ha
        rw [mem_range] at ha
        rw [sum_zeta_pow p hp.pos (a + 1)]
        by_cases h : a = p - 1
        · subst h
          have hd : p ∣ p - 1 + 1 := by rw [Nat.sub_add_cancel hp.pos]
          simp [hd]
        · have hnd : ¬ p ∣ a + 1 := by
            intro hd
            have := Nat.le_of_dvd (Nat.succ_pos a) hd
            omega
          simp [h, hnd]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      simp [Nat.sub_lt hp.pos Nat.one_pos]
    _ = -(p : ℂ) := by
      have hm1 : chiZ p (p - 1 : ℕ) = -1 := by
        rw [Nat.cast_sub hp.pos, Nat.cast_one, show (p : ℤ) - 1 = (-1) + 1 * p by ring,
          chiZ_add_mul, chiZ_neg_one p hp8]
      rw [hm1, Int.cast_neg, Int.cast_one, neg_one_mul]

/-- Spectral decomposition for a `p × p` complex matrix `A` satisfying `A^4 = 1`. -/
private lemma det_and_trace_of_pow_four_eq_one {p : ℕ} (A : Matrix (Fin p) (Fin p) ℂ)
    (hA4 : A ^ 4 = 1) :
    ∃ m : Fin 4 → ℕ,
      (∑ a : Fin 4, m a) = p ∧
      A.trace = (m 0 : ℂ) - m 1 + I * ((m 2 : ℂ) - m 3) ∧
      (A ^ 2).trace = ((m 0 : ℂ) + m 1) - ((m 2 : ℂ) + m 3) ∧
      A.det = (1 : ℂ) ^ m 0 * (-1 : ℂ) ^ m 1 * I ^ m 2 * (-I : ℂ) ^ m 3 := by
  classical
  let lam : Fin 4 → ℂ := ![1, -1, I, -I]
  let E : Fin 4 → Matrix (Fin p) (Fin p) ℂ := fun a =>
    ((4 : ℂ)⁻¹) • (1 + (lam a)⁻¹ • A + ((lam a)⁻¹ ^ 2) • A ^ 2 + ((lam a)⁻¹ ^ 3) • A ^ 3)
  have hA_one : A * 1 = A := Matrix.mul_one A
  have hA_A : A * A = A ^ 2 := (sq A).symm
  have hA_A2 : A * A ^ 2 = A ^ 3 := (pow_succ' A 2).symm
  have hA_A3 : A * A ^ 3 = 1 := by rw [← pow_succ', hA4]
  have hA_mul : ∀ a : Fin 4, A * E a = lam a • E a := by
    intro a
    dsimp only [E]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul,
      hA_one, hA_A, hA_A2, hA_A3]
    fin_cases a <;>
      dsimp [lam] <;>
      simp only [inv_one, inv_neg, Complex.inv_I, neg_neg, one_pow, neg_one_sq,
        Complex.I_sq, one_smul, smul_add, smul_smul] <;>
      ext i j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] <;>
      ring_nf <;>
      simp [Complex.I_sq] <;>
      ring
  have hA_pow_mul : ∀ (k : ℕ) (a : Fin 4), A ^ k * E a = (lam a ^ k) • E a := by
    intro k a
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Matrix.mul_assoc, ih, Matrix.mul_smul, hA_mul a, smul_smul, pow_succ']
      rw [mul_comm (lam a ^ k)]
  have hE_sum : ∑ a : Fin 4, E a = 1 := by
    rw [Fin.sum_univ_four]
    dsimp [E, lam]
    simp only [inv_one, inv_neg, Complex.inv_I, neg_neg, one_pow, neg_one_sq, Complex.I_sq]
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    ring_nf
    simp [Complex.I_sq]
  have hE_mul : ∀ a b : Fin 4, E a * E b = if a = b then E b else 0 := by
    intro a b
    have hm1 := hA_mul b
    have hm2 := hA_pow_mul 2 b
    have hm3 := hA_pow_mul 3 b
    generalize hEb : E b = X at hm1 hm2 hm3 ⊢
    dsimp only [E]
    rw [Matrix.smul_mul, Matrix.add_mul, Matrix.add_mul, Matrix.add_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
      hm1, hm2, hm3, smul_smul, smul_smul, smul_smul]
    have hcoeff : ((4 : ℂ)⁻¹) • (X + ((lam a)⁻¹ * lam b) • X +
        ((lam a)⁻¹ ^ 2 * lam b ^ 2) • X + ((lam a)⁻¹ ^ 3 * lam b ^ 3) • X) =
        (((4 : ℂ)⁻¹) * (1 + (lam a)⁻¹ * lam b + (lam a)⁻¹ ^ 2 * lam b ^ 2 +
          (lam a)⁻¹ ^ 3 * lam b ^ 3)) • X := by
      ext i j
      simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
      ring
    rw [hcoeff]
    have hval : ((4 : ℂ)⁻¹) * (1 + (lam a)⁻¹ * lam b + (lam a)⁻¹ ^ 2 * lam b ^ 2 +
        (lam a)⁻¹ ^ 3 * lam b ^ 3) = if a = b then 1 else 0 := by
      fin_cases a <;> fin_cases b <;> dsimp [lam] <;>
        simp [Complex.inv_I, Complex.I_sq] <;> ring_nf <;> simp [Complex.I_sq] <;> norm_num
    rw [hval]
    split_ifs <;> simp
  let V : Fin 4 → Submodule ℂ (Fin p → ℂ) := fun a => LinearMap.range (Matrix.toLin' (E a))
  have hmem_apply : ∀ (a b : Fin 4) (v : Fin p → ℂ), v ∈ V b →
      E a *ᵥ v = if a = b then v else 0 := by
    intro a b v hv
    rcases hv with ⟨u, rfl⟩
    change (E a *ᵥ (E b *ᵥ u)) = _
    rw [Matrix.mulVec_mulVec, hE_mul a b]
    split_ifs <;> simp
  let m : Fin 4 → ℕ := fun a => Module.finrank ℂ (V a)
  let Bsub : ∀ a : Fin 4, Module.Basis (Fin (m a)) ℂ (V a) := fun a => Module.finBasis ℂ (V a)
  let v : (Σ a : Fin 4, Fin (m a)) → (Fin p → ℂ) := fun x => ((Bsub x.1 x.2 : V x.1) : Fin p → ℂ)
  have hv_mem : ∀ x : Σ a : Fin 4, Fin (m a), v x ∈ V x.1 := fun x => (Bsub x.1 x.2).2
  have hv_linIndep : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ⟨a, j⟩
    have hEa : E a *ᵥ (∑ x : Σ b : Fin 4, Fin (m b), c x • v x) = 0 := by
      rw [hc, Matrix.mulVec_zero]
    rw [Matrix.mulVec_sum] at hEa
    have hterm : ∀ x : Σ b : Fin 4, Fin (m b),
        E a *ᵥ (c x • v x) = if x.1 = a then c x • v x else 0 := fun x => by
      rw [Matrix.mulVec_smul, hmem_apply a x.1 (v x) (hv_mem x)]
      by_cases hxa : x.1 = a
      · simp [hxa]
      · simp [hxa, Ne.symm hxa]
    simp_rw [hterm] at hEa
    rw [Fintype.sum_sigma] at hEa
    have hcollapse : ∑ b : Fin 4, ∑ k : Fin (m b), (if b = a then c ⟨b, k⟩ • v ⟨b, k⟩ else 0) =
        ∑ k : Fin (m a), c ⟨a, k⟩ • v ⟨a, k⟩ := by
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hba; simp [hba]
      · intro h; exact absurd (mem_univ a) h
    rw [hcollapse] at hEa
    have hsub_zero : (∑ k : Fin (m a), c ⟨a, k⟩ • Bsub a k : V a) = 0 := by
      apply Subtype.ext
      simpa [v] using hEa
    exact (Fintype.linearIndependent_iff.mp (Bsub a).linearIndependent)
      (fun k => c ⟨a, k⟩) hsub_zero j
  have hv_span : ⊤ ≤ Submodule.span ℂ (Set.range v) := by
    intro x _
    have hx : x = ∑ a : Fin 4, E a *ᵥ x := by
      have h1 : (∑ a : Fin 4, E a) *ᵥ x = x := by rw [hE_sum, Matrix.one_mulVec]
      conv_lhs => rw [← h1]
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_mul, Finset.sum_apply]
      rw [Finset.sum_comm]
    rw [hx]
    refine Submodule.sum_mem _ fun a _ => ?_
    have hmem : E a *ᵥ x ∈ V a := ⟨x, rfl⟩
    let y : V a := ⟨E a *ᵥ x, hmem⟩
    have hy : y = ∑ k : Fin (m a), ((Bsub a).repr y k) • Bsub a k :=
      ((Bsub a).sum_repr y).symm
    have hy_val : E a *ᵥ x = ∑ k : Fin (m a), ((Bsub a).repr y k) • v ⟨a, k⟩ := by
      have hsub := congrArg Subtype.val hy
      rw [AddSubmonoidClass.coe_finsetSum] at hsub
      exact hsub
    rw [hy_val]
    exact Submodule.sum_mem _ fun k _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨a, k⟩, rfl⟩)
  let B : Module.Basis (Σ a : Fin 4, Fin (m a)) ℂ (Fin p → ℂ) :=
    Module.Basis.mk hv_linIndep hv_span
  have hB_apply : ∀ x : Σ a : Fin 4, Fin (m a), B x = v x := fun x => by
    simp [B]
  have hAB : ∀ (a : Fin 4) (j : Fin (m a)),
      Matrix.toLin' A (B ⟨a, j⟩) = lam a • B ⟨a, j⟩ := by
    intro a j
    rw [hB_apply]
    obtain ⟨u, hu⟩ := hv_mem ⟨a, j⟩
    change A *ᵥ v ⟨a, j⟩ = lam a • v ⟨a, j⟩
    rw [← hu]
    change A *ᵥ (E a *ᵥ u) = lam a • (E a *ᵥ u)
    rw [Matrix.mulVec_mulVec, hA_mul a, Matrix.smul_mulVec]
  have hmatA : LinearMap.toMatrix B B (Matrix.toLin' A) =
      Matrix.diagonal (fun x : Σ a : Fin 4, Fin (m a) => lam x.1) := by
    ext x y
    rcases x with ⟨a, j⟩
    rcases y with ⟨b, k⟩
    rw [LinearMap.toMatrix_apply, hAB b k, map_smul, B.repr_self,
      Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
    by_cases h : (⟨a, j⟩ : Σ a : Fin 4, Fin (m a)) = ⟨b, k⟩
    · have hab : a = b := congrArg Sigma.fst h
      rw [if_pos h.symm, if_pos h, smul_eq_mul, mul_one]
      exact congrArg lam hab.symm
    · rw [if_neg (Ne.symm h), if_neg h, smul_zero]
  have hmatA2 : LinearMap.toMatrix B B (Matrix.toLin' (A ^ 2)) =
      Matrix.diagonal (fun x : Σ a : Fin 4, Fin (m a) => lam x.1 ^ 2) := by
    rw [sq, Matrix.toLin'_mul, LinearMap.toMatrix_comp B B B, hmatA, Matrix.diagonal_mul_diagonal]
    congr 1
    ext x
    rw [sq]
  refine ⟨m, ?_, ?_, ?_, ?_⟩
  · have hcard : Fintype.card (Σ a : Fin 4, Fin (m a)) = Fintype.card (Fin p) := by
      have h1 := Module.finrank_eq_card_basis B
      rw [Module.finrank_fin_fun] at h1
      simpa using h1.symm
    simpa [Fintype.card_sigma, Fintype.card_fin] using hcard
  · have htr := LinearMap.trace_eq_matrix_trace ℂ B (Matrix.toLin' A)
    rw [Matrix.trace_toLin'_eq, hmatA, Matrix.trace_diagonal, Fintype.sum_sigma] at htr
    rw [htr, Fin.sum_univ_four]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, lam,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  · have htr := LinearMap.trace_eq_matrix_trace ℂ B (Matrix.toLin' (A ^ 2))
    rw [Matrix.trace_toLin'_eq, hmatA2, Matrix.trace_diagonal, Fintype.sum_sigma] at htr
    rw [htr, Fin.sum_univ_four]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, lam,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, one_pow,
      Complex.I_sq, neg_sq]
    ring
  · have hdet := LinearMap.det_toMatrix B (Matrix.toLin' A)
    rw [LinearMap.det_toLin', hmatA, Matrix.det_diagonal, Fintype.prod_sigma] at hdet
    rw [← hdet, Fin.prod_univ_four]
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, lam,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]

/-- Sign of the quadratic Gauss sum for `p ≡ 7 (mod 8)`: `G(χ) = i √p`. -/
private lemma gaussS_eq_I_mul_sqrt (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) :
    gaussS p = I * (Real.sqrt p : ℂ) := by
  have hp_pos : 0 < p := hp.pos
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp_pos)
  have hs_sq : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    exact_mod_cast Real.sq_sqrt (by exact_mod_cast hp_pos.le : (0 : ℝ) ≤ p)
  have hs_ne : (Real.sqrt p : ℂ) ≠ 0 := by exact_mod_cast hs_pos.ne'
  have hpm : gaussS p = I * (Real.sqrt p : ℂ) ∨ gaussS p = -(I * (Real.sqrt p : ℂ)) := by
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    rw [gaussS_sq p hp hp8, mul_pow, Complex.I_sq, hs_sq]
    ring
  let M : Matrix (Fin p) (Fin p) ℂ := Matrix.vandermonde (fun j : Fin p => zeta p ^ j.val)
  let A : Matrix (Fin p) (Fin p) ℂ := ((Real.sqrt p : ℂ)⁻¹) • M
  have hM_apply : ∀ j k : Fin p, M j k = zeta p ^ (j.val * k.val) := fun j k => by
    simp [M, Matrix.vandermonde_apply, ← pow_mul]
  have hM_trace : M.trace = gaussS p := by
    rw [gaussS_eq_sum_sq p hp hp8]
    simp only [Matrix.trace, Matrix.diag, hM_apply, ← sq]
    exact Fin.sum_univ_eq_sum_range (fun k => zeta p ^ (k ^ 2)) p
  have hA_trace : A.trace = (Real.sqrt p : ℂ)⁻¹ * gaussS p := by
    rw [Matrix.trace_smul, hM_trace, smul_eq_mul]
  let P : Matrix (Fin p) (Fin p) ℂ := Matrix.of fun j k => if (j.val + k.val) % p = 0 then 1 else 0
  have hM2 : M ^ 2 = (p : ℂ) • P := by
    ext j k
    rw [sq, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [hM_apply, P, Matrix.of_apply]
    have hsum : ∑ l : Fin p, zeta p ^ (j.val * l.val) * zeta p ^ (l.val * k.val) =
        ∑ l ∈ range p, zeta p ^ ((j.val + k.val) * l) := by
      rw [Fin.sum_univ_eq_sum_range (fun l => zeta p ^ (j.val * l) * zeta p ^ (l * k.val))]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← pow_add]
      congr 1
      ring
    rw [hsum, sum_zeta_pow p hp_pos]
    by_cases hdiv : p ∣ j.val + k.val
    · rw [if_pos hdiv, if_pos (Nat.mod_eq_zero_of_dvd hdiv), mul_one]
    · rw [if_neg hdiv, if_neg (fun hm => hdiv (Nat.dvd_of_mod_eq_zero hm)), mul_zero]
  have hA2 : A ^ 2 = P := by
    dsimp [A]
    rw [sq, Matrix.smul_mul, Matrix.mul_smul, ← sq, hM2, smul_smul, smul_smul]
    have hinv : (Real.sqrt p : ℂ)⁻¹ * (Real.sqrt p : ℂ)⁻¹ * (p : ℂ) = 1 := by
      rw [← hs_sq]
      field_simp [hs_ne]
    rw [hinv, one_smul]
  have hP2 : P ^ 2 = 1 := by
    ext j k
    rw [sq, Matrix.mul_apply, Matrix.one_apply]
    simp only [P, Matrix.of_apply]
    let j' : Fin p := ⟨(p - j.val) % p, Nat.mod_lt _ hp_pos⟩
    have hj' : ∀ l : Fin p, (j.val + l.val) % p = 0 ↔ l = j' := fun l => by
      constructor
      · intro h
        apply Fin.ext
        have hjlt := j.isLt
        have hllt := l.isLt
        dsimp [j']
        by_cases hj0 : j.val = 0
        · simp [hj0] at h ⊢
          exact (Nat.mod_eq_of_lt hllt).symm.trans h
        · have hsum_p : j.val + l.val = p := by
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
            rcases q with _ | _ | q
            · omega
            · omega
            · have : p * (q + 1 + 1) ≥ 2 * p := by nlinarith
              omega
          rw [show p - j.val = l.val by omega, Nat.mod_eq_of_lt hllt]
      · rintro rfl
        have hjlt := j.isLt
        dsimp [j']
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · rw [Nat.mod_eq_of_lt (by omega : p - j.val < p), Nat.add_sub_of_le hjlt.le, Nat.mod_self]
    have hsum : ∑ l : Fin p, (if (j.val + l.val) % p = 0 then (1 : ℂ) else 0) *
        (if (l.val + k.val) % p = 0 then 1 else 0) =
        if (j'.val + k.val) % p = 0 then 1 else 0 := by
      rw [Finset.sum_eq_single j']
      · simp [(hj' j').mpr rfl]
      · intro l _ hl
        simp [(hj' l).not.mpr hl]
      · intro h; exact absurd (mem_univ j') h
    rw [hsum]
    have hkj : (j'.val + k.val) % p = 0 ↔ j = k := by
      have hjlt := j.isLt
      have hklt := k.isLt
      dsimp [j']
      by_cases hj0 : j.val = 0
      · simp only [hj0, Nat.sub_zero, Nat.mod_self, zero_add, Nat.mod_eq_of_lt hklt]
        exact ⟨fun h => Fin.ext (by omega), fun h => by rw [← h, hj0]⟩
      · rw [Nat.mod_eq_of_lt (by omega : p - j.val < p)]
        constructor
        · intro h
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h
          rcases q with _ | _ | q
          · omega
          · exact Fin.ext (by omega)
          · have : p * (q + 1 + 1) ≥ 2 * p := by nlinarith
            omega
        · rintro rfl
          rw [Nat.sub_add_cancel hjlt.le, Nat.mod_self]
    by_cases h : j = k <;> simp [hkj, h]
  have hA4 : A ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hA2, hP2]
  have hP_trace : P.trace = 1 := by
    rw [Matrix.trace]
    simp only [Matrix.diag, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (⟨0, hp_pos⟩ : Fin p)]
    · simp
    · intro j _ hj
      have hjne : j.val ≠ 0 := fun h => hj (Fin.ext h)
      have hjlt := j.isLt
      have hnd : (j.val + j.val) % p ≠ 0 := by
        intro h
        have hd := Nat.dvd_of_mod_eq_zero h
        have h2 : p ∣ 2 * j.val := by simpa [two_mul] using hd
        rcases hp.dvd_mul.mp h2 with h2' | hj'
        · have := Nat.le_of_dvd (by decide : 0 < 2) h2'
          omega
        · have := Nat.le_of_dvd (Nat.pos_of_ne_zero hjne) hj'
          omega
      simp [hnd]
    · intro h; exact absurd (mem_univ _) h
  have hM_det_form : ∃ c : ℝ, 0 < c ∧ M.det = I * (c : ℂ) := by
    have hdv := Matrix.det_vandermonde (fun j : Fin p => zeta p ^ j.val)
    change M.det = ∏ i : Fin p, ∏ j ∈ Ioi i, (zeta p ^ j.val - zeta p ^ i.val) at hdv
    have hfactor : ∀ (i j : Fin p), i < j →
        zeta p ^ j.val - zeta p ^ i.val =
          (I * Complex.exp (Real.pi * I * (j.val + i.val : ℕ) / p)) *
            ((2 * Real.sin (Real.pi * (j.val - i.val : ℕ) / p) : ℝ) : ℂ) := by
      intro i j hij
      have hlt : i.val < j.val := hij
      rw [zeta_pow, zeta_pow]
      set a : ℂ := Real.pi * I * (j.val + i.val : ℕ) / p
      set b : ℂ := Real.pi * I * (j.val - i.val : ℕ) / p
      have hsub : ((j.val - i.val : ℕ) : ℂ) = (j.val : ℂ) - (i.val : ℂ) := by
        exact_mod_cast Nat.cast_sub hlt.le
      have hadd : ((j.val + i.val : ℕ) : ℂ) = (j.val : ℂ) + (i.val : ℂ) := by push_cast; rfl
      have h1 : 2 * (Real.pi : ℂ) * I * (j.val : ℂ) / p = a + b := by
        dsimp [a, b]; rw [hadd, hsub]; ring
      have h2 : 2 * (Real.pi : ℂ) * I * (i.val : ℂ) / p = a + (-b) := by
        dsimp [a, b]; rw [hadd, hsub]; ring
      rw [h1, h2, Complex.exp_add, Complex.exp_add, ← mul_sub]
      have hsin : Complex.exp b - Complex.exp (-b) =
          2 * I * ((Real.sin (Real.pi * (j.val - i.val : ℕ) / p) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sin]
        have hb : b = ((Real.pi * (j.val - i.val : ℕ) / p : ℝ) : ℂ) * I := by
          dsimp [b]; push_cast; ring
        rw [hb, Complex.sin]
        have h2i : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
        rw [show -(((Real.pi * (j.val - i.val : ℕ) / p : ℝ) : ℂ) * I) =
          -((Real.pi * (j.val - i.val : ℕ) / p : ℝ) : ℂ) * I by ring]
        field_simp [h2i]
        rw [Complex.I_sq]
        ring
      rw [hsin]
      push_cast
      ring
    have hprod : M.det =
        (∏ i : Fin p, ∏ j ∈ Ioi i, (I * Complex.exp (Real.pi * I * (j.val + i.val : ℕ) / p))) *
        (((∏ i : Fin p, ∏ j ∈ Ioi i, (2 * Real.sin (Real.pi * (j.val - i.val : ℕ) / p))) : ℝ) : ℂ) := by
      rw [hdv, Complex.ofReal_prod]
      simp_rw [Complex.ofReal_prod]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => hfactor i j (Finset.mem_Ioi.mp hj)
    have hc_pos : 0 < ∏ i : Fin p, ∏ j ∈ Ioi i,
        (2 * Real.sin (Real.pi * (j.val - i.val : ℕ) / p)) := by
      refine Finset.prod_pos fun i _ => Finset.prod_pos fun j hj => ?_
      have hij : i < j := Finset.mem_Ioi.mp hj
      have hlt : i.val < j.val := hij
      have hjlt : j.val < p := j.isLt
      have h0 : 0 < Real.pi * (j.val - i.val : ℕ) / p := by
        have hdiff : (0 : ℝ) < (j.val - i.val : ℕ) := by exact_mod_cast Nat.sub_pos_of_lt hlt
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
        positivity
      have hpi : Real.pi * (j.val - i.val : ℕ) / p < Real.pi := by
        have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
        rw [div_lt_iff₀ hpR]
        have hdiff : ((j.val - i.val : ℕ) : ℝ) < p := by exact_mod_cast (show j.val - i.val < p by omega)
        nlinarith [Real.pi_pos]
      exact mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi h0 hpi)
    have hcard_pairs : ∑ i : Fin p, (Ioi i).card = p * (p - 1) / 2 := by
      have h1 : ∀ i : Fin p, (Ioi i).card = p - 1 - i.val := fun i => by
        have hflt : Ioi i = Finset.univ.filter (fun j : Fin p => i.val < j.val) := by
          ext j
          simp only [mem_Ioi, mem_filter, mem_univ, true_and]
          rfl
        rw [hflt]
        have hbij : (Finset.univ.filter (fun j : Fin p => i.val < j.val)).card =
            (Ioo i.val p).card := by
          refine Finset.card_nbij (fun j => j.val) ?_ ?_ ?_
          · intro j hj
            simp only [mem_coe, mem_filter, mem_univ, true_and] at hj
            exact mem_coe.mpr (mem_Ioo.mpr ⟨hj, j.isLt⟩)
          · intro a _ b _ h; exact Fin.ext h
          · intro k hk
            simp only [mem_coe, mem_Ioo] at hk
            exact ⟨⟨k, hk.2⟩, mem_coe.mpr (mem_filter.mpr ⟨mem_univ _, hk.1⟩), rfl⟩
        rw [hbij, Nat.card_Ioo]
        omega
      rw [Finset.sum_congr rfl (fun i _ => h1 i),
        Fin.sum_univ_eq_sum_range (fun i => p - 1 - i)]
      have hrev : ∑ i ∈ range p, (p - 1 - i) = ∑ i ∈ range p, i := by
        refine Finset.sum_nbij (fun i => p - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_range] at hi ⊢; omega
        · intro a ha b hb h; simp only [mem_coe, mem_range] at ha hb; dsimp only at h; omega
        · intro b hb; simp only [mem_coe, mem_range] at hb
          exact ⟨p - 1 - b, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
        · intro i _; rfl
      rw [hrev, Finset.sum_range_id]
    have hsum_pairs : ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) = (p - 1) * (p * (p - 1) / 2) := by
      have hdouble : 2 * ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) =
          ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val) := by
        have hsplit : ∀ i : Fin p,
            ∑ j ∈ Finset.univ.erase i, (j.val + i.val) =
              (∑ j ∈ Ioi i, (j.val + i.val)) + ∑ j ∈ Iio i, (j.val + i.val) := by
          intro i
          have hunion : Finset.univ.erase i = Ioi i ∪ Iio i := by
            ext j
            simp only [mem_erase, mem_univ, and_true, mem_union, mem_Ioi, mem_Iio]
            exact ne_iff_gt_or_lt
          have hdisj : Disjoint (Ioi i) (Iio i) := by
            rw [Finset.disjoint_left]
            intro j hj1 hj2
            simp only [mem_Ioi, mem_Iio] at hj1 hj2
            exact lt_asymm hj1 hj2
          rw [hunion, Finset.sum_union hdisj]
        have hsym : ∑ i : Fin p, ∑ j ∈ Iio i, (j.val + i.val) =
            ∑ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) := by
          have hIio : ∀ i : Fin p, ∑ j ∈ Iio i, (j.val + i.val) =
              ∑ j : Fin p, if j < i then j.val + i.val else 0 := fun i => by
            rw [← Finset.sum_filter]
            congr 1; ext j; simp
          have hIoi : ∀ i : Fin p, ∑ j ∈ Ioi i, (j.val + i.val) =
              ∑ j : Fin p, if i < j then j.val + i.val else 0 := fun i => by
            rw [← Finset.sum_filter]
            congr 1; ext j; simp
          simp_rw [hIio, hIoi]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          by_cases h : i < j <;> simp [h, add_comm]
        rw [Finset.sum_congr rfl (fun i _ => hsplit i), Finset.sum_add_distrib, hsym, two_mul]
      have hrhs : ∑ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val) =
          2 * ((p - 1) * ∑ i : Fin p, i.val) := by
        have h1 : ∀ i : Fin p, ∑ j ∈ Finset.univ.erase i, (j.val + i.val) =
            ((∑ j : Fin p, j.val) - i.val) + (p - 1) * i.val := by
          intro i
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (mem_univ i),
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
          congr 1
          have hadd := Finset.add_sum_erase Finset.univ (fun j : Fin p => j.val) (mem_univ i)
          omega
        have h2 : ∑ i : Fin p, (((∑ j : Fin p, j.val) - i.val) + (p - 1) * i.val) =
            ((∑ i : Fin p, (∑ j : Fin p, j.val)) - (∑ i : Fin p, i.val)) +
            (p - 1) * ∑ i : Fin p, i.val := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          have hle : ∀ i : Fin p, i.val ≤ ∑ j : Fin p, j.val := fun i =>
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)
          zify [hle, Finset.sum_le_sum (fun i _ => hle i)]
          rw [Finset.sum_sub_distrib]
        rw [Finset.sum_congr rfl (fun i _ => h1 i), h2, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
        set T := ∑ i : Fin p, i.val
        have : p * T - T = (p - 1) * T := by
          cases p with
          | zero => simp
          | succ k => simp [Nat.succ_mul]
        rw [this, two_mul]
      have hT : ∑ i : Fin p, i.val = p * (p - 1) / 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun i => i), Finset.sum_range_id]
      rw [hT] at hrhs
      omega
    have hphase : ∏ i : Fin p, ∏ j ∈ Ioi i,
        (I * Complex.exp (Real.pi * I * (j.val + i.val : ℕ) / p)) = I := by
      simp_rw [Finset.prod_mul_distrib, Finset.prod_const, ← Complex.exp_sum]
      rw [Finset.prod_pow_eq_pow_sum, hcard_pairs]
      have hsumC : ∑ i : Fin p, ∑ j ∈ Ioi i, (Real.pi * I * ((j.val + i.val : ℕ) : ℂ) / p) =
          Real.pi * I * (((p - 1) * (p * (p - 1) / 2) : ℕ) : ℂ) / p := by
        calc
          ∑ i : Fin p, ∑ j ∈ Ioi i, (Real.pi * I * ((j.val + i.val : ℕ) : ℂ) / p)
              = ∑ i : Fin p, ∑ j ∈ Ioi i, (Real.pi * I / p) * ((j.val + i.val : ℕ) : ℂ) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          _ = (Real.pi * I / p) * ∑ i : Fin p, ∑ j ∈ Ioi i, ((j.val + i.val : ℕ) : ℂ) := by
            simp_rw [← Finset.mul_sum]
          _ = Real.pi * I * (((p - 1) * (p * (p - 1) / 2) : ℕ) : ℂ) / p := by
            have hcast : ∑ i : Fin p, ∑ j ∈ Ioi i, ((j.val + i.val : ℕ) : ℂ) =
                (((p - 1) * (p * (p - 1) / 2) : ℕ) : ℂ) := by
              exact_mod_cast hsum_pairs
            rw [hcast]
            ring
      rw [hsumC]
      obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 8 * k + 7 := ⟨p / 8, by omega⟩
      have hp_half : p * (p - 1) / 2 = p * (4 * k + 3) := by
        rw [show p - 1 = 2 * (4 * k + 3) by omega,
          show p * (2 * (4 * k + 3)) = (p * (4 * k + 3)) * 2 by ring,
          Nat.mul_div_cancel _ (by decide : 0 < 2)]
      have hexp1 : Complex.exp (Real.pi * I * (((p - 1) * (p * (p - 1) / 2) : ℕ) : ℂ) / p) = 1 := by
        have hdiv : (p - 1) * (p * (p - 1) / 2) = p * (2 * ((4 * k + 3) ^ 2)) := by
          rw [hp_half, show p - 1 = 2 * (4 * k + 3) by omega]
          ring
        rw [hdiv]
        push_cast
        have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
        rw [show (Real.pi : ℂ) * I * ((p : ℂ) * (2 * ((4 * (k : ℂ) + 3) ^ 2))) / (p : ℂ) =
          (((4 * k + 3) ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I) by
          field_simp [hp0]; push_cast; ring]
        exact Complex.exp_nat_mul_two_pi_mul_I _
      have hi1 : I ^ (p * (p - 1) / 2) = I := by
        have hmod : p * (p - 1) / 2 = 4 * (8 * k ^ 2 + 13 * k + 5) + 1 := by
          rw [hp_half, hk]; ring
        rw [hmod, pow_add, pow_mul, show I ^ 4 = 1 by norm_num [pow_succ, Complex.I_sq],
          one_pow, one_mul, pow_one]
      rw [hi1, hexp1, mul_one]
    rw [hprod, hphase]
    exact ⟨_, hc_pos, rfl⟩
  obtain ⟨m, hm_sum, hm_tr, hm_tr2, hm_det⟩ := det_and_trace_of_pow_four_eq_one A hA4
  rw [hA2, hP_trace] at hm_tr2
  have htr2_re := congrArg Complex.re hm_tr2
  simp only [Complex.one_re, Complex.sub_re, Complex.add_re, Complex.natCast_re] at htr2_re
  have h01 : m 0 + m 1 = (p + 1) / 2 := by
    have : (m 0 : ℝ) + m 1 - (m 2 + m 3) = 1 := htr2_re.symm
    have hsumR : (m 0 : ℝ) + m 1 + (m 2 + m 3) = p := by
      have : m 0 + m 1 + (m 2 + m 3) = p := by
        rw [Fin.sum_univ_four] at hm_sum; omega
      exact_mod_cast this
    have h2 : (m 0 + m 1 : ℕ) * 2 = p + 1 := by
      have : ((m 0 + m 1 : ℕ) : ℝ) * 2 = (p : ℝ) + 1 := by push_cast; linarith
      exact_mod_cast this
    omega
  have h23 : m 2 + m 3 = (p - 1) / 2 := by
    rw [Fin.sum_univ_four] at hm_sum; omega
  obtain ⟨c, hc_pos, hMc⟩ := hM_det_form
  have hAdet_pos : ∃ d : ℝ, 0 < d ∧ A.det = I * (d : ℂ) := by
    dsimp [A]
    rw [Matrix.det_smul, Fintype.card_fin, hMc]
    refine ⟨(Real.sqrt p)⁻¹ ^ p * c, by positivity, ?_⟩
    push_cast
    ring
  rcases hpm with hpos | hneg
  · exact hpos
  · exfalso
    rw [hneg] at hA_trace
    have htr_val : A.trace = -I := by
      rw [hA_trace]
      field_simp [hs_ne]
    rw [htr_val] at hm_tr
    have hre := congrArg Complex.re hm_tr
    have him := congrArg Complex.im hm_tr
    simp only [Complex.neg_re, Complex.I_re, neg_zero, Complex.add_re, Complex.sub_re,
      Complex.natCast_re, Complex.mul_re, Complex.sub_im, Complex.natCast_im, sub_self,
      mul_zero, zero_mul, add_zero] at hre
    simp only [Complex.neg_im, Complex.I_im, Complex.add_im, Complex.sub_im, Complex.natCast_im,
      sub_self, Complex.mul_im, Complex.I_re, Complex.sub_re, Complex.natCast_re, one_mul,
      zero_mul, zero_add] at him
    obtain ⟨k, hk⟩ : ∃ k : ℕ, p = 8 * k + 7 := ⟨p / 8, by omega⟩
    have hm1 : m 1 = 2 * k + 2 := by
      have : (m 0 : ℝ) = m 1 := by linarith
      have : m 0 = m 1 := by exact_mod_cast this
      omega
    have hm23_diff : m 3 = m 2 + 1 := by
      have : (m 3 : ℝ) = m 2 + 1 := by linarith
      exact_mod_cast this
    have hm2 : m 2 = 2 * k + 1 := by omega
    have hm3 : m 3 = 2 * k + 2 := by omega
    rw [hm1, hm2, hm3] at hm_det
    have hAdet_neg : A.det = -I := by
      rw [hm_det, one_pow, one_mul]
      have h1 : (-1 : ℂ) ^ (2 * k + 2) = 1 := by
        rw [show 2 * k + 2 = 2 * (k + 1) by ring, pow_mul, neg_one_sq, one_pow]
      have h2 : I ^ (2 * k + 1) * (-I) ^ (2 * k + 2) = -I := by
        rw [show (-I : ℂ) ^ (2 * k + 2) = (-1 : ℂ) ^ (2 * k + 2) * I ^ (2 * k + 2) by
          rw [← mul_pow, neg_one_mul], h1, one_mul, ← pow_add,
          show 2 * k + 1 + (2 * k + 2) = 4 * k + 3 by ring, pow_add, pow_mul,
          show I ^ 4 = 1 by norm_num [pow_succ, Complex.I_sq], one_pow, one_mul,
          show I ^ 3 = -I by norm_num [pow_succ, Complex.I_sq]]
      rw [h1, one_mul, h2]
    obtain ⟨d, hd_pos, hAd⟩ := hAdet_pos
    rw [hAdet_neg] at hAd
    have him' := congrArg Complex.im hAd
    simp only [Complex.neg_im, Complex.I_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, one_mul, zero_add] at him'
    linarith

/-! ## Section 3: Analytic evaluation of L(1, χ) via Fourier series of (π - θ) / 2 -/

/-- Bounded geometric partial sums for `‖z‖ = 1`, `z ≠ 1`. -/
private lemma norm_sum_geom_le {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, z ^ n‖ ≤ 2 / ‖1 - z‖ := by
  have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr hzne.symm
  have hsum : ∑ n ∈ Icc 1 N, z ^ n = (z - z ^ (N + 1)) / (1 - z) := by
    have hmul : (1 - z) * ∑ n ∈ Icc 1 N, z ^ n = z - z ^ (N + 1) := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [Finset.sum_insert (by simp), mul_add, ih]
        ring
    exact eq_div_of_mul_eq h1z (by rw [mul_comm]; exact hmul)
  rw [hsum, norm_div]
  gcongr
  calc
    ‖z - z ^ (N + 1)‖ ≤ ‖z‖ + ‖z ^ (N + 1)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, hz1, one_pow]; norm_num

/-- Summation by parts for partial sums `∑_{n=1}^N z^n / n` (`‖z‖ = 1, z ≠ 1`) gives convergence
to `-Complex.log (1 - z)` via Abel's theorem, provided `(1 - z) ∈ Complex.slitPlane`. -/
private lemma tendsto_sum_pow_div_nat {z : ℂ} (hz1 : ‖z‖ = 1) (hzne : z ≠ 1)
    (hslit : 1 - z ∈ Complex.slitPlane) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, z ^ n / (n : ℂ)) atTop (nhds (-Complex.log (1 - z))) := by
  let S : ℕ → ℂ := fun N => ∑ n ∈ Icc 1 N, z ^ n / (n : ℂ)
  let s : ℕ → ℂ := fun N => ∑ n ∈ Icc 1 N, z ^ n
  let C : ℝ := 2 / ‖1 - z‖
  have hC_nn : 0 ≤ C := by positivity
  have hs_bd : ∀ N, ‖s N‖ ≤ C := norm_sum_geom_le hz1 hzne
  have hs_step : ∀ k : ℕ, s (k + 1) - s k = z ^ (k + 1) := fun k => by
    dsimp [s]
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    ring
  have hS_step : ∀ k : ℕ, S (k + 1) - S k = z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := fun k => by
    dsimp [S]
    rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by
      ext x; simp only [mem_Icc, mem_insert]; omega]
    rw [Finset.sum_insert (by simp)]
    ring
  have hS_diff : ∀ M N : ℕ, 1 ≤ M → M ≤ N →
      ‖S N - S M‖ ≤ 2 * C / (M : ℝ) := by
    intro M N hM hMN
    have htele : ∑ n ∈ Ico M N, (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) =
        1 / (M : ℝ) - 1 / (N : ℝ) := by
      induction N, hMN using Nat.le_induction with
      | base => simp
      | succ k hMk ih =>
        have hI : Ico M (k + 1) = insert k (Ico M k) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp), ih]
        ring
    have hpart : S N - S M = s N / (N : ℂ) - s M / (M : ℂ) +
        ∑ n ∈ Ico M N, s n * (1 / (n : ℂ) - 1 / ((n + 1 : ℕ) : ℂ)) := by
      clear htele
      induction N, hMN using Nat.le_induction with
      | base => simp
      | succ k hMk ih =>
        have hI : Ico M (k + 1) = insert k (Ico M k) := by
          ext x; simp only [mem_Ico, mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hstep := hS_step k
        have hsp := hs_step k
        have hSN : S (k + 1) - S M = (S k - S M) + z ^ (k + 1) / ((k + 1 : ℕ) : ℂ) := by
          linear_combination hstep
        rw [hSN, ih, ← hsp]
        ring
    rw [hpart]
    have hsum_norm : ‖∑ n ∈ Ico M N, s n * (1 / (n : ℂ) - 1 / ((n + 1 : ℕ) : ℂ))‖ ≤
        C * (1 / (M : ℝ) - 1 / (N : ℝ)) := by
      calc
        ‖∑ n ∈ Ico M N, s n * (1 / (n : ℂ) - 1 / ((n + 1 : ℕ) : ℂ))‖
            ≤ ∑ n ∈ Ico M N, ‖s n * (1 / (n : ℂ) - 1 / ((n + 1 : ℕ) : ℂ))‖ :=
              norm_sum_le _ _
        _ ≤ ∑ n ∈ Ico M N, C * (1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          rw [mem_Ico] at hn
          rw [norm_mul]
          have hdiff : (1 / (n : ℂ) - 1 / ((n + 1 : ℕ) : ℂ)) =
              ((1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) := by push_cast; rfl
          have hpos : 0 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
            have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
            have hle : (n : ℝ) ≤ (n + 1 : ℕ) := by exact_mod_cast Nat.le_succ n
            have := one_div_le_one_div_of_le hn0 hle
            linarith
          rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hpos]
          exact mul_le_mul_of_nonneg_right (hs_bd n) hpos
        _ = C * (1 / (M : ℝ) - 1 / (N : ℝ)) := by rw [← Finset.mul_sum, htele]
    have hM0 : (0 : ℝ) < M := by exact_mod_cast (show 0 < M by omega)
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    calc
      ‖s N / (N : ℂ) - s M / (M : ℂ) +
          ∑ n ∈ Ico M N, s n * (1 / (n : ℂ) - 1 / ((n + 1 : ℕ) : ℂ))‖
          ≤ ‖s N / (N : ℂ) - s M / (M : ℂ)‖ +
            ‖∑ n ∈ Ico M N, s n * (1 / (n : ℂ) - 1 / ((n + 1 : ℕ) : ℂ))‖ := norm_add_le _ _
      _ ≤ (‖s N / (N : ℂ)‖ + ‖s M / (M : ℂ)‖) + C * (1 / (M : ℝ) - 1 / (N : ℝ)) := by
        gcongr; exact norm_sub_le _ _
      _ ≤ (C / (N : ℝ) + C / (M : ℝ)) + C * (1 / (M : ℝ) - 1 / (N : ℝ)) := by
        rw [norm_div, norm_div, Complex.norm_natCast, Complex.norm_natCast]
        gcongr
        · exact hs_bd N
        · exact hs_bd M
      _ = 2 * C / (M : ℝ) := by ring
  have hCauchy : CauchySeq S := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (4 * C / ε)
    refine ⟨max M 1, fun m hm n hn => ?_⟩
    rw [dist_eq_norm]
    have hm1 : 1 ≤ max M 1 := le_max_right _ _
    have hMpos : (0 : ℝ) < (max M 1 : ℕ) := by exact_mod_cast (show 0 < max M 1 by omega)
    have hMgt : 4 * C / ε < (max M 1 : ℕ) := lt_of_lt_of_le hM (by exact_mod_cast le_max_left M 1)
    have hbd1 : ‖S m - S (max M 1)‖ ≤ 2 * C / (max M 1 : ℕ) := hS_diff _ _ hm1 hm
    have hbd2 : ‖S n - S (max M 1)‖ ≤ 2 * C / (max M 1 : ℕ) := hS_diff _ _ hm1 hn
    have htri : ‖S m - S n‖ ≤ ‖S m - S (max M 1)‖ + ‖S n - S (max M 1)‖ := by
      have : S m - S n = (S m - S (max M 1)) - (S n - S (max M 1)) := by ring
      rw [this]; exact norm_sub_le _ _
    have hlt : 4 * C / (max M 1 : ℕ) < ε := by
      rw [div_lt_iff₀ hMpos]
      rw [div_lt_iff₀ hε] at hMgt
      linarith
    have h2 : 2 * C / ((max M 1 : ℕ) : ℝ) + 2 * C / ((max M 1 : ℕ) : ℝ) =
        4 * C / ((max M 1 : ℕ) : ℝ) := by ring
    linarith
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hCauchy
  let rad : ℕ → ℝ := fun k => 1 - 1 / ((k + 2 : ℕ) : ℝ)
  have hrad_pos : ∀ k, 0 < rad k := fun k => by
    dsimp [rad]
    have hk : (2 : ℝ) ≤ (k + 2 : ℕ) := by exact_mod_cast (show 2 ≤ k + 2 by omega)
    have : 1 / ((k + 2 : ℕ) : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by positivity) hk
    linarith
  have hrad_lt1 : ∀ k, rad k < 1 := fun k => by
    dsimp [rad]
    have hk : (0 : ℝ) < (k + 2 : ℕ) := by positivity
    linarith [one_div_pos.mpr hk]
  have hrad_tendsto : Tendsto rad atTop (nhds 1) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) atTop (nhds 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine this.congr fun k => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      ring_nf
    simpa [rad] using tendsto_const_nhds.sub h0
  have hlog_val : ∀ k : ℕ,
      Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, ((rad k : ℂ) * z) ^ n / (n : ℂ))
        atTop (nhds (-Complex.log (1 - (rad k : ℂ) * z))) := by
    intro k
    have hnorm : ‖-((rad k : ℂ) * z)‖ < 1 := by
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hrad_pos k).le, hz1, mul_one]
      exact hrad_lt1 k
    have hsum := (Complex.hasSum_taylorSeries_log hnorm).neg
    have htend := hsum.tendsto_sum_nat
    have htend' := htend.comp (tendsto_add_atTop_nat 1)
    have hsub : 1 + -((rad k : ℂ) * z) = 1 - (rad k : ℂ) * z := by ring
    rw [hsub] at htend'
    refine htend'.congr' ?_
    filter_upwards with N
    simp only [Function.comp_apply]
    rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos N)]
    simp only [Nat.cast_zero, div_zero, neg_zero, zero_add]
    have hIco : Ico 1 (N + 1) = Icc 1 N := by
      ext x; simp only [mem_Ico, mem_Icc]; omega
    rw [hIco]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hneg : (-((rad k : ℂ) * z)) ^ n = (-1 : ℂ) ^ n * ((rad k : ℂ) * z) ^ n := by
      rw [← mul_pow, neg_one_mul]
    rw [hneg]
    have hsign : -((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n) = 1 := by
      rw [← pow_add, show n + 1 + n = 2 * n + 1 by ring, pow_succ, pow_mul, neg_one_sq,
        one_pow, one_mul, neg_neg]
    calc
      -((-1 : ℂ) ^ (n + 1) * ((-1 : ℂ) ^ n * ((rad k : ℂ) * z) ^ n) / (n : ℂ))
          = (-((-1 : ℂ) ^ (n + 1) * (-1 : ℂ) ^ n)) * (((rad k : ℂ) * z) ^ n / (n : ℂ)) := by ring
      _ = ((rad k : ℂ) * z) ^ n / (n : ℂ) := by rw [hsign, one_mul]
  have hS_bounded : ∃ B : ℝ, 0 ≤ B ∧ ∀ n, ‖S n‖ ≤ B := by
    refine ⟨‖S 0‖ + ‖S 1‖ + 2 * C, by positivity, fun n => ?_⟩
    rcases eq_or_ne n 0 with rfl | hn
    · linarith [norm_nonneg (S 1)]
    · have hbd := hS_diff 1 n (by omega) (by omega)
      simp only [Nat.cast_one, div_one] at hbd
      have htri : ‖S n‖ ≤ ‖S n - S 1‖ + ‖S 1‖ := by
        have := norm_add_le (S n - S 1) (S 1)
        simpa using this
      linarith [norm_nonneg (S 0)]
  obtain ⟨B, hB_nn, hB⟩ := hS_bounded
  have habel_eq : ∀ k : ℕ,
      -Complex.log (1 - (rad k : ℂ) * z) - (rad k : ℂ) * L =
        ∑' n : ℕ, (1 - (rad k : ℂ)) * (rad k : ℂ) ^ (n + 1) * (S (n + 1) - L) := by
    intro k
    set r : ℝ := rad k
    have hr0 : 0 < r := hrad_pos k
    have hr1 : r < 1 := hrad_lt1 k
    have hsum_part : ∀ N : ℕ,
        ∑ n ∈ Icc 1 N, ((r : ℂ) * z) ^ n / (n : ℂ) =
          (r : ℂ) ^ N * S N +
          (1 - (r : ℂ)) * ∑ n ∈ Icc 1 (N - 1), (r : ℂ) ^ n * S n := by
      intro N
      induction N with
      | zero => simp [S]
      | succ N ih =>
        rw [show Icc 1 (N + 1) = insert (N + 1) (Icc 1 N) by
          ext x; simp only [mem_Icc, mem_insert]; omega]
        rw [Finset.sum_insert (by simp), ih]
        rcases eq_or_ne N 0 with rfl | hN
        · simp [S]
        · have hI : Icc 1 N = insert N (Icc 1 (N - 1)) := by
            ext x; simp only [mem_Icc, mem_insert]; omega
          rw [Nat.add_sub_cancel, hI, Finset.sum_insert (by simp; omega)]
          have hstep := hS_step N
          have : ((r : ℂ) * z) ^ (N + 1) / ((N + 1 : ℕ) : ℂ) =
              (r : ℂ) ^ (N + 1) * (S (N + 1) - S N) := by
            rw [hstep, mul_pow, mul_div_assoc]
          rw [this]
          ring
    have hsumm_S : Summable (fun n : ℕ => (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * S (n + 1)) := by
      have hg : Summable (fun n : ℕ => (1 - r) * B * r ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_left ((1 - r) * B) |>.congr
          fun n => by rw [← pow_succ']
      refine Summable.of_norm_bounded hg fun n => ?_
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real,
        show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr0.le]
      calc
        (1 - r) * r ^ (n + 1) * ‖S (n + 1)‖ ≤ (1 - r) * r ^ (n + 1) * B := by
          gcongr; exact hB (n + 1)
        _ = (1 - r) * B * r ^ (n + 1) := by ring
    have hsumm_L : Summable (fun n : ℕ => (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * L) := by
      have hg := summable_geometric_of_norm_lt_one (x := (r : ℂ)) (by
        rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)
      exact ((hg.mul_left (r : ℂ)).mul_left (1 - (r : ℂ))).mul_right L |>.congr fun n => by
        rw [← pow_succ']
    have htsum_L : ∑' n : ℕ, (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * L = (r : ℂ) * L := by
      have hrew : (fun n : ℕ => (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * L) =
          fun n => ((1 - (r : ℂ)) * (r : ℂ) * L) * (r : ℂ) ^ n := funext fun n => by
        rw [pow_succ']; ring
      rw [hrew, tsum_mul_left, tsum_geometric_of_norm_lt_one (by
        rw [Complex.norm_real, Real.norm_of_nonneg hr0.le]; exact hr1)]
      have h1r : 1 - (r : ℂ) ≠ 0 := by
        intro h
        have : (1 - r : ℝ) = 0 := by exact_mod_cast h
        linarith
      field_simp [h1r]
    have htsum_S : ∑' n : ℕ, (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * S (n + 1) =
        -Complex.log (1 - (r : ℂ) * z) := by
      have hlim1 := hlog_val k
      have hlim2 : Tendsto (fun N : ℕ => (r : ℂ) ^ N * S N +
          (1 - (r : ℂ)) * ∑ n ∈ Icc 1 (N - 1), (r : ℂ) ^ n * S n)
          atTop (nhds (0 + ∑' n : ℕ, (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * S (n + 1))) := by
        refine Tendsto.add ?_ ?_
        · rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun _ => norm_nonneg _) (fun N => ?_)
            ((tendsto_pow_atTop_nhds_zero_of_lt_one hr0.le hr1).mul_const B |>.trans (by simp))
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
          gcongr
          exact hB N
        · have hts := hsumm_S.hasSum.tendsto_sum_nat
          have hts' := hts.comp (tendsto_sub_atTop_nat 1)
          refine hts'.congr' ?_
          filter_upwards [eventually_ge_atTop 1] with N hN
          simp only [Function.comp_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_nbij (fun n => n + 1) ?_ ?_ ?_ ?_
          · intro n hn
            simp only [mem_range, mem_Icc] at hn ⊢
            omega
          · intro a _ b _ h; dsimp only at h; omega
          · intro m hm
            simp only [mem_coe, mem_Icc] at hm
            exact ⟨m - 1, mem_coe.mpr (mem_range.mpr (by omega)), by dsimp only; omega⟩
          · intro n _; ring
      rw [zero_add] at hlim2
      exact (tendsto_nhds_unique hlim1 (hlim2.congr fun N => (hsum_part N).symm)).symm
    have hsub_eq : (fun n : ℕ => (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * (S (n + 1) - L)) =
        fun n => (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * S (n + 1) -
          (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * L := funext fun n => by ring
    rw [hsub_eq, hsumm_S.tsum_sub hsumm_L, htsum_S, htsum_L]
  have habel_lim : Tendsto (fun k : ℕ => -Complex.log (1 - (rad k : ℂ) * z)) atTop (nhds L) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_atTop] at hL
    obtain ⟨M, hM⟩ := hL (ε / 3) (by positivity)
    let K : ℝ := ∑ n ∈ range M, ‖S (n + 1) - L‖
    have hK_nn : 0 ≤ K := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have h1m : Tendsto (fun k : ℕ => (1 - rad k) * (K + ‖L‖)) atTop (nhds 0) := by
      have := ((tendsto_const_nhds (x := (1 : ℝ))).sub hrad_tendsto).mul_const (K + ‖L‖)
      simpa using this
    rw [Metric.tendsto_atTop] at h1m
    obtain ⟨N0, hN0⟩ := h1m (ε / 3) (by positivity)
    refine ⟨N0, fun k hk => ?_⟩
    rw [dist_eq_norm]
    set r : ℝ := rad k
    have hr0 : 0 < r := hrad_pos k
    have hr1 : r < 1 := hrad_lt1 k
    have hsmall : (1 - r) * (K + ‖L‖) < ε / 3 := by
      have h := hN0 k hk
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by linarith) (by positivity))] at h
      exact h
    have hdecomp : -Complex.log (1 - (r : ℂ) * z) - L =
        (-Complex.log (1 - (r : ℂ) * z) - (r : ℂ) * L) - (1 - (r : ℂ)) * L := by ring
    rw [hdecomp]
    have htail_bd : ‖-Complex.log (1 - (r : ℂ) * z) - (r : ℂ) * L‖ ≤ (1 - r) * K + ε / 3 := by
      rw [habel_eq k]
      have hg_dom : Summable (fun n : ℕ => (1 - r) * (B + ‖L‖) * r ^ (n + 1)) :=
        ((summable_geometric_of_lt_one hr0.le hr1).mul_left r).mul_left
          ((1 - r) * (B + ‖L‖)) |>.congr fun n => by rw [← pow_succ']
      have hsumm : Summable (fun n : ℕ => ‖(1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * (S (n + 1) - L)‖) := by
        refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_) hg_dom
        rw [norm_mul, norm_mul, norm_pow,
          show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr0.le]
        have htri : ‖S (n + 1) - L‖ ≤ B + ‖L‖ := (norm_sub_le _ _).trans (by gcongr; exact hB (n + 1))
        calc
          (1 - r) * r ^ (n + 1) * ‖S (n + 1) - L‖ ≤ (1 - r) * r ^ (n + 1) * (B + ‖L‖) := by gcongr
          _ = (1 - r) * (B + ‖L‖) * r ^ (n + 1) := by ring
      calc
        ‖∑' n : ℕ, (1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * (S (n + 1) - L)‖
            ≤ ∑' n : ℕ, ‖(1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * (S (n + 1) - L)‖ :=
              norm_tsum_le_tsum_norm hsumm
        _ = (∑ n ∈ range M, ‖(1 - (r : ℂ)) * (r : ℂ) ^ (n + 1) * (S (n + 1) - L)‖) +
            ∑' n : ℕ, ‖(1 - (r : ℂ)) * (r : ℂ) ^ (n + M + 1) * (S (n + M + 1) - L)‖ := by
          rw [← hsumm.sum_add_tsum_nat_add M]
        _ ≤ (1 - r) * K + ε / 3 := by
          gcongr
          · rw [show (1 - r) * K = ∑ n ∈ range M, (1 - r) * ‖S (n + 1) - L‖ by
              rw [← Finset.mul_sum]]
            refine Finset.sum_le_sum fun n _ => ?_
            rw [norm_mul, norm_mul, norm_pow,
              show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
              Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr0.le]
            have hrpow : r ^ (n + 1) ≤ 1 := pow_le_one₀ hr0.le hr1.le
            calc
              (1 - r) * r ^ (n + 1) * ‖S (n + 1) - L‖ ≤ (1 - r) * 1 * ‖S (n + 1) - L‖ := by gcongr
              _ = (1 - r) * ‖S (n + 1) - L‖ := by ring
          · have htsum_le : ∑' n : ℕ, ‖(1 - (r : ℂ)) * (r : ℂ) ^ (n + M + 1) * (S (n + M + 1) - L)‖ ≤
                ∑' n : ℕ, (1 - r) * (ε / 3) * r ^ n := by
              refine Summable.tsum_le_tsum (fun n => ?_)
                ((summable_nat_add_iff M).mpr hsumm)
                ((summable_geometric_of_lt_one hr0.le hr1).mul_left ((1 - r) * (ε / 3)))
              rw [norm_mul, norm_mul, norm_pow,
                show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
                Complex.norm_real, Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hr0.le]
              have hSn : ‖S (n + M + 1) - L‖ ≤ ε / 3 := by
                have := hM (n + M + 1) (by omega)
                rw [dist_eq_norm] at this
                exact this.le
              have hrp : r ^ (n + M + 1) ≤ r ^ n := by
                rw [show n + M + 1 = n + (M + 1) by omega, pow_add]
                exact mul_le_of_le_one_right (pow_nonneg hr0.le n) (pow_le_one₀ hr0.le hr1.le)
              calc
                (1 - r) * r ^ (n + M + 1) * ‖S (n + M + 1) - L‖
                    ≤ (1 - r) * r ^ n * (ε / 3) := by gcongr
                _ = (1 - r) * (ε / 3) * r ^ n := by ring
            have hgeo : ∑' n : ℕ, (1 - r) * (ε / 3) * r ^ n = ε / 3 := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one hr0.le hr1]
              have h1r : 1 - r ≠ 0 := by linarith
              field_simp [h1r]
            linarith
    have hnorm_sub : ‖(1 - (r : ℂ)) * L‖ = (1 - r) * ‖L‖ := by
      rw [norm_mul, show 1 - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    calc
      ‖(-Complex.log (1 - (r : ℂ) * z) - (r : ℂ) * L) - (1 - (r : ℂ)) * L‖
          ≤ ‖-Complex.log (1 - (r : ℂ) * z) - (r : ℂ) * L‖ + ‖(1 - (r : ℂ)) * L‖ := norm_sub_le _ _
      _ ≤ ((1 - r) * K + ε / 3) + (1 - r) * ‖L‖ := by rw [hnorm_sub]; gcongr
      _ = (1 - r) * (K + ‖L‖) + ε / 3 := by ring
      _ < ε := by linarith
  have hlog_cont : Tendsto (fun k : ℕ => -Complex.log (1 - (rad k : ℂ) * z))
      atTop (nhds (-Complex.log (1 - z))) := by
    have h1 : Tendsto (fun k : ℕ => 1 - (rad k : ℂ) * z) atTop (nhds (1 - z)) := by
      simpa using tendsto_const_nhds.sub ((Complex.continuous_ofReal.tendsto 1 |>.comp hrad_tendsto).mul_const z)
    exact ((continuousAt_clog hslit).tendsto.comp h1).neg
  have hLeq : L = -Complex.log (1 - z) := tendsto_nhds_unique habel_lim hlog_cont
  rwa [← hLeq]

/-- Classical Fourier series `∑_{n=1}^∞ sin(n θ) / n = (π - θ) / 2` for `0 < θ < 2π`. -/
private lemma tendsto_sum_sin_div_nat {θ : ℝ} (h0 : 0 < θ) (h2pi : θ < 2 * Real.pi) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, Real.sin ((n : ℝ) * θ) / (n : ℝ))
      atTop (nhds ((Real.pi - θ) / 2)) := by
  let z : ℂ := Complex.exp ((θ : ℂ) * I)
  have hz1 : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hcos_lt : Real.cos θ < 1 := by
    have hle := Real.cos_le_one θ
    have hne : Real.cos θ ≠ 1 := by
      intro h
      rw [Real.cos_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have hpi : 0 < Real.pi := Real.pi_pos
      have hk_gt : (0 : ℝ) < (k : ℝ) := by nlinarith
      have hk_lt : (k : ℝ) < 1 := by nlinarith
      have : (0 : ℤ) < k := by exact_mod_cast hk_gt
      have : k < 1 := by exact_mod_cast hk_lt
      omega
    exact lt_of_le_of_ne hle hne
  have hre_pos : 0 < (1 - z).re := by
    simp only [z, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re]
    linarith
  have hzne : z ≠ 1 := by
    intro h
    rw [h, sub_self, Complex.zero_re] at hre_pos
    linarith
  have hslit : 1 - z ∈ Complex.slitPlane := Or.inl hre_pos
  have hC := tendsto_sum_pow_div_nat hz1 hzne hslit
  have him := Complex.continuous_im.tendsto _ |>.comp hC
  have harg : Complex.arg (1 - z) = (θ - Real.pi) / 2 := by
    have hsin_pos : 0 < 2 * Real.sin (θ / 2) :=
      mul_pos two_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
    have hfac : 1 - z = ((2 * Real.sin (θ / 2) : ℝ) : ℂ) *
        Complex.exp ((((θ - Real.pi) / 2 : ℝ) : ℂ) * I) := by
      dsimp [z]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        rw [show (θ - Real.pi) / 2 = θ / 2 - Real.pi / 2 by ring, Real.cos_sub_pi_div_two]
        have h2 := Real.cos_two_mul (θ / 2)
        have hsq := Real.sin_sq_add_cos_sq (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h2
        nlinarith
      · simp only [Complex.sub_im, Complex.one_im, zero_sub, Complex.exp_ofReal_mul_I_im,
          Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [show (θ - Real.pi) / 2 = θ / 2 - Real.pi / 2 by ring, Real.sin_sub_pi_div_two]
        have h2 := Real.sin_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h2
        linarith
    rw [hfac, Complex.arg_real_mul _ hsin_pos, Complex.arg_exp_mul_I]
    exact toIocMod_eq_self Real.two_pi_pos |>.mpr ⟨by linarith, by linarith⟩
  have hlim_val : (-Complex.log (1 - z)).im = (Real.pi - θ) / 2 := by
    rw [Complex.neg_im, Complex.log_im, harg]
    ring
  rw [hlim_val] at him
  refine him.congr fun N => ?_
  simp only [Function.comp_apply, Complex.im_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hpow : z ^ n = Complex.exp ((((n : ℝ) * θ : ℝ) : ℂ) * I) := by
    dsimp [z]
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hpow, show (n : ℂ) = ((n : ℝ) : ℂ) by simp, Complex.div_ofReal_im,
    Complex.exp_ofReal_mul_I_im]

/-- Analytic evaluation of `L(1, χ)` for prime `p ≡ 7 (mod 8)`. -/
private lemma tendsto_L_chi (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) :
    Tendsto (fun N : ℕ => ∑ n ∈ Icc 1 N, (chiZ p n : ℝ) / (n : ℝ))
      atTop (nhds ((Real.pi / Real.sqrt p) * (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℝ))) := by
  have hp_pos : 0 < p := hp.pos
  have hs_pos : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp_pos)
  have hchi_sin : ∀ n : ℕ, Real.sqrt p * (chiZ p n : ℝ) =
      ∑ a ∈ Ico 1 p, (chiZ p a : ℝ) * Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / p)) := by
    intro n
    have h1 := gaussS_mul_chiZ p hp hp8 n
    rw [gaussS_eq_I_mul_sqrt p hp hp8] at h1
    have h2 := congrArg Complex.im h1
    have hlhs : ((chiZ p n : ℂ) * (I * (Real.sqrt p : ℂ))).im = Real.sqrt p * (chiZ p n : ℝ) := by
      rw [show (chiZ p n : ℂ) * (I * (Real.sqrt p : ℂ)) =
        (((Real.sqrt p * (chiZ p n : ℝ) : ℝ) : ℂ)) * I by push_cast; ring]
      simp
    have hrhs : (∑ a ∈ range p, (chiZ p a : ℂ) * zeta p ^ (a * n)).im =
        ∑ a ∈ Ico 1 p, (chiZ p a : ℝ) * Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / p)) := by
      rw [← Finset.sum_erase_add _ _ (mem_range.mpr hp_pos), Nat.cast_zero, chiZ_zero p hp,
        Int.cast_zero, zero_mul, add_zero]
      have hIco : (range p).erase 0 = Ico 1 p := by
        ext x; simp only [mem_erase, mem_range, mem_Ico]; omega
      rw [hIco, Complex.im_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [zeta_pow, show 2 * (Real.pi : ℂ) * I * ((a * n : ℕ) : ℂ) / (p : ℂ) =
        ((((n : ℝ) * (2 * Real.pi * (a : ℝ) / p) : ℝ) : ℂ)) * I by push_cast; ring]
      rw [show (chiZ p a : ℂ) = ((chiZ p a : ℝ) : ℂ) by norm_cast, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.exp_ofReal_mul_I_im]
    linarith
  have hsum_eq : ∀ N : ℕ,
      Real.sqrt p * ∑ n ∈ Icc 1 N, (chiZ p n : ℝ) / (n : ℝ) =
        ∑ a ∈ Ico 1 p, (chiZ p a : ℝ) *
          ∑ n ∈ Icc 1 N, Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / p)) / (n : ℝ) := by
    intro N
    rw [Finset.mul_sum]
    calc
      ∑ n ∈ Icc 1 N, Real.sqrt p * ((chiZ p n : ℝ) / (n : ℝ))
          = ∑ n ∈ Icc 1 N, (∑ a ∈ Ico 1 p, (chiZ p a : ℝ) *
              Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / p))) / (n : ℝ) := by
        refine Finset.sum_congr rfl fun n _ => by rw [← mul_div_assoc, hchi_sin n]
      _ = ∑ n ∈ Icc 1 N, ∑ a ∈ Ico 1 p, (chiZ p a : ℝ) *
            (Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / p)) / (n : ℝ)) := by
        refine Finset.sum_congr rfl fun n _ => by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun a _ => by ring
      _ = ∑ a ∈ Ico 1 p, (chiZ p a : ℝ) *
            ∑ n ∈ Icc 1 N, Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / p)) / (n : ℝ) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum]
  have hlim_sum : Tendsto
      (fun N : ℕ => ∑ a ∈ Ico 1 p, (chiZ p a : ℝ) *
        ∑ n ∈ Icc 1 N, Real.sin ((n : ℝ) * (2 * Real.pi * (a : ℝ) / p)) / (n : ℝ))
      atTop (nhds (∑ a ∈ Ico 1 p, (chiZ p a : ℝ) * ((Real.pi - 2 * Real.pi * (a : ℝ) / p) / 2))) := by
    refine tendsto_finsetSum _ fun a ha => ?_
    rw [mem_Ico] at ha
    have ha0 : (0 : ℝ) < a := by exact_mod_cast ha.1
    have hap : (a : ℝ) < p := by exact_mod_cast ha.2
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp_pos
    have hθ0 : 0 < 2 * Real.pi * (a : ℝ) / p := by positivity
    have hθ2 : 2 * Real.pi * (a : ℝ) / p < 2 * Real.pi := by
      rw [div_lt_iff₀ hpR]
      nlinarith [Real.pi_pos]
    exact (tendsto_sum_sin_div_nat hθ0 hθ2).const_mul _
  have hval : ∑ a ∈ Ico 1 p, (chiZ p a : ℝ) * ((Real.pi - 2 * Real.pi * (a : ℝ) / p) / 2) =
      Real.pi * (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℝ) := by
    have hchi_sum0 : (∑ a ∈ Ico 1 p, (chiZ p a : ℝ)) = 0 := by
      have h0 : ∑ a ∈ range p, chiZ p a = 0 := sum_chiZ_range p hp hp8
      rw [← Finset.sum_erase_add _ _ (mem_range.mpr hp_pos), Nat.cast_zero, chiZ_zero p hp,
        add_zero] at h0
      have hIco : (range p).erase 0 = Ico 1 p := by
        ext x; simp only [mem_erase, mem_range, mem_Ico]; omega
      rw [hIco] at h0
      exact_mod_cast h0
    have hw : (∑ a ∈ Ico 1 p, (a : ℝ) * (chiZ p a : ℝ)) =
        -(p : ℝ) * (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℝ) := by
      have h := weighted_sum_chiZ p hp hp8
      exact_mod_cast h
    have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp_pos.ne'
    calc
      ∑ a ∈ Ico 1 p, (chiZ p a : ℝ) * ((Real.pi - 2 * Real.pi * (a : ℝ) / p) / 2)
          = (Real.pi / 2) * (∑ a ∈ Ico 1 p, (chiZ p a : ℝ)) -
            (Real.pi / p) * (∑ a ∈ Ico 1 p, (a : ℝ) * (chiZ p a : ℝ)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => by ring
      _ = Real.pi * (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℝ) := by
        rw [hchi_sum0, hw]
        field_simp [hpR]
        ring
  rw [hval] at hlim_sum
  have hdiv := hlim_sum.const_mul (Real.sqrt p)⁻¹
  rw [show (Real.sqrt p)⁻¹ * (Real.pi * (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℝ)) =
      (Real.pi / Real.sqrt p) * (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℝ) by ring] at hdiv
  refine hdiv.congr fun N => ?_
  rw [← hsum_eq N, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]

/-! ## Section 4: Reduced binary quadratic forms and `R(n) = 2 ∑_{d ∣ n} χ(d)` -/

private structure SL2Z where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  det : a * d - b * c = 1

private def SL2Z.one : SL2Z := ⟨1, 0, 0, 1, by norm_num⟩
private def SL2Z.negOne : SL2Z := ⟨-1, 0, 0, -1, by norm_num⟩
private def SL2Z.S : SL2Z := ⟨0, -1, 1, 0, by norm_num⟩
private def SL2Z.T (k : ℤ) : SL2Z := ⟨1, k, 0, 1, by ring⟩
private def SL2Z.inv (M : SL2Z) : SL2Z := ⟨M.d, -M.b, -M.c, M.a, by linear_combination M.det⟩
private def SL2Z.mul (M N : SL2Z) : SL2Z :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d, by
    have h1 := M.det
    have h2 := N.det
    calc
      (M.a * N.a + M.b * N.c) * (M.c * N.b + M.d * N.d) -
          (M.a * N.b + M.b * N.d) * (M.c * N.a + M.d * N.c)
          = (M.a * M.d - M.b * M.c) * (N.a * N.d - N.b * N.c) := by ring
      _ = 1 := by rw [h1, h2, one_mul]⟩

private def evalForm (f : ℤ × ℤ × ℤ) (x y : ℤ) : ℤ :=
  f.1 * x ^ 2 + f.2.1 * x * y + f.2.2 * y ^ 2

private def discForm (f : ℤ × ℤ × ℤ) : ℤ :=
  f.2.1 ^ 2 - 4 * f.1 * f.2.2

private def actForm (M : SL2Z) (f : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  (f.1 * M.a ^ 2 + f.2.1 * M.a * M.c + f.2.2 * M.c ^ 2,
   2 * f.1 * M.a * M.b + f.2.1 * (M.a * M.d + M.b * M.c) + 2 * f.2.2 * M.c * M.d,
   f.1 * M.b ^ 2 + f.2.1 * M.b * M.d + f.2.2 * M.d ^ 2)

private lemma actForm_disc (M : SL2Z) (f : ℤ × ℤ × ℤ) :
    discForm (actForm M f) = discForm f := by
  have hdet := M.det
  dsimp [discForm, actForm]
  calc
    (2 * f.1 * M.a * M.b + f.2.1 * (M.a * M.d + M.b * M.c) + 2 * f.2.2 * M.c * M.d) ^ 2 -
        4 * (f.1 * M.a ^ 2 + f.2.1 * M.a * M.c + f.2.2 * M.c ^ 2) *
          (f.1 * M.b ^ 2 + f.2.1 * M.b * M.d + f.2.2 * M.d ^ 2)
        = (M.a * M.d - M.b * M.c) ^ 2 * (f.2.1 ^ 2 - 4 * f.1 * f.2.2) := by ring
    _ = f.2.1 ^ 2 - 4 * f.1 * f.2.2 := by rw [hdet, one_pow, one_mul]

private lemma actForm_mul (M N : SL2Z) (f : ℤ × ℤ × ℤ) :
    actForm (M.mul N) f = actForm N (actForm M f) := by
  ext <;> dsimp [actForm, SL2Z.mul] <;> ring

private lemma actForm_one (f : ℤ × ℤ × ℤ) : actForm SL2Z.one f = f := by
  ext <;> dsimp [actForm, SL2Z.one] <;> ring

private lemma actForm_inv_left (M : SL2Z) (f : ℤ × ℤ × ℤ) :
    actForm M.inv (actForm M f) = f := by
  rw [← actForm_mul]
  have h1 : M.mul M.inv = SL2Z.one := by
    cases M with | mk a b c d det =>
      simp only [SL2Z.mul, SL2Z.inv, SL2Z.one, SL2Z.mk.injEq]
      refine ⟨by linear_combination det, by ring, by ring, by linear_combination det⟩
  rw [h1, actForm_one]

private lemma actForm_inv_right (M : SL2Z) (f : ℤ × ℤ × ℤ) :
    actForm M (actForm M.inv f) = f := by
  rw [← actForm_mul]
  have h1 : M.inv.mul M = SL2Z.one := by
    cases M with | mk a b c d det =>
      simp only [SL2Z.mul, SL2Z.inv, SL2Z.one, SL2Z.mk.injEq]
      refine ⟨by linear_combination det, by ring, by ring, by linear_combination det⟩
  rw [h1, actForm_one]

private lemma evalForm_act (M : SL2Z) (f : ℤ × ℤ × ℤ) (u v : ℤ) :
    evalForm (actForm M f) u v = evalForm f (M.a * u + M.b * v) (M.c * u + M.d * v) := by
  dsimp [evalForm, actForm]
  ring

private lemma evalForm_pos {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ}
    (hdisc : discForm f = -(p : ℤ)) (ha : 0 < f.1) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    0 < evalForm f x y := by
  have hid : 4 * f.1 * evalForm f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    dsimp [evalForm, discForm] at hdisc ⊢
    linear_combination -y ^ 2 * hdisc
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hgt : 0 < (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    rcases eq_or_ne y 0 with hy0 | hynz
    · subst hy0
      have hxnz : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
      have : 2 * f.1 * x ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero ha.ne') hxnz
      nlinarith [sq_pos_of_ne_zero this]
    · have : 0 < (p : ℤ) * y ^ 2 := mul_pos hpZ (sq_pos_of_ne_zero hynz)
      nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
  nlinarith

private lemma actForm_fst_pos {p : ℕ} (hp : 0 < p) (M : SL2Z) {f : ℤ × ℤ × ℤ}
    (hdisc : discForm f = -(p : ℤ)) (ha : 0 < f.1) : 0 < (actForm M f).1 := by
  have hne : M.a ≠ 0 ∨ M.c ≠ 0 := by
    by_contra h
    push Not at h
    have := M.det
    rw [h.1, h.2] at this
    omega
  have heq : (actForm M f).1 = evalForm f M.a M.c := rfl
  rw [heq]
  exact evalForm_pos hp hdisc ha hne

private def IsRedForm (p : ℕ) (f : ℤ × ℤ × ℤ) : Prop :=
  f.2.1 ^ 2 - 4 * f.1 * f.2.2 = -(p : ℤ) ∧ |f.2.1| ≤ f.1 ∧
    f.1 ≤ f.2.2 ∧ (f.2.1 < 0 → |f.2.1| ≠ f.1 ∧ f.1 ≠ f.2.2)

private instance instDecidablePredIsRedForm (p : ℕ) : DecidablePred (IsRedForm p) := fun f => by
  unfold IsRedForm
  infer_instance

private lemma isRedForm_bounds {p : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsRedForm p f) :
    1 ≤ f.1 ∧ f.1 ≤ p ∧ -(p : ℤ) ≤ f.2.1 ∧ f.2.1 ≤ p ∧ 1 ≤ f.2.2 ∧ f.2.2 ≤ p := by
  rcases hf with ⟨hdisc, hba, hac, _⟩
  have ha0 : 0 ≤ f.1 := (abs_nonneg f.2.1).trans hba
  have ha1 : 1 ≤ f.1 := by
    by_contra! h
    have hz : f.1 = 0 := by omega
    rw [hz] at hba hdisc
    have hb0 : f.2.1 = 0 := abs_nonpos_iff.mp hba
    rw [hb0] at hdisc
    omega
  have hb2 : f.2.1 ^ 2 ≤ f.1 ^ 2 := by
    rw [← sq_abs f.2.1]
    nlinarith [abs_nonneg f.2.1]
  have h3a2 : 3 * f.1 ^ 2 ≤ (p : ℤ) := by nlinarith
  have hap : f.1 ≤ (p : ℤ) := by nlinarith
  have hbp : -(p : ℤ) ≤ f.2.1 ∧ f.2.1 ≤ (p : ℤ) := abs_le.mp (hba.trans hap)
  have hcp : f.2.2 ≤ (p : ℤ) := by nlinarith
  exact ⟨ha1, hap, hbp.1, hbp.2, by omega, hcp⟩

private noncomputable def redFinset (p : ℕ) : Finset (ℤ × ℤ × ℤ) :=
  ((Icc 1 (p : ℤ)) ×ˢ ((Icc (-(p : ℤ)) (p : ℤ)) ×ˢ (Icc 1 (p : ℤ)))).filter (IsRedForm p)

private lemma mem_redFinset_iff {p : ℕ} (hp : 0 < p) (f : ℤ × ℤ × ℤ) :
    f ∈ redFinset p ↔ IsRedForm p f := by
  simp only [redFinset, mem_filter, mem_product, mem_Icc, and_iff_right_iff_imp]
  intro hf
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := isRedForm_bounds hp hf
  exact ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩

private lemma redFinset_card_eq_h (p : ℕ) (hp : 0 < p) :
    (redFinset p).card = OMA.S_oeis_a319882.h p := by
  rw [OMA.S_oeis_a319882.h, ← Set.ncard_coe_finset (redFinset p)]
  congr 1
  ext f
  simp only [SetLike.mem_coe, mem_redFinset_iff hp, Set.mem_ofPred_eq, IsRedForm]

/-- Existence of a reduced form in every `SL₂(ℤ)`-orbit of positive-definite forms of discriminant `-p`. -/
private lemma exists_SL2Z_red {p : ℕ} (hp : 0 < p) (f : ℤ × ℤ × ℤ)
    (hdisc : discForm f = -(p : ℤ)) (ha : 0 < f.1) :
    ∃ M : SL2Z, IsRedForm p (actForm M f) := by
  suffices ∀ n : ℕ, ∀ g : ℤ × ℤ × ℤ, g.1.natAbs = n →
      discForm g = -(p : ℤ) → 0 < g.1 → ∃ M : SL2Z, IsRedForm p (actForm M g) from
    this f.1.natAbs f rfl hdisc ha
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rintro ⟨a, b, c⟩ hna hdisc ha
    dsimp only at hna ha
    -- Step 1: translate by T(-q) to make -a ≤ b₁ < a
    let q : ℤ := (b + a) / (2 * a)
    let M1 : SL2Z := SL2Z.T (-q)
    let g1 := actForm M1 (a, b, c)
    have hg1_a : g1.1 = a := by dsimp [g1, actForm, M1, SL2Z.T]; ring
    have hg1_b : g1.2.1 = b - 2 * a * q := by dsimp [g1, actForm, M1, SL2Z.T]; ring
    have hg1_disc : discForm g1 = -(p : ℤ) := (actForm_disc M1 _).trans hdisc
    have hb1_bounds : -a ≤ g1.2.1 ∧ g1.2.1 < a := by
      have hdiv := Int.mul_ediv_add_emod (b + a) (2 * a)
      have hmod0 := Int.emod_nonneg (b + a) (show (2 * a : ℤ) ≠ 0 by omega)
      have hmodlt := Int.emod_lt_of_pos (b + a) (show (0 : ℤ) < 2 * a by omega)
      dsimp only [q] at hg1_b
      omega
    have hc1_pos : 0 < g1.2.2 := by
      have hdisc1 : g1.2.1 ^ 2 - 4 * a * g1.2.2 = -(p : ℤ) := by
        simpa [discForm, hg1_a] using hg1_disc
      nlinarith [sq_nonneg g1.2.1]
    by_cases hca : g1.2.2 < a
    · -- Swap a and c₁; first coordinate strictly decreases
      let g2 := actForm SL2Z.S g1
      have hg2_a : g2.1 = g1.2.2 := by dsimp [g2, actForm, SL2Z.S]; ring
      have hg2_lt : g2.1.natAbs < n := by rw [hg2_a, ← hna]; omega
      obtain ⟨M2, hM2⟩ := ih g2.1.natAbs hg2_lt g2 rfl ((actForm_disc SL2Z.S g1).trans hg1_disc)
        (by rw [hg2_a]; exact hc1_pos)
      refine ⟨(M1.mul SL2Z.S).mul M2, ?_⟩
      rwa [actForm_mul, actForm_mul]
    · -- Now a ≤ c₁ and -a ≤ b₁ < a; fix boundary signs if needed
      have hac : a ≤ g1.2.2 := le_of_not_gt hca
      by_cases hbneg : g1.2.1 = -a
      · refine ⟨M1.mul (SL2Z.T 1), ?_⟩
        rw [actForm_mul]
        have hba' : (actForm (SL2Z.T 1) g1).1 = a := by
          dsimp [actForm, SL2Z.T]; rw [hg1_a]; ring
        have hbb' : (actForm (SL2Z.T 1) g1).2.1 = a := by
          dsimp [actForm, SL2Z.T]; rw [hg1_a, hbneg]; ring
        have hbc' : (actForm (SL2Z.T 1) g1).2.2 = g1.2.2 := by
          dsimp [actForm, SL2Z.T]; rw [hg1_a, hbneg]; ring
        have hdisc' := (actForm_disc (SL2Z.T 1) g1).trans hg1_disc
        refine ⟨hdisc', ?_, ?_, ?_⟩
        · rw [hba', hbb', abs_of_pos ha]
        · rw [hba', hbc']; exact hac
        · rw [hbb']; omega
      · by_cases htie : a = g1.2.2 ∧ g1.2.1 < 0
        · refine ⟨M1.mul SL2Z.S, ?_⟩
          rw [actForm_mul]
          have hba' : (actForm SL2Z.S g1).1 = a := by
            dsimp [actForm, SL2Z.S]; rw [← htie.1]; ring
          have hbb' : (actForm SL2Z.S g1).2.1 = -g1.2.1 := by
            dsimp [actForm, SL2Z.S]; ring
          have hbc' : (actForm SL2Z.S g1).2.2 = a := by
            dsimp [actForm, SL2Z.S]; rw [hg1_a]; ring
          have hdisc' := (actForm_disc SL2Z.S g1).trans hg1_disc
          refine ⟨hdisc', ?_, ?_, ?_⟩
          · rw [hba', hbb', abs_neg]; exact abs_le.mpr ⟨hb1_bounds.1, hb1_bounds.2.le⟩
          · rw [hba', hbc']
          · rw [hbb']; omega
        · refine ⟨M1, hg1_disc, ?_, ?_, ?_⟩
          · rw [hg1_a]; exact abs_le.mpr ⟨hb1_bounds.1, hb1_bounds.2.le⟩
          · rw [hg1_a]; exact hac
          · intro hlt
            rw [hg1_a]
            refine ⟨?_, fun heq => htie ⟨heq, hlt⟩⟩
            rw [abs_of_neg hlt]
            intro hneg
            exact hbneg (by linarith)

/-- Key lower bounds on `evalForm f x y` for a reduced form of prime discriminant `-p` (`p ≡ 7 mod 8`). -/
private lemma evalForm_red_ge {p : ℕ} (hp : p.Prime) (_hp8 : p % 8 = 7)
    {f : ℤ × ℤ × ℤ} (hf : IsRedForm p f) {x y : ℤ} (hxy : x ≠ 0 ∨ y ≠ 0) :
    f.1 ≤ evalForm f x y := by
  rcases hf with ⟨hdisc, hba, hac, _⟩
  have ha1 : 1 ≤ f.1 := (isRedForm_bounds hp.pos ⟨hdisc, hba, hac, by omega⟩).1
  by_cases hy0 : y = 0
  · subst hy0
    have hx : x ≠ 0 := hxy.resolve_right (not_not.mpr rfl)
    have hx2 : 1 ≤ x ^ 2 := by nlinarith [sq_pos_of_ne_zero hx]
    dsimp [evalForm]
    nlinarith
  · by_cases hx0 : x = 0
    · subst hx0
      have hy2 : 1 ≤ y ^ 2 := by nlinarith [sq_pos_of_ne_zero hy0]
      dsimp [evalForm]
      nlinarith
    · have hax : 1 ≤ |x| := Int.one_le_abs hx0
      have hay : 1 ≤ |y| := Int.one_le_abs hy0
      have hxy_nn : 0 ≤ |x| * |y| := mul_nonneg (abs_nonneg x) (abs_nonneg y)
      have htri : -(f.1 * |x| * |y|) ≤ f.2.1 * x * y := by
        have h1 : -(|f.2.1| * |x| * |y|) ≤ f.2.1 * x * y := by
          have := neg_abs_le (f.2.1 * x * y)
          rwa [abs_mul, abs_mul] at this
        have h2 : |f.2.1| * |x| * |y| ≤ f.1 * |x| * |y| := by
          have : (f.1 - |f.2.1|) * (|x| * |y|) ≥ 0 := mul_nonneg (by linarith) hxy_nn
          linarith
        linarith
      dsimp [evalForm]
      rw [← sq_abs x, ← sq_abs y]
      by_cases hle : |x| ≤ |y|
      · have t1 : 0 ≤ (f.2.2 - f.1) * |y| ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        have t2 : 0 ≤ f.1 * |y| * (|y| - |x|) := mul_nonneg (by nlinarith) (by linarith)
        have t3 : f.1 ≤ f.1 * |x| ^ 2 := le_mul_of_one_le_right (by omega) (by nlinarith)
        linarith
      · have t1 : 0 ≤ f.1 * |x| * (|x| - |y|) := mul_nonneg (by nlinarith) (by linarith)
        have t2 : f.1 ≤ f.2.2 * |y| ^ 2 := le_trans hac (le_mul_of_one_le_right (by omega) (by nlinarith))
        linarith

private lemma evalForm_red_eq_fst {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    {f : ℤ × ℤ × ℤ} (hf : IsRedForm p f) {x y : ℤ} (heq : evalForm f x y = f.1) :
    ((x = 1 ∨ x = -1) ∧ y = 0) ∨ (f.1 = f.2.2 ∧ x = 0 ∧ (y = 1 ∨ y = -1)) := by
  have hred := hf
  rcases hf with ⟨hdisc, hba, hac, hsign⟩
  have ha1 : 1 ≤ f.1 := (isRedForm_bounds hp.pos hred).1
  have hxy_ne : ¬ (x ≠ 0 ∧ y ≠ 0) := by
    rintro ⟨hx0, hy0⟩
    have hax : 1 ≤ |x| := Int.one_le_abs hx0
    have hay : 1 ≤ |y| := Int.one_le_abs hy0
    have h1 : -(|f.2.1| * |x| * |y|) ≤ f.2.1 * x * y := by
      have := neg_abs_le (f.2.1 * x * y)
      rwa [abs_mul, abs_mul] at this
    by_cases hba_lt : |f.2.1| < f.1
    · have hxy1 : 1 ≤ |x| * |y| := by nlinarith
      have hgap : 1 ≤ (f.1 - |f.2.1|) * (|x| * |y|) := by nlinarith
      have hgt : f.1 < evalForm f x y := by
        dsimp [evalForm]
        rw [← sq_abs x, ← sq_abs y]
        by_cases hle : |x| ≤ |y|
        · have t1 : 0 ≤ (f.2.2 - f.1) * |y| ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
          have t2 : 0 ≤ f.1 * |y| * (|y| - |x|) := mul_nonneg (by nlinarith) (by linarith)
          have t3 : f.1 ≤ f.1 * |x| ^ 2 := le_mul_of_one_le_right (by omega) (by nlinarith)
          linarith
        · have t1 : 0 ≤ f.1 * |x| * (|x| - |y|) := mul_nonneg (by nlinarith) (by linarith)
          have t2 : f.1 ≤ f.2.2 * |y| ^ 2 := le_trans hac (le_mul_of_one_le_right (by omega) (by nlinarith))
          linarith
      linarith
    · have hba_eq : |f.2.1| = f.1 := le_antisymm hba (not_lt.mp hba_lt)
      have ha_dvd : f.1 ∣ (p : ℤ) := by
        have hsq : f.2.1 ^ 2 = f.1 ^ 2 := by rw [← sq_abs f.2.1, hba_eq]
        exact ⟨4 * f.2.2 - f.1, by linear_combination hdisc - hsq⟩
      have ha_eq1 : f.1 = 1 := by
        have haN : f.1.natAbs ∣ p := Int.natCast_dvd_natCast.mp (by
          rwa [Int.natAbs_of_nonneg (by omega : 0 ≤ f.1)])
        rcases (Nat.dvd_prime hp).mp haN with h1' | hp'
        · omega
        · have h3 : 3 * f.1 ^ 2 ≤ (p : ℤ) := by
            have hsq : f.2.1 ^ 2 = f.1 ^ 2 := by rw [← sq_abs f.2.1, hba_eq]
            nlinarith
          have : f.1 = p := by omega
          nlinarith [hp.two_le]
      have hb_eq1 : f.2.1 = 1 := by
        by_cases hneg : f.2.1 < 0
        · exact absurd hba_eq (hsign hneg).1
        · rw [abs_of_nonneg (not_lt.mp hneg)] at hba_eq; omega
      have hc_ge2 : 2 ≤ f.2.2 := by
        rw [ha_eq1, hb_eq1] at hdisc
        omega
      have hgt : 4 < 4 * evalForm f x y := by
        have hid : 4 * evalForm f x y = (2 * x + y) ^ 2 + (4 * f.2.2 - 1) * y ^ 2 := by
          dsimp [evalForm]; rw [ha_eq1, hb_eq1]; ring
        have hy2 : 1 ≤ y ^ 2 := by nlinarith [sq_pos_of_ne_zero hy0]
        nlinarith [sq_nonneg (2 * x + y)]
      omega
  by_cases hy0 : y = 0
  · subst hy0
    dsimp [evalForm] at heq
    have hx2 : x ^ 2 = 1 := by nlinarith
    exact Or.inl ⟨sq_eq_one_iff.mp hx2, rfl⟩
  · have hx0 : x = 0 := by tauto
    subst hx0
    dsimp [evalForm] at heq
    have hy2 : 1 ≤ y ^ 2 := by nlinarith [sq_pos_of_ne_zero hy0]
    have hfc : f.1 = f.2.2 := by nlinarith
    have hy2' : y ^ 2 = 1 := by nlinarith
    exact Or.inr ⟨hfc, rfl, sq_eq_one_iff.mp hy2'⟩

/-- Uniqueness of reduced forms and trivial stabilizer `{±I}` for prime discriminant `-p` (`p ≡ 7 mod 8`). -/
private lemma redForm_unique_and_stab {p : ℕ} (hp : p.Prime) (hp8 : p % 8 = 7)
    {f f' : ℤ × ℤ × ℤ} (hf : IsRedForm p f) (hf' : IsRedForm p f')
    (M : SL2Z) (hM : actForm M f = f') :
    f = f' ∧ (M = SL2Z.one ∨ M = SL2Z.negOne) := by
  have hMinv : actForm M.inv f' = f := by rw [← hM, actForm_inv_left]
  have hne1 : M.a ≠ 0 ∨ M.c ≠ 0 := by
    by_contra h; push Not at h; have := M.det; rw [h.1, h.2] at this; omega
  have hne2 : M.inv.a ≠ 0 ∨ M.inv.c ≠ 0 := by
    by_contra h; push Not at h; have := M.inv.det; rw [h.1, h.2] at this; omega
  have hf'1_eq : f'.1 = evalForm f M.a M.c := by
    rw [← hM]; rfl
  have hf1_eq : f.1 = evalForm f' M.inv.a M.inv.c := by
    rw [← hMinv]; rfl
  have hle1 : f.1 ≤ f'.1 := hf'1_eq ▸ evalForm_red_ge hp hp8 hf hne1
  have hle2 : f'.1 ≤ f.1 := hf1_eq ▸ evalForm_red_ge hp hp8 hf' hne2
  have ha_eq : f.1 = f'.1 := le_antisymm hle1 hle2
  have ha1 : 1 ≤ f.1 := (isRedForm_bounds hp.pos hf).1
  have hstrict : ∀ (g g' : ℤ × ℤ × ℤ) (N : SL2Z),
      IsRedForm p g → IsRedForm p g' → actForm N g = g' → g.1 = g'.1 → g.1 < g.2.2 →
      g = g' ∧ (N = SL2Z.one ∨ N = SL2Z.negOne) := by
    intro g g' N hg hg' hN hga hlt
    have hg1 : 1 ≤ g.1 := (isRedForm_bounds hp.pos hg).1
    have hev : evalForm g N.a N.c = g.1 := by
      have : g'.1 = evalForm g N.a N.c := by rw [← hN]; rfl
      linarith
    have hsol := evalForm_red_eq_fst hp hp8 hg hev
    rcases hsol with ⟨hNa, hNc⟩ | ⟨heq, _, _⟩
    · have hNd : N.d = N.a := by
        have hd := N.det
        rw [hNc] at hd
        rcases hNa with h1 | h1 <;> rw [h1] at hd <;> omega
      have hb' : g'.2.1 = g.2.1 + 2 * g.1 * (N.a * N.b) := by
        rw [← hN]; dsimp [actForm]; rw [hNc, hNd]
        rcases hNa with h1 | h1 <;> rw [h1] <;> ring
      set k : ℤ := N.a * N.b
      have hba : |g.2.1| ≤ g.1 := hg.2.1
      have hba' : |g'.2.1| ≤ g.1 := hga ▸ hg'.2.1
      have hk_range : k = -1 ∨ k = 0 ∨ k = 1 := by
        have h1 := abs_le.mp hba
        have h2 := abs_le.mp hba'
        have : -2 * g.1 ≤ 2 * g.1 * k ∧ 2 * g.1 * k ≤ 2 * g.1 := by omega
        have : -1 ≤ k ∧ k ≤ 1 := by constructor <;> nlinarith
        omega
      have hk0 : k = 0 := by
        rcases hk_range with hk | hk | hk
        · exfalso
          have h1 := abs_le.mp hba
          have h2 := abs_le.mp hba'
          rw [hk] at hb'
          have hg'b : g'.2.1 = -g.1 := by omega
          have hneg : g'.2.1 < 0 := by omega
          have habs : |g'.2.1| = g'.1 := by rw [hg'b, abs_neg, abs_of_pos (by omega), hga]
          exact (hg'.2.2.2 hneg).1 habs
        · exact hk
        · exfalso
          have h1 := abs_le.mp hba
          have h2 := abs_le.mp hba'
          rw [hk] at hb'
          have hgb : g.2.1 = -g.1 := by omega
          have hneg : g.2.1 < 0 := by omega
          have habs : |g.2.1| = g.1 := by rw [hgb, abs_neg, abs_of_pos (by omega)]
          exact (hg.2.2.2 hneg).1 habs
      have hNb : N.b = 0 := by
        rcases hNa with h1 | h1 <;> (dsimp [k] at hk0; rw [h1] at hk0; omega)
      have hN_pm : N = SL2Z.one ∨ N = SL2Z.negOne := by
        rcases hNa with h1 | h1
        · left; cases N; dsimp only at h1 hNb hNc hNd; subst h1 hNb hNc hNd; rfl
        · right; cases N; dsimp only at h1 hNb hNc hNd; subst h1 hNb hNc hNd; rfl
      refine ⟨?_, hN_pm⟩
      rcases hN_pm with rfl | rfl
      · rw [← hN, actForm_one]
      · rw [← hN]; ext <;> dsimp [actForm, SL2Z.negOne] <;> ring
    · omega
  by_cases hlt : f.1 < f.2.2
  · exact hstrict f f' M hf hf' hM ha_eq hlt
  · have hfc : f.1 = f.2.2 := le_antisymm hf.2.2.1 (not_lt.mp hlt)
    by_cases hlt' : f'.1 < f'.2.2
    · obtain ⟨hfeq, hpm⟩ := hstrict f' f M.inv hf' hf hMinv ha_eq.symm hlt'
      rw [hfeq] at hlt'
      omega
    · have hfc' : f'.1 = f'.2.2 := le_antisymm hf'.2.2.1 (not_lt.mp hlt')
      have hb_pos : 0 < f.2.1 := by
        have hodd : f.2.1 ≠ 0 := by
          intro h0
          have hd := hf.1
          rw [h0] at hd
          have : (p : ℤ) = 4 * (f.1 * f.2.2) := by linarith
          omega
        by_contra! hle
        have hneg : f.2.1 < 0 := lt_of_le_of_ne hle hodd
        exact (hf.2.2.2 hneg).2 hfc
      have hb'_pos : 0 < f'.2.1 := by
        have hodd : f'.2.1 ≠ 0 := by
          intro h0
          have hd := hf'.1
          rw [h0] at hd
          have : (p : ℤ) = 4 * (f'.1 * f'.2.2) := by linarith
          omega
        by_contra! hle
        have hneg : f'.2.1 < 0 := lt_of_le_of_ne hle hodd
        exact (hf'.2.2.2 hneg).2 hfc'
      have hev1 : evalForm f M.a M.c = f.1 := by linarith
      have hev2 : evalForm f M.b M.d = f.1 := by
        have : f'.2.2 = evalForm f M.b M.d := by rw [← hM]; rfl
        linarith
      have hsol1 := evalForm_red_eq_fst hp hp8 hf hev1
      have hsol2 := evalForm_red_eq_fst hp hp8 hf hev2
      have hb'_eq : f'.2.1 = 2 * f.1 * M.a * M.b + f.2.1 * (M.a * M.d + M.b * M.c) +
          2 * f.2.2 * M.c * M.d := by rw [← hM]; rfl
      have hdet := M.det
      rcases hsol1 with ⟨hMa, hMc⟩ | ⟨_, hMa, hMc⟩ <;>
        rcases hsol2 with ⟨hMb, hMd⟩ | ⟨_, hMb, hMd⟩
      · rw [hMc, hMd] at hdet; omega
      · have hMpm : M = SL2Z.one ∨ M = SL2Z.negOne := by
          rcases hMa with h1 | h1 <;> rcases hMd with h2 | h2 <;>
            (rw [h1, h2, hMb, hMc] at hdet; try omega)
          · left; cases M; dsimp only at h1 h2 hMb hMc; subst h1 h2 hMb hMc; rfl
          · right; cases M; dsimp only at h1 h2 hMb hMc; subst h1 h2 hMb hMc; rfl
        refine ⟨?_, hMpm⟩
        rcases hMpm with rfl | rfl
        · rw [← hM, actForm_one]
        · rw [← hM]; ext <;> dsimp [actForm, SL2Z.negOne] <;> ring
      · exfalso
        rw [hMa, hMd] at hb'_eq hdet
        have hbc : M.b * M.c = -1 := by linarith
        rw [hbc] at hb'_eq
        linarith
      · rw [hMa, hMb] at hdet; omega

/-- Coordinate bound: every integer solution to `evalForm f x y = n` for reduced `f` satisfies
`|x| ≤ 2 * n` and `|y| ≤ 2 * n`. -/
private lemma evalForm_red_coord_bound {p n : ℕ} (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsRedForm p f)
    {x y : ℤ} (hxy : evalForm f x y ≤ n) :
    -(2 * (n : ℤ)) ≤ x ∧ x ≤ 2 * (n : ℤ) ∧ -(2 * (n : ℤ)) ≤ y ∧ y ≤ 2 * (n : ℤ) := by
  obtain ⟨ha1, hap, _, _, hc1, hcp⟩ := isRedForm_bounds hp hf
  have hdisc := hf.1
  have hpZ : (0 : ℤ) < p := by exact_mod_cast hp
  have hidy : 4 * f.1 * evalForm f x y = (2 * f.1 * x + f.2.1 * y) ^ 2 + (p : ℤ) * y ^ 2 := by
    dsimp [evalForm]; linear_combination -y ^ 2 * hdisc
  have hidx : 4 * f.2.2 * evalForm f x y = (2 * f.2.2 * y + f.2.1 * x) ^ 2 + (p : ℤ) * x ^ 2 := by
    dsimp [evalForm]; linear_combination -x ^ 2 * hdisc
  have hy2 : y ^ 2 ≤ 4 * (n : ℤ) := by
    have : (p : ℤ) * y ^ 2 ≤ 4 * (p : ℤ) * (n : ℤ) := by nlinarith [sq_nonneg (2 * f.1 * x + f.2.1 * y)]
    nlinarith
  have hx2 : x ^ 2 ≤ 4 * (n : ℤ) := by
    have : (p : ℤ) * x ^ 2 ≤ 4 * (p : ℤ) * (n : ℤ) := by nlinarith [sq_nonneg (2 * f.2.2 * y + f.2.1 * x)]
    nlinarith
  have hn_sq : (n : ℤ) ≤ (n : ℤ) ^ 2 := by
    rcases n with _ | n
    · simp
    · push_cast; nlinarith
  have hx2' : x ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith
  have hy2' : y ^ 2 ≤ (2 * (n : ℤ)) ^ 2 := by nlinarith
  have hxabs : |x| ≤ 2 * (n : ℤ) := by nlinarith [abs_nonneg x, sq_abs x]
  have hyabs : |y| ≤ 2 * (n : ℤ) := by nlinarith [abs_nonneg y, sq_abs y]
  exact ⟨(abs_le.mp hxabs).1, (abs_le.mp hxabs).2, (abs_le.mp hyabs).1, (abs_le.mp hyabs).2⟩

private noncomputable def box2 (n : ℕ) : Finset (ℤ × ℤ) :=
  Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)) ×ˢ Icc (-(2 * (n : ℤ))) (2 * (n : ℤ))

private noncomputable def repFormCount (f : ℤ × ℤ × ℤ) (n : ℕ) : ℕ :=
  ((box2 n).filter (fun xy => evalForm f xy.1 xy.2 = n)).card

private noncomputable def repCount (p n : ℕ) : ℕ :=
  ∑ f ∈ redFinset p, repFormCount f n

private noncomputable def primRepSet (p n : ℕ) : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
  (redFinset p ×ˢ box2 n).filter (fun pxy => Int.gcd pxy.2.1 pxy.2.2 = 1 ∧
    evalForm pxy.1 pxy.2.1 pxy.2.2 = n)

private def rootSet (p n : ℕ) : Finset ℕ :=
  (range (2 * n)).filter (fun B : ℕ => (4 * (n : ℤ)) ∣ (B : ℤ) ^ 2 + p)

/-- 2-to-1 bijection: `(primRepSet p n).card = 2 * (rootSet p n).card` for all `n ≥ 1`. -/
private lemma primRepSet_card_eq (p n : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) (hn : 0 < n) :
    (primRepSet p n).card = 2 * (rootSet p n).card := by
  classical
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  -- Given primitive (x, y), choose an SL₂(ℤ) completion M = (x, r; y, s)
  have hex_comp : ∀ x y : ℤ, Int.gcd x y = 1 → ∃ M : SL2Z, M.a = x ∧ M.c = y := by
    intro x y hgcd
    have hcop : IsCoprime x y := Int.isCoprime_iff_gcd_eq_one.mpr hgcd
    obtain ⟨s, t, hst⟩ := hcop
    exact ⟨⟨x, -t, y, s, by linear_combination hst⟩, rfl, rfl⟩
  let toRoot (z : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) : ℕ :=
    if h : Int.gcd z.2.1 z.2.2 = 1 then
      let M := (hex_comp z.2.1 z.2.2 h).choose
      ((actForm M z.1).2.1 % (2 * (n : ℤ))).toNat
    else 0
  have hmaps : ∀ z ∈ primRepSet p n, toRoot z ∈ rootSet p n := by
    intro z hz
    simp only [primRepSet, mem_filter, mem_product] at hz
    rcases hz with ⟨⟨hf, _⟩, hgcd, hev⟩
    have hf' := (mem_redFinset_iff hp.pos _).mp hf
    dsimp only [toRoot]
    rw [dif_pos hgcd]
    set M := (hex_comp z.2.1 z.2.2 hgcd).choose
    have hMa : M.a = z.2.1 := (hex_comp z.2.1 z.2.2 hgcd).choose_spec.1
    have hMc : M.c = z.2.2 := (hex_comp z.2.1 z.2.2 hgcd).choose_spec.2
    set g := actForm M z.1
    have hg1 : g.1 = n := by
      have : g.1 = evalForm z.1 M.a M.c := rfl
      rw [this, hMa, hMc, hev]
    have hgdisc : g.2.1 ^ 2 - 4 * (n : ℤ) * g.2.2 = -(p : ℤ) := by
      have h := actForm_disc M z.1
      dsimp only [discForm] at h
      rw [hf'.1] at h
      change g.2.1 ^ 2 - 4 * g.1 * g.2.2 = -(p : ℤ) at h
      rwa [hg1] at h
    set r : ℤ := g.2.1 % (2 * (n : ℤ))
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrlt : r < 2 * (n : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hrcast : (r.toNat : ℤ) = r := Int.toNat_of_nonneg hr0
    simp only [rootSet, mem_filter, mem_range]
    refine ⟨by omega, ?_⟩
    rw [hrcast]
    have hq := Int.mul_ediv_add_emod g.2.1 (2 * (n : ℤ))
    set q : ℤ := g.2.1 / (2 * (n : ℤ))
    have hrem : r = g.2.1 - 2 * (n : ℤ) * q := by linarith
    refine ⟨g.2.2 - g.2.1 * q + (n : ℤ) * q ^ 2, ?_⟩
    rw [hrem]
    linear_combination hgdisc
  -- Characterization: toRoot (f, (x, y)) = B iff ∃ M : SL2Z with M.a = x, M.c = y, actForm M f = (n, B, C)
  have hchar : ∀ (z : (ℤ × ℤ × ℤ) × (ℤ × ℤ)) (B : ℕ), z ∈ primRepSet p n → B ∈ rootSet p n →
      (toRoot z = B ↔ ∃ M : SL2Z, M.a = z.2.1 ∧ M.c = z.2.2 ∧
        actForm M z.1 = ((n : ℤ), (B : ℤ), ((B : ℤ) ^ 2 + p) / (4 * (n : ℤ)))) := by
    intro z B hz hB
    simp only [primRepSet, mem_filter, mem_product] at hz
    rcases hz with ⟨⟨hf, _⟩, hgcd, hev⟩
    have hf' := (mem_redFinset_iff hp.pos _).mp hf
    simp only [rootSet, mem_filter, mem_range] at hB
    rcases hB with ⟨hBlt, hBdvd⟩
    set C : ℤ := ((B : ℤ) ^ 2 + p) / (4 * (n : ℤ))
    have h4nC : 4 * (n : ℤ) * C = (B : ℤ) ^ 2 + p := Int.mul_ediv_cancel' hBdvd
    dsimp only [toRoot]
    rw [dif_pos hgcd]
    set M0 := (hex_comp z.2.1 z.2.2 hgcd).choose
    have hM0a : M0.a = z.2.1 := (hex_comp z.2.1 z.2.2 hgcd).choose_spec.1
    have hM0c : M0.c = z.2.2 := (hex_comp z.2.1 z.2.2 hgcd).choose_spec.2
    set g0 := actForm M0 z.1
    have hg01 : g0.1 = n := by
      have : g0.1 = evalForm z.1 M0.a M0.c := rfl
      rw [this, hM0a, hM0c, hev]
    constructor
    · intro hEq
      set q : ℤ := g0.2.1 / (2 * (n : ℤ))
      have hrem : g0.2.1 % (2 * (n : ℤ)) = (B : ℤ) := by
        have hr0 : 0 ≤ g0.2.1 % (2 * (n : ℤ)) := Int.emod_nonneg _ (by omega)
        have h1 : ((g0.2.1 % (2 * (n : ℤ))).toNat : ℤ) = (B : ℤ) := by exact_mod_cast hEq
        rwa [Int.toNat_of_nonneg hr0] at h1
      have hdiv := Int.mul_ediv_add_emod g0.2.1 (2 * (n : ℤ))
      let M := M0.mul (SL2Z.T (-q))
      refine ⟨M, ?_, ?_, ?_⟩
      · dsimp [M, SL2Z.mul, SL2Z.T]; rw [hM0a]; ring
      · dsimp [M, SL2Z.mul, SL2Z.T]; rw [hM0c]; ring
      · rw [show actForm M z.1 = actForm (SL2Z.T (-q)) g0 from actForm_mul M0 _ z.1]
        have ha' : (actForm (SL2Z.T (-q)) g0).1 = n := by
          dsimp only [actForm, SL2Z.T]; rw [hg01]; ring
        have hb' : (actForm (SL2Z.T (-q)) g0).2.1 = B := by
          dsimp only [actForm, SL2Z.T]; rw [hg01]; linarith
        have hdisc' : discForm (actForm (SL2Z.T (-q)) g0) = -(p : ℤ) := by
          rw [actForm_disc, show discForm g0 = discForm z.1 from actForm_disc M0 z.1]
          exact hf'.1
        have hc' : (actForm (SL2Z.T (-q)) g0).2.2 = C := by
          dsimp [discForm] at hdisc'
          rw [ha', hb'] at hdisc'
          have : 4 * (n : ℤ) * (actForm (SL2Z.T (-q)) g0).2.2 = 4 * (n : ℤ) * C := by
            linarith
          exact mul_left_cancel₀ (by omega) this
        exact Prod.ext ha' (Prod.ext hb' hc')
    · rintro ⟨M, hMa, hMc, hact⟩
      let U := M0.inv.mul M
      have hUa : U.a = 1 := by
        dsimp [U, SL2Z.mul, SL2Z.inv]; rw [hMa, hMc, ← hM0a, ← hM0c]; linear_combination M0.det
      have hUc : U.c = 0 := by
        dsimp [U, SL2Z.mul, SL2Z.inv]; rw [hMa, hMc, ← hM0a, ← hM0c]; ring
      have hUd : U.d = 1 := by
        have hd := U.det; rw [hUa, hUc] at hd; omega
      have hMU : actForm M z.1 = actForm U g0 := by
        rw [show g0 = actForm M0 z.1 from rfl, ← actForm_mul]
        have h1 : M0.mul U = M := by
          dsimp [U]
          cases M0 with | mk a0 b0 c0 d0 det0 =>
          cases M with | mk a b c d det =>
            simp only [SL2Z.mul, SL2Z.inv, SL2Z.mk.injEq]
            refine ⟨by linear_combination a * det0, by linear_combination b * det0,
                    by linear_combination c * det0, by linear_combination d * det0⟩
        rw [h1]
      have hb_rel : (B : ℤ) = g0.2.1 + 2 * (n : ℤ) * U.b := by
        have h1 := congrArg (fun t => t.2.1) (hact.symm.trans hMU)
        change (B : ℤ) = 2 * g0.1 * U.a * U.b + g0.2.1 * (U.a * U.d + U.b * U.c) + 2 * g0.2.2 * U.c * U.d at h1
        rw [hg01, hUa, hUc, hUd] at h1
        linarith
      have hmod : g0.2.1 % (2 * (n : ℤ)) = (B : ℤ) := by
        have h1 : g0.2.1 = (B : ℤ) + (-U.b) * (2 * (n : ℤ)) := by linarith
        rw [h1, Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by omega) (by omega)]
      change (g0.2.1 % (2 * (n : ℤ))).toNat = B
      rw [hmod]
      omega
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hfiber : ∀ B ∈ rootSet p n, ((primRepSet p n).filter (fun z => toRoot z = B)).card = 2 := by
    intro B hB
    have hB' := hB
    simp only [rootSet, mem_filter, mem_range] at hB'
    set C : ℤ := ((B : ℤ) ^ 2 + p) / (4 * (n : ℤ))
    have h4nC : 4 * (n : ℤ) * C = (B : ℤ) ^ 2 + p := Int.mul_ediv_cancel' hB'.2
    let g : ℤ × ℤ × ℤ := ((n : ℤ), (B : ℤ), C)
    have hgdisc : discForm g = -(p : ℤ) := by dsimp [discForm, g]; linarith
    obtain ⟨U, hU⟩ := exists_SL2Z_red hp.pos g hgdisc hnZ
    let f := actForm U g
    let V := U.inv
    have hVf : actForm V f = g := actForm_inv_left U g
    have hgcdV : Int.gcd V.a V.c = 1 :=
      Int.isCoprime_iff_gcd_eq_one.mp ⟨V.d, -V.b, by linear_combination V.det⟩
    have hevV : evalForm f V.a V.c = n := by
      have : g.1 = evalForm f V.a V.c := by rw [← hVf]; rfl
      simpa [g] using this.symm
    have hboxV : (V.a, V.c) ∈ box2 n := by
      have hb := evalForm_red_coord_bound hp.pos hU (by linarith : evalForm f V.a V.c ≤ n)
      simp only [box2, mem_product, mem_Icc]
      exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩
    have hboxNeg : (-V.a, -V.c) ∈ box2 n := by
      simp only [box2, mem_product, mem_Icc] at hboxV ⊢
      omega
    let z1 : (ℤ × ℤ × ℤ) × (ℤ × ℤ) := (f, (V.a, V.c))
    let z2 : (ℤ × ℤ × ℤ) × (ℤ × ℤ) := (f, (-V.a, -V.c))
    have hne : z1 ≠ z2 := by
      intro h
      have h1 := congrArg (fun t => t.2.1) h
      have h2 := congrArg (fun t => t.2.2) h
      dsimp [z1, z2] at h1 h2
      have h0a : V.a = 0 := by omega
      have h0c : V.c = 0 := by omega
      have := V.det; rw [h0a, h0c] at this; omega
    have hset : (primRepSet p n).filter (fun z => toRoot z = B) = {z1, z2} := by
      ext z
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hz, hto⟩
        obtain ⟨M, hMa, hMc, hact⟩ := (hchar z B hz hB).mp hto
        have hzf : IsRedForm p z.1 := by
          simp only [primRepSet, mem_filter, mem_product] at hz
          exact (mem_redFinset_iff hp.pos _).mp hz.1.1
        have hW : actForm (M.mul U) z.1 = f := by
          rw [actForm_mul, hact]
        obtain ⟨hfeq, hpm⟩ := redForm_unique_and_stab hp hp8 hzf hU (M.mul U) hW
        have hMV : M = V ∨ M = SL2Z.negOne.mul V := by
          rcases hpm with h1 | h1
          · left
            have hmul := congrArg (fun X => X.mul V) h1
            cases M with | mk a b c d det =>
            cases U with | mk u1 u2 u3 u4 udet =>
              simp only [SL2Z.mul, SL2Z.inv, SL2Z.one, V, SL2Z.mk.injEq] at hmul ⊢
              exact ⟨by linear_combination hmul.1 - a * udet,
                     by linear_combination hmul.2.1 - b * udet,
                     by linear_combination hmul.2.2.1 - c * udet,
                     by linear_combination hmul.2.2.2 - d * udet⟩
          · right
            have hmul := congrArg (fun X => X.mul V) h1
            cases M with | mk a b c d det =>
            cases U with | mk u1 u2 u3 u4 udet =>
              simp only [SL2Z.mul, SL2Z.inv, SL2Z.negOne, V, SL2Z.mk.injEq] at hmul ⊢
              exact ⟨by linear_combination hmul.1 - a * udet,
                     by linear_combination hmul.2.1 - b * udet,
                     by linear_combination hmul.2.2.1 - c * udet,
                     by linear_combination hmul.2.2.2 - d * udet⟩
        rcases hMV with rfl | rfl
        · left; exact Prod.ext hfeq (Prod.ext hMa.symm hMc.symm)
        · right
          refine Prod.ext hfeq (Prod.ext ?_ ?_)
          · rw [← hMa]; dsimp [SL2Z.mul, SL2Z.negOne]; ring
          · rw [← hMc]; dsimp [SL2Z.mul, SL2Z.negOne]; ring
      · rintro (rfl | rfl)
        · have hz1 : z1 ∈ primRepSet p n := by
            simp only [primRepSet, mem_filter, mem_product, z1]
            exact ⟨⟨(mem_redFinset_iff hp.pos _).mpr hU, hboxV⟩, hgcdV, hevV⟩
          exact ⟨hz1, (hchar z1 B hz1 hB).mpr ⟨V, rfl, rfl, hVf⟩⟩
        · have hz2 : z2 ∈ primRepSet p n := by
            simp only [primRepSet, mem_filter, mem_product, z2]
            refine ⟨⟨(mem_redFinset_iff hp.pos _).mpr hU, hboxNeg⟩, ?_, ?_⟩
            · simpa [Int.gcd_neg] using hgcdV
            · dsimp [evalForm] at hevV ⊢; linear_combination hevV
          refine ⟨hz2, (hchar z2 B hz2 hB).mpr ⟨SL2Z.negOne.mul V, ?_, ?_, ?_⟩⟩
          · dsimp [SL2Z.mul, SL2Z.negOne]; ring
          · dsimp [SL2Z.mul, SL2Z.negOne]; ring
          · rw [actForm_mul, show actForm SL2Z.negOne f = f by
              ext <;> dsimp [actForm, SL2Z.negOne] <;> ring, hVf]
    rw [hset, Finset.card_pair hne]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, mul_comm]

/-- Decomposition of total representations into primitive representations by `gcd(x, y)`. -/
private lemma repCount_eq_sum_prim (p n : ℕ) (hp : 0 < p) (hn : 0 < n) :
    repCount p n = ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (primRepSet p (n / d ^ 2)).card := by
  let S : Finset ((ℤ × ℤ × ℤ) × (ℤ × ℤ)) :=
    (redFinset p ×ˢ box2 n).filter (fun z => evalForm z.1 z.2.1 z.2.2 = n)
  have hS_card : S.card = repCount p n := by
    rw [repCount]
    have hmap : ∀ z ∈ S, z.1 ∈ redFinset p := fun z hz => by
      simp only [S, mem_filter, mem_product] at hz; exact hz.1.1
    rw [Finset.card_eq_sum_card_fiberwise hmap]
    refine Finset.sum_congr rfl fun f hf => ?_
    dsimp only [repFormCount]
    refine Finset.card_nbij Prod.snd ?_ ?_ ?_
    · intro z hz
      simp only [mem_coe, mem_filter, S, mem_product] at hz
      exact mem_coe.mpr (mem_filter.mpr ⟨hz.1.1.2, hz.2 ▸ hz.1.2⟩)
    · intro z1 hz1 z2 hz2 heq
      simp only [mem_coe, mem_filter] at hz1 hz2
      exact Prod.ext (hz1.2.trans hz2.2.symm) heq
    · intro xy hxy
      simp only [mem_coe, mem_filter] at hxy
      exact ⟨(f, xy), mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hf, hxy.1⟩, hxy.2⟩, rfl⟩), rfl⟩
  rw [← hS_card]
  have hmaps : ∀ z ∈ S, Int.gcd z.2.1 z.2.2 ∈ n.divisors.filter (fun d => d ^ 2 ∣ n) := by
    intro z hz
    simp only [S, mem_filter, mem_product] at hz
    set d : ℕ := Int.gcd z.2.1 z.2.2
    have hd_x : (d : ℤ) ∣ z.2.1 := Int.gcd_dvd_left z.2.1 z.2.2
    have hd_y : (d : ℤ) ∣ z.2.2 := Int.gcd_dvd_right z.2.1 z.2.2
    obtain ⟨x', hx'⟩ := hd_x
    obtain ⟨y', hy'⟩ := hd_y
    have hev : (d : ℤ) ^ 2 * evalForm z.1 x' y' = n := by
      rw [← hz.2, hx', hy']; dsimp [evalForm]; ring
    have hd2_dvd : d ^ 2 ∣ n := by
      have hf' := (mem_redFinset_iff hp _).mp hz.1.1
      have hpos : 0 ≤ evalForm z.1 x' y' := by
        by_cases h0 : x' = 0 ∧ y' = 0
        · rw [h0.1, h0.2]; dsimp [evalForm]; ring_nf; omega
        · exact (evalForm_pos hp hf'.1 (isRedForm_bounds hp hf').1 (not_and_or.mp h0)).le
      have hcast : ((d ^ 2 : ℕ) : ℤ) ∣ (n : ℤ) := ⟨evalForm z.1 x' y', by push_cast; linarith⟩
      exact Int.natCast_dvd_natCast.mp hcast
    have hd_dvd : d ∣ n := dvd_trans ⟨d, sq d⟩ hd2_dvd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd_dvd, hn.ne'⟩, hd2_dvd⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  simp only [mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hdn, _⟩, hd2⟩ := hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd_pos
  let m := n / d ^ 2
  have hmul : d ^ 2 * m = n := Nat.mul_div_cancel' hd2
  refine Finset.card_nbij (fun z => (z.1, (z.2.1 / (d : ℤ), z.2.2 / (d : ℤ)))) ?_ ?_ ?_
  · intro z hz
    simp only [mem_coe, mem_filter, S, mem_product] at hz
    rcases hz with ⟨⟨⟨hf, _⟩, hev⟩, hgcd⟩
    have hdx : (d : ℤ) ∣ z.2.1 := hgcd ▸ Int.gcd_dvd_left z.2.1 z.2.2
    have hdy : (d : ℤ) ∣ z.2.2 := hgcd ▸ Int.gcd_dvd_right z.2.1 z.2.2
    set x' := z.2.1 / (d : ℤ)
    set y' := z.2.2 / (d : ℤ)
    have hx' : z.2.1 = (d : ℤ) * x' := (Int.mul_ediv_cancel' hdx).symm
    have hy' : z.2.2 = (d : ℤ) * y' := (Int.mul_ediv_cancel' hdy).symm
    have hev' : evalForm z.1 x' y' = m := by
      have h1 : (d : ℤ) ^ 2 * evalForm z.1 x' y' = (d : ℤ) ^ 2 * (m : ℤ) := by
        have h2 : (d : ℤ) ^ 2 * evalForm z.1 x' y' = evalForm z.1 z.2.1 z.2.2 := by
          rw [hx', hy']; dsimp [evalForm]; ring
        rw [h2, hev]
        exact_mod_cast hmul.symm
      exact mul_left_cancel₀ (pow_ne_zero 2 hdZ.ne') h1
    have hgcd' : Int.gcd x' y' = 1 := by
      have h1 : d * Int.gcd x' y' = d := by
        calc
          d * Int.gcd x' y' = Int.gcd ((d : ℤ) * x') ((d : ℤ) * y') := by
            rw [Int.gcd_mul_left, Int.natAbs_natCast]
          _ = Int.gcd z.2.1 z.2.2 := by rw [← hx', ← hy']
          _ = d := hgcd
      exact mul_left_cancel₀ hd_pos.ne' (by simpa using h1)
    have hbox' : (x', y') ∈ box2 m := by
      have hf' := (mem_redFinset_iff hp _).mp hf
      have hb := evalForm_red_coord_bound hp hf' (by linarith : evalForm z.1 x' y' ≤ m)
      simp only [box2, mem_product, mem_Icc]
      exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩
    exact mem_coe.mpr (mem_filter.mpr ⟨mem_product.mpr ⟨hf, hbox'⟩, hgcd', hev'⟩)
  · intro z1 hz1 z2 hz2 heq
    simp only [mem_coe, mem_filter] at hz1 hz2
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg (fun t => t.2.1) heq
    have h3 := congrArg (fun t => t.2.2) heq
    dsimp only at h1 h2 h3
    have hdx1 : (d : ℤ) ∣ z1.2.1 := hz1.2 ▸ Int.gcd_dvd_left z1.2.1 z1.2.2
    have hdy1 : (d : ℤ) ∣ z1.2.2 := hz1.2 ▸ Int.gcd_dvd_right z1.2.1 z1.2.2
    have hdx2 : (d : ℤ) ∣ z2.2.1 := hz2.2 ▸ Int.gcd_dvd_left z2.2.1 z2.2.2
    have hdy2 : (d : ℤ) ∣ z2.2.2 := hz2.2 ▸ Int.gcd_dvd_right z2.2.1 z2.2.2
    refine Prod.ext h1 (Prod.ext ?_ ?_)
    · rw [← Int.mul_ediv_cancel' hdx1, ← Int.mul_ediv_cancel' hdx2, h2]
    · rw [← Int.mul_ediv_cancel' hdy1, ← Int.mul_ediv_cancel' hdy2, h3]
  · intro w hw
    simp only [mem_coe, primRepSet, mem_filter, mem_product] at hw
    rcases hw with ⟨⟨hf, _⟩, hgcd', hev'⟩
    let z : (ℤ × ℤ × ℤ) × (ℤ × ℤ) := (w.1, ((d : ℤ) * w.2.1, (d : ℤ) * w.2.2))
    have hevz : evalForm z.1 z.2.1 z.2.2 = n := by
      have hev'' : evalForm w.1 w.2.1 w.2.2 = m := hev'
      calc
        evalForm z.1 z.2.1 z.2.2
            = (d : ℤ) ^ 2 * evalForm w.1 w.2.1 w.2.2 := by dsimp [z, evalForm]; ring
        _ = (d : ℤ) ^ 2 * (m : ℤ) := by rw [hev'']
        _ = n := by exact_mod_cast hmul
    have hboxz : z.2 ∈ box2 n := by
      have hf' := (mem_redFinset_iff hp _).mp hf
      have hb := evalForm_red_coord_bound hp hf' (by linarith : evalForm z.1 z.2.1 z.2.2 ≤ n)
      simp only [box2, mem_product, mem_Icc]
      exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩
    have hgcdz : Int.gcd z.2.1 z.2.2 = d := by
      dsimp [z]
      rw [Int.gcd_mul_left, Int.natAbs_natCast, hgcd', mul_one]
    refine ⟨z, mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hf, hboxz⟩, hevz⟩, hgcdz⟩), ?_⟩
    dsimp [z]
    rw [Int.mul_ediv_cancel_left _ hdZ.ne', Int.mul_ediv_cancel_left _ hdZ.ne']

/-! ### Multiplicative evaluation of `rootSet` and `∑_{d² ∣ n} ψ(n/d²) = ∑_{d ∣ n} χ(d)` -/

private def psi (p n : ℕ) : ℕ := (rootSet p n).card

private def psiOdd (p m : ℕ) : ℕ := ((range m).filter (fun B : ℕ => (m : ℤ) ∣ (B : ℤ) ^ 2 + p)).card

private lemma psi_two_mul_odd (p e m : ℕ) (hm_odd : Odd m) :
    psi p (2 ^ e * m) = psi p (2 ^ e) * psiOdd p m := by
  have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm_odd; omega
  have hcop1 : Nat.Coprime (2 ^ (e + 1)) m :=
    (Nat.coprime_two_left.mpr hm_odd).pow_left (e + 1)
  have hcop2 : Nat.Coprime (2 ^ (e + 2)) m :=
    (Nat.coprime_two_left.mpr hm_odd).pow_left (e + 2)
  have hne_a : NeZero (2 ^ (e + 1)) := ⟨by positivity⟩
  have hne_b : NeZero m := ⟨hm_pos.ne'⟩
  have hne_ab : NeZero (2 ^ (e + 1) * m) := ⟨by positivity⟩
  let eCRT := ZMod.chineseRemainder hcop1
  have h2n : 2 * (2 ^ e * m) = 2 ^ (e + 1) * m := by rw [pow_succ']; ring
  have h4n : 4 * (2 ^ e * m) = 2 ^ (e + 2) * m := by
    rw [pow_succ', pow_succ']; ring
  have hmod_pow2 : ∀ B : ℕ, ((2 ^ (e + 2) : ℕ) : ℤ) ∣ (B : ℤ) ^ 2 + p ↔
      ((2 ^ (e + 2) : ℕ) : ℤ) ∣ ((B % 2 ^ (e + 1) : ℕ) : ℤ) ^ 2 + p := by
    intro B
    set r := B % 2 ^ (e + 1)
    set q := B / 2 ^ (e + 1)
    have hB : (B : ℤ) = (2 ^ (e + 1) : ℕ) * (q : ℤ) + (r : ℤ) := by
      exact_mod_cast (Nat.div_add_mod B (2 ^ (e + 1))).symm
    have hdiff : ((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p) =
        ((2 ^ (e + 2) : ℕ) : ℤ) * ((q : ℤ) * (r : ℤ) + (2 ^ e : ℕ) * (q : ℤ) ^ 2) := by
      rw [hB]
      push_cast
      rw [show (2 : ℤ) ^ (e + 2) = 2 * (2 : ℤ) ^ (e + 1) by rw [pow_succ]; ring,
        show (2 : ℤ) ^ (e + 1) = 2 * (2 : ℤ) ^ e by rw [pow_succ]; ring]
      ring
    constructor
    · intro h
      have hsub := dvd_sub h ⟨(q : ℤ) * r + (2 ^ e : ℕ) * q ^ 2, hdiff⟩
      rwa [show ((B : ℤ) ^ 2 + p) - (((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (r : ℤ) ^ 2 + p by ring] at hsub
    · intro h
      have hadd := dvd_add h ⟨(q : ℤ) * r + (2 ^ e : ℕ) * q ^ 2, hdiff⟩
      rwa [show ((r : ℤ) ^ 2 + p) + (((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (B : ℤ) ^ 2 + p by ring] at hadd
  have hmod_m : ∀ B : ℕ, (m : ℤ) ∣ (B : ℤ) ^ 2 + p ↔
      (m : ℤ) ∣ ((B % m : ℕ) : ℤ) ^ 2 + p := by
    intro B
    set r := B % m
    set q := B / m
    have hB : (B : ℤ) = (m : ℤ) * q + r := by exact_mod_cast (Nat.div_add_mod B m).symm
    have hdiff : ((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p) = (m : ℤ) * (2 * q * r + m * q ^ 2) := by
      rw [hB]; ring
    constructor
    · intro h
      have hsub := dvd_sub h ⟨2 * q * r + m * q ^ 2, hdiff⟩
      rwa [show ((B : ℤ) ^ 2 + p) - (((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (r : ℤ) ^ 2 + p by ring] at hsub
    · intro h
      have hadd := dvd_add h ⟨2 * q * r + m * q ^ 2, hdiff⟩
      rwa [show ((r : ℤ) ^ 2 + p) + (((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (B : ℤ) ^ 2 + p by ring] at hadd
  have hdvd_split : ∀ B : ℕ, (4 * ((2 ^ e * m : ℕ) : ℤ)) ∣ (B : ℤ) ^ 2 + p ↔
      ((2 ^ (e + 2) : ℕ) : ℤ) ∣ ((B % 2 ^ (e + 1) : ℕ) : ℤ) ^ 2 + p ∧
      (m : ℤ) ∣ ((B % m : ℕ) : ℤ) ^ 2 + p := by
    intro B
    rw [show (4 * ((2 ^ e * m : ℕ) : ℤ)) = ((2 ^ (e + 2) : ℕ) : ℤ) * (m : ℤ) by
      exact_mod_cast h4n]
    have hcopZ : IsCoprime ((2 ^ (e + 2) : ℕ) : ℤ) (m : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop2)
    rw [← hmod_pow2 B, ← hmod_m B]
    exact ⟨fun h => ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
      fun ⟨h1, h2⟩ => hcopZ.mul_dvd h1 h2⟩
  rw [psi, psi, psiOdd, ← Finset.card_product]
  refine Finset.card_nbij (fun B => (B % 2 ^ (e + 1), B % m)) ?_ ?_ ?_
  · intro B hB
    simp only [mem_coe, rootSet, mem_filter, mem_range, mem_product] at hB ⊢
    have hsp := (hdvd_split B).mp hB.2
    refine ⟨⟨by rw [show 2 * 2 ^ e = 2 ^ (e + 1) by rw [pow_succ']]; exact Nat.mod_lt _ (by positivity), ?_⟩,
      ⟨Nat.mod_lt _ hm_pos, hsp.2⟩⟩
    rw [show 4 * ((2 ^ e : ℕ) : ℤ) = ((2 ^ (e + 2) : ℕ) : ℤ) by
      push_cast; rw [pow_succ', pow_succ']; ring]
    exact hsp.1
  · intro a ha b hb heq
    simp only [mem_coe, rootSet, mem_filter, mem_range] at ha hb
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    have hza : eCRT (a : ZMod (2 ^ (e + 1) * m)) = eCRT (b : ZMod (2 ^ (e + 1) * m)) := by
      rw [map_natCast, map_natCast]
      apply Prod.ext
      · change ((a : ZMod (2 ^ (e + 1))) = (b : ZMod (2 ^ (e + 1))))
        rw [ZMod.natCast_eq_natCast_iff']; exact h1
      · change ((a : ZMod m) = (b : ZMod m))
        rw [ZMod.natCast_eq_natCast_iff']; exact h2
    have hab := eCRT.injective hza
    have hval := congrArg ZMod.val hab
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hval
    exact hval
  · rintro ⟨a, b⟩ hab
    simp only [mem_coe, mem_product, rootSet, mem_filter, mem_range] at hab
    let B : ℕ := (eCRT.symm ((a : ZMod (2 ^ (e + 1))), (b : ZMod m))).val
    have hBlt : B < 2 ^ (e + 1) * m := ZMod.val_lt _
    have hB_eq : eCRT (B : ZMod (2 ^ (e + 1) * m)) = ((a : ZMod (2 ^ (e + 1))), (b : ZMod m)) := by
      dsimp only [B]
      rw [ZMod.natCast_zmod_val, eCRT.apply_symm_apply]
    have hBa : B % 2 ^ (e + 1) = a := by
      have h1 : (B : ZMod (2 ^ (e + 1))) = (a : ZMod (2 ^ (e + 1))) := by
        have := congrArg Prod.fst hB_eq
        rw [map_natCast] at this
        exact this
      rw [ZMod.natCast_eq_natCast_iff'] at h1
      have halt : a < 2 ^ (e + 1) := by
        have := hab.1.1; rw [show 2 * 2 ^ e = 2 ^ (e + 1) by rw [pow_succ']] at this; exact this
      rwa [Nat.mod_eq_of_lt halt] at h1
    have hBb : B % m = b := by
      have h1 : (B : ZMod m) = (b : ZMod m) := by
        have := congrArg Prod.snd hB_eq
        rw [map_natCast] at this
        exact this
      rw [ZMod.natCast_eq_natCast_iff'] at h1
      rwa [Nat.mod_eq_of_lt hab.2.1] at h1
    refine ⟨B, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩), Prod.ext hBa hBb⟩
    rw [hdvd_split B, hBa, hBb]
    refine ⟨?_, hab.2.2⟩
    rw [show ((2 ^ (e + 2) : ℕ) : ℤ) = 4 * ((2 ^ e : ℕ) : ℤ) by
      push_cast; rw [pow_succ', pow_succ']; ring]
    exact hab.1.2

private lemma psiOdd_mul_coprime (p m1 m2 : ℕ) (h1 : 0 < m1) (h2 : 0 < m2)
    (hcop : Nat.Coprime m1 m2) :
    psiOdd p (m1 * m2) = psiOdd p m1 * psiOdd p m2 := by
  have : NeZero m1 := ⟨h1.ne'⟩
  have : NeZero m2 := ⟨h2.ne'⟩
  have : NeZero (m1 * m2) := ⟨by positivity⟩
  let eCRT := ZMod.chineseRemainder hcop
  have hmod : ∀ (m B : ℕ), (m : ℤ) ∣ (B : ℤ) ^ 2 + p ↔ (m : ℤ) ∣ ((B % m : ℕ) : ℤ) ^ 2 + p := by
    intro m B
    set r := B % m
    set q := B / m
    have hB : (B : ℤ) = (m : ℤ) * q + r := by exact_mod_cast (Nat.div_add_mod B m).symm
    have hdiff : ((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p) = (m : ℤ) * (2 * q * r + m * q ^ 2) := by
      rw [hB]; ring
    constructor
    · intro h
      have hsub := dvd_sub h ⟨2 * q * r + m * q ^ 2, hdiff⟩
      rwa [show ((B : ℤ) ^ 2 + p) - (((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (r : ℤ) ^ 2 + p by ring] at hsub
    · intro h
      have hadd := dvd_add h ⟨2 * q * r + m * q ^ 2, hdiff⟩
      rwa [show ((r : ℤ) ^ 2 + p) + (((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (B : ℤ) ^ 2 + p by ring] at hadd
  have hcopZ : IsCoprime (m1 : ℤ) (m2 : ℤ) :=
    Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
  rw [psiOdd, psiOdd, psiOdd, ← Finset.card_product]
  refine Finset.card_nbij (fun B => (B % m1, B % m2)) ?_ ?_ ?_
  · intro B hB
    simp only [mem_coe, mem_filter, mem_range, mem_product] at hB ⊢
    have h' : (m1 : ℤ) * (m2 : ℤ) ∣ (B : ℤ) ^ 2 + p := by exact_mod_cast hB.2
    have hsp1 : (m1 : ℤ) ∣ (B : ℤ) ^ 2 + p := dvd_trans (dvd_mul_right _ _) h'
    have hsp2 : (m2 : ℤ) ∣ (B : ℤ) ^ 2 + p := dvd_trans (dvd_mul_left _ _) h'
    exact ⟨⟨Nat.mod_lt _ h1, (hmod m1 B).mp hsp1⟩, ⟨Nat.mod_lt _ h2, (hmod m2 B).mp hsp2⟩⟩
  · intro a ha b hb heq
    simp only [mem_coe, mem_filter, mem_range] at ha hb
    have hza : eCRT (a : ZMod (m1 * m2)) = eCRT (b : ZMod (m1 * m2)) := by
      rw [map_natCast, map_natCast]
      apply Prod.ext
      · change (a : ZMod m1) = (b : ZMod m1)
        rw [ZMod.natCast_eq_natCast_iff']; exact congrArg Prod.fst heq
      · change (a : ZMod m2) = (b : ZMod m2)
        rw [ZMod.natCast_eq_natCast_iff']; exact congrArg Prod.snd heq
    have hval := congrArg ZMod.val (eCRT.injective hza)
    rwa [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at hval
  · rintro ⟨a, b⟩ hab
    simp only [mem_coe, mem_product, mem_filter, mem_range] at hab
    let B : ℕ := (eCRT.symm ((a : ZMod m1), (b : ZMod m2))).val
    have hB_eq : eCRT (B : ZMod (m1 * m2)) = ((a : ZMod m1), (b : ZMod m2)) := by
      dsimp only [B]
      rw [ZMod.natCast_zmod_val, eCRT.apply_symm_apply]
    have hBa : B % m1 = a := by
      have h1' : (B : ZMod m1) = (a : ZMod m1) := by
        have := congrArg Prod.fst hB_eq; rw [map_natCast] at this; exact this
      rw [ZMod.natCast_eq_natCast_iff'] at h1'
      rwa [Nat.mod_eq_of_lt hab.1.1] at h1'
    have hBb : B % m2 = b := by
      have h1' : (B : ZMod m2) = (b : ZMod m2) := by
        have := congrArg Prod.snd hB_eq; rw [map_natCast] at this; exact this
      rw [ZMod.natCast_eq_natCast_iff'] at h1'
      rwa [Nat.mod_eq_of_lt hab.2.1] at h1'
    refine ⟨B, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), ?_⟩), Prod.ext hBa hBb⟩
    have h1' : (m1 : ℤ) ∣ (B : ℤ) ^ 2 + p := (hmod m1 B).mpr (hBa ▸ hab.1.2)
    have h2' : (m2 : ℤ) ∣ (B : ℤ) ^ 2 + p := (hmod m2 B).mpr (hBb ▸ hab.2.2)
    have hmul := hcopZ.mul_dvd h1' h2'
    exact_mod_cast hmul

private lemma psi_one (p : ℕ) (hp8 : p % 8 = 7) : psi p 1 = 1 := by
  have hset : rootSet p 1 = {1} := by
    ext B
    simp only [rootSet, mem_filter, mem_range, mem_singleton]
    constructor
    · rintro ⟨hB, ⟨k, hk⟩⟩
      interval_cases B <;> omega
    · rintro rfl
      exact ⟨by decide, ⟨(p + 1) / 4, by omega⟩⟩
  rw [psi, hset, card_singleton]

private lemma psi_two_pow (p e : ℕ) (hp8 : p % 8 = 7) (he : 1 ≤ e) : psi p (2 ^ e) = 2 := by
  induction e, he using Nat.le_induction with
  | base =>
    have hset : rootSet p (2 ^ 1) = {1, 3} := by
      ext B
      simp only [rootSet, mem_filter, mem_range, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hB, ⟨k, hk⟩⟩
        interval_cases B <;> omega
      · rintro (rfl | rfl)
        · exact ⟨by decide, ⟨(p + 1) / 8, by omega⟩⟩
        · exact ⟨by decide, ⟨(p + 9) / 8, by omega⟩⟩
    rw [psi, hset, Finset.card_pair (by decide)]
  | succ k hk ih =>
    suffices psi p (2 ^ (k + 1)) = psi p (2 ^ k) from this.trans ih
    rw [psi, psi]
    have hpow1 : 2 * 2 ^ (k + 1) = 2 ^ (k + 2) := by rw [pow_succ']; ring
    have hpow0 : 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ']
    have h4pow1 : (4 * ((2 ^ (k + 1) : ℕ) : ℤ)) = ((2 ^ (k + 3) : ℕ) : ℤ) := by
      push_cast; rw [pow_succ', pow_succ']; ring
    have h4pow0 : (4 * ((2 ^ k : ℕ) : ℤ)) = ((2 ^ (k + 2) : ℕ) : ℤ) := by
      push_cast; rw [pow_succ', pow_succ']; ring
    refine Finset.card_nbij (fun B => B % 2 ^ (k + 1)) ?_ ?_ ?_
    · intro B hB
      simp only [mem_coe, rootSet, mem_filter, mem_range] at hB ⊢
      refine ⟨by rw [hpow0]; exact Nat.mod_lt _ (by positivity), ?_⟩
      rw [h4pow0]
      have hdiv1 : ((2 ^ (k + 2) : ℕ) : ℤ) ∣ (B : ℤ) ^ 2 + p := by
        rw [h4pow1] at hB
        exact dvd_trans ⟨2, by push_cast; rw [pow_succ]⟩ hB.2
      set r := B % 2 ^ (k + 1)
      set q := B / 2 ^ (k + 1)
      have hB_eq : (B : ℤ) = (2 ^ (k + 1) : ℕ) * (q : ℤ) + (r : ℤ) := by
        exact_mod_cast (Nat.div_add_mod B (2 ^ (k + 1))).symm
      have hdiff : ((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p) =
          ((2 ^ (k + 2) : ℕ) : ℤ) * ((q : ℤ) * (r : ℤ) + (2 ^ k : ℕ) * (q : ℤ) ^ 2) := by
        rw [hB_eq]; push_cast
        rw [show (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) by rw [pow_succ]; ring,
          show (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k by rw [pow_succ]; ring]
        ring
      have hsub := dvd_sub hdiv1 ⟨(q : ℤ) * r + (2 ^ k : ℕ) * q ^ 2, hdiff⟩
      rwa [show ((B : ℤ) ^ 2 + p) - (((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (r : ℤ) ^ 2 + p by ring] at hsub
    · intro a ha b hb heq
      simp only [mem_coe, rootSet, mem_filter, mem_range] at ha hb
      dsimp only at heq
      rw [hpow1] at ha hb
      rw [h4pow1] at ha hb
      set r := a % 2 ^ (k + 1)
      have hqa : a / 2 ^ (k + 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        rw [show 2 * 2 ^ (k + 1) = 2 ^ (k + 2) by rw [pow_succ']; ring]; exact ha.1
      have hqb : b / 2 ^ (k + 1) < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        rw [show 2 * 2 ^ (k + 1) = 2 ^ (k + 2) by rw [pow_succ']; ring]; exact hb.1
      by_contra hne
      have ha_eq := (Nat.div_add_mod a (2 ^ (k + 1))).symm
      have hb_eq := (Nat.div_add_mod b (2 ^ (k + 1))).symm
      have hdiff_ab : (a : ℤ) - b = 2 ^ (k + 1) ∨ (b : ℤ) - a = 2 ^ (k + 1) := by
        have hmod_eq : a % 2 ^ (k + 1) = b % 2 ^ (k + 1) := heq
        have hqne : a / 2 ^ (k + 1) ≠ b / 2 ^ (k + 1) := by
          intro h; apply hne; rw [ha_eq, hb_eq, h, hmod_eq]
        have hqcases : (a / 2 ^ (k + 1) = 1 ∧ b / 2 ^ (k + 1) = 0) ∨
            (a / 2 ^ (k + 1) = 0 ∧ b / 2 ^ (k + 1) = 1) := by
          revert hqa hqb hqne
          generalize a / 2 ^ (k + 1) = qa
          generalize b / 2 ^ (k + 1) = qb
          omega
        rcases hqcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left
          rw [h1, mul_one] at ha_eq
          rw [h2, mul_zero, zero_add] at hb_eq
          have hN : a = 2 ^ (k + 1) + b := by rw [ha_eq, hmod_eq, ← hb_eq]
          have hZ : (a : ℤ) = (2 : ℤ) ^ (k + 1) + (b : ℤ) := by exact_mod_cast hN
          linarith
        · right
          rw [h1, mul_zero, zero_add] at ha_eq
          rw [h2, mul_one] at hb_eq
          have hN : b = 2 ^ (k + 1) + a := by rw [hb_eq, ← hmod_eq, ← ha_eq]
          have hZ : (b : ℤ) = (2 : ℤ) ^ (k + 1) + (a : ℤ) := by exact_mod_cast hN
          linarith
      have hsub_dvd : ((2 ^ (k + 3) : ℕ) : ℤ) ∣ (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
        simpa using dvd_sub ha.2 hb.2
      have hodd_a : a % 2 = 1 := by
        have h4 : (4 : ℤ) ∣ (a : ℤ) ^ 2 + p :=
          dvd_trans ⟨(2 ^ (k + 1) : ℕ), by push_cast; rw [show k + 3 = 2 + (k + 1) by omega, pow_add]; ring⟩ ha.2
        obtain ⟨t, ht⟩ := h4
        have : a % 2 = 0 ∨ a % 2 = 1 := by omega
        rcases this with h0 | h1
        · obtain ⟨u, hu⟩ : ∃ u, a = 2 * u := ⟨a / 2, by omega⟩
          rw [hu] at ht; push_cast at ht
          have : (4 : ℤ) ∣ (p : ℤ) := ⟨t - (u : ℤ) ^ 2, by linarith⟩
          omega
        · exact h1
      have h2k_ge2 : (2 : ℤ) ∣ (2 : ℤ) ^ k := by
        rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]; exact dvd_mul_right _ _
      rcases hdiff_ab with h | h
      · have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 =
            ((2 ^ (k + 2) : ℕ) : ℤ) * (a - (2 ^ k : ℕ)) := by
          have hb' : (b : ℤ) = (a : ℤ) - (2 ^ (k + 1) : ℕ) := by push_cast; linarith
          rw [hb']; push_cast
          rw [show (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) by rw [pow_succ]; ring,
            show (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k by rw [pow_succ]; ring]
          ring
        rw [hfac] at hsub_dvd
        have h2dvd : (2 : ℤ) ∣ (a : ℤ) - (2 ^ k : ℕ) := by
          obtain ⟨t, ht⟩ := hsub_dvd
          refine ⟨t, ?_⟩
          have hpos : ((2 ^ (k + 2) : ℕ) : ℤ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hpos
          have : ((2 ^ (k + 3) : ℕ) : ℤ) = ((2 ^ (k + 2) : ℕ) : ℤ) * 2 := by
            push_cast; rw [pow_succ]
          rw [this] at ht; linarith
        have h2a : (2 : ℤ) ∣ (a : ℤ) := by
          have := dvd_add h2dvd (by exact_mod_cast h2k_ge2 : (2 : ℤ) ∣ (2 ^ k : ℕ))
          simpa using this
        omega
      · have hfac : (b : ℤ) ^ 2 - (a : ℤ) ^ 2 =
            ((2 ^ (k + 2) : ℕ) : ℤ) * (a + (2 ^ k : ℕ)) := by
          have hb' : (b : ℤ) = (a : ℤ) + (2 ^ (k + 1) : ℕ) := by push_cast; linarith
          rw [hb']; push_cast
          rw [show (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) by rw [pow_succ]; ring,
            show (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k by rw [pow_succ]; ring]
          ring
        have hsub' : ((2 ^ (k + 3) : ℕ) : ℤ) ∣ (b : ℤ) ^ 2 - (a : ℤ) ^ 2 := by
          simpa using dvd_sub hb.2 ha.2
        rw [hfac] at hsub'
        have h2dvd : (2 : ℤ) ∣ (a : ℤ) + (2 ^ k : ℕ) := by
          obtain ⟨t, ht⟩ := hsub'
          refine ⟨t, ?_⟩
          have hpos : ((2 ^ (k + 2) : ℕ) : ℤ) ≠ 0 := by positivity
          apply mul_left_cancel₀ hpos
          have : ((2 ^ (k + 3) : ℕ) : ℤ) = ((2 ^ (k + 2) : ℕ) : ℤ) * 2 := by
            push_cast; rw [pow_succ]
          rw [this] at ht; linarith
        have h2a : (2 : ℤ) ∣ (a : ℤ) := by
          have := dvd_sub h2dvd (by exact_mod_cast h2k_ge2 : (2 : ℤ) ∣ (2 ^ k : ℕ))
          simpa using this
        omega
    · intro r hr
      simp only [mem_coe, rootSet, mem_filter, mem_range] at hr
      rw [hpow0] at hr
      rw [h4pow0] at hr
      obtain ⟨w, hw⟩ := hr.2
      have hodd_r : r % 2 = 1 := by
        have h4 : (4 : ℤ) ∣ (r : ℤ) ^ 2 + p :=
          dvd_trans ⟨(2 ^ k : ℕ), by push_cast; rw [show k + 2 = 2 + k by omega, pow_add]; ring⟩ ⟨w, hw⟩
        obtain ⟨t, ht⟩ := h4
        have : r % 2 = 0 ∨ r % 2 = 1 := by omega
        rcases this with h0 | h1
        · obtain ⟨u, hu⟩ : ∃ u, r = 2 * u := ⟨r / 2, by omega⟩
          rw [hu] at ht; push_cast at ht
          have : (4 : ℤ) ∣ (p : ℤ) := ⟨t - (u : ℤ) ^ 2, by linarith⟩
          omega
        · exact h1
      by_cases hwev : (2 : ℤ) ∣ w
      · obtain ⟨w', rfl⟩ := hwev
        refine ⟨r, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩), Nat.mod_eq_of_lt hr.1⟩
        · rw [hpow1]; have : 2 ^ (k + 1) < 2 ^ (k + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
          omega
        · rw [h4pow1]
          refine ⟨w', ?_⟩
          rw [hw]; push_cast; rw [pow_succ]; ring
      · refine ⟨r + 2 ^ (k + 1), mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩), ?_⟩
        · rw [hpow1, show 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) by rw [pow_succ]; ring]; omega
        · rw [h4pow1]
          have h2k_even : (2 : ℤ) ∣ (2 ^ k : ℕ) := by
            push_cast; rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]; exact dvd_mul_right _ _
          have hsum_even : (2 : ℤ) ∣ w + (r : ℤ) + (2 ^ k : ℕ) := by
            obtain ⟨t, ht⟩ := h2k_even
            omega
          obtain ⟨w', hw'⟩ := hsum_even
          refine ⟨w', ?_⟩
          push_cast
          have hpow_rel : (2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 2) * (2 : ℤ) ^ k := by
            rw [← pow_add, ← pow_add]; congr 1; omega
          have h2rel : 2 * (2 : ℤ) ^ (k + 1) = (2 : ℤ) ^ (k + 2) := by rw [pow_succ']; ring
          have h3rel : (2 : ℤ) ^ (k + 3) = (2 : ℤ) ^ (k + 2) * 2 := by rw [pow_succ]
          push_cast at hw hw'
          calc
            ((r : ℤ) + (2 : ℤ) ^ (k + 1)) ^ 2 + (p : ℤ)
                = ((r : ℤ) ^ 2 + (p : ℤ)) + (2 * (2 : ℤ) ^ (k + 1)) * (r : ℤ) +
                  ((2 : ℤ) ^ (k + 1) * (2 : ℤ) ^ (k + 1)) := by ring
            _ = (2 : ℤ) ^ (k + 2) * (w + (r : ℤ) + (2 : ℤ) ^ k) := by
              rw [hw, h2rel, hpow_rel]; ring
            _ = (2 : ℤ) ^ (k + 3) * w' := by rw [hw', h3rel]; ring
        · dsimp only
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr.1]

private lemma psiOdd_one (p : ℕ) : psiOdd p 1 = 1 := by
  have hset : (range 1).filter (fun B : ℕ => ((1 : ℕ) : ℤ) ∣ (B : ℤ) ^ 2 + p) = {0} := by
    ext B; simp only [mem_filter, mem_range, mem_singleton, Nat.cast_one, one_dvd, and_true]; omega
  rw [psiOdd, hset, card_singleton]

private lemma psiOdd_prime_eq (p q : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) :
    (psiOdd p q : ℤ) = 1 + chiZ p q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_odd : Odd q := hq.odd_of_ne_two hq2
  have hp_odd : Odd p := Nat.odd_iff.mpr (by omega)
  have hpz : (-(p : ℤ) : ZMod q) ≠ 0 := by
    intro h
    rw [neg_eq_zero, Int.cast_natCast, ZMod.natCast_eq_zero_iff] at h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp h)
  have hqr : jacobiSym (-(p : ℤ)) q = chiZ p q := by
    rw [jacobiSym.neg _ hq_odd, jacobiSym.quadratic_reciprocity hp_odd hq_odd]
    have h4p : ZMod.χ₄ (p : ℕ) = -1 := ZMod.χ₄_nat_three_mod_four (by omega)
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by
      have := Nat.odd_iff.mp hq_odd; omega
    rcases hq4 with h1 | h3
    · have h4q : ZMod.χ₄ (q : ℕ) = 1 := ZMod.χ₄_nat_one_mod_four h1
      have hexp : (-1 : ℤ) ^ (p / 2 * (q / 2)) = 1 := by
        have : Even (q / 2) := ⟨q / 4, by omega⟩
        exact (Even.mul_left this _).neg_one_pow
      rw [h4q, hexp, one_mul, one_mul]; rfl
    · have h4q : ZMod.χ₄ (q : ℕ) = -1 := ZMod.χ₄_nat_three_mod_four h3
      have hexp : (-1 : ℤ) ^ (p / 2 * (q / 2)) = -1 := by
        have h1 : Odd (p / 2) := ⟨p / 4, by omega⟩
        have h2 : Odd (q / 2) := ⟨q / 4, by omega⟩
        exact (h1.mul h2).neg_one_pow
      rw [h4q, hexp]; dsimp [chiZ]; ring
  have hcard : psiOdd p q = (Finset.univ.filter (fun x : ZMod q => x ^ 2 = (-(p : ℤ) : ZMod q))).card := by
    rw [psiOdd]
    refine Finset.card_nbij (fun B => (B : ZMod q)) ?_ ?_ ?_
    · intro B hB
      simp only [mem_coe, mem_filter, mem_range, mem_univ, true_and] at hB ⊢
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hB.2
      push_cast at hz ⊢
      linear_combination hz
    · intro a ha b hb hab
      simp only [mem_coe, mem_filter, mem_range] at ha hb
      have := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt ha.1, ZMod.val_natCast_of_lt hb.1] at this
    · intro x hx
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hx
      refine ⟨x.val, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr x.val_lt, ?_⟩), ZMod.natCast_zmod_val x⟩
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, hx, Int.cast_natCast, neg_add_cancel]
  have hqchar : quadraticChar (ZMod q) (-(p : ℤ) : ZMod q) = chiZ p q := by
    rw [← hqr, ← jacobiSym.legendreSym.to_jacobiSym, legendreSym]
    congr 1; push_cast; rfl
  rw [hcard, ← hqchar]
  rcases quadraticChar_dichotomy hpz with h1 | hm1
  · rw [h1]
    obtain ⟨u, hu⟩ := (quadraticChar_one_iff_isSquare hpz).mp h1
    have hu2 : u ^ 2 = (-(p : ℤ) : ZMod q) := by rw [sq, ← hu]
    have hu0 : u ≠ 0 := by rintro rfl; rw [zero_pow two_ne_zero] at hu2; exact hpz hu2.symm
    have hne : u ≠ -u := by
      intro h
      have h2u : (2 : ZMod q) * u = 0 := by linear_combination h
      rcases mul_eq_zero.mp h2u with h2 | hu'
      · have hd := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h2)
        have := Nat.le_of_dvd (by decide : 0 < 2) hd
        have := hq.two_le; omega
      · exact hu0 hu'
    have hset : Finset.univ.filter (fun x : ZMod q => x ^ 2 = (-(p : ℤ) : ZMod q)) = {u, -u} := by
      ext x; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, ← hu2,
        sq_eq_sq_iff_eq_or_eq_neg]
    rw [hset, Finset.card_pair hne]; norm_num
  · rw [hm1]
    have hnsq := quadraticChar_neg_one_iff_not_isSquare.mp hm1
    have hset : Finset.univ.filter (fun x : ZMod q => x ^ 2 = (-(p : ℤ) : ZMod q)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro x _ hx
      exact hnsq ⟨x, by rw [← sq, hx]⟩
    rw [hset, card_empty]; norm_num

private lemma psiOdd_prime_pow (p q e : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqp : q ≠ p) (he : 1 ≤ e) :
    (psiOdd p (q ^ e) : ℤ) = 1 + chiZ p q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq_pos : 0 < q := hq.pos
  induction e, he using Nat.le_induction with
  | base => rw [pow_one]; exact psiOdd_prime_eq p q hp hp8 hq hq2 hqp
  | succ k hk ih =>
    rw [← ih]
    congr 1
    dsimp only [psiOdd]
    have hq_not_dvd_root : ∀ B : ℕ, ((q ^ k : ℕ) : ℤ) ∣ (B : ℤ) ^ 2 + p → ¬ q ∣ B := by
      intro B hB hqB
      have h1 : (q : ℤ) ∣ (B : ℤ) ^ 2 + p :=
        dvd_trans (by exact_mod_cast dvd_pow_self q (by omega : k ≠ 0)) hB
      have h2 : (q : ℤ) ∣ (B : ℤ) ^ 2 := dvd_pow (by exact_mod_cast hqB) two_ne_zero
      have h3 : (q : ℤ) ∣ (p : ℤ) := by simpa using dvd_sub h1 h2
      exact hqp ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Int.natCast_dvd_natCast.mp h3))
    have h2B_ne : ∀ B : ℕ, ¬ q ∣ B → ((2 * B : ℕ) : ZMod q) ≠ 0 := by
      intro B hnd h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      rcases hq.dvd_mul.mp h0 with h2 | hB
      · have := Nat.le_of_dvd (by decide : 0 < 2) h2; have := hq.two_le; omega
      · exact hnd hB
    refine Finset.card_nbij (fun B => B % q ^ k) ?_ ?_ ?_
    · intro B hB
      simp only [mem_coe, mem_filter, mem_range] at hB ⊢
      refine ⟨Nat.mod_lt _ (by positivity), ?_⟩
      have hd1 : ((q ^ k : ℕ) : ℤ) ∣ (B : ℤ) ^ 2 + p :=
        dvd_trans ⟨(q : ℤ), by push_cast; rw [pow_succ]⟩ hB.2
      set r := B % q ^ k
      set t := B / q ^ k
      have hB_eq : (B : ℤ) = (q ^ k : ℕ) * t + r := by
        exact_mod_cast (Nat.div_add_mod B (q ^ k)).symm
      have hdiff : ((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p) =
          (q ^ k : ℕ) * (2 * t * r + (q ^ k : ℕ) * t ^ 2) := by rw [hB_eq]; ring
      have hsub := dvd_sub hd1 ⟨2 * t * r + (q ^ k : ℕ) * t ^ 2, hdiff⟩
      rwa [show ((B : ℤ) ^ 2 + p) - (((B : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (r : ℤ) ^ 2 + p by ring] at hsub
    · intro a ha b hb heq
      simp only [mem_coe, mem_filter, mem_range] at ha hb
      dsimp only at heq
      set r := a % q ^ k
      set ta := a / q ^ k
      set tb := b / q ^ k
      have hta_lt : ta < q := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact ha.1
      have htb_lt : tb < q := by
        rw [Nat.div_lt_iff_lt_mul (by positivity), mul_comm, ← pow_succ]; exact hb.1
      have ha_eq : (a : ℤ) = (q ^ k : ℕ) * ta + r := by
        exact_mod_cast (Nat.div_add_mod a (q ^ k)).symm
      have hb_eq : (b : ℤ) = (q ^ k : ℕ) * tb + r := by
        have := (Nat.div_add_mod b (q ^ k)).symm; rw [← heq] at this; exact_mod_cast this
      have hsub : ((q ^ (k + 1) : ℕ) : ℤ) ∣ (a : ℤ) ^ 2 - (b : ℤ) ^ 2 := by
        simpa using dvd_sub ha.2 hb.2
      have hfac : (a : ℤ) ^ 2 - (b : ℤ) ^ 2 =
          ((q ^ k : ℕ) : ℤ) * (2 * (r : ℤ) * ((ta : ℤ) - tb) +
            ((q ^ k : ℕ) : ℤ) * ((ta : ℤ) ^ 2 - (tb : ℤ) ^ 2)) := by
        rw [ha_eq, hb_eq]; ring
      rw [hfac] at hsub
      have hq_dvd_inner : (q : ℤ) ∣ 2 * (r : ℤ) * ((ta : ℤ) - tb) +
          ((q ^ k : ℕ) : ℤ) * ((ta : ℤ) ^ 2 - (tb : ℤ) ^ 2) := by
        obtain ⟨w, hw⟩ := hsub
        refine ⟨w, ?_⟩
        apply mul_left_cancel₀ (show ((q ^ k : ℕ) : ℤ) ≠ 0 by positivity)
        have : ((q ^ (k + 1) : ℕ) : ℤ) = ((q ^ k : ℕ) : ℤ) * q := by push_cast; rw [pow_succ]
        rw [this] at hw; linarith
      have hq_qk : (q : ℤ) ∣ ((q ^ k : ℕ) : ℤ) := by
        exact_mod_cast dvd_pow_self q (by omega : k ≠ 0)
      have hq_mul : (q : ℤ) ∣ 2 * (r : ℤ) * ((ta : ℤ) - tb) := by
        have := dvd_sub hq_dvd_inner (dvd_mul_of_dvd_left hq_qk ((ta : ℤ) ^ 2 - (tb : ℤ) ^ 2))
        simpa using this
      have hnd_r : ¬ q ∣ r := by
        apply hq_not_dvd_root r
        have hd1 : ((q ^ k : ℕ) : ℤ) ∣ (a : ℤ) ^ 2 + p :=
          dvd_trans ⟨(q : ℤ), by push_cast; rw [pow_succ]⟩ ha.2
        have hdiff : ((a : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p) =
            (q ^ k : ℕ) * (2 * ta * r + (q ^ k : ℕ) * ta ^ 2) := by rw [ha_eq]; ring
        have hsub' := dvd_sub hd1 ⟨2 * ta * r + (q ^ k : ℕ) * ta ^ 2, hdiff⟩
        rwa [show ((a : ℤ) ^ 2 + p) - (((a : ℤ) ^ 2 + p) - ((r : ℤ) ^ 2 + p)) = (r : ℤ) ^ 2 + p by ring] at hsub'
      have h2r_ne : ((2 * r : ℕ) : ZMod q) ≠ 0 := h2B_ne r hnd_r
      have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hq_mul
      push_cast at hz
      have htz : ((ta : ZMod q) - (tb : ZMod q)) = 0 := by
        have h2r' : (2 * (r : ZMod q)) ≠ 0 := by simpa using h2r_ne
        exact (mul_eq_zero.mp hz).resolve_left h2r'
      have htab : ta = tb := by
        have h1 : (ta : ZMod q) = (tb : ZMod q) := sub_eq_zero.mp htz
        have h2 := congrArg ZMod.val h1
        rwa [ZMod.val_natCast_of_lt hta_lt, ZMod.val_natCast_of_lt htb_lt] at h2
      have : (a : ℤ) = (b : ℤ) := by rw [ha_eq, hb_eq, htab]
      exact_mod_cast this
    · intro r hr
      simp only [mem_coe, mem_filter, mem_range] at hr
      obtain ⟨w, hw⟩ := hr.2
      have hnd_r : ¬ q ∣ r := hq_not_dvd_root r ⟨w, hw⟩
      have h2r_ne : ((2 * r : ℕ) : ZMod q) ≠ 0 := h2B_ne r hnd_r
      let tZ : ZMod q := -(w : ZMod q) * ((2 * r : ℕ) : ZMod q)⁻¹
      let t : ℕ := tZ.val
      have ht_lt : t < q := ZMod.val_lt _
      have hq_solve : (q : ℤ) ∣ w + 2 * (r : ℤ) * (t : ℤ) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp only [tZ]
        have h2r' : (2 : ZMod q) * (r : ZMod q) = ((2 * r : ℕ) : ZMod q) := by push_cast; rfl
        rw [← h2r'] at h2r_ne ⊢
        calc (w : ZMod q) + 2 * (r : ZMod q) * (-(w : ZMod q) * (2 * (r : ZMod q))⁻¹)
            = (w : ZMod q) - (w : ZMod q) * ((2 * (r : ZMod q)) * (2 * (r : ZMod q))⁻¹) := by ring
          _ = (w : ZMod q) - (w : ZMod q) * 1 := by rw [mul_inv_cancel₀ h2r_ne]
          _ = 0 := by ring
      refine ⟨r + q ^ k * t, mem_coe.mpr (mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩), ?_⟩
      · have h1 : q ^ k * t + r < q ^ k * (t + 1) := by rw [Nat.mul_succ]; omega
        have h2 : q ^ k * (t + 1) ≤ q ^ k * q := Nat.mul_le_mul_left _ (by omega)
        rw [pow_succ]; omega
      · have hq_qk : (q : ℤ) ∣ ((q ^ k : ℕ) : ℤ) := by
          exact_mod_cast dvd_pow_self q (by omega : k ≠ 0)
        have hq_tot : (q : ℤ) ∣ w + 2 * (r : ℤ) * (t : ℤ) + ((q ^ k : ℕ) : ℤ) * (t : ℤ) ^ 2 :=
          dvd_add hq_solve (dvd_mul_of_dvd_left hq_qk _)
        obtain ⟨u, hu⟩ := hq_tot
        refine ⟨u, ?_⟩
        push_cast
        rw [pow_succ]
        calc
          ((r : ℤ) + (q : ℤ) ^ k * (t : ℤ)) ^ 2 + (p : ℤ)
              = ((r : ℤ) ^ 2 + (p : ℤ)) + (q : ℤ) ^ k * (2 * (r : ℤ) * (t : ℤ) + (q : ℤ) ^ k * (t : ℤ) ^ 2) := by ring
          _ = (q : ℤ) ^ k * (w + 2 * (r : ℤ) * (t : ℤ) + (q : ℤ) ^ k * (t : ℤ) ^ 2) := by
            push_cast at hw; rw [hw]; ring
          _ = (q : ℤ) ^ k * (q : ℤ) * u := by push_cast at hu; rw [hu]; ring
      · dsimp only
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr.1]

private lemma psiOdd_p_pow (p e : ℕ) (hp : p.Prime) :
    psiOdd p (p ^ e) = if e ≤ 1 then 1 else 0 := by
  rcases e with _ | _ | e
  · simp [psiOdd_one]
  · simp only [zero_add, pow_one, le_refl, ↓reduceIte, psiOdd]
    have hset : (range p).filter (fun B : ℕ => (p : ℤ) ∣ (B : ℤ) ^ 2 + p) = {0} := by
      ext B
      simp only [mem_filter, mem_range, mem_singleton]
      constructor
      · rintro ⟨hB, hd⟩
        have h1 : (p : ℤ) ∣ (B : ℤ) ^ 2 := by simpa using dvd_sub hd (dvd_refl (p : ℤ))
        have h2 : p ∣ B ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using h1)
        have h3 : p ∣ B := hp.dvd_of_dvd_pow h2
        by_contra h0
        have := Nat.le_of_dvd (Nat.pos_of_ne_zero h0) h3
        omega
      · rintro rfl; exact ⟨hp.pos, by simp⟩
    rw [hset, card_singleton]
  · simp only [show ¬ (e + 2 ≤ 1) by omega, ↓reduceIte, psiOdd]
    have hset : (range (p ^ (e + 2))).filter (fun B : ℕ => ((p ^ (e + 2) : ℕ) : ℤ) ∣ (B : ℤ) ^ 2 + p) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro B _ hd
      have h2 : ((p ^ 2 : ℕ) : ℤ) ∣ (B : ℤ) ^ 2 + p :=
        dvd_trans (by exact_mod_cast Nat.pow_dvd_pow p (show 2 ≤ e + 2 by omega)) hd
      have h1 : (p : ℤ) ∣ (B : ℤ) ^ 2 + p :=
        dvd_trans ⟨(p : ℤ), by push_cast; ring⟩ h2
      have hpB : (p : ℤ) ∣ (B : ℤ) := by
        have : p ∣ B ^ 2 := Int.natCast_dvd_natCast.mp (by simpa using dvd_sub h1 (dvd_refl (p : ℤ)))
        exact_mod_cast hp.dvd_of_dvd_pow this
      have hp2B2 : ((p ^ 2 : ℕ) : ℤ) ∣ (B : ℤ) ^ 2 := by
        push_cast; exact pow_dvd_pow_of_dvd hpB 2
      have hp2p : ((p ^ 2 : ℕ) : ℤ) ∣ (p : ℤ) := by simpa using dvd_sub h2 hp2B2
      have hN : p ^ 2 ∣ p := Int.natCast_dvd_natCast.mp hp2p
      have := Nat.le_of_dvd hp.pos hN
      nlinarith [hp.two_le]
    rw [hset, card_empty]

/-- Multiplicativity of `psi` on coprime positive integers. -/
private lemma psi_mul_coprime (p a b : ℕ) (hp8 : p % 8 = 7) (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) : psi p (a * b) = psi p a * psi p b := by
  have hnotboth : Odd a ∨ Odd b := by
    by_contra h
    push Not at h
    have ha2 : 2 ∣ a := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h.1)
    have hb2 : 2 ∣ b := even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp h.2)
    have h21 : 2 ∣ Nat.gcd a b := Nat.dvd_gcd ha2 hb2
    rw [hcop.gcd_eq_one] at h21
    omega
  have helper : ∀ x y : ℕ, 0 < x → Odd y → Nat.Coprime x y →
      psi p (x * y) = psi p x * psi p y := by
    intro x y hx hy hxy
    have hy_pos : 0 < y := by obtain ⟨k, rfl⟩ := hy; omega
    obtain ⟨e, m, hm_odd, hx_eq⟩ : ∃ e m : ℕ, Odd m ∧ x = 2 ^ e * m := by
      refine ⟨x.factorization 2, x / 2 ^ (x.factorization 2), ?_, ?_⟩
      · have hnd : ¬ 2 ∣ x / 2 ^ (x.factorization 2) :=
          Nat.not_dvd_ordCompl Nat.prime_two hx.ne'
        exact Nat.odd_iff.mpr (by omega)
      · exact (Nat.mul_div_cancel' (Nat.ordProj_dvd x 2)).symm
    have hm_pos : 0 < m := by obtain ⟨k, rfl⟩ := hm_odd; omega
    have hmy : Nat.Coprime m y := by
      rw [hx_eq] at hxy; exact (Nat.coprime_mul_iff_left.mp hxy).2
    rw [hx_eq, mul_assoc, psi_two_mul_odd p e (m * y) (hm_odd.mul hy),
      psiOdd_mul_coprime p m y hm_pos hy_pos hmy, psi_two_mul_odd p e m hm_odd]
    have hpy : psi p y = psiOdd p y := by
      have := psi_two_mul_odd p 0 y hy
      simp only [pow_zero, one_mul, psi_one p hp8] at this
      exact this
    rw [hpy]
    ring
  rcases hnotboth with ha_odd | hb_odd
  · rw [mul_comm, helper b a hb ha_odd hcop.symm, mul_comm]
  · exact helper a b ha hb_odd hcop

/-- Exact identity `∑_{d² ∣ n} ψ(n/d²) = ∑_{d ∣ n} χ(d)` for every positive integer `n`. -/
private lemma sum_psi_sq_dvd_eq_sum_chiZ (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) :
    ∀ n : ℕ, 0 < n →
      (∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (psi p (n / d ^ 2) : ℤ)) =
        ∑ d ∈ n.divisors, chiZ p d := by
  let F : ℕ → ℤ := fun n => ∑ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n), (psi p (n / d ^ 2) : ℤ)
  let G : ℕ → ℤ := fun n => ∑ d ∈ n.divisors, chiZ p d
  -- Multiplicativity of F and G
  have hF_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → F (a * b) = F a * F b := by
    intro a b ha hb hcop
    dsimp only [F]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun d12 => d12.1 * d12.2) ?_ ?_ ?_ ?_
    · rintro ⟨d1, d2⟩ hd
      simp only [mem_product, mem_filter, Nat.mem_divisors] at hd ⊢
      exact ⟨⟨mul_dvd_mul hd.1.1.1 hd.2.1.1, by positivity⟩,
        by rw [mul_pow]; exact mul_dvd_mul hd.1.2 hd.2.2⟩
    · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      simp only [mem_coe, mem_product, mem_filter, Nat.mem_divisors] at h1 h2
      dsimp only at heq
      have hc1 : Nat.Coprime a1 b2 := hcop.coprime_dvd_left h1.1.1.1 |>.coprime_dvd_right h2.2.1.1
      have hc2 : Nat.Coprime a2 b1 := hcop.coprime_dvd_left h2.1.1.1 |>.coprime_dvd_right h1.2.1.1
      have ha12 : a1 ∣ a2 := hc1.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩
      have ha21 : a2 ∣ a1 := hc2.dvd_of_dvd_mul_right ⟨b2, heq⟩
      have haeq : a1 = a2 := Nat.dvd_antisymm ha12 ha21
      have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1.1 ha
      have hbeq : b1 = b2 := mul_left_cancel₀ ha1_pos.ne' (by rwa [← haeq] at heq)
      exact Prod.ext haeq hbeq
    · intro d hd
      simp only [mem_coe, mem_filter, Nat.mem_divisors] at hd
      let d1 := Nat.gcd d a
      let d2 := Nat.gcd d b
      have hmul : d1 * d2 = d := by
        have h2 : Nat.gcd d (a * b) = d := Nat.gcd_eq_left hd.1.1
        have hcop_gcd := Nat.Coprime.gcd_mul d hcop
        dsimp [d1, d2]
        rw [← hcop_gcd, h2]
      have hd1_sq : d1 ^ 2 ∣ a := by
        have hcop_d1b : Nat.Coprime (d1 ^ 2) b := (hcop.coprime_dvd_left (Nat.gcd_dvd_right d a)).pow_left 2
        have hd1_dvd : d1 ^ 2 ∣ a * b := dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d a) 2) hd.2
        exact hcop_d1b.dvd_of_dvd_mul_right hd1_dvd
      have hd2_sq : d2 ^ 2 ∣ b := by
        have hcop_d2a : Nat.Coprime (d2 ^ 2) a := (hcop.symm.coprime_dvd_left (Nat.gcd_dvd_right d b)).pow_left 2
        have hd2_dvd : d2 ^ 2 ∣ b * a := by rw [mul_comm]; exact dvd_trans (pow_dvd_pow_of_dvd (Nat.gcd_dvd_left d b) 2) hd.2
        exact hcop_d2a.dvd_of_dvd_mul_right hd2_dvd
      refine ⟨(d1, d2), mem_coe.mpr (mem_product.mpr ⟨mem_filter.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩, hd1_sq⟩,
        mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩, hd2_sq⟩⟩), hmul⟩
    · rintro ⟨d1, d2⟩ hd
      simp only [mem_product, mem_filter, Nat.mem_divisors] at hd
      have hq1 : a / d1 ^ 2 > 0 := Nat.div_pos (Nat.le_of_dvd ha hd.1.2) (by
        have := Nat.pos_of_dvd_of_pos hd.1.1.1 ha; positivity)
      have hq2 : b / d2 ^ 2 > 0 := Nat.div_pos (Nat.le_of_dvd hb hd.2.2) (by
        have := Nat.pos_of_dvd_of_pos hd.2.1.1 hb; positivity)
      have hdiv_eq : a * b / (d1 * d2) ^ 2 = (a / d1 ^ 2) * (b / d2 ^ 2) := by
        rw [mul_pow]
        have h1 := Nat.mul_div_cancel' hd.1.2
        have h2 := Nat.mul_div_cancel' hd.2.2
        have hpos : 0 < d1 ^ 2 * d2 ^ 2 := by
          have := Nat.pos_of_dvd_of_pos hd.1.1.1 ha
          have := Nat.pos_of_dvd_of_pos hd.2.1.1 hb
          positivity
        apply Nat.div_eq_of_eq_mul_right hpos
        calc
          a * b = (d1 ^ 2 * (a / d1 ^ 2)) * (d2 ^ 2 * (b / d2 ^ 2)) := by rw [h1, h2]
          _ = d1 ^ 2 * d2 ^ 2 * (a / d1 ^ 2 * (b / d2 ^ 2)) := by ring
      have hcop_q : Nat.Coprime (a / d1 ^ 2) (b / d2 ^ 2) :=
        hcop.coprime_dvd_left (Nat.div_dvd_of_dvd hd.1.2) |>.coprime_dvd_right (Nat.div_dvd_of_dvd hd.2.2)
      rw [hdiv_eq, psi_mul_coprime p _ _ hp8 hq1 hq2 hcop_q, Nat.cast_mul]
  have hG_mul : ∀ a b : ℕ, 0 < a → 0 < b → Nat.Coprime a b → G (a * b) = G a * G b := by
    intro a b ha hb hcop
    dsimp only [G]
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_nbij (fun d12 => d12.1 * d12.2) ?_ ?_ ?_ ?_
    · rintro ⟨d1, d2⟩ hd
      simp only [mem_product, Nat.mem_divisors] at hd ⊢
      exact ⟨mul_dvd_mul hd.1.1 hd.2.1, by positivity⟩
    · rintro ⟨a1, b1⟩ h1 ⟨a2, b2⟩ h2 heq
      simp only [mem_coe, mem_product, Nat.mem_divisors] at h1 h2
      dsimp only at heq
      have hc1 : Nat.Coprime a1 b2 := hcop.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
      have hc2 : Nat.Coprime a2 b1 := hcop.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
      have haeq : a1 = a2 := Nat.dvd_antisymm
        (hc1.dvd_of_dvd_mul_right ⟨b1, heq.symm⟩) (hc2.dvd_of_dvd_mul_right ⟨b2, heq⟩)
      have ha1_pos : 0 < a1 := Nat.pos_of_dvd_of_pos h1.1.1 ha
      have hbeq : b1 = b2 := mul_left_cancel₀ ha1_pos.ne' (by rwa [← haeq] at heq)
      exact Prod.ext haeq hbeq
    · intro d hd
      simp only [mem_coe, Nat.mem_divisors] at hd
      refine ⟨(Nat.gcd d a, Nat.gcd d b), mem_coe.mpr (mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha.ne'⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb.ne'⟩⟩), ?_⟩
      dsimp only
      rw [← Nat.Coprime.gcd_mul d hcop, Nat.gcd_eq_left hd.1]
    · rintro ⟨d1, d2⟩ _
      rw [Nat.cast_mul, chiZ_mul]
  -- Agreement on prime powers q^e
  have hpp : ∀ q e : ℕ, q.Prime → F (q ^ e) = G (q ^ e) := by
    intro q e hq
    have hq_pos : 0 < q := hq.pos
    have hchi_pow : ∀ j : ℕ, chiZ p (q ^ j : ℕ) = chiZ p q ^ j := fun j => by
      induction j with
      | zero => simp [chiZ_one]
      | succ j ih => rw [pow_succ, Nat.cast_mul, chiZ_mul, ih, pow_succ]
    have hdiv_G : G (q ^ e) = ∑ j ∈ range (e + 1), chiZ p q ^ j := by
      dsimp only [G]
      rw [Nat.divisors_prime_pow hq, Finset.sum_map]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Function.Embedding.coeFn_mk]
      exact hchi_pow j
    have hdiv_F : F (q ^ e) = ∑ j ∈ range (e / 2 + 1), (psi p (q ^ (e - 2 * j)) : ℤ) := by
      dsimp only [F]
      symm
      refine Finset.sum_nbij (fun j => q ^ j) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_range, mem_filter, Nat.mem_divisors] at hj ⊢
        refine ⟨⟨Nat.pow_dvd_pow q (by omega), by positivity⟩, ?_⟩
        rw [← pow_mul]
        exact Nat.pow_dvd_pow q (by omega)
      · intro a _ b _ heq
        dsimp only at heq
        exact Nat.pow_right_injective hq.two_le heq
      · intro d hd
        simp only [mem_coe, mem_filter, Nat.mem_divisors] at hd
        obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hq).mp hd.1.1
        have h2j : 2 * j ≤ e := by
          rw [← pow_mul] at hd
          have := (Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hd.2
          omega
        exact ⟨j, mem_coe.mpr (mem_range.mpr (by omega)), rfl⟩
      · intro j hj
        rw [mem_range] at hj
        rw [← pow_mul, Nat.pow_div (by omega) hq.pos, mul_comm j 2]
    rw [hdiv_F, hdiv_G]
    clear hdiv_F hdiv_G
    by_cases hq2 : q = 2
    · subst hq2
      rw [Nat.cast_ofNat, chiZ_two p hp8]
      simp only [one_pow, Finset.sum_const, card_range, nsmul_eq_mul, mul_one]
      induction e using Nat.strong_induction_on with
      | _ e ih =>
        rcases e with _ | _ | e
        · simp [psi_one p hp8]
        · have h2 := psi_two_pow p 1 hp8 (by omega)
          simp only [pow_one] at h2
          simp [h2]
        · rw [show (e + 2) / 2 + 1 = (e / 2 + 1) + 1 by omega, Finset.sum_range_succ']
          simp only [mul_zero, Nat.sub_zero, psi_two_pow p (e + 2) hp8 (by omega)]
          have hshift : ∑ j ∈ range (e / 2 + 1), (psi p (2 ^ (e + 2 - 2 * (j + 1))) : ℤ) =
              ∑ j ∈ range (e / 2 + 1), (psi p (2 ^ (e - 2 * j)) : ℤ) :=
            Finset.sum_congr rfl fun j _ => by congr 3; omega
          rw [hshift, ih e (by omega)]
          push_cast; ring
    · by_cases hqp : q = p
      · subst q
        have hG1 : ∑ j ∈ range (e + 1), chiZ p p ^ j = 1 := by
          rw [Finset.sum_range_succ']
          have h0 : chiZ p p = 0 := by
            rw [← chiZ_mod, Int.emod_self, chiZ_zero p hp]
          simp [h0]
        rw [hG1]
        have hpsi_eq : ∀ k : ℕ, psi p (p ^ k) = psiOdd p (p ^ k) := fun k => by
          have := psi_two_mul_odd p 0 (p ^ k) (Odd.pow (Nat.odd_iff.mpr (by omega)))
          simp only [pow_zero, one_mul, psi_one p hp8] at this
          exact this
        simp_rw [hpsi_eq, psiOdd_p_pow p _ hp]
        have hsum1 : ∑ j ∈ range (e / 2 + 1), ((if e - 2 * j ≤ 1 then 1 else 0 : ℕ) : ℤ) = 1 := by
          rw [Finset.sum_eq_single (e / 2)]
          · simp [show e - 2 * (e / 2) ≤ 1 by omega]
          · intro j hj hne
            rw [mem_range] at hj
            simp [show ¬ (e - 2 * j ≤ 1) by omega]
          · intro h; exact absurd (mem_range.mpr (by omega)) h
        exact hsum1
      · have hq_odd : Odd q := hq.odd_of_ne_two hq2
        have hpsi_eq : ∀ k : ℕ, psi p (q ^ k) = psiOdd p (q ^ k) := fun k => by
          have := psi_two_mul_odd p 0 (q ^ k) (Odd.pow hq_odd)
          simp only [pow_zero, one_mul, psi_one p hp8] at this
          exact this
        simp_rw [hpsi_eq]
        induction e using Nat.strong_induction_on with
        | _ e ih =>
          rcases e with _ | _ | e
          · simp [psiOdd_one]
          · simp only [Nat.reduceDiv, zero_add, mul_zero, Nat.sub_zero,
              pow_one, Finset.sum_range_succ, Finset.sum_range_zero, pow_zero]
            exact psiOdd_prime_eq p q hp hp8 hq hq2 hqp
          · rw [show (e + 2) / 2 + 1 = (e / 2 + 1) + 1 by omega, Finset.sum_range_succ',
              mul_zero, Nat.sub_zero, psiOdd_prime_pow p q (e + 2) hp hp8 hq hq2 hqp (by omega)]
            have hshift : ∑ j ∈ range (e / 2 + 1), (psiOdd p (q ^ (e + 2 - 2 * (j + 1))) : ℤ) =
                ∑ j ∈ range (e / 2 + 1), (psiOdd p (q ^ (e - 2 * j)) : ℤ) :=
              Finset.sum_congr rfl fun j _ => by congr 3; omega
            rw [hshift, ih e (by omega)]
            conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
            have hsq : chiZ p q ^ 2 = 1 := by
              have : Fact p.Prime := ⟨hp⟩
              exact chiZ_sq_eq_one p (fun hd => hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp
                (Int.natCast_dvd_natCast.mp hd)).symm)
            have hpow_even : chiZ p q ^ (e + 1) + chiZ p q ^ (e + 2) = 1 + chiZ p q := by
              have hev : (e + 1) % 2 = 0 ∨ (e + 1) % 2 = 1 := by omega
              have hval : ∀ k : ℕ, chiZ p q ^ k = if k % 2 = 0 then 1 else chiZ p q := by
                intro k
                rw [← Nat.div_add_mod k 2, pow_add, pow_mul, hsq, one_pow, one_mul]
                have : k % 2 = 0 ∨ k % 2 = 1 := by omega
                rcases this with h0 | h1
                · simp [h0]
                · simp [h1]
              rw [hval (e + 1), hval (e + 2)]
              rcases hev with h0 | h1
              · rw [if_pos h0, if_neg (by omega : (e + 2) % 2 ≠ 0)]
              · rw [if_neg (by omega : (e + 1) % 2 ≠ 0), if_pos (by omega : (e + 2) % 2 = 0), add_comm]
            linarith
  -- Finish by strong induction on n ≥ 1 peeling off minFac^e
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      simpa [F, G, pow_zero] using hpp 2 0 Nat.prime_two
    · let q := n.minFac
      have hq : q.Prime := Nat.minFac_prime hn1
      have hq_pos : 0 < q := hq.pos
      let e := n.factorization q
      let m := n / q ^ e
      have he_pos : 1 ≤ e := by
        have h1 : q ∣ n := Nat.minFac_dvd n
        exact Nat.Prime.factorization_pos_of_dvd hq hn.ne' h1
      have hmul : q ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n q)
      have hm_pos : 0 < m := by
        by_contra! h0; have hm0 : m = 0 := Nat.eq_zero_of_le_zero h0
        rw [hm0, mul_zero] at hmul; omega
      have hcop : Nat.Coprime (q ^ e) m :=
        (hq.coprime_iff_not_dvd.mpr (Nat.not_dvd_ordCompl hq hn.ne')).pow_left e
      have hm_lt : m < n := by
        have hqe : 1 < q ^ e := one_lt_pow₀ hq.one_lt (by omega)
        nlinarith
      have ihm : F m = G m := ih m hm_lt hm_pos
      change F n = G n
      rw [← hmul, hF_mul _ _ (by positivity) hm_pos hcop,
        hG_mul _ _ (by positivity) hm_pos hcop, hpp q e hq, ihm]

/-- Exact representation-count identity `R(n) = 2 ∑_{d ∣ n} χ(d)` for every `n ≥ 1`. -/
private lemma repCount_eq_two_mul_sum_chiZ (p n : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) (hn : 0 < n) :
    (repCount p n : ℤ) = 2 * ∑ d ∈ n.divisors, chiZ p d := by
  rw [repCount_eq_sum_prim p n hp.pos hn, Nat.cast_sum]
  have hterm : ∀ d ∈ n.divisors.filter (fun d => d ^ 2 ∣ n),
      ((primRepSet p (n / d ^ 2)).card : ℤ) = 2 * (psi p (n / d ^ 2) : ℤ) := by
    intro d hd
    simp only [mem_filter, Nat.mem_divisors] at hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1.1 hn
    have hq_pos : 0 < n / d ^ 2 := Nat.div_pos (Nat.le_of_dvd hn hd.2) (by positivity)
    exact_mod_cast primRepSet_card_eq p (n / d ^ 2) hp hp8 hq_pos
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_psi_sq_dvd_eq_sum_chiZ p hp hp8 n hn]

/-! ## Section 5: Ellipse lattice-point counting, Dirichlet hyperbola, and main theorem -/

/-- For a fixed reduced form `f` of discriminant `-p`, `(1/N) ∑_{n=1}^N R_f(n) → 2π / √p`. -/
private lemma tendsto_ellipse_avg (p : ℕ) (hp : 0 < p) {f : ℤ × ℤ × ℤ} (hf : IsRedForm p f) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (repFormCount f n : ℝ)) / (N : ℝ))
      atTop (nhds (2 * Real.pi / Real.sqrt p)) := by
  obtain ⟨ha1, _, _, _, _, _⟩ := isRedForm_bounds hp hf
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have haR : (0 : ℝ) < f.1 := by exact_mod_cast (show (0 : ℤ) < f.1 by omega)
  have hdiscR : (f.2.1 : ℝ) ^ 2 - 4 * (f.1 : ℝ) * (f.2.2 : ℝ) = -(p : ℝ) := by exact_mod_cast hf.1
  have hsa : 0 < Real.sqrt (f.1 : ℝ) := Real.sqrt_pos.mpr haR
  have hsp : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hpR
  let M : Matrix (Fin 2) (Fin 2) ℝ :=
    !![Real.sqrt (f.1 : ℝ), (f.2.1 : ℝ) / (2 * Real.sqrt (f.1 : ℝ));
       0, Real.sqrt (p : ℝ) / (2 * Real.sqrt (f.1 : ℝ))]
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' M
  let g : (Fin 2 → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap
  have hdetM : M.det = Real.sqrt (p : ℝ) / 2 := by
    simp only [M, Matrix.det_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, sub_zero]
    field_simp [hsa.ne']
  have hdet_pos : 0 < M.det := by rw [hdetM]; positivity
  have hnorm_sq : ∀ v : Fin 2 → ℝ,
      ‖g (L v)‖ ^ 2 = (f.1 : ℝ) * v 0 ^ 2 + (f.2.1 : ℝ) * v 0 * v 1 + (f.2.2 : ℝ) * v 1 ^ 2 := by
    intro v
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have h0 : g (L v) 0 = Real.sqrt (f.1 : ℝ) * v 0 + (f.2.1 : ℝ) / (2 * Real.sqrt (f.1 : ℝ)) * v 1 := by
      simp [g, L, M, dotProduct, Fin.sum_univ_two]
    have h1 : g (L v) 1 = Real.sqrt (p : ℝ) / (2 * Real.sqrt (f.1 : ℝ)) * v 1 := by
      simp [g, L, M, dotProduct, Fin.sum_univ_two]
    rw [h0, h1]
    have hsqa : Real.sqrt (f.1 : ℝ) ^ 2 = (f.1 : ℝ) := Real.sq_sqrt haR.le
    have hsqp : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hpR.le
    field_simp [hsa.ne']
    rw [hsqa, hsqp]
    linear_combination v 1 ^ 2 * hdiscR
  -- Volume of ellipse E(R) = {v | ‖g (L v)‖ ≤ R}
  let E (R : ℝ) : Set (Fin 2 → ℝ) := (g ∘ₗ L) ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R
  have hvolE : ∀ R : ℝ, 0 ≤ R →
      volume (E R) = ENNReal.ofReal ((2 * Real.pi / Real.sqrt p) * R ^ 2) := by
    intro R hR
    have hE_eq : E R = L ⁻¹' (g ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) := rfl
    rw [hE_eq, Measure.addHaar_preimage_linearMap volume (by rw [LinearMap.det_toLin']; exact hdet_pos.ne'),
      LinearMap.det_toLin', hdetM, abs_of_pos (by positivity)]
    have hB : volume (g ⁻¹' Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) =
        ENNReal.ofReal R ^ 2 * ENNReal.ofReal Real.pi := by
      have h1 := (PiLp.volume_preserving_toLp (Fin 2)).measure_preimage
        (Metric.isClosed_closedBall (x := (0 : EuclideanSpace ℝ (Fin 2))) (ε := R)).measurableSet.nullMeasurableSet
      rw [EuclideanSpace.volume_closedBall_fin_two] at h1
      exact h1
    rw [hB, ← ENNReal.ofReal_pow hR, ← ENNReal.ofReal_mul (sq_nonneg R),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp [hsp.ne']
  -- Unit square tiling Q(z)
  let Q (z : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
    Set.univ.pi fun i => Set.Ico (if i = 0 then (z.1 : ℝ) else (z.2 : ℝ))
      (if i = 0 then (z.1 : ℝ) + 1 else (z.2 : ℝ) + 1)
  have hQ_meas : ∀ z, MeasurableSet (Q z) := fun z =>
    MeasurableSet.univ_pi fun _ => measurableSet_Ico
  have hQ_vol : ∀ z, volume (Q z) = 1 := fun z => by
    dsimp [Q]
    rw [Real.volume_pi_Ico, Fin.prod_univ_two]
    simp
  have hQ_disj : Pairwise (Function.onFun Disjoint Q) := by
    intro z1 z2 hne
    rw [Function.onFun, Set.disjoint_left]
    intro w hw1 hw2
    have h0a := hw1 0 (Set.mem_univ _)
    have h0b := hw2 0 (Set.mem_univ _)
    have h1a := hw1 1 (Set.mem_univ _)
    have h1b := hw2 1 (Set.mem_univ _)
    simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Set.mem_Ico] at h0a h0b h1a h1b
    have heq1 : z1.1 = z2.1 := by
      have h1 : z1.1 < z2.1 + 1 := by exact_mod_cast lt_of_le_of_lt h0a.1 h0b.2
      have h2 : z2.1 < z1.1 + 1 := by exact_mod_cast lt_of_le_of_lt h0b.1 h0a.2
      omega
    have heq2 : z1.2 = z2.2 := by
      have h1 : z1.2 < z2.2 + 1 := by exact_mod_cast lt_of_le_of_lt h1a.1 h1b.2
      have h2 : z2.2 < z1.2 + 1 := by exact_mod_cast lt_of_le_of_lt h1b.1 h1a.2
      omega
    exact hne (Prod.ext heq1 heq2)
  -- Norm bound for points in [0, 1]^2
  let Cf : ℝ := ‖g (L ![1, 0])‖ + ‖g (L ![0, 1])‖
  have hCf_nn : 0 ≤ Cf := by positivity
  have hunit_bd : ∀ u : Fin 2 → ℝ, 0 ≤ u 0 → u 0 ≤ 1 → 0 ≤ u 1 → u 1 ≤ 1 →
      ‖g (L u)‖ ≤ Cf := by
    intro u h0a h0b h1a h1b
    have hu : u = u 0 • ![1, 0] + u 1 • ![0, 1] := by
      ext i; fin_cases i <;> simp
    rw [hu, map_add, map_smul, map_smul, map_add, map_smul, map_smul]
    calc
      ‖u 0 • g (L ![1, 0]) + u 1 • g (L ![0, 1])‖
          ≤ ‖u 0 • g (L ![1, 0])‖ + ‖u 1 • g (L ![0, 1])‖ := norm_add_le _ _
      _ = |u 0| * ‖g (L ![1, 0])‖ + |u 1| * ‖g (L ![0, 1])‖ := by rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ = u 0 * ‖g (L ![1, 0])‖ + u 1 * ‖g (L ![0, 1])‖ := by rw [abs_of_nonneg h0a, abs_of_nonneg h1a]
      _ ≤ 1 * ‖g (L ![1, 0])‖ + 1 * ‖g (L ![0, 1])‖ := by gcongr
      _ = Cf := by ring
  -- Lattice points in E(√N)
  let pts (N : ℕ) : Finset (ℤ × ℤ) := (box2 N).filter (fun xy => evalForm f xy.1 xy.2 ≤ N)
  have hpts_card : ∀ N : ℕ, (pts N).card = 1 + ∑ n ∈ Icc 1 N, repFormCount f n := by
    intro N
    have hzero : (0, 0) ∈ pts N := by
      simp only [pts, mem_filter, box2, mem_product, mem_Icc]
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, ?_⟩
      dsimp [evalForm]; omega
    have hsplit : (pts N).card = 1 + ((pts N).erase (0, 0)).card := by
      have := Finset.card_erase_add_one hzero; omega
    rw [hsplit]
    congr 1
    have hmaps : ∀ xy ∈ (pts N).erase (0, 0), (evalForm f xy.1 xy.2).toNat ∈ Icc 1 N := by
      intro xy hxy
      simp only [mem_erase, pts, mem_filter] at hxy
      have hne : xy.1 ≠ 0 ∨ xy.2 ≠ 0 := by
        by_contra h; push Not at h; exact hxy.1 (Prod.ext h.1 h.2)
      have hpos := evalForm_pos hp hf.1 (by omega : 0 < f.1) hne
      simp only [mem_Icc]
      omega
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [mem_Icc] at hn
    dsimp only [repFormCount]
    congr 1
    ext xy
    simp only [mem_filter, mem_erase, pts]
    constructor
    · rintro ⟨⟨_, _, hle⟩, hto⟩
      have hpos : 0 ≤ evalForm f xy.1 xy.2 := by
        by_cases h0 : xy.1 = 0 ∧ xy.2 = 0
        · rw [h0.1, h0.2]; dsimp [evalForm]; norm_num
        · exact (evalForm_pos hp hf.1 (by omega : 0 < f.1) (not_and_or.mp h0)).le
      have heq : evalForm f xy.1 xy.2 = n := by omega
      have hb := evalForm_red_coord_bound hp hf (by linarith : evalForm f xy.1 xy.2 ≤ n)
      exact ⟨by simp only [box2, mem_product, mem_Icc]; exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, heq⟩
    · rintro ⟨_, heq⟩
      have hne : xy ≠ (0, 0) := by
        rintro rfl; dsimp [evalForm] at heq; omega
      have hb := evalForm_red_coord_bound hp hf (by omega : evalForm f xy.1 xy.2 ≤ N)
      refine ⟨⟨hne, by simp only [box2, mem_product, mem_Icc]; exact ⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩,
        by omega⟩, by omega⟩
  -- Upper and lower bounds on (pts N).card via volume of E(√N ± Cf)
  have hupper : ∀ N : ℕ, ((pts N).card : ℝ) ≤ (2 * Real.pi / Real.sqrt p) * (Real.sqrt N + Cf) ^ 2 := by
    intro N
    have hsub : (⋃ z ∈ pts N, Q z) ⊆ E (Real.sqrt N + Cf) := by
      intro w hw
      simp only [Set.mem_iUnion] at hw
      obtain ⟨z, hz, hwz⟩ := hw
      simp only [pts, mem_filter] at hz
      have h0 := hwz 0 (Set.mem_univ _)
      have h1 := hwz 1 (Set.mem_univ _)
      simp only [↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self, Set.mem_Ico] at h0 h1
      let zv : Fin 2 → ℝ := ![(z.1 : ℝ), (z.2 : ℝ)]
      have hzv_norm : ‖g (L zv)‖ ≤ Real.sqrt N := by
        rw [Real.le_sqrt (norm_nonneg _) (by positivity), hnorm_sq zv]
        simp only [zv, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact_mod_cast hz.2
      have hdiff_norm : ‖g (L (w - zv))‖ ≤ Cf := by
        apply hunit_bd (w - zv) <;> simp only [Pi.sub_apply, zv, Matrix.cons_val_zero,
          Matrix.cons_val_one] <;> linarith
      simp only [E, Set.mem_preimage, Metric.mem_closedBall, dist_zero_right, LinearMap.comp_apply]
      have hw_eq : g (L w) = g (L zv) + g (L (w - zv)) := by
        rw [← map_add, ← map_add, add_sub_cancel]
      rw [hw_eq]
      exact (norm_add_le _ _).trans (add_le_add hzv_norm hdiff_norm)
    have hvol_le : volume (⋃ z ∈ pts N, Q z) ≤ volume (E (Real.sqrt N + Cf)) := measure_mono hsub
    rw [measure_biUnion_finset (fun a _ b _ hab => hQ_disj hab) (fun z _ => hQ_meas z),
      Finset.sum_congr rfl (fun z _ => hQ_vol z), Finset.sum_const, nsmul_eq_mul, mul_one,
      hvolE _ (by positivity)] at hvol_le
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
    exact hvol_le
  have hlower : ∀ N : ℕ, Cf ≤ Real.sqrt N →
      (2 * Real.pi / Real.sqrt p) * (Real.sqrt N - Cf) ^ 2 ≤ ((pts N).card : ℝ) := by
    intro N hN
    have hsub : E (Real.sqrt N - Cf) ⊆ ⋃ z ∈ pts N, Q z := by
      intro w hw
      let z : ℤ × ℤ := (⌊w 0⌋, ⌊w 1⌋)
      have hwQ : w ∈ Q z := by
        intro i _
        fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, Fin.one_eq_zero_iff,
          Nat.succ_ne_self, Set.mem_Ico, z, Int.floor_le, Int.lt_floor_add_one, and_self]
      let zv : Fin 2 → ℝ := ![(z.1 : ℝ), (z.2 : ℝ)]
      have hdiff_norm : ‖g (L (w - zv))‖ ≤ Cf := by
        apply hunit_bd (w - zv) <;>
          simp only [Pi.sub_apply, zv, z, Matrix.cons_val_zero, Matrix.cons_val_one]
        · linarith [Int.floor_le (w 0)]
        · linarith [Int.lt_floor_add_one (w 0)]
        · linarith [Int.floor_le (w 1)]
        · linarith [Int.lt_floor_add_one (w 1)]
      have hzv_norm : ‖g (L zv)‖ ≤ Real.sqrt N := by
        have hzv_eq : g (L zv) = g (L w) - g (L (w - zv)) := by
          rw [← map_sub, ← map_sub, sub_sub_cancel]
        rw [hzv_eq]
        have hw_le : ‖g (L w)‖ ≤ Real.sqrt N - Cf := by simpa [E] using hw
        exact (norm_sub_le _ _).trans (by linarith)
      have hev_le : evalForm f z.1 z.2 ≤ N := by
        have hsq : ‖g (L zv)‖ ^ 2 ≤ (Real.sqrt N) ^ 2 := by gcongr
        rw [hnorm_sq zv, Real.sq_sqrt (by positivity)] at hsq
        simp only [zv, Matrix.cons_val_zero, Matrix.cons_val_one] at hsq
        exact_mod_cast hsq
      have hz_mem : z ∈ pts N := by
        have hb := evalForm_red_coord_bound hp hf hev_le
        simp only [pts, mem_filter, box2, mem_product, mem_Icc]
        exact ⟨⟨⟨hb.1, hb.2.1⟩, ⟨hb.2.2.1, hb.2.2.2⟩⟩, hev_le⟩
      exact Set.mem_biUnion hz_mem hwQ
    have hvol_le : volume (E (Real.sqrt N - Cf)) ≤ volume (⋃ z ∈ pts N, Q z) := measure_mono hsub
    rw [measure_biUnion_finset (fun a _ b _ hab => hQ_disj hab) (fun z _ => hQ_meas z),
      Finset.sum_congr rfl (fun z _ => hQ_vol z), Finset.sum_const, nsmul_eq_mul, mul_one,
      hvolE _ (by linarith)] at hvol_le
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hvol_le
    exact hvol_le
  -- Squeeze as N → ∞
  have hinv_sqrt : Tendsto (fun N : ℕ => Cf / Real.sqrt N) atTop (nhds 0) := by
    have hsq : Tendsto (fun N : ℕ => Real.sqrt (N : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    exact tendsto_const_nhds.div_atTop hsq
  have hinv_N : Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim_hi : Tendsto (fun N : ℕ => (2 * Real.pi / Real.sqrt p) * (1 + Cf / Real.sqrt N) ^ 2 - 1 / (N : ℝ))
      atTop (nhds (2 * Real.pi / Real.sqrt p)) := by
    have h1 : Tendsto (fun N : ℕ => (2 * Real.pi / Real.sqrt p) * (1 + Cf / Real.sqrt N) ^ 2)
        atTop (nhds ((2 * Real.pi / Real.sqrt p) * (1 + 0) ^ 2)) :=
      ((tendsto_const_nhds.add hinv_sqrt).pow 2).const_mul _
    simpa using h1.sub hinv_N
  have hlim_lo : Tendsto (fun N : ℕ => (2 * Real.pi / Real.sqrt p) * (1 - Cf / Real.sqrt N) ^ 2 - 1 / (N : ℝ))
      atTop (nhds (2 * Real.pi / Real.sqrt p)) := by
    have h1 : Tendsto (fun N : ℕ => (2 * Real.pi / Real.sqrt p) * (1 - Cf / Real.sqrt N) ^ 2)
        atTop (nhds ((2 * Real.pi / Real.sqrt p) * (1 - 0) ^ 2)) :=
      ((tendsto_const_nhds.sub hinv_sqrt).pow 2).const_mul _
    simpa using h1.sub hinv_N
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim_lo hlim_hi ?_ ?_
  · filter_upwards [eventually_ge_atTop (Nat.ceil (Cf ^ 2) + 1)] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hCf_le : Cf ≤ Real.sqrt N := by
      rw [Real.le_sqrt hCf_nn hNpos.le]
      have : Cf ^ 2 ≤ (Nat.ceil (Cf ^ 2) : ℝ) := Nat.le_ceil _
      have : (Nat.ceil (Cf ^ 2) : ℝ) ≤ N := by exact_mod_cast (show Nat.ceil (Cf ^ 2) ≤ N by omega)
      linarith
    have hlo := hlower N hCf_le
    rw [hpts_card N, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hlo
    have hsq_eq : (Real.sqrt N - Cf) ^ 2 / (N : ℝ) = (1 - Cf / Real.sqrt N) ^ 2 := by
      have hs0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      calc (Real.sqrt N - Cf) ^ 2 / (N : ℝ)
          = (Real.sqrt N - Cf) ^ 2 / Real.sqrt N ^ 2 := by rw [hsq]
        _ = (1 - Cf / Real.sqrt N) ^ 2 := by field_simp [hs0]
    have hdiv := div_le_div_of_nonneg_right hlo hNpos.le
    rw [mul_div_assoc, hsq_eq] at hdiv
    conv_rhs at hdiv => rw [add_div]
    linarith
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hhi := hupper N
    rw [hpts_card N, Nat.cast_add, Nat.cast_one, Nat.cast_sum] at hhi
    have hsq_eq : (Real.sqrt N + Cf) ^ 2 / (N : ℝ) = (1 + Cf / Real.sqrt N) ^ 2 := by
      have hs0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
      have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
      calc (Real.sqrt N + Cf) ^ 2 / (N : ℝ)
          = (Real.sqrt N + Cf) ^ 2 / Real.sqrt N ^ 2 := by rw [hsq]
        _ = (1 + Cf / Real.sqrt N) ^ 2 := by field_simp [hs0]
    have hdiv := div_le_div_of_nonneg_right hhi hNpos.le
    rw [mul_div_assoc, hsq_eq] at hdiv
    conv_lhs at hdiv => rw [add_div]
    linarith

/-- Boundedness of interval sums of `χ` over any interval `Ioc a b`: `|∑_{d ∈ Ioc a b} χ(d)| ≤ p`. -/
private lemma abs_sum_Ioc_chiZ_le (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) (a b : ℕ) :
    |∑ d ∈ Ioc a b, chiZ p d| ≤ p := by
  have hblock : ∀ k : ℕ, ∑ d ∈ Ioc k (k + p), chiZ p d = 0 := by
    intro k
    have hbij : ∑ d ∈ Ioc k (k + p), chiZ p d = ∑ r ∈ range p, chiZ p r := by
      refine Finset.sum_nbij (fun d => d % p) ?_ ?_ ?_ ?_
      · intro d _; exact mem_range.mpr (Nat.mod_lt _ hp.pos)
      · intro x hx y hy hxy
        simp only [mem_coe, mem_Ioc] at hx hy
        dsimp only at hxy
        have hq : x / p = y / p := by
          have h1 := Nat.div_add_mod x p
          have h2 := Nat.div_add_mod y p
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have : p * (y / p) ≥ p * (x / p + 1) := Nat.mul_le_mul_left p hlt
            rw [mul_add, mul_one] at this; omega
          · have : p * (x / p) ≥ p * (y / p + 1) := Nat.mul_le_mul_left p hgt
            rw [mul_add, mul_one] at this; omega
        rw [← Nat.div_add_mod x p, ← Nat.div_add_mod y p, hq, hxy]
      · intro r hr
        simp only [mem_coe, mem_range] at hr
        have hkm : k % p < p := Nat.mod_lt k hp.pos
        -- Find the unique d ∈ (k, k + p] with d % p = r
        by_cases hkr : k % p < r
        · refine ⟨p * (k / p) + r, mem_coe.mpr (mem_Ioc.mpr ⟨?_, ?_⟩), ?_⟩
          · have := Nat.div_add_mod k p; omega
          · have := Nat.div_add_mod k p; omega
          · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
        · refine ⟨p * (k / p + 1) + r, mem_coe.mpr (mem_Ioc.mpr ⟨?_, ?_⟩), ?_⟩
          · have := Nat.div_add_mod k p; rw [mul_add, mul_one]; omega
          · have := Nat.div_add_mod k p; rw [mul_add, mul_one]; omega
          · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
      · intro d _
        rw [Int.natCast_emod, chiZ_mod]
    rw [hbij, sum_chiZ_range p hp hp8]
  -- Reduce b - a modulo p by strong induction on b - a
  suffices ∀ len : ℕ, ∀ a b : ℕ, b - a = len → |∑ d ∈ Ioc a b, chiZ p d| ≤ p from
    this (b - a) a b rfl
  intro len
  induction len using Nat.strong_induction_on with
  | _ len ih =>
    intro a b hlen
    by_cases hlt : b - a ≤ p
    · calc
        |∑ d ∈ Ioc a b, chiZ p d| ≤ ∑ d ∈ Ioc a b, |chiZ p d| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Ioc a b, (1 : ℤ) := Finset.sum_le_sum fun d _ => abs_chiZ_le_one p d
        _ = (Ioc a b).card := by simp
        _ ≤ p := by rw [Nat.card_Ioc]; exact_mod_cast hlt
    · have hsplit : Ioc a b = Ioc a (a + p) ∪ Ioc (a + p) b := by
        ext x; simp only [mem_Ioc, mem_union]; omega
      have hdisj : Disjoint (Ioc a (a + p)) (Ioc (a + p) b) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_Ioc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj, hblock a, zero_add]
      exact ih (b - (a + p)) (by omega) (a + p) b rfl

/-- Dirichlet hyperbola identity for `∑_{n=1}^N ∑_{d ∣ n} χ(d)`. -/
private lemma dirichlet_hyperbola_chiZ (p N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, chiZ p d =
      (∑ d ∈ Icc 1 (Nat.sqrt N), ((N / d : ℕ) : ℤ) * chiZ p d) +
      ∑ k ∈ Icc 1 (Nat.sqrt N), ∑ d ∈ Ioc (Nat.sqrt N) (N / k), chiZ p d := by
  let M := Nat.sqrt N
  let P := (Icc 1 N ×ˢ Icc 1 N).filter (fun dk => dk.1 * dk.2 ≤ N)
  -- Step 1: ∑_{n=1}^N ∑_{d ∣ n} χ(d) = ∑_{(d,k) ∈ P} χ(d)
  have h1 : ∑ n ∈ Icc 1 N, ∑ d ∈ n.divisors, chiZ p d = ∑ dk ∈ P, chiZ p dk.1 := by
    have hmap : ∀ dk ∈ P, dk.1 * dk.2 ∈ Icc 1 N := by
      rintro ⟨d, k⟩ hdk
      simp only [P, mem_filter, mem_product, mem_Icc] at hdk ⊢
      exact ⟨by nlinarith, hdk.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun n hn => ?_
    simp only [mem_Icc] at hn
    refine Finset.sum_nbij (fun d => (d, n / d)) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [Nat.mem_divisors] at hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd.1 (by omega)
      have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd.1) hd_pos
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd.1
      simp only [mem_filter, P, mem_product, mem_Icc]
      exact ⟨⟨⟨⟨by omega, by nlinarith⟩, ⟨by omega, by nlinarith⟩⟩, by omega⟩, hmul⟩
    · intro a _ b _ h; exact congrArg Prod.fst h
    · rintro ⟨d, k⟩ hdk
      simp only [mem_coe, mem_filter, P, mem_product, mem_Icc] at hdk
      refine ⟨d, mem_coe.mpr (Nat.mem_divisors.mpr ⟨⟨k, hdk.2.symm⟩, by omega⟩), ?_⟩
      exact Prod.ext rfl (by dsimp only; rw [← hdk.2, Nat.mul_div_cancel_left k (by omega)])
    · intro _ _; rfl
  -- Step 2: Split P into d ≤ M and d > M
  let P1 := P.filter (fun dk => dk.1 ≤ M)
  let P2 := P.filter (fun dk => ¬ dk.1 ≤ M)
  have hsplit := Finset.sum_filter_add_sum_filter_not (s := P) (fun dk => dk.1 ≤ M) (fun dk => chiZ p dk.1)
  have hP1 : ∑ dk ∈ P1, chiZ p dk.1 = ∑ d ∈ Icc 1 M, ((N / d : ℕ) : ℤ) * chiZ p d := by
    have hmap : ∀ dk ∈ P1, dk.1 ∈ Icc 1 M := by
      rintro ⟨d, k⟩ hdk
      simp only [P1, P, mem_filter, mem_product, mem_Icc] at hdk ⊢
      exact ⟨hdk.1.1.1.1, hdk.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun d hd => ?_
    simp only [mem_Icc] at hd
    have hconst : ∑ dk ∈ P1.filter (fun dk => dk.1 = d), chiZ p dk.1 =
        ((P1.filter (fun dk => dk.1 = d)).card : ℤ) * chiZ p d := by
      rw [Finset.sum_congr rfl (fun dk hdk => by rw [(mem_filter.mp hdk).2]),
        Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    congr 2
    have hbij : (P1.filter (fun dk => dk.1 = d)).card = (Icc 1 (N / d)).card := by
      refine Finset.card_nbij Prod.snd ?_ ?_ ?_
      · rintro ⟨a, k⟩ hak
        simp only [mem_coe, mem_filter, P1, P, mem_product, mem_Icc] at hak ⊢
        refine ⟨hak.1.1.1.2.1, ?_⟩
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm, ← hak.2]
        exact hak.1.1.2
      · rintro ⟨a1, k1⟩ h1 ⟨a2, k2⟩ h2 hk
        simp only [mem_coe, mem_filter] at h1 h2
        exact Prod.ext (h1.2.trans h2.2.symm) hk
      · intro k hk
        simp only [mem_coe, mem_Icc] at hk
        have hdk : d * k ≤ N := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hk.2
        have hdleN : d ≤ N := le_trans (Nat.le_mul_of_pos_right d (by omega)) hdk
        have hkleN : k ≤ N := le_trans (Nat.le_mul_of_pos_left k (by omega)) hdk
        refine ⟨(d, k), mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hd.1, hdleN⟩, mem_Icc.mpr ⟨hk.1, hkleN⟩⟩, hdk⟩,
          hd.2⟩, rfl⟩), rfl⟩
    rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
  have hP2 : ∑ dk ∈ P2, chiZ p dk.1 = ∑ k ∈ Icc 1 M, ∑ d ∈ Ioc M (N / k), chiZ p d := by
    have hmap : ∀ dk ∈ P2, dk.2 ∈ Icc 1 M := by
      rintro ⟨d, k⟩ hdk
      simp only [P2, P, mem_filter, mem_product, mem_Icc] at hdk ⊢
      refine ⟨hdk.1.1.2.1, ?_⟩
      have hMlt : N < (M + 1) * (M + 1) := Nat.lt_succ_sqrt N
      have hdg : M + 1 ≤ d := by omega
      have hkm : (M + 1) * k ≤ N := le_trans (Nat.mul_le_mul_right k hdg) hdk.1.2
      by_contra hgt
      have hkg : M + 1 ≤ k := by omega
      have : (M + 1) * (M + 1) ≤ (M + 1) * k := Nat.mul_le_mul_left _ hkg
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [mem_Icc] at hk
    refine Finset.sum_nbij Prod.fst ?_ ?_ ?_ ?_
    · rintro ⟨d, b⟩ hdb
      simp only [mem_filter, P2, P, mem_product, mem_Icc, mem_Ioc] at hdb ⊢
      refine ⟨by omega, ?_⟩
      rw [Nat.le_div_iff_mul_le (by omega), ← hdb.2]
      exact hdb.1.1.2
    · rintro ⟨d1, k1⟩ h1 ⟨d2, k2⟩ h2 hd
      simp only [mem_coe, mem_filter] at h1 h2
      exact Prod.ext hd (h1.2.trans h2.2.symm)
    · intro d hd
      simp only [mem_coe, mem_Ioc] at hd
      have hdk : d * k ≤ N := (Nat.le_div_iff_mul_le (by omega)).mp hd.2
      have hdleN : d ≤ N := le_trans (Nat.le_mul_of_pos_right d (by omega)) hdk
      have hkleN : k ≤ N := le_trans (Nat.le_mul_of_pos_left k (by omega)) hdk
      refine ⟨(d, k), mem_coe.mpr (mem_filter.mpr ⟨mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hdleN⟩, mem_Icc.mpr ⟨hk.1, hkleN⟩⟩, hdk⟩,
        by omega⟩, rfl⟩), rfl⟩
    · intro _ _; rfl
  rw [h1, ← hsplit]
  exact congrArg₂ (· + ·) hP1 hP2

/-- Second evaluation of `(1/N) ∑_{n=1}^N R(n)` via Dirichlet's hyperbola method. -/
private lemma tendsto_hyperbola_avg (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) :
    Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (repCount p n : ℝ)) / (N : ℝ))
      atTop (nhds (2 * ((Real.pi / Real.sqrt p) * (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℝ)))) := by
  -- Express (∑_{n=1}^N R(n)) / N = 2 * (∑_{d=1}^M χ(d)/d + err1 + err2)
  have hsqrt_atTop : Tendsto Nat.sqrt atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b * b, fun n hn => ?_⟩
    exact Nat.le_sqrt.mpr hn
  have hmain := (tendsto_L_chi p hp hp8).comp hsqrt_atTop
  have herr : Tendsto (fun N : ℕ =>
      (∑ n ∈ Icc 1 N, (repCount p n : ℝ)) / (N : ℝ) -
        2 * ∑ d ∈ Icc 1 (Nat.sqrt N), (chiZ p d : ℝ) / (d : ℝ)) atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hbd_lim : Tendsto (fun N : ℕ => (2 * (1 + (p : ℝ))) / Real.sqrt N) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hbd_lim
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hsumR : ∑ n ∈ Icc 1 N, (repCount p n : ℝ) =
        2 * (((∑ d ∈ Icc 1 (Nat.sqrt N), ((N / d : ℕ) : ℤ) * chiZ p d) +
          ∑ k ∈ Icc 1 (Nat.sqrt N), ∑ d ∈ Ioc (Nat.sqrt N) (N / k), chiZ p d : ℤ) : ℝ) := by
      have hZ : (∑ n ∈ Icc 1 N, (repCount p n : ℤ)) =
          2 * ((∑ d ∈ Icc 1 (Nat.sqrt N), ((N / d : ℕ) : ℤ) * chiZ p d) +
            ∑ k ∈ Icc 1 (Nat.sqrt N), ∑ d ∈ Ioc (Nat.sqrt N) (N / k), chiZ p d) := by
        rw [← dirichlet_hyperbola_chiZ p N, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [mem_Icc] at hn
        exact repCount_eq_two_mul_sum_chiZ p n hp hp8 (by omega)
      exact_mod_cast hZ
    rw [hsumR, Real.norm_eq_abs]
    simp only [Int.cast_add, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    set M := Nat.sqrt N
    have hM_le : (M : ℝ) ≤ Real.sqrt N := by
      rw [Real.le_sqrt (by positivity) hNpos.le, sq]
      exact_mod_cast Nat.sqrt_le N
    have hrewrite :
        2 * ((∑ d ∈ Icc 1 M, ((N / d : ℕ) : ℝ) * (chiZ p d : ℝ)) +
            ∑ k ∈ Icc 1 M, ∑ d ∈ Ioc M (N / k), (chiZ p d : ℝ)) / (N : ℝ) -
          2 * ∑ d ∈ Icc 1 M, (chiZ p d : ℝ) / (d : ℝ) =
        (2 / (N : ℝ)) *
          ((∑ d ∈ Icc 1 M, (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * (chiZ p d : ℝ)) +
            ∑ k ∈ Icc 1 M, ∑ d ∈ Ioc M (N / k), (chiZ p d : ℝ)) := by
      have h1 : ∑ d ∈ Icc 1 M, (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * (chiZ p d : ℝ) =
          (∑ d ∈ Icc 1 M, ((N / d : ℕ) : ℝ) * (chiZ p d : ℝ)) -
            (N : ℝ) * ∑ d ∈ Icc 1 M, (chiZ p d : ℝ) / (d : ℝ) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun d _ => by ring
      rw [h1]
      field_simp [hNpos.ne']
      ring
    rw [hrewrite, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / (N : ℝ))]
    have hterm1 : |∑ d ∈ Icc 1 M, (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * (chiZ p d : ℝ)| ≤ (M : ℝ) := by
      calc
        |∑ d ∈ Icc 1 M, (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * (chiZ p d : ℝ)|
            ≤ ∑ d ∈ Icc 1 M, |(((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * (chiZ p d : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _d ∈ Icc 1 M, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d hd => ?_
          rw [mem_Icc] at hd
          have hdpos : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
          rw [abs_mul]
          have hfrac : |((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)| ≤ 1 := by
            have h1 : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
              rw [le_div_iff₀ hdpos]
              exact_mod_cast Nat.div_mul_le_self N d
            have h2 : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := by
              rw [div_lt_iff₀ hdpos]
              have hlt : N < (N / d + 1) * d := by
                have := Nat.div_add_mod N d
                have := Nat.mod_lt N (show 0 < d by omega)
                nlinarith
              exact_mod_cast hlt
            rw [abs_le]; constructor <;> linarith
          have hchi1 : |(chiZ p d : ℝ)| ≤ 1 := by exact_mod_cast abs_chiZ_le_one p d
          nlinarith [abs_nonneg (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)), abs_nonneg (chiZ p d : ℝ)]
        _ = (M : ℝ) := by simp [Nat.card_Icc]
    have hterm2 : |∑ k ∈ Icc 1 M, ∑ d ∈ Ioc M (N / k), (chiZ p d : ℝ)| ≤ (M : ℝ) * (p : ℝ) := by
      calc
        |∑ k ∈ Icc 1 M, ∑ d ∈ Ioc M (N / k), (chiZ p d : ℝ)|
            ≤ ∑ k ∈ Icc 1 M, |∑ d ∈ Ioc M (N / k), (chiZ p d : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _k ∈ Icc 1 M, (p : ℝ) := by
          refine Finset.sum_le_sum fun k _ => ?_
          have hZ := abs_sum_Ioc_chiZ_le p hp hp8 M (N / k)
          exact_mod_cast hZ
        _ = (M : ℝ) * (p : ℝ) := by simp [Nat.card_Icc]
    have hsum_abs : |((∑ d ∈ Icc 1 M, (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * (chiZ p d : ℝ)) +
          ∑ k ∈ Icc 1 M, ∑ d ∈ Ioc M (N / k), (chiZ p d : ℝ))| ≤ (M : ℝ) * (1 + (p : ℝ)) := by
      calc
        _ ≤ |∑ d ∈ Icc 1 M, (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * (chiZ p d : ℝ)| +
            |∑ k ∈ Icc 1 M, ∑ d ∈ Ioc M (N / k), (chiZ p d : ℝ)| := abs_add_le _ _
        _ ≤ (M : ℝ) + (M : ℝ) * (p : ℝ) := add_le_add hterm1 hterm2
        _ = (M : ℝ) * (1 + (p : ℝ)) := by ring
    calc
      2 / (N : ℝ) * |((∑ d ∈ Icc 1 M, (((N / d : ℕ) : ℝ) - (N : ℝ) / (d : ℝ)) * (chiZ p d : ℝ)) +
            ∑ k ∈ Icc 1 M, ∑ d ∈ Ioc M (N / k), (chiZ p d : ℝ))|
          ≤ 2 / (N : ℝ) * ((M : ℝ) * (1 + (p : ℝ))) := by gcongr
      _ ≤ 2 / (N : ℝ) * (Real.sqrt N * (1 + (p : ℝ))) := by gcongr
      _ = (2 * (1 + (p : ℝ))) / Real.sqrt N := by
        have hs0 : Real.sqrt N ≠ 0 := (Real.sqrt_pos.mpr hNpos).ne'
        have hsq : Real.sqrt N ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
        calc 2 / (N : ℝ) * (Real.sqrt N * (1 + (p : ℝ)))
            = 2 / Real.sqrt N ^ 2 * (Real.sqrt N * (1 + (p : ℝ))) := by rw [hsq]
          _ = (2 * (1 + (p : ℝ))) / Real.sqrt N := by field_simp [hs0]
  have hcomb := (hmain.const_mul 2).add herr
  simpa using hcomb

/-- Main identity: for every prime `p ≡ 7 (mod 8)`, `∑_{x=1}^{(p-1)/2} (x/p) = h(-p)`. -/
theorem dirichlet_class_number_seven_mod_eight (p : ℕ) (hp : p.Prime) (hp8 : p % 8 = 7) :
    (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x) = (OMA.S_oeis_a319882.h p : ℤ) := by
  -- Limit 1: from ellipse lattice-point counting over all reduced forms
  have hlim1 : Tendsto (fun N : ℕ => (∑ n ∈ Icc 1 N, (repCount p n : ℝ)) / (N : ℝ))
      atTop (nhds (((redFinset p).card : ℝ) * (2 * Real.pi / Real.sqrt p))) := by
    have hsum : Tendsto (fun N : ℕ => ∑ f ∈ redFinset p,
        (∑ n ∈ Icc 1 N, (repFormCount f n : ℝ)) / (N : ℝ))
        atTop (nhds (∑ _f ∈ redFinset p, (2 * Real.pi / Real.sqrt p))) :=
      tendsto_finsetSum _ fun f hf => tendsto_ellipse_avg p hp.pos ((mem_redFinset_iff hp.pos _).mp hf)
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    refine hsum.congr fun N => ?_
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun n _ => ?_
    simp [repCount]
  -- Limit 2: from Dirichlet hyperbola + L(1, χ)
  have hlim2 := tendsto_hyperbola_avg p hp hp8
  have heqR := tendsto_nhds_unique hlim1 hlim2
  have hfac_pos : 0 < 2 * Real.pi / Real.sqrt p := by
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr (by exact_mod_cast hp.pos)
    positivity
  have hR_eq : (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℝ) = ((redFinset p).card : ℝ) := by
    apply mul_left_cancel₀ hfac_pos.ne'
    linear_combination -heqR
  have hZ_eq : (∑ x ∈ Icc 1 ((p - 1) / 2), chiZ p x : ℤ) = ((redFinset p).card : ℤ) := by
    exact_mod_cast hR_eq
  rw [hZ_eq, redFinset_card_eq_h p hp.pos]

end OMA.P_oeis_a319882_R1_H2

theorem OMA.solution : OMA.R_oeis_a319882_R1.H2 := by
  intro p hp hp8
  exact OMA.P_oeis_a319882_R1_H2.dirichlet_class_number_seven_mod_eight p hp hp8

