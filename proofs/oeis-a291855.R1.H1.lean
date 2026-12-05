import OMAReductions.R_oeis_a291855_R1

-- Problem: Step H1 of oeis-a291855.R1 (Swan theorem for Mersenne-prime trinomials over GF(2))
-- Upstream: reductions/oeis-a291855.R1.lean (declaration OMA.R_oeis_a291855_R1.H1)
-- Credit: @KoteevichBro

namespace OeisA291855R1H1Proof

open Polynomial

private lemma two_pow_sub_one_dvd {d q : ℕ} : 2 ^ d - 1 ∣ 2 ^ (d * q) - 1 := by
  have hZ : ((2 ^ d - 1 : ℕ) : ℤ) ∣ ((2 ^ (d * q) - 1 : ℕ) : ℤ) := by
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    have h2 : 1 ≤ 2 ^ (d * q) := Nat.one_le_two_pow
    rw [Nat.cast_sub h1, Nat.cast_sub h2, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    clear h1 h2
    simp only [Nat.cast_ofNat]
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, pow_add]
      have hrewrite : (2 : ℤ) ^ (d * q) * (2 : ℤ) ^ d - 1 =
          ((2 : ℤ) ^ (d * q) - 1) * (2 : ℤ) ^ d + ((2 : ℤ) ^ d - 1) := by ring
      rw [hrewrite]
      exact dvd_add (dvd_mul_of_dvd_left ih _) (dvd_refl _)
  exact Int.natCast_dvd_natCast.mp hZ

private lemma prime_of_mersenne_prime {n : ℕ} (hM : (2 ^ n - 1).Prime) : n.Prime := by
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> norm_num at hM
  rw [Nat.prime_def_lt]
  refine ⟨hn2, fun d hdn hd => ?_⟩
  obtain ⟨q, rfl⟩ := hd
  by_cases hd1 : d = 1
  · exact hd1
  exfalso
  have hd0 : d ≠ 0 := by rintro rfl; simp at hn2
  have hq0 : q ≠ 0 := by rintro rfl; simp at hn2
  have hq1 : q ≠ 1 := by rintro rfl; simp at hdn
  have hd_gt : 1 < d := by omega
  have hq_gt : 1 < q := by omega
  have hdvd : 2 ^ d - 1 ∣ 2 ^ (d * q) - 1 := two_pow_sub_one_dvd
  have hlt1 : 1 < 2 ^ d - 1 := by
    have : 4 ≤ 2 ^ d := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_gt
    omega
  have hlt2 : 2 ^ d - 1 < 2 ^ (d * q) - 1 := by
    have hdq : d < d * q := by nlinarith
    have hp : 2 ^ d < 2 ^ (d * q) := Nat.pow_lt_pow_right (by decide) hdq
    have h1 : 1 ≤ 2 ^ d := Nat.one_le_two_pow
    omega
  rcases hM.eq_one_or_self_of_dvd (2 ^ d - 1) hdvd with h1 | h2 <;> omega

private lemma trinomial_natDegree {R : Type*} [CommRing R] [Nontrivial R]
    {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    (X ^ n + X ^ j + 1 : Polynomial R).natDegree = n := by
  have h1 : (X ^ j + 1 : Polynomial R).natDegree < (X ^ n : Polynomial R).natDegree := by
    rw [natDegree_X_pow]
    have hdeg1 : (X ^ j + 1 : Polynomial R).natDegree ≤
        max (X ^ j : Polynomial R).natDegree (1 : Polynomial R).natDegree :=
      natDegree_add_le _ _
    simp only [natDegree_X_pow, natDegree_one] at hdeg1
    omega
  rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]

private lemma trinomial_monic {R : Type*} [CommRing R]
    {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    (X ^ n + X ^ j + 1 : Polynomial R).Monic := by
  nontriviality R
  rw [Polynomial.Monic, Polynomial.leadingCoeff, trinomial_natDegree hj0 hjn]
  simp [coeff_X_pow, coeff_one, Nat.ne_of_gt hjn, Nat.ne_of_gt (lt_trans hj0 hjn)]

private lemma trinomial_coeff_zero {R : Type*} [CommRing R]
    {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    (X ^ n + X ^ j + 1 : Polynomial R).coeff 0 = 1 := by
  simp [coeff_X_pow, show 0 ≠ j by omega, show 0 ≠ n by omega]

private lemma natDegree_reverse_le_self {R : Type*} [Semiring R] (f : Polynomial R) :
    f.reverse.natDegree ≤ f.natDegree := by
  rw [natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_reverse, revAt_eq_self_of_lt hm]
  exact coeff_eq_zero_of_natDegree_lt hm

private lemma trinomial_reverse {R : Type*} [CommRing R] [Nontrivial R]
    {n j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    (X ^ n + X ^ j + 1 : Polynomial R).reverse = X ^ n + X ^ (n - j) + 1 := by
  have hdeg : (X ^ n + X ^ j + 1 : Polynomial R).natDegree = n := trinomial_natDegree hj0 hjn
  ext m
  by_cases hmn : m ≤ n
  · rw [coeff_reverse, hdeg, revAt_le hmn]
    simp only [coeff_add, coeff_X_pow, coeff_one]
    have h1 : (n - m = n) ↔ (m = 0) := by omega
    have h2 : (n - m = j) ↔ (m = n - j) := by omega
    have h3 : (n - m = 0) ↔ (m = n) := by omega
    simp only [h1, h2, h3]
    ring
  · have hmgt : n < m := by omega
    have hrev_le : (X ^ n + X ^ j + 1 : Polynomial R).reverse.natDegree ≤ n :=
      le_trans (natDegree_reverse_le_self _) (le_of_eq hdeg)
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hrev_le hmgt)]
    simp only [coeff_add, coeff_X_pow, coeff_one,
      show m ≠ n by omega, show m ≠ n - j by omega, show m ≠ 0 by omega, ↓reduceIte, add_zero]

private lemma irreducible_reverse_of_coeff_zero_ne_zero {K : Type*} [Field K]
    {f : Polynomial K} (hf : Irreducible f) (h0 : f.coeff 0 ≠ 0) :
    Irreducible f.reverse := by
  have hdeg : f.reverse.natDegree = f.natDegree := by
    apply le_antisymm (natDegree_reverse_le_self f)
    apply le_natDegree_of_ne_zero
    rw [coeff_reverse, revAt_le (le_refl _), Nat.sub_self]
    exact h0
  have hrev2 : f.reverse.reverse = f := by
    ext m
    by_cases hm : m ≤ f.natDegree
    · rw [coeff_reverse, hdeg, revAt_le hm, coeff_reverse,
        revAt_le (Nat.sub_le _ _), Nat.sub_sub_self hm]
    · have hgt : f.natDegree < m := by omega
      have hle : f.reverse.reverse.natDegree ≤ f.natDegree :=
        le_trans (natDegree_reverse_le_self _) (le_of_eq hdeg)
      rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hle hgt),
        coeff_eq_zero_of_natDegree_lt hgt]
  have hnu : ¬ IsUnit f.reverse := by
    intro hu
    have hdeg0 : f.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hu
    rw [hdeg] at hdeg0
    exact hf.not_isUnit (isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq hf.ne_zero).mpr hdeg0))
  refine ⟨hnu, fun g h hgh => ?_⟩
  have hrev_ne : f.reverse ≠ 0 := by
    intro hzero
    rw [hzero] at hrev2
    simp at hrev2
    exact hf.ne_zero hrev2.symm
  have hg0 : g ≠ 0 := by rintro rfl; rw [zero_mul] at hgh; exact hrev_ne hgh
  have hh0 : h ≠ 0 := by rintro rfl; rw [mul_zero] at hgh; exact hrev_ne hgh
  have hcoeff0 : f.reverse.coeff 0 ≠ 0 := by
    rw [coeff_reverse, revAt_le (Nat.zero_le _), Nat.sub_zero]
    exact leadingCoeff_ne_zero.mpr hf.ne_zero
  have hmul0 : g.coeff 0 * h.coeff 0 ≠ 0 := by
    rw [← mul_coeff_zero, ← hgh]
    exact hcoeff0
  have hgc0 : g.coeff 0 ≠ 0 := left_ne_zero_of_mul hmul0
  have hhc0 : h.coeff 0 ≠ 0 := right_ne_zero_of_mul hmul0
  have hlc : g.leadingCoeff * h.leadingCoeff ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hg0) (leadingCoeff_ne_zero.mpr hh0)
  have hf_eq : f = g.reverse * h.reverse := by
    rw [← hrev2, hgh, reverse_mul hlc]
  rcases hf.isUnit_or_isUnit hf_eq with hgu | hhu
  · left
    have hdg : g.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hgu
    have hgdeg : g.natDegree = 0 := by
      have : g.reverse.natDegree = g.natDegree := by
        apply le_antisymm (natDegree_reverse_le_self g)
        apply le_natDegree_of_ne_zero
        rw [coeff_reverse, revAt_le (le_refl _), Nat.sub_self]
        exact hgc0
      omega
    exact isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq hg0).mpr hgdeg)
  · right
    have hdh : h.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit hhu
    have hhdeg : h.natDegree = 0 := by
      have : h.reverse.natDegree = h.natDegree := by
        apply le_antisymm (natDegree_reverse_le_self h)
        apply le_natDegree_of_ne_zero
        rw [coeff_reverse, revAt_le (le_refl _), Nat.sub_self]
        exact hhc0
      omega
    exact isUnit_iff_degree_eq_zero.mpr ((degree_eq_iff_natDegree_eq hh0).mpr hhdeg)

private lemma mod_three_eq_two_of_irred_two {n : ℕ} (hn7 : 7 ≤ n) (hn_prime : n.Prime)
    (hirr : Irreducible (X ^ n + X ^ 2 + 1 : Polynomial (ZMod 2))) : n % 3 = 2 := by
  have hne0 : n % 3 ≠ 0 := by
    intro h0
    have h3dvd : 3 ∣ n := Nat.dvd_of_mod_eq_zero h0
    rcases hn_prime.eq_one_or_self_of_dvd 3 h3dvd with h1 | h3 <;> omega
  by_contra hne2
  have hmod1 : n % 3 = 1 := by omega
  set m := n / 3
  have hn_eq : n = 3 * m + 1 := by omega
  let d : Polynomial (ZMod 2) := X ^ 2 + X + 1
  have hd_dvd_cube : d ∣ (X ^ 3 - 1 : Polynomial (ZMod 2)) :=
    ⟨X - 1, by dsimp [d]; ring⟩
  have hd_dvd_pow : d ∣ (X ^ (3 * m) - 1 : Polynomial (ZMod 2)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Nat.mul_succ, pow_add]
      have hrew : (X ^ (3 * m) * X ^ 3 - 1 : Polynomial (ZMod 2)) =
          (X ^ (3 * m) - 1) * X ^ 3 + (X ^ 3 - 1) := by ring
      rw [hrew]
      exact dvd_add (dvd_mul_of_dvd_left ih _) hd_dvd_cube
  have hd_dvd_f : d ∣ (X ^ n + X ^ 2 + 1 : Polynomial (ZMod 2)) := by
    rw [hn_eq, pow_succ]
    have hrew : (X ^ (3 * m) * X + X ^ 2 + 1 : Polynomial (ZMod 2)) =
        X * (X ^ (3 * m) - 1) + d := by
      dsimp [d]; ring
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right hd_dvd_pow X) (dvd_refl d)
  obtain ⟨q, hq⟩ := hd_dvd_f
  have hd_deg : d.natDegree = 2 := by
    have h1 : (X + 1 : Polynomial (ZMod 2)).natDegree < (X ^ 2 : Polynomial (ZMod 2)).natDegree := by
      rw [show (X + 1 : Polynomial (ZMod 2)) = X + C 1 by simp, natDegree_X_pow, natDegree_X_add_C]
      decide
    dsimp [d]
    rw [add_assoc, natDegree_add_eq_left_of_natDegree_lt h1, natDegree_X_pow]
  have hf_deg : (X ^ n + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = n :=
    trinomial_natDegree (by decide) (by omega)
  have hd_ne : d ≠ 0 := by intro h0; rw [h0] at hd_deg; simp at hd_deg
  have hq_ne : q ≠ 0 := by rintro rfl; simp at hq; exact hirr.ne_zero hq
  rcases hirr.isUnit_or_isUnit hq with hdu | hqu
  · have := natDegree_eq_zero_of_isUnit hdu; omega
  · have hqdeg : q.natDegree = 0 := natDegree_eq_zero_of_isUnit hqu
    have hmul : (X ^ n + X ^ 2 + 1 : Polynomial (ZMod 2)).natDegree = d.natDegree + q.natDegree := by
      rw [hq, natDegree_mul hd_ne hq_ne]
    omega

/-!
## Elementary ZMod 8 & polynomial helpers (zero heavy case splits)
-/

private abbrev cast82 : ZMod 8 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 8) (ZMod 2)

private lemma cast82_val (c : ZMod 8) : cast82 c = ((c.val : ℕ) : ZMod 2) := by
  have : c = (c.val : ZMod 8) := (ZMod.natCast_zmod_val c).symm
  conv_lhs => rw [this]
  rw [map_natCast]

private lemma cast82_eq_zero_iff_dvd (c : ZMod 8) : cast82 c = 0 ↔ 2 ∣ c.val := by
  rw [cast82_val, ZMod.natCast_eq_zero_iff]

private lemma cast82_surjective : Function.Surjective cast82 := by
  intro y
  exact ⟨(y.val : ZMod 8), by rw [map_natCast, ZMod.natCast_zmod_val]⟩

private lemma cast82_eq_zero_iff (c : ZMod 8) : cast82 c = 0 ↔ ∃ d : ZMod 8, c = 2 * d := by
  constructor
  · intro h
    obtain ⟨m, hm⟩ := (cast82_eq_zero_iff_dvd c).mp h
    refine ⟨(m : ZMod 8), ?_⟩
    rw [← ZMod.natCast_zmod_val c, hm]
    push_cast; rfl
  · rintro ⟨d, rfl⟩
    rw [map_mul, map_ofNat]
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul]

private lemma cast82_sq (c : ZMod 8) : cast82 c ^ 2 = cast82 c := by
  rw [cast82_val]
  have hmod : c.val % 2 = 0 ∨ c.val % 2 = 1 := Nat.mod_two_eq_zero_or_one c.val
  rw [← ZMod.natCast_mod]
  rcases hmod with h | h <;> rw [h] <;> simp

private lemma zmod8_two_mul_eq_zero_imp (c : ZMod 8) (h : 2 * c = 0) : cast82 c = 0 := by
  rw [cast82_eq_zero_iff_dvd]
  have h1 : ((2 * c.val : ℕ) : ZMod 8) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h1
  omega

private lemma zmod8_four_mul_eq_zero_imp (c : ZMod 8) (h : 4 * c = 0) : cast82 c = 0 := by
  rw [cast82_eq_zero_iff_dvd]
  have h1 : ((4 * c.val : ℕ) : ZMod 8) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact h
  rw [ZMod.natCast_eq_zero_iff] at h1
  omega

private lemma zmod8_odd_sq (m : ℕ) (hm : m % 2 = 1) : (m : ZMod 8) * (m : ZMod 8) = 1 := by
  have h8 : ((m * m - 1 : ℕ) : ℕ) % 8 = 0 := by
    set q := m / 2
    have hmq : m = 2 * q + 1 := by omega
    rw [hmq]
    have h1 : (2 * q + 1) * (2 * q + 1) - 1 = 4 * (q * (q + 1)) := by
      have hmul : (2 * q + 1) * (2 * q + 1) = 4 * (q * (q + 1)) + 1 := by ring
      omega
    rw [h1]
    have hev : 2 ∣ q * (q + 1) := by
      rcases Nat.even_or_odd q with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨t * (t + t + 1), by rw [ht]; ring⟩
      · exact ⟨(2 * t + 1) * (t + 1), by rw [ht]; ring⟩
    obtain ⟨r, hr⟩ := hev
    rw [hr]; omega
  have hdvd : 8 ∣ m * m - 1 := Nat.dvd_of_mod_eq_zero h8
  have h0 : ((m * m - 1 : ℕ) : ZMod 8) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  have hm1 : 1 ≤ m := by omega
  have hge : 1 ≤ m * m := by nlinarith
  rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_one] at h0
  exact sub_eq_zero.mp h0

private lemma zmod8_unit_sq (d : ZMod 8) (hd : IsUnit d) : d ^ 2 = 1 := by
  have hne : cast82 d ≠ 0 := by
    obtain ⟨u, hu⟩ := hd.exists_right_inv
    intro h0
    have := congrArg cast82 hu
    rw [map_mul, h0, zero_mul, map_one] at this
    exact zero_ne_one this
  have hodd : d.val % 2 = 1 := by
    have hndvd : ¬ 2 ∣ d.val := fun h => hne ((cast82_eq_zero_iff_dvd d).mpr h)
    omega
  rw [sq, ← ZMod.natCast_zmod_val d]
  exact zmod8_odd_sq d.val hodd

private lemma zmod8_isUnit_of_cast82_ne_zero (d : ZMod 8) (hd : cast82 d ≠ 0) : IsUnit d := by
  have hodd : d.val % 2 = 1 := by
    have hndvd : ¬ 2 ∣ d.val := fun h => hd ((cast82_eq_zero_iff_dvd d).mpr h)
    omega
  rw [isUnit_iff_exists_inv]
  refine ⟨d, ?_⟩
  rw [← ZMod.natCast_zmod_val d]
  exact zmod8_odd_sq d.val hodd

private lemma zmod8_pow_add_two_mul {R : Type*} [CommRing R] (r d : R) (m : ℕ) :
    ∃ q : R, (r + 2 * d) ^ m = r ^ m + (m : R) * r ^ (m - 1) * (2 * d) + 4 * d ^ 2 * q := by
  induction m with
  | zero => exact ⟨0, by simp⟩
  | succ m ih =>
    obtain ⟨q, hq⟩ := ih
    cases m with
    | zero => exact ⟨0, by simp⟩
    | succ m =>
      refine ⟨q * r + (m + 1 : R) * r ^ m + 2 * d * q, ?_⟩
      rw [pow_succ, hq]
      simp only [Nat.add_sub_cancel]
      rw [pow_succ]
      push_cast
      ring

private lemma zmod8_eval_trinomial_add_two_mul {R : Type*} [CommRing R]
    (n k : ℕ) (r d : R) :
    let F : Polynomial R := X ^ n + X ^ k + 1
    ∃ q : R, F.eval (r + 2 * d) = F.eval r + 2 * d * F.derivative.eval r + 4 * d ^ 2 * q := by
  intro F
  obtain ⟨q₁, hq₁⟩ := zmod8_pow_add_two_mul r d n
  obtain ⟨q₂, hq₂⟩ := zmod8_pow_add_two_mul r d k
  refine ⟨q₁ + q₂, ?_⟩
  have hder : F.derivative = C (n : R) * X ^ (n - 1) + C (k : R) * X ^ (k - 1) := by
    simp [F, derivative_add, derivative_X_pow, derivative_one]
  simp only [F, eval_add, eval_pow, eval_X, eval_one, hder, eval_mul, eval_C]
  rw [hq₁, hq₂]
  ring

private lemma eq_prod_X_sub_of_roots {R : Type*} [CommRing R] [Nontrivial R]
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (β : ι → R) :
    ∀ (P : Polynomial R), P.Monic → P.natDegree = s.card →
      (∀ i ∈ s, P.eval (β i) = 0) →
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (β i - β j)) →
      P = ∏ i ∈ s, (X - C (β i)) := by
  induction s using Finset.induction_on with
  | empty =>
    intro P hmon hdeg _ _
    simp only [Finset.card_empty] at hdeg
    simp only [Finset.prod_empty]
    exact eq_one_of_monic_natDegree_zero hmon hdeg
  | @insert a s has ih =>
    intro P hmon hdeg hroot hdiff
    have ha_root : P.IsRoot (β a) := hroot a (Finset.mem_insert_self a s)
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr ha_root
    have hXsub_mon : (X - C (β a) : Polynomial R).Monic := monic_X_sub_C (β a)
    have hQ_mon : Q.Monic := by
      have : (X - C (β a)).leadingCoeff * Q.leadingCoeff = P.leadingCoeff := by
        rw [← leadingCoeff_mul' (by
          rw [hXsub_mon.leadingCoeff, one_mul]
          intro hQ0
          have hP0 : P = 0 := by rw [hPQ, leadingCoeff_eq_zero.mp hQ0, mul_zero]
          exact hmon.ne_zero hP0), ← hPQ]
      rw [hXsub_mon.leadingCoeff, one_mul, hmon.leadingCoeff] at this
      exact this
    have hQ_deg : Q.natDegree = s.card := by
      have hmul : P.natDegree = (X - C (β a)).natDegree + Q.natDegree := by
        rw [hPQ, hXsub_mon.natDegree_mul hQ_mon]
      rw [natDegree_X_sub_C] at hmul
      rw [Finset.card_insert_of_notMem has] at hdeg
      omega
    have hQ_root : ∀ i ∈ s, Q.eval (β i) = 0 := by
      intro i hi
      have h0 : P.eval (β i) = 0 := hroot i (Finset.mem_insert_of_mem hi)
      rw [hPQ, eval_mul, eval_sub, eval_X, eval_C] at h0
      have hne : i ≠ a := fun h => has (h ▸ hi)
      have hu : IsUnit (β i - β a) :=
        hdiff i (Finset.mem_insert_of_mem hi) a (Finset.mem_insert_self a s) hne
      exact hu.mul_right_eq_zero.mp h0
    have hQ_diff : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsUnit (β i - β j) :=
      fun i hi j hj hij =>
        hdiff i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    rw [hPQ, Finset.prod_insert has, ih Q hQ_mon hQ_deg hQ_root hQ_diff]

private lemma prod_derivative_eval_eq_disc {R : Type*} [CommRing R]
    {n : ℕ} (P : Polynomial R) (α : Fin n → R)
    (hP : P = ∏ i : Fin n, (X - C (α i))) :
    let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)
    let Δ : R := ∏ p ∈ pairs, (α p.1 - α p.2)
    ∏ i : Fin n, P.derivative.eval (α i) = (-1 : R) ^ (n * (n - 1) / 2) * Δ ^ 2 := by
  intro pairs Δ
  have hder_eval : ∀ i : Fin n, P.derivative.eval (α i) =
      ∏ j ∈ Finset.univ.erase i, (α i - α j) := by
    intro i
    have hfac : P = (X - C (α i)) * ∏ j ∈ Finset.univ.erase i, (X - C (α j)) := by
      rw [hP, Finset.mul_prod_erase Finset.univ (fun j => X - C (α j)) (Finset.mem_univ i)]
    rw [hfac, derivative_mul, eval_add, eval_mul, eval_mul, derivative_X_sub_C, eval_one,
      one_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero, eval_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp
  have hprod_eq : ∏ i : Fin n, P.derivative.eval (α i) =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2),
        (α p.1 - α p.2) := by
    trans ∏ i : Fin n, ∏ j ∈ Finset.univ.erase i, (α i - α j)
    · exact Finset.prod_congr rfl fun i _ => hder_eval i
    · rw [Finset.prod_filter, Finset.prod_product]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Finset.prod_filter]
      refine Finset.prod_congr ?_ fun j _ => rfl
      ext j
      simp [eq_comm]
  let pairsGt := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.2 < p.1)
  have hdisj : Disjoint pairs pairsGt := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pairs, pairsGt, Finset.mem_filter] at hp1 hp2
    exact lt_asymm hp1.2 hp2.2
  have hunion : pairs ∪ pairsGt =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 ≠ p.2) := by
    ext p
    simp only [pairs, pairsGt, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    exact ne_iff_lt_or_gt.symm
  have hgt_eq : ∏ p ∈ pairsGt, (α p.1 - α p.2) = (-1 : R) ^ pairs.card * Δ := by
    have hbij : ∏ p ∈ pairsGt, (α p.1 - α p.2) = ∏ p ∈ pairs, ((-1 : R) * (α p.1 - α p.2)) := by
      refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [pairsGt, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
      · intro p₁ _ p₂ _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, rfl⟩
        simp only [pairsGt, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and] at hp ⊢
        exact hp
      · intro p _; ring
    rw [hbij, Finset.prod_mul_distrib, Finset.prod_const]
  have hcard_eq : pairsGt.card = pairs.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [pairsGt, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [pairsGt, pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hp ⊢
      exact hp
  have hcard_ne : ((Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin n × Fin n => p.1 ≠ p.2)).card = n * (n - 1) := by
    have hsplit : ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n => p.1 ≠ p.2)).card +
        ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n => p.1 = p.2)).card = n * n := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n)) ×ˢ Finset.univ)
        (p := fun p : Fin n × Fin n => p.1 = p.2)
      simp only [Finset.card_product, Finset.card_univ, Fintype.card_fin, ne_eq] at h1 ⊢
      omega
    have hdiag : ((Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin n × Fin n => p.1 = p.2)).card = n := by
      have hbij : ((Finset.univ ×ˢ Finset.univ).filter
          (fun p : Fin n × Fin n => p.1 = p.2)).card = (Finset.univ : Finset (Fin n)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext h (by rw [← hp₁.2, ← hp₂.2, h])
        · intro i _; exact ⟨(i, i), by simp, rfl⟩
      simpa using hbij
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel] at hsplit hdiag ⊢
      nlinarith
  have hpairs_card : pairs.card = n * (n - 1) / 2 := by
    have hu := Finset.card_union_of_disjoint hdisj
    rw [hunion, hcard_ne, hcard_eq] at hu
    omega
  rw [hprod_eq, ← hunion, Finset.prod_union hdisj, hgt_eq, hpairs_card]
  ring

private lemma cycle_fixes_delta {R : Type*} [CommRing R]
    {n : ℕ} (hn_odd : n % 2 = 1) (φ : R →+* R) (α : Fin n → R)
    (hstep : ∀ i : Fin n, φ (α i) = α ⟨(i.val + 1) % n, Nat.mod_lt _ (by omega)⟩) :
    let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)
    φ (∏ p ∈ pairs, (α p.1 - α p.2)) = ∏ p ∈ pairs, (α p.1 - α p.2) := by
  intro pairs
  have hn0 : 0 < n := by omega
  let σ : Fin n → Fin n := fun i => ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩
  let σinv : Fin n → Fin n := fun i => ⟨(i.val + n - 1) % n, Nat.mod_lt _ hn0⟩
  have hσ_inv : ∀ i : Fin n, σ (σinv i) = i := by
    intro i
    apply Fin.ext
    dsimp [σ, σinv]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n),
        show n - 1 + 1 = n by omega, Nat.mod_self]
    · have h1 : (i.val + n - 1) % n = i.val - 1 := by
        rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.val - 1 + 1 = i.val by omega]
      exact Nat.mod_eq_of_lt hi
  have hinv_σ : ∀ i : Fin n, σinv (σ i) = i := by
    intro i
    apply Fin.ext
    dsimp [σ, σinv]
    have hi := i.isLt
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : n - 1 < n)]
      omega
    · have h1 : (i.val + 1) % n = i.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [h1, show i.val + 1 + n - 1 = i.val + n by omega, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt hi
  have hσ_inj : Function.Injective σ := Function.LeftInverse.injective hinv_σ
  let τ : Fin n × Fin n → Fin n × Fin n := fun p =>
    if σ p.1 < σ p.2 then (σ p.1, σ p.2) else (σ p.2, σ p.1)
  have hτ_mem : ∀ p ∈ pairs, τ p ∈ pairs := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
    dsimp [τ]
    split_ifs with hlt
    · exact hlt
    · have hne : σ p.1 ≠ σ p.2 := fun h => ne_of_lt hp (hσ_inj h)
      exact lt_of_le_of_ne (not_lt.mp hlt) hne.symm
  have hτ_inj : ∀ p₁ ∈ pairs, ∀ p₂ ∈ pairs, τ p₁ = τ p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp₁ hp₂
    dsimp [τ] at heq
    split_ifs at heq with h1 h2 h2
    · exact Prod.ext (hσ_inj (congrArg Prod.fst heq)) (hσ_inj (congrArg Prod.snd heq))
    · have ha : p₁.1 = p₂.2 := hσ_inj (congrArg Prod.fst heq)
      have hb : p₁.2 = p₂.1 := hσ_inj (congrArg Prod.snd heq)
      exact absurd (lt_trans hp₁ (hb ▸ hp₂)) (ha ▸ lt_irrefl _)
    · have ha : p₁.2 = p₂.1 := hσ_inj (congrArg Prod.fst heq)
      have hb : p₁.1 = p₂.2 := hσ_inj (congrArg Prod.snd heq)
      exact absurd (lt_trans hp₂ (hb ▸ hp₁)) (ha ▸ lt_irrefl _)
    · exact Prod.ext (hσ_inj (congrArg Prod.snd heq)) (hσ_inj (congrArg Prod.fst heq))
  have hτ_surj : ∀ q ∈ pairs, ∃ p ∈ pairs, τ p = q := by
    intro q hq
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
    have hne : σinv q.1 ≠ σinv q.2 := by
      intro h
      have := congrArg σ h
      rw [hσ_inv, hσ_inv] at this
      exact ne_of_lt hq this
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨(σinv q.1, σinv q.2), ?_, ?_⟩
      · simp [pairs, hlt]
      · dsimp [τ]; rw [hσ_inv, hσ_inv, if_pos hq]
    · refine ⟨(σinv q.2, σinv q.1), ?_, ?_⟩
      · simp [pairs, hgt]
      · dsimp [τ]; rw [hσ_inv, hσ_inv, if_neg (not_lt_of_gt hq)]
  have hflip_iff : ∀ p ∈ pairs, (¬ σ p.1 < σ p.2) ↔ p.2.val + 1 = n := by
    intro p hp
    simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    have h1 := p.1.isLt
    have h2 := p.2.isLt
    have h12 : p.1.val < p.2.val := hp
    dsimp [σ]
    change ¬ ((p.1.val + 1) % n < (p.2.val + 1) % n) ↔ p.2.val + 1 = n
    rw [Nat.mod_eq_of_lt (by omega : p.1.val + 1 < n)]
    by_cases hlast : p.2.val + 1 = n
    · rw [hlast, Nat.mod_self]; simp
    · rw [Nat.mod_eq_of_lt (by omega : p.2.val + 1 < n)]
      simp [hlast, show p.1.val + 1 < p.2.val + 1 by omega]
  have hterm : ∀ p ∈ pairs, φ (α p.1 - α p.2) =
      (if p.2.val + 1 = n then (-1 : R) else 1) * (α (τ p).1 - α (τ p).2) := by
    intro p hp
    rw [map_sub, hstep p.1, hstep p.2]
    change α (σ p.1) - α (σ p.2) = _
    dsimp [τ]
    by_cases hlt : σ p.1 < σ p.2
    · have hnotlast : p.2.val + 1 ≠ n := fun h => ((hflip_iff p hp).mpr h) hlt
      rw [if_neg hnotlast, if_pos hlt]; simp
    · have hlast : p.2.val + 1 = n := (hflip_iff p hp).mp hlt
      rw [if_pos hlast, if_neg hlt]; ring
  rw [map_prod]
  trans ∏ p ∈ pairs, ((if p.2.val + 1 = n then (-1 : R) else 1) * (α (τ p).1 - α (τ p).2))
  · exact Finset.prod_congr rfl hterm
  rw [Finset.prod_mul_distrib]
  have hsign : (∏ p ∈ pairs, if p.2.val + 1 = n then (-1 : R) else 1) = 1 := by
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
    have hcard : (pairs.filter (fun p : Fin n × Fin n => p.2.val + 1 = n)).card = n - 1 := by
      have hbij : (pairs.filter (fun p : Fin n × Fin n => p.2.val + 1 = n)).card =
          (Finset.univ.filter (fun i : Fin n => i.val < n - 1)).card := by
        refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
        · intro p hp
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
          have : p.1.val < p.2.val := hp.1
          omega
        · intro p₁ hp₁ p₂ hp₂ h
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext h (Fin.ext (by have h1 := hp₁.2; have h2 := hp₂.2; omega))
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          refine ⟨(i, ⟨n - 1, by omega⟩), ?_, rfl⟩
          simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
          exact ⟨hi, by omega⟩
      rw [hbij]
      have hbij2 : (Finset.univ.filter (fun i : Fin n => i.val < n - 1)).card =
          (Finset.range (n - 1)).card := by
        refine Finset.card_bij (fun i _ => i.val) ?_ ?_ ?_
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range] at hi ⊢
          exact hi
        · intro i₁ _ i₂ _ h; exact Fin.ext h
        · intro m hm
          simp only [Finset.mem_range] at hm
          exact ⟨⟨m, by omega⟩, by simp [hm], rfl⟩
      rw [hbij2, Finset.card_range]
    rw [hcard]
    exact Even.neg_one_pow ⟨(n - 1) / 2, by omega⟩
  rw [hsign, one_mul]
  exact Finset.prod_bij (fun p _ => τ p) hτ_mem hτ_inj
    (fun q hq => let ⟨p, hp, h⟩ := hτ_surj q hq; ⟨p, hp, h⟩) (fun _ _ => rfl)

/-!
## Top-level Galois ring A8 n k = (ZMod 8)[X]/(X^n + X^k + 1) and residue field K2 n k
-/

private noncomputable def F8 (n k : ℕ) : Polynomial (ZMod 8) := X ^ n + X ^ k + 1
private noncomputable def f2 (n k : ℕ) : Polynomial (ZMod 2) := X ^ n + X ^ k + 1
private noncomputable def I8 (n k : ℕ) : Ideal (Polynomial (ZMod 8)) := Ideal.span ({F8 n k} : Set (Polynomial (ZMod 8)))
private noncomputable def I2 (n k : ℕ) : Ideal (Polynomial (ZMod 2)) := Ideal.span ({f2 n k} : Set (Polynomial (ZMod 2)))
private abbrev A8 (n k : ℕ) := Polynomial (ZMod 8) ⧸ I8 n k
private abbrev K2 (n k : ℕ) := Polynomial (ZMod 2) ⧸ I2 n k
private noncomputable def redPoly : Polynomial (ZMod 8) →+* Polynomial (ZMod 2) := Polynomial.mapRingHom cast82
private noncomputable def alg8 (n k : ℕ) : ZMod 8 →+* A8 n k := (Ideal.Quotient.mk (I8 n k)).comp C

private lemma redPoly_F8 (n k : ℕ) : redPoly (F8 n k) = f2 n k := by
  simp [redPoly, F8, f2]

private lemma redPoly_surjective : Function.Surjective redPoly :=
  Polynomial.map_surjective cast82 cast82_surjective

private noncomputable def pi82 (n k : ℕ) : A8 n k →+* K2 n k :=
  Ideal.Quotient.lift (I8 n k) ((Ideal.Quotient.mk (I2 n k)).comp redPoly) (by
    intro P hP
    rw [I8, Ideal.mem_span_singleton] at hP
    obtain ⟨Q, rfl⟩ := hP
    change Ideal.Quotient.mk (I2 n k) (redPoly (F8 n k * Q)) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, map_mul, redPoly_F8]
    exact Ideal.mul_mem_right _ (I2 n k) (Ideal.subset_span rfl))

private lemma pi82_surjective (n k : ℕ) : Function.Surjective (pi82 n k) := by
  intro y
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨P, rfl⟩ := redPoly_surjective p
  exact ⟨Ideal.Quotient.mk (I8 n k) P, rfl⟩

private lemma A8_char8 (n k : ℕ) : (8 : A8 n k) = 0 := by
  change Ideal.Quotient.mk (I8 n k) (C (8 : ZMod 8)) = 0
  have h8 : (8 : ZMod 8) = 0 := by decide
  rw [h8, map_zero, map_zero]

private lemma K2_char2 (n k : ℕ) : (2 : K2 n k) = 0 := by
  change Ideal.Quotient.mk (I2 n k) (C (2 : ZMod 2)) = 0
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, map_zero, map_zero]

private lemma ker_pi82_iff (n k : ℕ) (a : A8 n k) :
    pi82 n k a = 0 ↔ ∃ b : A8 n k, a = 2 * b := by
  constructor
  · intro ha
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    change Ideal.Quotient.mk (I2 n k) (redPoly P) = 0 at ha
    rw [Ideal.Quotient.eq_zero_iff_mem, I2, Ideal.mem_span_singleton] at ha
    obtain ⟨q₂, hq₂⟩ := ha
    obtain ⟨Q, rfl⟩ := redPoly_surjective q₂
    set D := P - F8 n k * Q
    have hD0 : redPoly D = 0 := by simp [D, map_sub, map_mul, redPoly_F8, hq₂]
    have hcoeff_even : ∀ m : ℕ, ∃ d : ZMod 8, D.coeff m = 2 * d := by
      intro m
      rw [← cast82_eq_zero_iff]
      have := congrArg (fun p : Polynomial (ZMod 2) => p.coeff m) hD0
      simpa [redPoly] using this
    let R : Polynomial (ZMod 8) :=
      ∑ m ∈ D.support, Polynomial.monomial m (hcoeff_even m).choose
    have hD_eq : D = C (2 : ZMod 8) * R := by
      ext m
      simp only [R, coeff_C_mul, finsetSum_coeff, coeff_monomial]
      rw [Finset.sum_ite_eq']
      by_cases hm : m ∈ D.support
      · simp only [hm, ↓reduceIte]; exact (hcoeff_even m).choose_spec
      · simp only [hm, ↓reduceIte, mul_zero]; exact Polynomial.notMem_support_iff.mp hm
    refine ⟨Ideal.Quotient.mk (I8 n k) R, ?_⟩
    have hP_eq : P = F8 n k * Q + C (2 : ZMod 8) * R := by
      dsimp [D] at hD_eq; linear_combination hD_eq
    rw [hP_eq, map_add, map_mul, map_mul]
    have hF0 : Ideal.Quotient.mk (I8 n k) (F8 n k) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
    rw [hF0, zero_mul, zero_add]
    rfl
  · rintro ⟨b, rfl⟩
    rw [map_mul, map_ofNat, K2_char2, zero_mul]

private lemma isUnit_of_pi82_ne_zero {n k : ℕ} [(I2 n k).IsMaximal]
    {a : A8 n k} (ha : pi82 n k a ≠ 0) : IsUnit a := by
  let _ : Field (K2 n k) := Ideal.Quotient.field (I2 n k)
  obtain ⟨b, hb⟩ := pi82_surjective n k (pi82 n k a)⁻¹
  have h1 : pi82 n k (1 - a * b) = 0 := by
    rw [map_sub, map_one, map_mul, hb, mul_inv_cancel₀ ha, sub_self]
  obtain ⟨c, hc⟩ := (ker_pi82_iff n k (1 - a * b)).mp h1
  have hab : a * b = 1 - 2 * c := by
    calc a * b = 1 - (1 - a * b) := by ring
      _ = 1 - 2 * c := by rw [hc]
  rw [isUnit_iff_exists_inv]
  refine ⟨b * (1 + 2 * c + 4 * c ^ 2), ?_⟩
  rw [← mul_assoc, hab]
  have hcalc : (1 - 2 * c) * (1 + 2 * c + 4 * c ^ 2) = 1 - 8 * c ^ 3 := by ring
  rw [hcalc, A8_char8, zero_mul, sub_zero]

private lemma mul_zero_imp_pi82 {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (s : ZMod 8) (a : A8 n k)
    (hs : ∀ c : ZMod 8, s * c = 0 → cast82 c = 0)
    (hmul : alg8 n k s * a = 0) : pi82 n k a = 0 := by
  have _ : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  have hF8_mon : (F8 n k).Monic := trinomial_monic hk0 hkn
  obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
  set Q := P %ₘ F8 n k
  have hPQ : Ideal.Quotient.mk (I8 n k) P = Ideal.Quotient.mk (I8 n k) Q := by
    rw [Ideal.Quotient.eq, I8, Ideal.mem_span_singleton]
    refine ⟨P /ₘ F8 n k, ?_⟩
    have hdiv := Polynomial.modByMonic_add_div P (F8 n k)
    linear_combination -hdiv
  rw [hPQ] at hmul ⊢
  change Ideal.Quotient.mk (I8 n k) (C s) * Ideal.Quotient.mk (I8 n k) Q = 0 at hmul
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem, I8, Ideal.mem_span_singleton] at hmul
  obtain ⟨T, hT⟩ := hmul
  have hQ_lt : Q.degree < (F8 n k).degree := Polynomial.degree_modByMonic_lt P hF8_mon
  have hC_deg : (C s * Q).degree < (F8 n k).degree := by
    have hFdeg_nat : (F8 n k).natDegree = n := trinomial_natDegree hk0 hkn
    have hFdeg : (F8 n k).degree = (n : WithBot ℕ) := by
      rw [Polynomial.degree_eq_natDegree hF8_mon.ne_zero, hFdeg_nat]
    rw [hFdeg, Polynomial.degree_lt_iff_coeff_zero]
    rw [hFdeg, Polynomial.degree_lt_iff_coeff_zero] at hQ_lt
    intro m hm
    rw [coeff_C_mul, hQ_lt m hm, mul_zero]
  have hT0 : T = 0 := by
    by_contra hTne
    have hT_nonneg : (0 : WithBot ℕ) ≤ T.degree := by
      rw [Polynomial.degree_eq_natDegree hTne]
      exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have hdeg_ge : (F8 n k).degree ≤ (F8 n k * T).degree := by
      rw [mul_comm, hF8_mon.degree_mul]
      exact le_add_of_nonneg_left hT_nonneg
    rw [← hT] at hdeg_ge
    exact not_lt_of_ge hdeg_ge hC_deg
  rw [hT0, mul_zero] at hT
  have hredQ : redPoly Q = 0 := by
    ext m
    have hm := congrArg (fun p : Polynomial (ZMod 8) => p.coeff m) hT
    simp only [coeff_C_mul, coeff_zero] at hm
    simpa [redPoly] using hs (Q.coeff m) hm
  change Ideal.Quotient.mk (I2 n k) (redPoly Q) = 0
  rw [hredQ, map_zero]

private lemma alg8_injective {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Function.Injective (alg8 n k) := by
  have _ : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  have hn0 : 0 < n := lt_trans hk0 hkn
  have hF8_mon : (F8 n k).Monic := trinomial_monic hk0 hkn
  have hF8_deg : (F8 n k).natDegree = n := trinomial_natDegree hk0 hkn
  intro c₁ c₂ h
  have hsub : Ideal.Quotient.mk (I8 n k) (C (c₁ - c₂)) = 0 := by
    rw [map_sub, map_sub]; exact sub_eq_zero.mpr h
  rw [Ideal.Quotient.eq_zero_iff_mem, I8, Ideal.mem_span_singleton] at hsub
  obtain ⟨T, hT⟩ := hsub
  have hT0 : T = 0 := by
    by_contra hTne
    have hT_nonneg : (0 : WithBot ℕ) ≤ T.degree := by
      rw [Polynomial.degree_eq_natDegree hTne]
      exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
    have hge : (F8 n k).degree ≤ (F8 n k * T).degree := by
      rw [mul_comm, hF8_mon.degree_mul]
      exact le_add_of_nonneg_left hT_nonneg
    have hlt : (C (c₁ - c₂)).degree < (F8 n k).degree := by
      have hFdeg : (0 : WithBot ℕ) < (F8 n k).degree := by
        rw [Polynomial.degree_eq_natDegree hF8_mon.ne_zero, hF8_deg]
        exact_mod_cast hn0
      exact lt_of_le_of_lt degree_C_le hFdeg
    rw [← hT] at hge
    exact not_lt_of_ge hge hlt
  rw [hT0, mul_zero] at hT
  exact sub_eq_zero.mp (C_eq_zero.mp hT)

private lemma K2_equiv_fin {n k : ℕ} (hk0 : 0 < k) (hkn : k < n) :
    Nonempty (K2 n k ≃ (Fin n → ZMod 2)) := by
  have hn0 : 0 < n := lt_trans hk0 hkn
  have hf2_deg : (f2 n k).natDegree = n := trinomial_natDegree hk0 hkn
  have hf2_mon : (f2 n k).Monic := trinomial_monic hk0 hkn
  let toVec : K2 n k → (Fin n → ZMod 2) := fun y =>
    let p := (Ideal.Quotient.mk_surjective y).choose %ₘ f2 n k
    fun i => p.coeff i.val
  let fromVec : (Fin n → ZMod 2) → K2 n k := fun v =>
    Ideal.Quotient.mk (I2 n k) (∑ i : Fin n, Polynomial.monomial i.val (v i))
  have hfrom_to : Function.LeftInverse toVec fromVec := by
    intro v; ext i; dsimp [toVec, fromVec]
    set Q := ∑ j : Fin n, Polynomial.monomial j.val (v j)
    have hQ_lt : Q.degree < (f2 n k).degree := by
      have hQ_le : Q.degree < (n : WithBot ℕ) := by
        rw [Polynomial.degree_lt_iff_coeff_zero]
        intro m hm
        simp only [Q, finsetSum_coeff, coeff_monomial]
        exact Finset.sum_eq_zero fun j _ => if_neg (by have := j.isLt; omega)
      rwa [Polynomial.degree_eq_natDegree hf2_mon.ne_zero, hf2_deg]
    set P := (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (I2 n k) Q)).choose
    have hPQ : Ideal.Quotient.mk (I2 n k) P = Ideal.Quotient.mk (I2 n k) Q :=
      (Ideal.Quotient.mk_surjective (Ideal.Quotient.mk (I2 n k) Q)).choose_spec
    have hmod_eq : P %ₘ f2 n k = Q := by
      have hdiff_mem : P - Q ∈ I2 n k := Ideal.Quotient.eq.mp hPQ
      rw [I2, Ideal.mem_span_singleton] at hdiff_mem
      obtain ⟨T, hT⟩ := hdiff_mem
      have hP_eq : P = Q + f2 n k * T := by linear_combination hT
      have h1 : (P %ₘ f2 n k - Q) = f2 n k * (T - P /ₘ f2 n k) := by
        have hdiv := Polynomial.modByMonic_add_div P (f2 n k)
        linear_combination hdiv + hP_eq
      have hlt1 : (P %ₘ f2 n k - Q).degree < (f2 n k).degree :=
        lt_of_le_of_lt (degree_sub_le _ _) (max_lt (degree_modByMonic_lt P hf2_mon) hQ_lt)
      have hT0 : T - P /ₘ f2 n k = 0 := by
        by_contra hne
        have hT_nonneg : (0 : WithBot ℕ) ≤ (T - P /ₘ f2 n k).degree := by
          rw [Polynomial.degree_eq_natDegree hne]
          exact WithBot.coe_le_coe.mpr (Nat.zero_le _)
        have hge : (f2 n k).degree ≤ (f2 n k * (T - P /ₘ f2 n k)).degree := by
          rw [mul_comm, hf2_mon.degree_mul]
          exact le_add_of_nonneg_left hT_nonneg
        rw [← h1] at hge
        exact not_lt_of_ge hge hlt1
      rw [hT0, mul_zero] at h1
      exact sub_eq_zero.mp h1
    rw [hmod_eq]
    simp only [Q, finsetSum_coeff, coeff_monomial]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hij; exact if_neg (fun h => hij (Fin.ext h))
    · intro h; exact absurd (Finset.mem_univ i) h
  have hto_from : Function.RightInverse toVec fromVec := by
    intro y; dsimp [toVec, fromVec]
    set P := (Ideal.Quotient.mk_surjective y).choose
    have hPy : Ideal.Quotient.mk (I2 n k) P = y := (Ideal.Quotient.mk_surjective y).choose_spec
    set R := P %ₘ f2 n k
    have hR_lt : R.natDegree < n := by
      by_cases hR0 : R = 0
      · rw [hR0, natDegree_zero]; exact hn0
      · have hdeg := degree_modByMonic_lt P hf2_mon
        rw [degree_eq_natDegree hR0, degree_eq_natDegree hf2_mon.ne_zero, hf2_deg] at hdeg
        exact WithBot.coe_lt_coe.mp hdeg
    have hR_eq : ∑ i : Fin n, Polynomial.monomial i.val (R.coeff i.val) = R := by
      ext m; simp only [finsetSum_coeff, coeff_monomial]
      by_cases hm : m < n
      · rw [Finset.sum_eq_single ⟨m, hm⟩]
        · simp
        · intro j _ hj; simp [show j.val ≠ m from fun h => hj (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [Finset.sum_eq_zero]
        · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
        · intro j _; simp [show j.val ≠ m by omega]
    rw [hR_eq, ← hPy, Ideal.Quotient.eq, I2, Ideal.mem_span_singleton]
    refine ⟨-(P /ₘ f2 n k), ?_⟩
    have hdiv := Polynomial.modByMonic_add_div P (f2 n k)
    linear_combination hdiv
  exact ⟨⟨toVec, fromVec, hto_from, hfrom_to⟩⟩

private lemma deriv_trinomial_unit {n k : ℕ} [(I2 n k).IsMaximal]
    (hn_odd : n % 2 = 1) (hk_even : k % 2 = 0) {r : A8 n k} (hr : pi82 n k r ≠ 0) :
    IsUnit ((X ^ n + X ^ k + 1 : Polynomial (A8 n k)).derivative.eval r) := by
  let _ : Field (K2 n k) := Ideal.Quotient.field (I2 n k)
  apply isUnit_of_pi82_ne_zero
  have hder : (X ^ n + X ^ k + 1 : Polynomial (A8 n k)).derivative =
      C (n : A8 n k) * X ^ (n - 1) + C (k : A8 n k) * X ^ (k - 1) := by
    simp [derivative_add, derivative_X_pow, derivative_one]
  rw [hder, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X,
    map_add, map_mul, map_mul, map_natCast, map_natCast, map_pow, map_pow]
  have hnK : (n : K2 n k) = 1 := by
    rw [show n = 2 * (n / 2) + 1 by omega]; push_cast
    rw [K2_char2, zero_mul, zero_add]
  have hkK : (k : K2 n k) = 0 := by
    rw [show k = 2 * (k / 2) by omega]; push_cast
    rw [K2_char2, zero_mul]
  rw [hnK, hkK, one_mul, zero_mul, add_zero]
  exact pow_ne_zero _ hr

private lemma hensel_lift_exists {n k : ℕ} [(I2 n k).IsMaximal]
    (hn_odd : n % 2 = 1) (hk_even : k % 2 = 0) (r₀ : A8 n k)
    (hr₀ : pi82 n k r₀ ≠ 0)
    (hFr₀ : pi82 n k ((X ^ n + X ^ k + 1 : Polynomial (A8 n k)).eval r₀) = 0) :
    ∃ r : A8 n k, (X ^ n + X ^ k + 1 : Polynomial (A8 n k)).eval r = 0 ∧
      pi82 n k r = pi82 n k r₀ := by
  let F : Polynomial (A8 n k) := X ^ n + X ^ k + 1
  obtain ⟨e₀, he₀⟩ := (ker_pi82_iff n k (F.eval r₀)).mp hFr₀
  obtain ⟨u₀, hu₀⟩ := (deriv_trinomial_unit hn_odd hk_even hr₀).exists_right_inv
  let r₁ : A8 n k := r₀ + 2 * (-e₀ * u₀)
  have hπr₁ : pi82 n k r₁ = pi82 n k r₀ := by simp [r₁, map_add, map_mul, map_ofNat, K2_char2]
  obtain ⟨q₁, hq₁⟩ := zmod8_eval_trinomial_add_two_mul n k r₀ (-e₀ * u₀)
  have hFr₁ : F.eval r₁ = 4 * ((-e₀ * u₀) ^ 2 * q₁) := by
    change F.eval (r₀ + 2 * (-e₀ * u₀)) = _
    rw [hq₁, he₀]
    have hcancel : 2 * e₀ + 2 * (-e₀ * u₀) * F.derivative.eval r₀ = 0 := by
      calc 2 * e₀ + 2 * (-e₀ * u₀) * F.derivative.eval r₀
          = 2 * e₀ - 2 * e₀ * (F.derivative.eval r₀ * u₀) := by ring
        _ = 2 * e₀ - 2 * e₀ * 1 := by rw [hu₀]
        _ = 0 := by ring
    linear_combination hcancel
  set e₁ : A8 n k := (-e₀ * u₀) ^ 2 * q₁
  obtain ⟨u₁, hu₁⟩ := (deriv_trinomial_unit hn_odd hk_even (hπr₁.symm ▸ hr₀)).exists_right_inv
  let r₂ : A8 n k := r₁ + 2 * (-(2 * e₁ * u₁))
  have hπr₂ : pi82 n k r₂ = pi82 n k r₀ := by
    rw [show pi82 n k r₂ = pi82 n k r₁ by simp [r₂, map_add, map_mul, map_ofNat, K2_char2], hπr₁]
  obtain ⟨q₂, hq₂⟩ := zmod8_eval_trinomial_add_two_mul n k r₁ (-(2 * e₁ * u₁))
  refine ⟨r₂, ?_, hπr₂⟩
  change F.eval (r₁ + 2 * (-(2 * e₁ * u₁))) = 0
  rw [hq₂, hFr₁]
  have h16 : (4 : A8 n k) * (-(2 * e₁ * u₁)) ^ 2 * q₂ = 0 := by
    have : (4 : A8 n k) * (-(2 * e₁ * u₁)) ^ 2 * q₂ = 8 * (2 * e₁ ^ 2 * u₁ ^ 2 * q₂) := by ring
    rw [this, A8_char8, zero_mul]
  rw [h16, add_zero]
  calc 4 * e₁ + 2 * -(2 * e₁ * u₁) * F.derivative.eval r₁
      = 4 * e₁ - 4 * e₁ * (F.derivative.eval r₁ * u₁) := by ring
    _ = 4 * e₁ - 4 * e₁ * 1 := by rw [hu₁]
    _ = 0 := by ring

private lemma hensel_lift_unique {n k : ℕ} [(I2 n k).IsMaximal]
    (hn_odd : n % 2 = 1) (hk_even : k % 2 = 0) {a b : A8 n k}
    (ha : (X ^ n + X ^ k + 1 : Polynomial (A8 n k)).eval a = 0)
    (hb : (X ^ n + X ^ k + 1 : Polynomial (A8 n k)).eval b = 0)
    (hπab : pi82 n k a = pi82 n k b) (hπb : pi82 n k b ≠ 0) : a = b := by
  let _ : Field (K2 n k) := Ideal.Quotient.field (I2 n k)
  let F : Polynomial (A8 n k) := X ^ n + X ^ k + 1
  have hsub0 : pi82 n k (a - b) = 0 := by rw [map_sub, hπab, sub_self]
  obtain ⟨d, hd⟩ := (ker_pi82_iff n k (a - b)).mp hsub0
  have ha_eq : a = b + 2 * d := by calc a = b + (a - b) := by ring
    _ = b + 2 * d := by rw [hd]
  obtain ⟨q, hq⟩ := zmod8_eval_trinomial_add_two_mul n k b d
  have h0 : F.eval (b + 2 * d) = 0 := ha_eq ▸ ha
  rw [hq, hb, zero_add] at h0
  have hfac : (2 * d) * (F.derivative.eval b + 2 * d * q) = 0 := by linear_combination h0
  have hunit : IsUnit (F.derivative.eval b + 2 * d * q) := by
    apply isUnit_of_pi82_ne_zero
    rw [map_add, map_mul, map_mul, map_ofNat, K2_char2, zero_mul, zero_mul, add_zero]
    obtain ⟨w, hw⟩ := (deriv_trinomial_unit hn_odd hk_even hπb).exists_right_inv
    intro hzero
    have := congrArg (pi82 n k) hw
    rw [map_mul, hzero, zero_mul, map_one] at this
    exact zero_ne_one this
  have h2d0 : 2 * d = 0 := hunit.mul_left_eq_zero.mp hfac
  rw [ha_eq, h2d0, add_zero]

private lemma frob_orbit_distinct {n k : ℕ} [(I2 n k).IsMaximal]
    (hk0 : 0 < k) (hkn : k < n) {a b : ℕ} (hab : a < b) (hbn : b < n) :
    let xK : K2 n k := Ideal.Quotient.mk (I2 n k) X
    xK ^ (2 ^ a) ≠ xK ^ (2 ^ b) := by
  classical
  let _ : Field (K2 n k) := Ideal.Quotient.field (I2 n k)
  intro xK hpow
  obtain ⟨eK⟩ := K2_equiv_fin hk0 hkn
  let _ : Fintype (K2 n k) := Fintype.ofEquiv (Fin n → ZMod 2) eK.symm
  have hcardK : Fintype.card (K2 n k) = 2 ^ n := by
    rw [Fintype.card_congr eK, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  set d := b - a
  have hd0 : 0 < d := by omega
  have hdn : d < n := by omega
  have hpow_inj : ∀ m : ℕ, ∀ u v : K2 n k, u ^ (2 ^ m) = v ^ (2 ^ m) → u = v := by
    intro m; induction m with
    | zero => intro u v h; simpa using h
    | succ m ih =>
      intro u v h
      apply ih
      rw [pow_succ, pow_mul, pow_mul] at h
      have hsub : (u ^ (2 ^ m) - v ^ (2 ^ m)) ^ 2 = 0 := by
        have hsq : (u ^ (2 ^ m) - v ^ (2 ^ m)) ^ 2 =
            (u ^ (2 ^ m)) ^ 2 - 2 * (u ^ (2 ^ m)) * (v ^ (2 ^ m)) + (v ^ (2 ^ m)) ^ 2 := by ring
        rw [hsq, K2_char2, zero_mul, zero_mul, sub_zero, h]
        have h2 : (v ^ (2 ^ m)) ^ 2 + (v ^ (2 ^ m)) ^ 2 = 2 * (v ^ (2 ^ m)) ^ 2 := by ring
        rw [h2, K2_char2, zero_mul]
      rw [sq] at hsub
      rcases mul_eq_zero.mp hsub with h0 | h0 <;> exact sub_eq_zero.mp h0
  have hpow_d : xK ^ (2 ^ d) = xK := by
    have h1 : (xK ^ (2 ^ d)) ^ (2 ^ a) = xK ^ (2 ^ a) := by
      rw [← pow_mul, ← pow_add, show d + a = b by omega]; exact hpow.symm
    exact hpow_inj a (xK ^ (2 ^ d)) xK h1
  have hall : ∀ y : K2 n k, y ^ (2 ^ d) = y := by
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using Polynomial.induction_on' with
    | add p₁ p₂ hp₁ hp₂ =>
      rw [map_add]
      have hadd_pow : ∀ m : ℕ, ∀ u v : K2 n k, (u + v) ^ (2 ^ m) = u ^ (2 ^ m) + v ^ (2 ^ m) := by
        intro m; induction m with
        | zero => intro u v; simp
        | succ m ihm =>
          intro u v
          rw [pow_succ, pow_mul, pow_mul, pow_mul, ihm]
          have : (u ^ 2 ^ m + v ^ 2 ^ m) ^ 2 =
              (u ^ 2 ^ m) ^ 2 + 2 * (u ^ 2 ^ m) * (v ^ 2 ^ m) + (v ^ 2 ^ m) ^ 2 := by ring
          rw [this, K2_char2, zero_mul, zero_mul, add_zero]
      rw [hadd_pow, hp₁, hp₂]
    | monomial m c =>
      have hmon : monomial m c = C c * X ^ m := by
        ext i; simp [coeff_monomial, coeff_C_mul, coeff_X_pow, eq_comm]
      have hmk : Ideal.Quotient.mk (I2 n k) (monomial m c) =
          Ideal.Quotient.mk (I2 n k) (C c) * xK ^ m := by
        rw [hmon, map_mul, map_pow]
      rw [hmk, mul_pow, ← pow_mul, mul_comm m (2 ^ d), pow_mul, hpow_d]
      congr 1
      rw [← map_pow, ← map_pow]
      have hcpow : c ^ (2 ^ d) = c := by
        fin_cases c
        · exact zero_pow (Nat.ne_of_gt (Nat.two_pow_pos d))
        · exact one_pow _
      rw [hcpow]
  let G : Polynomial (K2 n k) := X ^ (2 ^ d) - X
  have hG_ne : G ≠ 0 := by
    intro h0
    have hcoeff := congrArg (fun p : Polynomial (K2 n k) => p.coeff (2 ^ d)) h0
    have hgt1 : 1 < 2 ^ d := by
      calc 1 < 2 ^ 1 := by decide
        _ ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd0
    simp only [G, coeff_sub, coeff_X_pow, coeff_X, coeff_zero, ↓reduceIte] at hcoeff
    rw [if_neg (Nat.ne_of_lt hgt1), sub_zero] at hcoeff
    exact one_ne_zero hcoeff
  have hG_deg : G.natDegree ≤ 2 ^ d := by
    refine le_trans (natDegree_sub_le _ _) ?_
    simp only [natDegree_X_pow, natDegree_X]
    have : 1 ≤ 2 ^ d := Nat.one_le_two_pow; omega
  have hcard_le : Fintype.card (K2 n k) ≤ G.roots.card := by
    calc Fintype.card (K2 n k) = (Finset.univ : Finset (K2 n k)).card := rfl
      _ ≤ G.roots.toFinset.card := by
          apply Finset.card_le_card
          intro y _; rw [Multiset.mem_toFinset, mem_roots hG_ne]; simp [G, hall y]
      _ ≤ G.roots.card := Multiset.toFinset_card_le _
  have hle : 2 ^ n ≤ 2 ^ d := by
    calc 2 ^ n = Fintype.card (K2 n k) := hcardK.symm
      _ ≤ G.roots.card := hcard_le
      _ ≤ G.natDegree := card_roots' G
      _ ≤ 2 ^ d := hG_deg
  have hlt : 2 ^ d < 2 ^ n := Nat.pow_lt_pow_right (by decide) hdn
  omega

private lemma fixed_point_in_alg8 {n k : ℕ} [(I2 n k).IsMaximal]
    (hk0 : 0 < k) (hkn : k < n) (φ : A8 n k →+* A8 n k)
    (hφ_alg8 : ∀ c : ZMod 8, φ (alg8 n k c) = alg8 n k c)
    (hφ_π : ∀ a : A8 n k, pi82 n k (φ a) = (pi82 n k a) ^ 2)
    (a : A8 n k) (ha : φ a = a) : ∃ c : ZMod 8, a = alg8 n k c := by
  let _ : Field (K2 n k) := Ideal.Quotient.field (I2 n k)
  have hstep_mod2 : ∀ u : A8 n k, pi82 n k (φ u - u) = 0 →
      ∃ (b₀ : ZMod 8) (v : A8 n k), u = alg8 n k b₀ + 2 * v := by
    intro u hu
    rw [map_sub, hφ_π, sub_eq_zero] at hu
    have h01 : pi82 n k u = 0 ∨ pi82 n k u = 1 := by
      have hfac : pi82 n k u * (pi82 n k u - 1) = 0 := by linear_combination hu
      rcases mul_eq_zero.mp hfac with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    rcases h01 with h0 | h1
    · obtain ⟨v, hv⟩ := (ker_pi82_iff n k u).mp h0
      exact ⟨0, v, by rw [map_zero, zero_add]; exact hv⟩
    · have hsub : pi82 n k (u - alg8 n k 1) = 0 := by rw [map_sub, map_one, map_one, h1, sub_self]
      obtain ⟨v, hv⟩ := (ker_pi82_iff n k (u - alg8 n k 1)).mp hsub
      exact ⟨1, v, by linear_combination hv⟩
  have h0 : pi82 n k (φ a - a) = 0 := by rw [ha, sub_self, map_zero]
  obtain ⟨c₀, b₁, hb₁⟩ := hstep_mod2 a h0
  have h1_zero : alg8 n k 2 * (φ b₁ - b₁) = 0 := by
    have h2eq : alg8 n k 2 = (2 : A8 n k) := by rw [map_ofNat]
    rw [h2eq]
    have : φ a - a = 2 * (φ b₁ - b₁) := by
      rw [hb₁, map_add, hφ_alg8, map_mul, map_ofNat]; ring
    rw [← this, ha, sub_self]
  have hπ1 : pi82 n k (φ b₁ - b₁) = 0 :=
    mul_zero_imp_pi82 hk0 hkn 2 _ zmod8_two_mul_eq_zero_imp h1_zero
  obtain ⟨c₁, b₂, hb₂⟩ := hstep_mod2 b₁ hπ1
  have h2_zero : alg8 n k 4 * (φ b₂ - b₂) = 0 := by
    have h4eq : alg8 n k 4 = (4 : A8 n k) := by rw [map_ofNat]
    rw [h4eq]
    have : φ a - a = 4 * (φ b₂ - b₂) := by
      rw [hb₁, hb₂, map_add, map_mul, map_add, map_mul, hφ_alg8, hφ_alg8, map_ofNat]; ring
    rw [← this, ha, sub_self]
  have hπ2 : pi82 n k (φ b₂ - b₂) = 0 :=
    mul_zero_imp_pi82 hk0 hkn 4 _ zmod8_four_mul_eq_zero_imp h2_zero
  obtain ⟨c₂, b₃, hb₃⟩ := hstep_mod2 b₂ hπ2
  refine ⟨c₀ + 2 * c₁ + 4 * c₂, ?_⟩
  rw [hb₁, hb₂, hb₃]
  simp only [map_add, map_mul, map_ofNat]
  have h8b : (8 : A8 n k) * b₃ = 0 := by rw [A8_char8, zero_mul]
  linear_combination h8b

private lemma swan_even_k_eq_two {n k : ℕ} (hn7 : 7 ≤ n) (hn_prime : n.Prime)
    (hk_even : k % 2 = 0) (hk0 : 0 < k) (hkn : k < n)
    (hn_mod : n % 8 = 3 ∨ n % 8 = 5)
    (hirr : Irreducible (X ^ n + X ^ k + 1 : Polynomial (ZMod 2))) : k = 2 := by
  by_contra hk_ne2
  have hk4 : 4 ≤ k := by omega
  have hn_odd : n % 2 = 1 := by omega
  have hn0 : 0 < n := by omega
  have _ : (I2 n k).IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible hirr
  let _ : Field (K2 n k) := Ideal.Quotient.field (I2 n k)
  have _ : Nontrivial (A8 n k) := ⟨⟨alg8 n k 0, alg8 n k 1, fun h => by
    have := alg8_injective hk0 hkn h; revert this; decide⟩⟩
  let xA : A8 n k := Ideal.Quotient.mk (I8 n k) X
  let xK : K2 n k := pi82 n k xA
  let F8A : Polynomial (A8 n k) := X ^ n + X ^ k + 1
  have hxA_root : F8A.eval xA = 0 := by
    have : Ideal.Quotient.mk (I8 n k) (F8 n k) = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.subset_span rfl)
    simpa [F8A, F8, xA] using this
  have hxK_root : xK ^ n + xK ^ k + 1 = 0 := by
    have := congrArg (pi82 n k) hxA_root; simpa [F8A, xK] using this
  have hxK_ne0 : xK ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega), zero_pow (by omega), zero_add, zero_add] at hxK_root
    exact one_ne_zero hxK_root
  have hx2_root : pi82 n k (F8A.eval (xA ^ 2)) = 0 := by
    simp only [F8A, eval_add, eval_pow, eval_X, eval_one, map_add, map_pow, map_one]
    have hsq : ∀ y z : K2 n k, (y + z) ^ 2 = y ^ 2 + z ^ 2 := by
      intro y z
      have : (y + z) ^ 2 = y ^ 2 + 2 * y * z + z ^ 2 := by ring
      rw [this, K2_char2, zero_mul, zero_mul, add_zero]
    calc (pi82 n k xA ^ 2) ^ n + (pi82 n k xA ^ 2) ^ k + 1
        = (xK ^ n) ^ 2 + (xK ^ k) ^ 2 + 1 ^ 2 := by simp only [xK, one_pow, ← pow_mul, mul_comm]
      _ = (xK ^ n + xK ^ k + 1) ^ 2 := by rw [hsq, hsq]
      _ = 0 := by rw [hxK_root, zero_pow (by decide)]
  obtain ⟨r₁, hr₁_root, hr₁_π⟩ :=
    hensel_lift_exists hn_odd hk_even (xA ^ 2) (by rw [map_pow]; exact pow_ne_zero 2 hxK_ne0) hx2_root
  let φ : A8 n k →+* A8 n k :=
    Ideal.Quotient.lift (I8 n k) (Polynomial.eval₂RingHom (alg8 n k) r₁) (by
      intro P hP
      rw [I8, Ideal.mem_span_singleton] at hP
      obtain ⟨Q, rfl⟩ := hP
      rw [map_mul]
      have hF : Polynomial.eval₂RingHom (alg8 n k) r₁ (F8 n k) = 0 := by
        simpa [F8, F8A] using hr₁_root
      rw [hF, zero_mul])
  have hφ_xA : φ xA = r₁ := by change Polynomial.eval₂RingHom (alg8 n k) r₁ X = r₁; simp
  have hφ_alg8 : ∀ c : ZMod 8, φ (alg8 n k c) = alg8 n k c := fun c => by
    change Polynomial.eval₂RingHom (alg8 n k) r₁ (C c) = alg8 n k c; simp
  have hφ_π : ∀ a : A8 n k, pi82 n k (φ a) = (pi82 n k a) ^ 2 := by
    intro a
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    induction P using Polynomial.induction_on' with
    | add p q hp hq =>
      rw [map_add, map_add, map_add, map_add, hp, hq]
      have : (pi82 n k (Ideal.Quotient.mk (I8 n k) p) + pi82 n k (Ideal.Quotient.mk (I8 n k) q)) ^ 2 =
          pi82 n k (Ideal.Quotient.mk (I8 n k) p) ^ 2 +
            2 * pi82 n k (Ideal.Quotient.mk (I8 n k) p) * pi82 n k (Ideal.Quotient.mk (I8 n k) q) +
            pi82 n k (Ideal.Quotient.mk (I8 n k) q) ^ 2 := by ring
      rw [this, K2_char2, zero_mul, zero_mul, add_zero]
    | monomial m c =>
      have hmon : monomial m c = C c * X ^ m := by
        ext i; simp [coeff_monomial, coeff_C_mul, coeff_X_pow, eq_comm]
      have hmk : Ideal.Quotient.mk (I8 n k) (monomial m c) = alg8 n k c * xA ^ m := by
        rw [hmon, map_mul, map_pow]; rfl
      rw [hmk, map_mul, map_pow, hφ_alg8, hφ_xA, map_mul, map_pow, hr₁_π,
        map_mul, map_pow, map_pow, mul_pow, ← pow_mul, ← pow_mul, mul_comm 2 m]
      congr 1
      have hcast : pi82 n k (alg8 n k c) = Ideal.Quotient.mk (I2 n k) (C (cast82 c)) := by
        simp [pi82, alg8, redPoly]
      rw [hcast, ← map_pow, ← map_pow, cast82_sq]
  have hφ_iter_π : ∀ m : ℕ, ∀ a : A8 n k, pi82 n k (φ^[m] a) = (pi82 n k a) ^ (2 ^ m) := by
    intro m; induction m with
    | zero => intro a; simp
    | succ m ih => intro a; rw [Function.iterate_succ_apply', hφ_π, ih, ← pow_mul, pow_succ]
  have hφ_iter_root : ∀ m : ℕ, F8A.eval (φ^[m] xA) = 0 := by
    intro m; induction m with
    | zero => exact hxA_root
    | succ m ih => rw [Function.iterate_succ_apply']; have := congrArg φ ih; simpa [F8A] using this
  obtain ⟨eK⟩ := K2_equiv_fin hk0 hkn
  let _ : Fintype (K2 n k) := Fintype.ofEquiv (Fin n → ZMod 2) eK.symm
  have hcardK : Fintype.card (K2 n k) = 2 ^ n := by
    rw [Fintype.card_congr eK, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hφ_n_xA : φ^[n] xA = xA := by
    apply hensel_lift_unique hn_odd hk_even (hφ_iter_root n) hxA_root
    · rw [hφ_iter_π, ← hcardK]; exact FiniteField.pow_card xK
    · exact hxK_ne0
  let α : Fin n → A8 n k := fun i => φ^[i.val] xA
  have hα_root : ∀ i : Fin n, F8A.eval (α i) = 0 := fun i => hφ_iter_root i.val
  have hα_step : ∀ i : Fin n, φ (α i) = α ⟨(i.val + 1) % n, Nat.mod_lt _ hn0⟩ := by
    intro i; dsimp [α]
    rw [← Function.iterate_succ_apply' φ i.val xA, Nat.succ_eq_add_one]
    by_cases hlast : i.val + 1 = n
    · rw [hlast, Nat.mod_self, hφ_n_xA]; rfl
    · rw [Nat.mod_eq_of_lt (by omega)]
  have hxK_mk : pi82 n k xA = Ideal.Quotient.mk (I2 n k) X := by simp [pi82, xA, redPoly]
  have hα_π_ne : ∀ i j : Fin n, i ≠ j → pi82 n k (α i) ≠ pi82 n k (α j) := by
    intro i j hij heq
    have hi := hφ_iter_π i.val xA
    have hj := hφ_iter_π j.val xA
    dsimp only [α] at heq
    rw [hi, hj, hxK_mk] at heq
    rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with h1 | h2
    · exact frob_orbit_distinct hk0 hkn h1 j.isLt heq
    · exact frob_orbit_distinct hk0 hkn h2 i.isLt heq.symm
  have hα_diff_unit : ∀ i j : Fin n, i ≠ j → IsUnit (α i - α j) := fun i j hij =>
    isUnit_of_pi82_ne_zero (by rw [map_sub]; exact sub_ne_zero.mpr (hα_π_ne i j hij))
  have hF8A_fac : F8A = ∏ i : Fin n, (X - C (α i)) :=
    eq_prod_X_sub_of_roots Finset.univ α F8A (trinomial_monic hk0 hkn)
      (by simpa using trinomial_natDegree (R := A8 n k) hk0 hkn)
      (fun i _ => hα_root i) (fun i _ j _ hij => hα_diff_unit i j hij)
  let pairs := (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)
  let Δ : A8 n k := ∏ p ∈ pairs, (α p.1 - α p.2)
  obtain ⟨d, hd⟩ := fixed_point_in_alg8 hk0 hkn φ hφ_alg8 hφ_π Δ (cycle_fixes_delta hn_odd φ α hα_step)
  have hΔ_unit : IsUnit Δ :=
    Finset.prod_induction _ (fun x => IsUnit x) (fun _ _ ha hb => ha.mul hb) isUnit_one
      (fun p hp => by
        simp only [pairs, Finset.mem_filter] at hp
        exact hα_diff_unit p.1 p.2 (ne_of_lt hp.2))
  have hd_unit : IsUnit d := by
    apply zmod8_isUnit_of_cast82_ne_zero
    intro h0
    obtain ⟨w, hw⟩ := hΔ_unit.exists_right_inv
    have h1 := congrArg (pi82 n k) hw
    rw [map_mul, hd, show pi82 n k (alg8 n k d) = Ideal.Quotient.mk (I2 n k) (C (cast82 d)) by
      simp [pi82, alg8, redPoly], h0, map_zero, map_zero, zero_mul, map_one] at h1
    exact zero_ne_one h1
  have hΔ_sq : Δ ^ 2 = 1 := by
    rw [hd, ← map_pow, zmod8_unit_sq d hd_unit, map_one]
  have hneg_pow_k : ∀ x : A8 n k, (-x) ^ k = x ^ k := fun x => by
    calc (-x) ^ k = (-x) ^ (2 * (k / 2)) := by congr 1; omega
      _ = ((-x) ^ 2) ^ (k / 2) := pow_mul _ _ _
      _ = (x ^ 2) ^ (k / 2) := by congr 1; ring
      _ = x ^ (2 * (k / 2)) := (pow_mul _ _ _).symm
      _ = x ^ k := by congr 1; omega
  have hneg_pow_n : ∀ x : A8 n k, (-x) ^ n = -(x ^ n) := fun x => by
    calc (-x) ^ n = (-x) ^ (2 * (n / 2) + 1) := by congr 1; omega
      _ = ((-x) ^ 2) ^ (n / 2) * (-x) := by rw [pow_succ, pow_mul]
      _ = (x ^ 2) ^ (n / 2) * (-x) := by congr 2; ring
      _ = -(x ^ (2 * (n / 2) + 1)) := by rw [← pow_mul, pow_succ x (2 * (n / 2))]; ring
      _ = -(x ^ n) := by congr 2; omega
  have hneg1_n : (-1 : A8 n k) ^ n = -1 := by
    rw [hneg_pow_n 1, one_pow]
  have hprod_α : ∏ i : Fin n, α i = -1 := by
    have hev0 := congrArg (fun P : Polynomial (A8 n k) => P.eval 0) hF8A_fac
    rw [eval_prod] at hev0
    have hlhs : F8A.eval 0 = 1 := by
      simp [F8A, zero_pow (by omega : n ≠ 0), zero_pow (by omega : k ≠ 0)]
    rw [hlhs] at hev0
    have hrhs : (∏ i : Fin n, (X - C (α i)).eval 0) = (-1 : A8 n k) ^ n * ∏ i : Fin n, α i := by
      trans ∏ i : Fin n, ((-1 : A8 n k) * α i)
      · exact Finset.prod_congr rfl fun i _ => by simp; ring
      · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hrhs, hneg1_n] at hev0
    linear_combination hev0
  let Q : Polynomial (A8 n k) := X ^ n - (X + 1) ^ k
  have hX1_eq : (X + 1 : Polynomial (A8 n k)) = X + C 1 := by simp
  have hQ_hlt : ((X + 1 : Polynomial (A8 n k)) ^ k).natDegree <
      (X ^ n : Polynomial (A8 n k)).natDegree := by
    rw [natDegree_X_pow]
    have h1 : (X + 1 : Polynomial (A8 n k)).Monic := hX1_eq ▸ monic_X_add_C 1
    rw [h1.natDegree_pow, hX1_eq, natDegree_X_add_C, mul_one]; exact hkn
  have hQ_mon : Q.Monic := by
    dsimp only [Q]
    rw [Polynomial.Monic, Polynomial.leadingCoeff, sub_eq_add_neg,
      natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_neg] using hQ_hlt),
      natDegree_X_pow]
    simp only [coeff_add, coeff_neg, coeff_X_pow, ↓reduceIte]
    have hcoeff0 : ((X + 1 : Polynomial (A8 n k)) ^ k).coeff n = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      have h1 : (X + 1 : Polynomial (A8 n k)).Monic := hX1_eq ▸ monic_X_add_C 1
      rw [h1.natDegree_pow, hX1_eq, natDegree_X_add_C, mul_one]; exact hkn
    rw [hcoeff0, neg_zero, add_zero]
  have hQ_deg : Q.natDegree = n := by
    dsimp only [Q]
    rw [sub_eq_add_neg,
      natDegree_add_eq_left_of_natDegree_lt (by simpa [natDegree_neg] using hQ_hlt),
      natDegree_X_pow]
  have hQ_root : ∀ i : Fin n, Q.eval (α i ^ k) = 0 := by
    intro i
    have hri : α i ^ n + α i ^ k + 1 = 0 := by simpa [F8A] using hα_root i
    have han : α i ^ n = -(α i ^ k + 1) := by linear_combination hri
    simp only [Q, eval_sub, eval_pow, eval_add, eval_X, eval_one]
    rw [← pow_mul, mul_comm k n, pow_mul, han, hneg_pow_k, sub_self]
  have hcop : Nat.Coprime n k :=
    hn_prime.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hk0 hkn)
  have hQ_diff : ∀ i j : Fin n, i ≠ j → IsUnit (α i ^ k - α j ^ k) := by
    intro i j hij
    apply isUnit_of_pi82_ne_zero
    rw [map_sub, map_pow, map_pow]
    apply sub_ne_zero.mpr
    intro heqk
    have hi_root : pi82 n k (α i) ^ n + pi82 n k (α i) ^ k + 1 = 0 := by
      have := congrArg (pi82 n k) (hα_root i); simpa [F8A] using this
    have hj_root : pi82 n k (α j) ^ n + pi82 n k (α j) ^ k + 1 = 0 := by
      have := congrArg (pi82 n k) (hα_root j); simpa [F8A] using this
    have heqn : pi82 n k (α i) ^ n = pi82 n k (α j) ^ n := by
      linear_combination hi_root - hj_root - heqk
    have hi0 : pi82 n k (α i) ≠ 0 := by
      rw [show α i = φ^[i.val] xA from rfl, hφ_iter_π]; exact pow_ne_zero _ hxK_ne0
    have hj0 : pi82 n k (α j) ≠ 0 := by
      rw [show α j = φ^[j.val] xA from rfl, hφ_iter_π]; exact pow_ne_zero _ hxK_ne0
    let u : (K2 n k)ˣ := Units.mk0 (pi82 n k (α i)) hi0
    let v : (K2 n k)ˣ := Units.mk0 (pi82 n k (α j)) hj0
    have hun : u ^ n = v ^ n := by ext; exact heqn
    have huk : u ^ k = v ^ k := by ext; exact heqk
    have hbez : (1 : ℤ) = (n : ℤ) * Nat.gcdA n k + (k : ℤ) * Nat.gcdB n k := by
      have := Nat.gcd_eq_gcd_ab n k
      rw [hcop.gcd_eq_one] at this; simpa using this
    have huv : u = v := by
      calc u = u ^ (1 : ℤ) := (zpow_one u).symm
        _ = u ^ ((n : ℤ) * Nat.gcdA n k + (k : ℤ) * Nat.gcdB n k) := by rw [← hbez]
        _ = (u ^ (n : ℤ)) ^ Nat.gcdA n k * (u ^ (k : ℤ)) ^ Nat.gcdB n k := by
            rw [zpow_add, zpow_mul, zpow_mul]
        _ = (v ^ (n : ℤ)) ^ Nat.gcdA n k * (v ^ (k : ℤ)) ^ Nat.gcdB n k := by
            rw [zpow_natCast, zpow_natCast, hun, huk, ← zpow_natCast, ← zpow_natCast]
        _ = v ^ ((n : ℤ) * Nat.gcdA n k + (k : ℤ) * Nat.gcdB n k) := by
            rw [← zpow_mul, ← zpow_mul, ← zpow_add]
        _ = v ^ (1 : ℤ) := by rw [← hbez]
        _ = v := zpow_one v
    exact hα_π_ne i j hij (congrArg Units.val huv)
  have hQ_fac : Q = ∏ i : Fin n, (X - C (α i ^ k)) :=
    eq_prod_X_sub_of_roots Finset.univ (fun i => α i ^ k) Q hQ_mon (by simpa using hQ_deg)
      (fun i _ => hQ_root i) (fun i _ j _ hij => hQ_diff i j hij)
  let c8 : ZMod 8 := ((n - k : ℕ) : ZMod 8)
  have hc8_sq : c8 * c8 = 1 := zmod8_odd_sq (n - k) (by omega)
  let cA : A8 n k := alg8 n k c8
  let y₀ : A8 n k := alg8 n k (-(n : ZMod 8) * c8)
  have hcA_y0 : cA * y₀ = -(n : A8 n k) := by
    dsimp [cA, y₀]
    rw [← map_mul, show c8 * (-(n : ZMod 8) * c8) = -(n : ZMod 8) * (c8 * c8) by ring,
      hc8_sq, mul_one, map_neg, map_natCast]
  have hnk : cA + (k : A8 n k) = (n : A8 n k) := by
    dsimp [cA, c8]
    rw [map_natCast, ← Nat.cast_add, Nat.sub_add_cancel (le_of_lt hkn)]
  have hcA_y0_add : cA * (y₀ + 1) = -(k : A8 n k) := by
    rw [mul_add, hcA_y0, mul_one]; linear_combination hnk
  have heval_Q_1 : cA ^ n * Q.eval y₀ = -(n : A8 n k) ^ n - cA ^ (n - k) * (k : A8 n k) ^ k := by
    simp only [Q, eval_sub, eval_pow, eval_add, eval_X, eval_one]
    rw [mul_sub, ← mul_pow, hcA_y0, hneg_pow_n]
    congr 1
    have hcAn_split : cA ^ n = cA ^ (n - k) * cA ^ k := by
      rw [← pow_add, Nat.sub_add_cancel (le_of_lt hkn)]
    rw [hcAn_split, mul_assoc, ← mul_pow, hcA_y0_add, hneg_pow_k]
  have heval_Q_2 : cA ^ n * Q.eval y₀ = -(∏ i : Fin n, (cA * α i ^ k + (n : A8 n k))) := by
    rw [hQ_fac, eval_prod]
    have hcAn : cA ^ n = ∏ _i : Fin n, cA := by simp
    rw [hcAn, ← Finset.prod_mul_distrib]
    trans ∏ i : Fin n, ((-1 : A8 n k) * (cA * α i ^ k + (n : A8 n k)))
    · refine Finset.prod_congr rfl fun i _ => ?_
      simp only [eval_sub, eval_X, eval_C]
      rw [mul_sub, hcA_y0]; ring
    · rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hneg1_n]
      ring
  have hprod_lin : ∏ i : Fin n, (cA * α i ^ k + (n : A8 n k)) =
      (n : A8 n k) ^ n + cA ^ (n - k) * (k : A8 n k) ^ k := by
    linear_combination heval_Q_2 - heval_Q_1
  have hder_prod : ∏ i : Fin n, F8A.derivative.eval (α i) =
      (n : A8 n k) ^ n + cA ^ (n - k) * (k : A8 n k) ^ k := by
    have hpt : ∀ i : Fin n, α i * F8A.derivative.eval (α i) =
        (-1 : A8 n k) * (cA * α i ^ k + (n : A8 n k)) := by
      intro i
      have hder : F8A.derivative = C (n : A8 n k) * X ^ (n - 1) + C (k : A8 n k) * X ^ (k - 1) := by
        simp [F8A, derivative_add, derivative_X_pow, derivative_one]
      rw [hder, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_pow, eval_pow, eval_X]
      have hri : α i ^ n + α i ^ k + 1 = 0 := by simpa [F8A] using hα_root i
      have han : α i * α i ^ (n - 1) = α i ^ n := by rw [← pow_succ', Nat.sub_add_cancel hn0]
      have hak : α i * α i ^ (k - 1) = α i ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk0]
      calc α i * ((n : A8 n k) * α i ^ (n - 1) + (k : A8 n k) * α i ^ (k - 1))
          = (n : A8 n k) * (α i * α i ^ (n - 1)) + (k : A8 n k) * (α i * α i ^ (k - 1)) := by ring
        _ = (n : A8 n k) * α i ^ n + (k : A8 n k) * α i ^ k := by rw [han, hak]
        _ = (-1 : A8 n k) * (cA * α i ^ k + (n : A8 n k)) := by
            linear_combination (n : A8 n k) * hri + α i ^ k * hnk
    have hmul : (∏ i : Fin n, α i) * (∏ i : Fin n, F8A.derivative.eval (α i)) =
        ∏ i : Fin n, ((-1 : A8 n k) * (cA * α i ^ k + (n : A8 n k))) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => hpt i
    rw [hprod_α, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hneg1_n, hprod_lin] at hmul
    linear_combination -hmul
  have hdisc := prod_derivative_eval_eq_disc F8A α hF8A_fac
  dsimp only at hdisc
  rw [hder_prod, hΔ_sq, mul_one] at hdisc
  have hk_pow8 : ((k : ZMod 8) ^ k) = 0 := by
    have h8dvd : 8 ∣ k ^ k := by
      have h2k : 2 ∣ k := Nat.dvd_of_mod_eq_zero hk_even
      exact dvd_trans (by decide : 8 ∣ 2 ^ 4)
        (dvd_trans (pow_dvd_pow_of_dvd h2k 4) (pow_dvd_pow k hk4))
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact h8dvd
  have hA_eq : alg8 n k ((-1 : ZMod 8) ^ (n * (n - 1) / 2)) = alg8 n k ((n : ZMod 8) ^ n) := by
    have hkA : (k : A8 n k) ^ k = 0 := by
      have : (k : A8 n k) ^ k = alg8 n k ((k : ZMod 8) ^ k) := by simp
      rw [this, hk_pow8, map_zero]
    rw [hkA, mul_zero, add_zero] at hdisc
    simpa using hdisc.symm
  have h8_eq : (-1 : ZMod 8) ^ (n * (n - 1) / 2) = (n : ZMod 8) ^ n := alg8_injective hk0 hkn hA_eq
  have hn_pow8 : (n : ZMod 8) ^ n = (n : ZMod 8) := by
    have hsq : (n : ZMod 8) ^ 2 = 1 := by rw [sq]; exact zmod8_odd_sq n hn_odd
    calc (n : ZMod 8) ^ n = (n : ZMod 8) ^ (2 * (n / 2) + 1) := by congr 1; omega
      _ = ((n : ZMod 8) ^ 2) ^ (n / 2) * (n : ZMod 8) := by rw [pow_succ, pow_mul]
      _ = (n : ZMod 8) := by rw [hsq, one_pow, one_mul]
  rw [hn_pow8] at h8_eq
  have hn_mod8 : (n : ZMod 8) = ((n % 8 : ℕ) : ZMod 8) := by rw [← ZMod.natCast_mod]
  rw [hn_mod8] at h8_eq
  rcases hn_mod with h3 | h5
  · have hodd_tri : Odd (n * (n - 1) / 2) := by
      set q := n / 8
      have hnq : n = 8 * q + 3 := by omega
      refine ⟨16 * q ^ 2 + 10 * q + 1, ?_⟩
      rw [hnq]
      have hprod : (8 * q + 3) * (8 * q + 3 - 1) = 2 * (32 * q ^ 2 + 20 * q + 3) := by
        have : 8 * q + 3 - 1 = 8 * q + 2 := by omega
        rw [this]; ring
      rw [hprod, Nat.mul_div_cancel_left _ (by decide)]
      ring
    rw [hodd_tri.neg_one_pow, h3] at h8_eq
    revert h8_eq; decide
  · have heven_tri : Even (n * (n - 1) / 2) := by
      set q := n / 8
      have hnq : n = 8 * q + 5 := by omega
      refine ⟨16 * q ^ 2 + 18 * q + 5, ?_⟩
      rw [hnq]
      have hprod : (8 * q + 5) * (8 * q + 5 - 1) = 2 * (32 * q ^ 2 + 36 * q + 10) := by
        have : 8 * q + 5 - 1 = 8 * q + 4 := by omega
        rw [this]; ring
      rw [hprod, Nat.mul_div_cancel_left _ (by decide)]
      ring
    rw [heven_tri.neg_one_pow, h5] at h8_eq
    revert h8_eq; decide

end OeisA291855R1H1Proof

theorem OMA.solution : OMA.R_oeis_a291855_R1.H1 := by
  intro n hn7 ⟨hM, j, hj0, hjn, hirr⟩
  have hn_prime : n.Prime := OeisA291855R1H1Proof.prime_of_mersenne_prime hM
  have hn_odd : n % 2 = 1 := Nat.odd_iff.mp (hn_prime.odd_of_ne_two (by omega))
  by_cases h1 : n % 8 = 1
  · exact Or.inl h1
  by_cases h7 : n % 8 = 7
  · exact Or.inr (Or.inl h7)
  right; right
  have hn_mod : n % 8 = 3 ∨ n % 8 = 5 := by omega
  have hirr_two : Irreducible (Polynomial.X ^ n + Polynomial.X ^ 2 + 1 :
      Polynomial (ZMod 2)) := by
    by_cases hje : j % 2 = 0
    · have hj2 : j = 2 :=
        OeisA291855R1H1Proof.swan_even_k_eq_two hn7 hn_prime hje hj0 hjn hn_mod hirr
      rwa [hj2] at hirr
    · have hk_even : (n - j) % 2 = 0 := by omega
      have hirr_rev : Irreducible (Polynomial.X ^ n + Polynomial.X ^ (n - j) + 1 :
          Polynomial (ZMod 2)) := by
        rw [← OeisA291855R1H1Proof.trinomial_reverse hj0 hjn]
        exact OeisA291855R1H1Proof.irreducible_reverse_of_coeff_zero_ne_zero hirr (by
          rw [OeisA291855R1H1Proof.trinomial_coeff_zero hj0 hjn]
          exact one_ne_zero)
      have hnj2 : n - j = 2 :=
        OeisA291855R1H1Proof.swan_even_k_eq_two hn7 hn_prime hk_even (by omega) (by omega)
          hn_mod hirr_rev
      rwa [hnj2] at hirr_rev
  exact ⟨OeisA291855R1H1Proof.mod_three_eq_two_of_irred_two hn7 hn_prime hirr_two, hirr_two⟩
