import OMAStatements.S_mo_139457

-- Problem: Diophantine approximations by norms of quadratic irrrationalities
-- Upstream: formal-conjectures statements/mo-139457.lean:0 (declaration OMA.S_mo_139457.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.GaussApprox

def obstruction (m : ℕ) (z : ℤ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ^ 2 ∣ m ∧ (p : ℤ) ∣ z ∧ ¬ (p : ℤ) ^ 2 ∣ z

lemma obstruction_of_modEq {m : ℕ} {z w : ℤ} (h : z ≡ w [ZMOD (m : ℤ)])
    (hw : obstruction m w) : obstruction m z := by
  obtain ⟨p, hp, hp4, hpm, hd, hnd⟩ := hw
  have h2 : z ≡ w [ZMOD (p : ℤ) ^ 2] := h.of_dvd (by exact_mod_cast hpm)
  have h1 : z ≡ w [ZMOD (p : ℤ)] := h2.of_dvd (by rw [pow_two]; exact dvd_mul_right _ _)
  refine ⟨p, hp, hp4, hpm, Int.modEq_zero_iff_dvd.mp (h1.trans hd.modEq_zero_int), ?_⟩
  intro hz
  exact hnd (Int.modEq_zero_iff_dvd.mp (h2.symm.trans hz.modEq_zero_int))

lemma obstruction_of_dvd {m n : ℕ} {z : ℤ} (hmn : m ∣ n)
    (hz : obstruction m z) : obstruction n z := by
  obtain ⟨p, hp, hp4, hpm, hd, hnd⟩ := hz
  exact ⟨p, hp, hp4, hpm.trans hmn, hd, hnd⟩

lemma obstruction_mul {p m : ℕ} {a b : ℤ} (hp : p.Prime) (hp4 : p % 4 = 3)
    (hm : p ^ 2 ∣ m) (ha : a ≡ (p : ℤ) [ZMOD (p : ℤ) ^ 2]) (hb : ¬ (p : ℤ) ∣ b) :
    obstruction m (a * b) := by
  have hpz : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have ha1 : a ≡ (p : ℤ) [ZMOD (p : ℤ)] := ha.of_dvd (by rw [pow_two]; exact dvd_mul_right _ _)
  have hd : (p : ℤ) ∣ a := Int.modEq_zero_iff_dvd.mp
    (ha1.trans ((dvd_refl (p : ℤ)).modEq_zero_int))
  refine ⟨p, hp, hp4, hm, dvd_mul_of_dvd_left hd b, ?_⟩
  intro hab
  have hprod := ha.mul_right b
  have hp2 : (p : ℤ) ^ 2 ∣ (p : ℤ) * b :=
    Int.modEq_zero_iff_dvd.mp (hprod.symm.trans hab.modEq_zero_int)
  obtain ⟨c, hc⟩ := hp2
  apply hb
  refine ⟨c, mul_left_cancel₀ hpz ?_⟩
  rw [hc]
  ring

def shearedProduct (k x y : ℤ) : ℤ := (x + k * y) * (3 * (x + k * y) + y)

lemma shearedProduct_modEq {m k k' x x' y y' : ℤ} (hk : k ≡ k' [ZMOD m])
    (hx : x ≡ x' [ZMOD m]) (hy : y ≡ y' [ZMOD m]) :
    shearedProduct k x y ≡ shearedProduct k' x' y' [ZMOD m] := by
  have h := hx.add (hk.mul hy)
  exact h.mul ((h.mul_left 3).add hy)

-- Impose one prime-square congruence for each pair with nonzero second coordinate.
lemma finite_obstructions (s : Finset (ℤ × ℤ)) :
    ∃ m : ℕ, 0 < m ∧ 9 ∣ m ∧ ∃ k : ℕ,
      ∀ z ∈ s, z.2 ≠ 0 → obstruction m (shearedProduct k z.1 z.2) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      exact ⟨9, by decide, dvd_refl 9, 0, by simp⟩
  | @insert z s hzs ih =>
      obtain ⟨m, hm, h9, k, hprev⟩ := ih
      by_cases hz : z.2 = 0
      · refine ⟨m, hm, h9, k, ?_⟩
        intro w hw hw0
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact (hw0 hz).elim
        · exact hprev w hw hw0
      obtain ⟨p, hbig, hp, hp4⟩ := Nat.forall_exists_prime_gt_and_modEq
        (q := 4) (a := 3) (m + z.2.natAbs) (by decide) (by decide)
      have hp4' : p % 4 = 3 := hp4
      have hpy : ¬ p ∣ z.2.natAbs := by
        intro hd
        have hle := Nat.le_of_dvd (Int.natAbs_pos.mpr hz) hd
        omega
      have hpm : p.Coprime m := hp.coprime_iff_not_dvd.mpr fun hd => by
        have hle := Nat.le_of_dvd hm hd
        omega
      have hco : IsCoprime (z.2) ((p : ℤ) ^ 2) := by
        apply Int.isCoprime_iff_nat_coprime.mpr
        simpa [Int.natAbs_pow] using (hp.coprime_iff_not_dvd.mpr hpy).symm.pow_right 2
      obtain ⟨u, v, huv⟩ := hco
      let k₀ : ℤ := u * ((p : ℤ) - z.1)
      have hlocal : z.1 + k₀ * z.2 ≡ (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
        apply Int.modEq_iff_dvd.mpr
        refine ⟨v * ((p : ℤ) - z.1), ?_⟩
        dsimp [k₀]
        linear_combination -((p : ℤ) - z.1) * huv
      let j : ℕ := (k₀ % ((p : ℤ) ^ 2)).toNat
      have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
      have hjcast : (j : ℤ) = k₀ % ((p : ℤ) ^ 2) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ (pow_ne_zero _ hp0))
      have hj : (j : ℤ) ≡ k₀ [ZMOD (p : ℤ) ^ 2] := by
        rw [hjcast]
        exact Int.mod_modEq _ _
      let k' := Nat.chineseRemainder (hpm.symm.pow_right 2) k j
      have hk : (k'.val : ℤ) ≡ (k : ℤ) [ZMOD (m : ℤ)] :=
        Int.natCast_modEq_iff.mpr k'.property.1
      have hk' : (k'.val : ℤ) ≡ k₀ [ZMOD (p : ℤ) ^ 2] := by
        have hkj := Int.natCast_modEq_iff.mpr k'.property.2
        exact (by simpa only [Nat.cast_pow] using hkj : (k'.val : ℤ) ≡ (j : ℤ)
          [ZMOD (p : ℤ) ^ 2]).trans hj
      refine ⟨m * p ^ 2, Nat.mul_pos hm (pow_pos hp.pos _),
        h9.trans (dvd_mul_right _ _), k'.val, ?_⟩
      intro w hw hw0
      rcases Finset.mem_insert.mp hw with rfl | hw
      · have ha := ((hk'.mul_right w.2).add_left w.1).trans hlocal
        have hdiv : (p : ℤ) ∣ w.1 + (k'.val : ℤ) * w.2 :=
          Int.modEq_zero_iff_dvd.mp
            ((ha.of_dvd (by rw [pow_two]; exact dvd_mul_right _ _)).trans
              ((dvd_refl (p : ℤ)).modEq_zero_int))
        have hb : ¬ (p : ℤ) ∣ 3 * (w.1 + (k'.val : ℤ) * w.2) + w.2 := by
          intro hd
          apply hpy
          apply Int.natCast_dvd.mp
          simpa using Int.dvd_sub hd (dvd_mul_of_dvd_right hdiv (3 : ℤ))
        exact obstruction_mul hp hp4' (dvd_mul_left _ _) ha hb
      · exact obstruction_of_dvd (dvd_mul_right _ _)
          (obstruction_of_modEq (shearedProduct_modEq hk Int.ModEq.rfl Int.ModEq.rfl)
            (hprev w hw hw0))

lemma bounded_obstructions (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∃ k : ℕ, ∀ x y : ℤ, IsCoprime x y →
      |x| ≤ (n : ℤ) → |y| ≤ (n : ℤ) → obstruction m (shearedProduct k x y) := by
  classical
  let s := (Finset.Icc (-(n : ℤ)) (n : ℤ)) ×ˢ (Finset.Icc (-(n : ℤ)) (n : ℤ))
  obtain ⟨m, hm, h9, k, hk⟩ := finite_obstructions s
  refine ⟨m, hm, k, ?_⟩
  intro x y hxy hx hy
  by_cases hy0 : y = 0
  · subst y
    have hunit := isCoprime_zero_right.mp hxy
    have hprod : shearedProduct k x 0 = 3 := by
      rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> simp [shearedProduct]
    rw [hprod]
    exact ⟨3, by decide, by decide, by simpa using h9, by decide, by decide⟩
  · apply hk (x, y) _ hy0
    simpa only [s, Finset.mem_product, Finset.mem_Icc] using
      And.intro (abs_le.mp hx) (abs_le.mp hy)

-- Clearing rational denominators multiplies the value by a square.
lemma obstruction_not_sum_squares {m : ℕ} {z : ℤ} (hz : obstruction m z)
    {a b : ℚ} (h : (z : ℚ) = a ^ 2 + b ^ 2) : False := by
  obtain ⟨p, hp, hp4, _, hd, hnd⟩ := hz
  let _ : Fact p.Prime := ⟨hp⟩
  have hz0 : z ≠ 0 := fun he => hnd (he ▸ dvd_zero _)
  have hznonneg : 0 ≤ z := by
    exact_mod_cast (show (0 : ℚ) ≤ (z : ℚ) by rw [h]; positivity)
  let d := a.den * b.den
  let x := a.num * (b.den : ℤ)
  let y := b.num * (a.den : ℤ)
  have hd0 : d ≠ 0 := Nat.mul_ne_zero a.den_ne_zero b.den_ne_zero
  have ha : (a.den : ℚ) ≠ 0 := by exact_mod_cast a.den_ne_zero
  have hb : (b.den : ℚ) ≠ 0 := by exact_mod_cast b.den_ne_zero
  have hInt : z * (d : ℤ) ^ 2 = x ^ 2 + y ^ 2 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    dsimp [d, x, y]
    push_cast
    have ha' : a * (a.den : ℚ) = (a.num : ℚ) :=
      (eq_div_iff ha).mp (Rat.num_div_den a).symm
    have hb' : b * (b.den : ℚ) = (b.num : ℚ) :=
      (eq_div_iff hb).mp (Rat.num_div_den b).symm
    rw [← ha', ← hb', h]
    ring
  have hNat : z.natAbs * d ^ 2 = x.natAbs ^ 2 + y.natAbs ^ 2 := by
    have hx : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
    have hy : (y.natAbs : ℤ) ^ 2 = y ^ 2 := by
      rw [Int.natCast_natAbs, sq_abs]
    exact_mod_cast
      (show (z.natAbs : ℤ) * (d : ℤ) ^ 2 = (x.natAbs : ℤ) ^ 2 + (y.natAbs : ℤ) ^ 2 by
        rwa [Int.natCast_natAbs, abs_of_nonneg hznonneg, hx, hy])
  have hnz : z.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hz0
  have hdiv : p ∣ z.natAbs := Int.natCast_dvd.mp hd
  have hndiv : ¬ p ^ 2 ∣ z.natAbs := by
    intro hNat
    apply hnd
    simpa only [Nat.cast_pow] using Int.natCast_dvd.mpr hNat
  have hpone : padicValNat p z.natAbs = 1 := by
    have hlo := one_le_padicValNat_of_dvd hnz hdiv
    have hhi := (Nat.pow_dvd_iff_le_padicValNat hp.ne_one hnz (k := 2)).not.mp hndiv
    omega
  have hm0 : z.natAbs * d ^ 2 ≠ 0 := Nat.mul_ne_zero hnz (pow_ne_zero _ hd0)
  have hmdiv : p ∣ z.natAbs * d ^ 2 := dvd_mul_of_dvd_left hdiv _
  have heven := Nat.eq_sq_add_sq_iff.mp ⟨x.natAbs, y.natAbs, hNat⟩ p
    (Nat.mem_primeFactors.mpr ⟨hp, hmdiv, hm0⟩) hp4
  rw [padicValNat.mul hnz (pow_ne_zero _ hd0), padicValNat.pow, hpone] at heven
  obtain ⟨t, ht⟩ := heven
  omega

def quadratic (A x y : ℤ) : ℤ := x ^ 2 - A * x * y - y ^ 2

def expanding (A : ℤ) (t : ℝ) (x y : ℤ) : ℝ := x + (t - A) * y

def sameOrSwapped (m x y u v : ℤ) : Prop :=
  ((x ≡ u [ZMOD m]) ∧ (y ≡ v [ZMOD m])) ∨
    ((x ≡ v [ZMOD m]) ∧ (y ≡ u [ZMOD m]))

lemma sameOrSwapped_step {m x y u v u' v' : ℤ}
    (h : sameOrSwapped m x y u v)
    (hu : u ≡ v' [ZMOD m]) (hv : v ≡ u' [ZMOD m]) :
    sameOrSwapped m x y u' v' := by
  rcases h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Or.inr ⟨hx.trans hu, hy.trans hv⟩
  · exact Or.inl ⟨hx.trans hv, hy.trans hu⟩

lemma quadratic_cast {A x y : ℤ} {t : ℝ} (ht : t * (t - A) = 1) :
    (quadratic A x y : ℝ) = expanding A t x y * ((x : ℝ) - t * y) := by
  simp only [quadratic, expanding, Int.cast_sub, Int.cast_pow, Int.cast_mul]
  linear_combination ((y : ℝ) ^ 2) * ht

lemma quadratic_root {A : ℤ} (hA : 2 ≤ A) :
    ∃ t : ℝ, 1 < t ∧ 0 < t - (A : ℝ) ∧ t - (A : ℝ) < 1 ∧
      t * (t - A) = 1 ∧ Irrational t := by
  have hAr : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
  let s := Real.sqrt ((A : ℝ) ^ 2 + 4)
  have hs : s ^ 2 = (A : ℝ) ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hsl : (A : ℝ) < s := by
    by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ (A : ℝ) + s by linarith)
    nlinarith
  have hsu : s < (A : ℝ) + 1 := by
    by_contra! h
    have hmul := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s + ((A : ℝ) + 1) by linarith)
    nlinarith
  have hsi : Irrational s := by
    apply irrational_nrt_of_notint_nrt 2 (A ^ 2 + 4)
    · push_cast
      exact hs
    · rintro ⟨b, hb⟩
      rw [hb] at hsl hsu
      have hbl : A < b := by exact_mod_cast hsl
      have hbu : b < A + 1 := by exact_mod_cast hsu
      omega
    · decide
  refine ⟨((A : ℝ) + s) / 2, by linarith, by linarith, by linarith, ?_, ?_⟩
  · linear_combination (1 / 4) * hs
  · have hsum := hsi.intCast_add A
    simpa only [div_eq_mul_inv, Rat.cast_inv, Rat.cast_ofNat] using
      hsum.mul_ratCast (q := (2 : ℚ)⁻¹) (by norm_num)

lemma expanding_ne_zero {A x y : ℤ} {t : ℝ} (ht : Irrational t)
    (hcop : IsCoprime x y) : expanding A t x y ≠ 0 := by
  intro h
  by_cases hy : y = 0
  · subst y
    have hx : x ≠ 0 := (isCoprime_zero_right.mp hcop).ne_zero
    apply hx
    exact_mod_cast (show (x : ℝ) = 0 from by simpa [expanding] using h)
  · apply (ht.sub_intCast A).ne_rational (-x) y
    apply (eq_div_iff (by exact_mod_cast hy : (y : ℝ) ≠ 0)).mpr
    push_cast
    dsimp [expanding] at h
    linarith

-- The forward and inverse integer steps swap the residues and preserve the absolute form.
lemma quadratic_orbit {m A x y : ℤ} {t : ℝ} (ht : 1 < t) (hte : t * (t - A) = 1)
    (hm : m ∣ A) (hcop : IsCoprime x y) (n : ℤ) :
    ∃ u v : ℤ, IsCoprime u v ∧ sameOrSwapped m x y u v ∧
      |(quadratic A u v : ℝ)| = |(quadratic A x y : ℝ)| ∧
      |expanding A t u v| = t ^ n * |expanding A t x y| := by
  have ht0 : 0 < t := by linarith
  have htne := ht0.ne'
  have hm0 : A ≡ 0 [ZMOD m] := hm.modEq_zero_int
  induction n using Int.induction_on with
  | zero =>
      exact ⟨x, y, hcop, Or.inl ⟨Int.ModEq.rfl, Int.ModEq.rfl⟩, rfl, by simp⟩
  | succ n ih =>
      obtain ⟨u, v, huv, hmod, hquad, hexp⟩ := ih
      have hh : A * u + v ≡ v [ZMOD m] := by
        simpa only [zero_mul, zero_add] using (hm0.mul_right u).add_right v
      refine ⟨A * u + v, u, ?_, sameOrSwapped_step hmod Int.ModEq.rfl hh.symm, ?_, ?_⟩
      · simpa only [add_comm] using huv.symm.add_mul_right_left A
      · have heq : quadratic A (A * u + v) u = -quadratic A u v := by
          unfold quadratic
          ring
        rw [heq, Int.cast_neg, abs_neg, hquad]
      · have heq : expanding A t (A * u + v) u = t * expanding A t u v := by
          simp only [expanding, Int.cast_add, Int.cast_mul]
          linear_combination -(v : ℝ) * hte
        rw [heq, abs_mul, abs_of_pos ht0, hexp, zpow_add₀ htne, zpow_one]
        ring
  | pred n ih =>
      obtain ⟨u, v, huv, hmod, hquad, hexp⟩ := ih
      have hh : u - A * v ≡ u [ZMOD m] := by
        simpa only [zero_mul, sub_zero] using (hm0.mul_right v).sub_left u
      refine ⟨v, u - A * v, ?_, sameOrSwapped_step hmod hh.symm Int.ModEq.rfl, ?_, ?_⟩
      · exact (IsCoprime.sub_mul_right_right_iff.mpr huv.symm)
      · have heq : quadratic A v (u - A * v) = -quadratic A u v := by
          unfold quadratic
          ring
        rw [heq, Int.cast_neg, abs_neg, hquad]
      · have heq : t * expanding A t v (u - A * v) = expanding A t u v := by
          simp only [expanding, Int.cast_sub, Int.cast_mul]
          linear_combination ((u : ℝ) - (A : ℝ) * v) * hte
        have heq' : expanding A t v (u - A * v) = t⁻¹ * expanding A t u v := by
          rw [← div_eq_inv_mul]
          exact (eq_div_iff htne).mpr (by simpa only [mul_comm] using heq)
        rw [heq', abs_mul, abs_of_pos (inv_pos.mpr ht0), hexp, sub_eq_add_neg,
          zpow_add₀ htne, zpow_neg_one]
        ring

-- Scale the expanding coordinate into the interval from one half to t over two.
lemma reduced_pairs {m A x y : ℤ} {t B : ℝ} (ht : 1 < t)
    (hδ : 0 < t - (A : ℝ)) (hδ' : t - (A : ℝ) < 1) (hte : t * (t - A) = 1)
    (hti : Irrational t) (hm : m ∣ A) (hcop : IsCoprime x y) (hB : 0 < B)
    (hquad : |(quadratic A x y : ℝ)| ≤ (t + (t - A)) * B) :
    ∃ u v : ℤ, IsCoprime u v ∧ sameOrSwapped m x y u v ∧
      |(u : ℝ)| ≤ 4 * B + 1 ∧ |(v : ℝ)| ≤ 4 * B + 1 := by
  have ht0 : 0 < t := by linarith
  have hsum : 0 < t + (t - (A : ℝ)) := by linarith
  obtain ⟨n, hn⟩ := exists_mem_Ico_zpow (y := t)
    (show 0 < 2 * |expanding A t x y| from
      mul_pos (by norm_num) (abs_pos.mpr (expanding_ne_zero hti hcop))) ht
  obtain ⟨u, v, huv, hmod, hvq, hve⟩ := quadratic_orbit ht hte hm hcop (-n)
  have huEq : |expanding A t u v| * t ^ n = |expanding A t x y| := by
    rw [hve, zpow_neg, mul_comm (t ^ n)⁻¹, mul_assoc, inv_mul_cancel₀ (zpow_ne_zero _ ht0.ne'),
      mul_one]
  have hpow : 0 < t ^ n := zpow_pos ht0 _
  have hlow : (1 : ℝ) / 2 ≤ |expanding A t u v| := by
    apply (le_of_mul_le_mul_right ?_ hpow)
    have hle := hn.1
    linarith
  have hhigh : |expanding A t u v| < t / 2 := by
    apply (lt_of_mul_lt_mul_right ?_ hpow.le)
    have hlt := hn.2
    rw [zpow_add₀ ht0.ne', zpow_one, mul_comm (t ^ n)] at hlt
    linarith
  refine ⟨u, v, huv, hmod, ?_⟩
  by_cases hv : v = 0
  · subst v
    have hunit : IsUnit u := isCoprime_zero_right.mp huv
    have hu : |(u : ℝ)| = 1 := by
      rcases Int.isUnit_iff.mp hunit with rfl | rfl <;> norm_num
    simp only [Int.cast_zero, abs_zero, hu]
    constructor <;> linarith
  · let U := expanding A t u v
    let V := (u : ℝ) - t * v
    let S := t + (t - (A : ℝ))
    have hp : |U| * |V| ≤ S * B := by
      rw [← abs_mul, ← quadratic_cast hte, hvq]
      exact hquad
    have hvU : U - V = S * (v : ℝ) := by
      dsimp [U, V, S, expanding]
      ring
    have htri : S * |(v : ℝ)| ≤ |U| + |V| := by
      have h := abs_sub U V
      rw [hvU, abs_mul, abs_of_pos hsum] at h
      exact h
    have hv1 : (1 : ℝ) ≤ |(v : ℝ)| := by
      rw [← Int.cast_abs, ← Int.cast_one]
      have hvpos : (0 : ℤ) < |v| := abs_pos.mpr hv
      exact_mod_cast (show (1 : ℤ) ≤ |v| by omega)
    have hVbig : S / 2 ≤ |V| := by
      have hm' := mul_le_mul_of_nonneg_left hv1 hsum.le
      change |U| < t / 2 at hhigh
      dsimp [S] at htri hm' ⊢
      linarith
    have hVsmall : |V| ≤ 2 * S * B := by
      have hm' := mul_le_mul_of_nonneg_right hlow (abs_nonneg V)
      linarith
    have hUsmall : |U| ≤ 2 * B := by
      have hm' := mul_le_mul_of_nonneg_left hVbig (abs_nonneg U)
      apply le_of_mul_le_mul_right _ hsum
      nlinarith only [hm', hp]
    have hvsmall : |(v : ℝ)| ≤ 2 * B + 1 := by
      apply le_of_mul_le_mul_right _ hsum
      have hU : |U| ≤ S := by
        change |U| < t / 2 at hhigh
        dsimp [S]
        linarith
      nlinarith only [htri, hVsmall, hU]
    have husmall : |(u : ℝ)| ≤ |U| + (t - (A : ℝ)) * |(v : ℝ)| := by
      have h := abs_sub U ((t - (A : ℝ)) * (v : ℝ))
      rw [abs_mul, abs_of_pos hδ] at h
      have heq : U - (t - (A : ℝ)) * (v : ℝ) = (u : ℝ) := by
        dsimp [U, expanding]
        ring
      simpa only [heq] using h
    have hm' := mul_le_mul_of_nonneg_right hδ'.le (abs_nonneg (v : ℝ))
    constructor <;> linarith

-- Pull approximants back through the two shears and bound their quadratic form.
lemma quadratic_bound {A : ℤ} {k : ℕ} {t C : ℝ}
    (ht : 1 < t) (hδ : 0 < t - (A : ℝ)) (hte : t * (t - A) = 1) (hC : 0 < C) :
    let β := (t + k) / (3 * (t + k) + 1)
    ∃ K : ℕ, ∀ (p : ℤ) (q : ℕ), K < q →
      |(q : ℝ) * β - p| ≤ C / q →
      |(quadratic A (p - (k : ℤ) * ((q : ℤ) - 3 * p)) ((q : ℤ) - 3 * p) : ℝ)|
        ≤ (t + (t - A)) * (2 * C) := by
  let T := t + (k : ℝ)
  let D := 3 * T + 1
  let β := T / D
  let S := t + (t - (A : ℝ))
  let E := D * (D - 3 * S)
  have ht0 : 0 < t := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hS : 1 ≤ S := by dsimp [S]; linarith
  have hcross : D * β = T := by
    dsimp [β]
    field_simp [hD.ne']
  obtain ⟨K, hK⟩ := exists_nat_gt (max C |E|)
  refine ⟨K, ?_⟩
  intro p q hqK hpq
  change |(q : ℝ) * β - p| ≤ C / q at hpq
  have hqK' : (K : ℝ) < (q : ℝ) := by exact_mod_cast hqK
  have hCq := (lt_of_le_of_lt (le_max_left C |E|) hK).trans hqK'
  have hEq := (lt_of_le_of_lt (le_max_right C |E|) hK).trans hqK'
  have hq : 0 < (q : ℝ) := hC.trans hCq
  let e := (p : ℝ) - β * (q : ℝ)
  let y := (q : ℤ) - 3 * p
  let x := p - (k : ℤ) * y
  have he : |e| ≤ C / q := by
    simpa only [e, abs_sub_comm, mul_comm] using hpq
  have he1 : |e| ≤ 1 := he.trans ((div_le_iff₀ hq).mpr (by simpa using hCq.le))
  have hV : (x : ℝ) - t * (y : ℝ) = D * e := by
    dsimp [x, y, e, D, T] at ⊢
    push_cast
    dsimp [D, T] at hcross
    linear_combination (q : ℝ) * hcross
  have hy : D * (y : ℝ) = (q : ℝ) - 3 * D * e := by
    dsimp [y, e, D, T] at ⊢
    push_cast
    linear_combination -3 * (q : ℝ) * hcross
  have hU : expanding A t x y = ((x : ℝ) - t * (y : ℝ)) + S * (y : ℝ) := by
    dsimp [expanding, S]
    ring
  have hF : (quadratic A x y : ℝ) = e * (S * q + E * e) := by
    rw [quadratic_cast hte, hU, hV]
    dsimp [E]
    linear_combination S * e * hy
  have hSq : (q : ℝ) ≤ S * q := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hS hq.le
  have hEe : |E| * |e| ≤ S * (q : ℝ) := by
    calc
      |E| * |e| ≤ |E| * 1 := mul_le_mul_of_nonneg_left he1 (abs_nonneg _)
      _ ≤ (q : ℝ) := by simpa using hEq.le
      _ ≤ S * q := hSq
  change |(quadratic A x y : ℝ)| ≤ S * (2 * C)
  rw [hF, abs_mul]
  calc
    |e| * |S * (q : ℝ) + E * e| ≤ |e| * (S * q + |E| * |e|) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      have hh := abs_add_le (S * (q : ℝ)) (E * e)
      rwa [abs_mul E e, abs_of_nonneg (mul_nonneg (by linarith : 0 ≤ S) hq.le)] at hh
    _ ≤ |e| * (2 * (S * q)) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      linarith
    _ ≤ (C / q) * (2 * (S * q)) :=
      mul_le_mul_of_nonneg_right he (by positivity)
    _ = S * (2 * C) := by field_simp

lemma finite_bounded_denominator (β C : ℝ) (hβ : 0 < β) (hC : 0 < C) (K : ℕ) :
    {r : ℚ | r.den ≤ K ∧ |(r.den : ℝ) * β - r.num| ≤ C / r.den}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt ((K : ℝ) * β + C)
  let f : ℚ → ℤ × ℕ := fun r => (r.num, r.den)
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f, Prod.mk_inj] at hab
    rw [← Rat.num_div_den a, ← Rat.num_div_den b, hab.1, hab.2]
  refine (Set.Finite.preimage hinj.injOn
    (Set.Finite.prod (Set.finite_Icc (-(N : ℤ)) (N : ℤ)) (Set.finite_le_nat K))).subset ?_
  intro r hr
  change r.den ≤ K ∧ |(r.den : ℝ) * β - r.num| ≤ C / r.den at hr
  have hq : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hq0 : 0 < (r.den : ℝ) := by linarith
  have hqK : (r.den : ℝ) ≤ K := by exact_mod_cast hr.1
  have hcq : C / (r.den : ℝ) ≤ C := (div_le_iff₀ hq0).mpr (by nlinarith)
  have habs := abs_sub ((r.den : ℝ) * β) ((r.den : ℝ) * β - r.num)
  rw [show (r.den : ℝ) * β - ((r.den : ℝ) * β - r.num) = (r.num : ℝ) by ring,
      abs_of_nonneg (mul_nonneg hq0.le hβ.le)] at habs
  have hp := (mul_le_mul_of_nonneg_right hqK hβ.le)
  have hnumR : |(r.num : ℝ)| ≤ (N : ℝ) := by linarith [hr.2]
  have hnum : |r.num| ≤ (N : ℤ) := by exact_mod_cast hnumR
  exact ⟨abs_le.mp hnum, hr.1⟩

end OMA.GaussApprox

open OMA.GaussApprox in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139457.main) := by
  rintro ⟨C, hC, hall⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (2 * C) + 1)
  obtain ⟨m, hm, k, hk⟩ := bounded_obstructions N
  let A : ℤ := 2 * (m : ℤ)
  have hmA : (m : ℤ) ∣ A := dvd_mul_left _ _
  have hA : 2 ≤ A := by
    dsimp [A]
    have hm' : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    omega
  obtain ⟨t, ht, hδ, hδ', hte, hti⟩ := quadratic_root hA
  let T := t + (k : ℝ)
  let D := 3 * T + 1
  let β := T / D
  have ht0 : 0 < t := by linarith
  have hT : 0 < T := by dsimp [T]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  have hβ : 0 < β := div_pos hT hD
  have hβi : Irrational β := by
    have heq : β = (3 + T⁻¹)⁻¹ := by
      have hne : (3 + T⁻¹ : ℝ) ≠ 0 := by positivity
      dsimp only [β, D]
      field_simp
    rw [heq]
    have hTi : Irrational T := hti.add_natCast k
    simpa only [Int.cast_ofNat] using (hTi.inv.intCast_add 3).inv
  obtain ⟨K, hK⟩ := quadratic_bound (k := k) ht hδ hte hC
  apply hall β hβi hβ
  refine (finite_bounded_denominator β C hβ hC K).subset ?_
  intro r hr
  change OMA.S_mo_139457.IsGaussNorm r ∧
    |(r.den : ℝ) * β - r.num| ≤ C / r.den at hr
  refine ⟨?_, hr.2⟩
  by_contra! hlarge
  let y : ℤ := (r.den : ℤ) - 3 * r.num
  let x : ℤ := r.num - (k : ℤ) * y
  have hcop : IsCoprime x y := by
    have hcop' : IsCoprime r.num (r.den : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using r.reduced)
    simpa only [x, y, IsCoprime.sub_mul_right_left_iff, IsCoprime.sub_mul_right_right_iff]
      using hcop'
  have hbound := hK r.num r.den hlarge hr.2
  obtain ⟨u, v, huv, hmod, hu, hv⟩ :=
    reduced_pairs ht hδ hδ' hte hti hmA hcop (by positivity : 0 < 2 * C) hbound
  have hu' : |u| ≤ (N : ℤ) := by exact_mod_cast hu.trans (le_of_lt hN)
  have hv' : |v| ≤ (N : ℤ) := by exact_mod_cast hv.trans (le_of_lt hN)
  have hobs : obstruction m (shearedProduct k x y) := by
    rcases hmod with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact obstruction_of_modEq (shearedProduct_modEq Int.ModEq.rfl hx hy)
        (hk u v huv hu' hv')
    · exact obstruction_of_modEq (shearedProduct_modEq Int.ModEq.rfl hx hy)
        (hk v u huv.symm hv' hu')
  have heq : shearedProduct k x y = r.num * (r.den : ℤ) := by
    dsimp [shearedProduct, x, y]
    ring
  rw [heq] at hobs
  obtain ⟨a, b, hab⟩ := hr.1
  have hq0 : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hp : (r.num : ℚ) = (r : ℚ) * (r.den : ℚ) :=
    (div_eq_iff hq0).mp (Rat.num_div_den r)
  apply obstruction_not_sum_squares hobs (a := a * (r.den : ℚ)) (b := b * (r.den : ℚ))
  push_cast
  rw [hp, hab]
  ring
