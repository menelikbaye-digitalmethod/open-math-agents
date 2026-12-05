import OMAStatements.S_oeis_a253233

namespace A253233
open Polynomial Finset
open OMA.S_oeis_a253233

lemma cyclo_dvd_sum (k p : ℕ) (hk : 0 < k) (hp : 1 < p) (b : ℤ) :
    (cyclotomic (k * p) ℤ).eval b ∣ ∑ i ∈ range p, (b ^ k) ^ i := by
  -- Raising a primitive (k*p)-th root to k gives a root of the p-term geometric sum.
  let z := Complex.exp (2 * ↑Real.pi * Complex.I / ↑(k * p))
  have hn : 0 < k * p := Nat.mul_pos hk (by omega)
  have hz : IsPrimitiveRoot z (k * p) := Complex.isPrimitiveRoot_exp _ hn.ne'
  have hzk : IsPrimitiveRoot (z ^ k) p := by
    simpa [Nat.mul_div_cancel_left _ hk] using hz.pow_of_dvd hk.ne' (dvd_mul_right k p)
  let f : ℤ[X] := ∑ i ∈ range p, (X ^ k) ^ i
  have hf : cyclotomic (k * p) ℤ ∣ f := by
    rw [cyclotomic_eq_minpoly hz hn]
    apply minpoly.isIntegrallyClosed_dvd (hz.isIntegral hn)
    simpa [f] using hzk.geom_sum_eq_zero hp
  simpa [f] using map_dvd (evalRingHom b) hf

lemma prime_sq_not_dvd_sum (x : ℤ) {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ¬(p : ℤ) ^ 2 ∣ ∑ i ∈ range p, x ^ i := by
  intro h
  have : Fact p.Prime := ⟨hp⟩
  have hd : (p : ℤ) ∣ x ^ p - 1 := by
    rw [← geom_sum_mul x p]
    exact dvd_mul_of_dvd_left ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans h) _
  -- Fermat turns x^p = 1 modulo p into x = 1 modulo p.
  have hx : (p : ℤ) ∣ x - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd ⊢
    simpa [ZMod.pow_card] using hd
  have hx' : ¬(p : ℤ) ∣ x := by
    intro hx'
    have : (p : ℤ) ∣ 1 := by simpa using dvd_sub hx' hx
    exact hp.not_dvd_one (by exact_mod_cast this)
  have hm := emultiplicity_geom_sum₂_eq_one (Nat.prime_iff_prime_int.mp hp) ho hx hx'
  simp only [one_pow, mul_one] at hm
  have hval : emultiplicity (p : ℤ) (∑ i ∈ range p, x ^ i) = (1 : ℕ) := hm
  exact (emultiplicity_eq_coe.mp hval).2 h

lemma primitive_prime {b n : ℕ} (hb : 3 ≤ b) (hn : 1 < n) (ho : Odd n) :
    ∃ q : ℕ, q.Prime ∧ IsPrimitiveRoot (b : ZMod q) n := by
  let c := (cyclotomic n ℤ).eval (b : ℤ)
  have hlarge : n < c.natAbs := by
    have he := Nat.ModEq.pow_totient ho.coprime_two_left
    have hpow : 1 < 2 ^ n.totient := one_lt_pow₀ (by decide) (Nat.totient_pos.mpr (by omega)).ne'
    have hd := (Nat.modEq_iff_dvd' hpow.le).mp he.symm
    calc
      n ≤ 2 ^ n.totient - 1 := Nat.le_of_dvd (by omega) hd
      _ ≤ (b - 1) ^ n.totient := (Nat.sub_le _ _).trans (Nat.pow_le_pow_left (by omega) _)
      _ < c.natAbs := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn (by omega)
  -- If all prime factors of the cyclotomic value divided n, it would be a squarefree divisor of n.
  have hgood : ∃ q : ℕ, q.Prime ∧ q ∣ c.natAbs ∧ ¬ q ∣ n := by
    by_contra! h
    have hs : Squarefree c.natAbs := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hs
      have hpc : p ∣ c.natAbs := (dvd_mul_right p p).trans hs
      obtain ⟨k, hk⟩ := h p hp hpc
      have hkpos : 0 < k := by
        by_contra! hzero
        simp_all
      have hop : Odd p := by
        rw [hk, Nat.odd_mul] at ho
        exact ho.1
      have hd : (p : ℤ) ^ 2 ∣ c := by
        apply Int.dvd_natAbs.mp
        exact_mod_cast (show p ^ 2 ∣ c.natAbs by simpa [pow_two] using hs)
      have hsum : c ∣ ∑ i ∈ range p, ((b : ℤ) ^ k) ^ i := by
        dsimp [c]
        rw [hk, Nat.mul_comm p k]
        exact cyclo_dvd_sum k p hkpos hp.one_lt b
      exact prime_sq_not_dvd_sum _ hp hop (hd.trans hsum)
    exact hlarge.not_ge (Nat.le_of_dvd (by omega) (by
      rw [← Nat.prod_primeFactors_of_squarefree hs]
      apply (Nat.prod_primeFactors_dvd_iff (by omega)).mpr
      intro p hp
      obtain ⟨hpp, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      exact Nat.mem_primeFactors.mpr ⟨hpp, h p hpp hpd, by omega⟩))
  obtain ⟨q,hq,hqc,hqn⟩ := hgood
  have : Fact q.Prime := ⟨hq⟩
  have : NeZero (n : ZMod q) := NeZero.of_not_dvd _ hqn
  refine ⟨q, hq, isRoot_cyclotomic_iff.mp ?_⟩
  have hc0 : (c : ZMod q) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr (Int.dvd_natAbs.mp (by exact_mod_cast hqc))
  change (cyclotomic n (ZMod q)).eval _ = 0
  calc
    _ = (Int.castRingHom (ZMod q)) c := by
      simpa only [map_natCast] using cyclotomic.eval_apply (b : ℤ) n (Int.castRingHom (ZMod q))
    _ = 0 := hc0

lemma seed {b : ℕ} (hb : 3 ≤ b) (ho : Odd b) :
    (EvenPseudoprimes b).Nonempty := by
  by_cases hthree : b = 3
  · subst b
    refine ⟨286, ?_⟩
    change Even 286 ∧ 3 < 286 ∧ ¬ Nat.Prime 286 ∧ 3 ^ (286 - 1) % 286 = 1
    refine ⟨by decide, by decide, by norm_num, ?_⟩
    have h : 3 ^ 15 ≡ 1 [MOD 286] := by decide
    have h' := h.pow 19
    rw [show 286 - 1 = 15 * 19 by decide, pow_mul]
    exact h'
  have hb' : 5 ≤ b := by obtain ⟨k, hk⟩ := ho; omega
  obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show b - 2 ≠ 1 by omega)
  let m := b ^ r - 1
  have hsq : b ^ 2 ≤ b ^ r := pow_right_mono₀ (by omega : 1 ≤ b) hr.two_le
  have hpow : b + 1 < b ^ r := by nlinarith
  have hbm : b < m := by dsimp [m]; omega
  have hev : Even m := by
    obtain ⟨k, hk⟩ := (ho.pow : Odd (b ^ r))
    exact ⟨k, by dsimp [m]; omega⟩
  have hcomp : ¬ Nat.Prime m := fun h => by have := h.even_iff.mp hev; omega
  have hf : b ^ r ≡ b [MOD r] := by
    rw [← Int.natCast_modEq_iff, Nat.cast_pow]
    exact Int.ModEq.pow_prime_eq_self hr b
  have htwo : 2 ≡ b [MOD r] := (Nat.modEq_iff_dvd' (by omega)).2 hd
  have hrm : r ∣ m - 1 := by
    dsimp [m]
    rw [Nat.sub_sub]
    exact (Nat.modEq_iff_dvd' (by omega : 2 ≤ b ^ r)).1 (htwo.trans hf.symm)
  have hp : b ^ r ≡ 1 [MOD m] :=
    ((Nat.modEq_iff_dvd' (by omega : 1 ≤ b ^ r)).2 (dvd_refl m)).symm
  obtain ⟨k, hk⟩ := hrm
  have hps : b ^ (m - 1) ≡ 1 [MOD m] := by rw [hk, pow_mul]; simpa using hp.pow k
  refine ⟨m, hev, hbm, hcomp, ?_⟩
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < m)] using hps

lemma grow_with_prime {b m q : ℕ} (hb : 3 ≤ b)
    (hm : m ∈ EvenPseudoprimes b) (hq : q.Prime)
    (ho : orderOf (b : ZMod q) = m - 1) :
    m < m * q ∧ m * q ∈ EvenPseudoprimes b := by
  obtain ⟨heme, hbm, hmc, hbp⟩ := hm
  have hm2 : 2 < m := by omega
  have hm1 : 1 < m := by omega
  have hne : m - 1 ≠ 0 := by omega
  let : Fact q.Prime := ⟨hq⟩
  have hqpow : (b : ZMod q) ^ (m - 1) = 1 := ho ▸ pow_orderOf_eq_one _
  have hbne : (b : ZMod q) ≠ 0 := by
    intro h
    simp [h, zero_pow hne] at hqpow
  have hd : m - 1 ∣ q - 1 := ho ▸ ZMod.orderOf_dvd_card_sub_one hbne
  have hqm : m ≤ q := by
    have hq2 := hq.two_le
    have := Nat.le_of_dvd (show 0 < q - 1 by omega) hd
    omega
  -- The order gives m ≤ q, and equality would make the composite m prime.
  have hcop : m.Coprime q := by
    apply Nat.Coprime.symm
    apply hq.coprime_iff_not_dvd.mpr
    intro h
    have he : q = m := le_antisymm (Nat.le_of_dvd (by omega) h) hqm
    exact hmc (he ▸ hq)
  have hg : m < m * q := by
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt (show 0 < m by omega)
  refine ⟨hg, heme.mul_right q, by omega, Nat.not_prime_mul (by omega) hq.ne_one, ?_⟩
  have hmo : m ≡ 1 [MOD m - 1] :=
    ((Nat.modEq_iff_dvd' (by omega)).mpr (dvd_refl _)).symm
  have hqo : q ≡ 1 [MOD m - 1] :=
    ((Nat.modEq_iff_dvd' hq.one_le).mpr hd).symm
  have hdprod : m - 1 ∣ m * q - 1 :=
    (Nat.modEq_iff_dvd' (show 1 ≤ m * q by omega)).mp
      (by simpa using (hmo.mul hqo).symm)
  obtain ⟨k, hk⟩ := hdprod
  have hbpm : b ^ (m - 1) ≡ 1 [MOD m] := by
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hm1] using hbp
  have hbpq : b ^ (m - 1) ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    simpa using hqpow
  have hprod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hbpm, hbpq⟩
  simpa only [hk, pow_mul, Nat.ModEq, one_pow, Nat.mod_eq_of_lt (show 1 < m * q by omega)]
    using hprod.pow k

end A253233

open A253233

theorem OMA.solution : type_of% @OMA.S_oeis_a253233.main := by
  intro n hn
  let b := 2 * n + 1
  have hb : 3 ≤ b := by dsimp [b]; omega
  have hodd : Odd b := ⟨n, rfl⟩
  change (OMA.S_oeis_a253233.EvenPseudoprimes b).Infinite
  apply Set.infinite_of_forall_exists_gt
  intro t
  induction t with
  | zero =>
      obtain ⟨m, hm⟩ := seed hb hodd
      have hbm := hm.2.1
      exact ⟨m, hm, by omega⟩
  | succ t ih =>
      obtain ⟨m, hm, htm⟩ := ih
      have hbm := hm.2.1
      have hd : Odd (m - 1) := (Nat.odd_sub' (by omega)).mpr (by simpa using hm.1)
      obtain ⟨q, hq, hroot⟩ := primitive_prime hb (by omega : 1 < m - 1) hd
      obtain ⟨hgt, hmem⟩ := grow_with_prime hb hm hq hroot.eq_orderOf.symm
      exact ⟨m * q, hmem, by omega⟩
