import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3

/-!
# Sources of the multiplicity of 65537

Write F = 65537. Each F-adic lifting layer produces a new prime q > F
congruent to 2 modulo 3. Since 5 already supplies the single factor of 3
in the unitary product, every such q divides n at least twice. Thus the
2-component contributes at most 44 to the F-adic valuation, and the exponent
of any other repeated supplier contributes at most 42 through lifting.

There are at most 43 repeated suppliers other than F. If each of their base
valuations is at most 52, and at most 65 simple suppliers contribute at most
63 each, the total is at most 44 + 43 * (52 + 42) + 65 * 63 = 8181.
The prescribed multiplicity of F is at least 8192.

The order and lifting identities build on the arguments of @Pixelstorm44
in PR #43138 and @Rexarrior in PR #44398 on the nonseed supplier sum.
The parent Fermat step is PR #44141.
-/
-- Credit: @yuka30240

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (prod_one_add_mul_le)

/-- A lifting layer at a prime congruent to two modulo three contains a new
prime of the same residue class. The order computation also excludes 2 and 5. -/
theorem layer_prime {r x : ℕ} (hr : r.Prime) (hr3 : r % 3 = 2) (hrbig : 5 < r)
    (hx : x % 3 = 1) (hd : r ∣ x + 1) :
    ∃ q : ℕ, q.Prime ∧ r < q ∧ q % 3 = 2 ∧ q ∣ x ^ r + 1 ∧ ¬ q ∣ x + 1 := by
  let : Fact r.Prime := ⟨hr⟩
  have oddr := hr.odd_of_ne_two (by omega)
  obtain ⟨t, ht⟩ := (show x + 1 ∣ x ^ r + 1 by
    simpa using oddr.nat_add_dvd_pow_add_pow x 1)
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht
  have hxr : ¬ r ∣ x := fun h => hr.not_dvd_one ((Nat.dvd_add_right h).mp hd)
  have hv := padicValNat.pow_add_pow oddr hd hxr oddr
  simp only [one_pow, ht, padicValNat.mul (Nat.succ_ne_zero x) ht0,
    padicValNat.self hr.one_lt, Nat.add_left_cancel_iff] at hv
  obtain ⟨s, hs⟩ := (dvd_iff_padicValNat_ne_zero (p := r) ht0).mpr (by omega)
  have hxpow : x ^ r % 3 = 1 := by
    simpa only [Nat.ModEq, one_pow, show 1 % 3 = 1 by decide] using (show x ≡ 1 [MOD 3] from hx).pow r
  have hs3 : s % 3 = 2 := by
    have eqn := congrArg (· % 3) ht
    change (x ^ r + 1) % 3 = ((x + 1) * t) % 3 at eqn
    rw [Nat.add_mod (x ^ r), hxpow, Nat.mul_mod (x + 1), Nat.add_mod x, hx, hs,
      Nat.mul_mod r, hr3] at eqn
    norm_num at eqn
    omega
  obtain ⟨q, hq, hqs, hq3⟩ := exists_prime_mod3 s hs3
  let : Fact q.Prime := ⟨hq⟩
  have hqr : q ≠ r := by
    rintro rfl
    have hh : q ^ 2 ∣ t := by rw [hs, pow_two]; exact Nat.mul_dvd_mul_left q hqs
    have := (padicValNat_dvd_iff_le ht0).mp hh
    omega
  have hqt : q ∣ t := hqs.trans (hs ▸ dvd_mul_left s r)
  have hqbig : q ∣ x ^ r + 1 := hqt.trans (ht ▸ dvd_mul_left t (x + 1))
  have geom : (t : ℤ) = ∑ i ∈ Finset.range r, (-(x : ℤ)) ^ i := by
    have g := geom_sum_mul (-(x : ℤ)) r
    rw [oddr.neg_pow] at g
    have eqn : (x : ℤ) ^ r + 1 = (x + 1) * t := by exact_mod_cast ht
    apply mul_right_cancel₀ (show (x : ℤ) + 1 ≠ 0 by positivity)
    linear_combination g - eqn
  have hne : -(x : ZMod q) ≠ 1 := by
    intro he
    have g := congrArg (Int.castRingHom (ZMod q)) geom
    simp [he] at g
    exact hqr ((Nat.prime_dvd_prime_iff_eq hq hr).mp
      ((ZMod.natCast_eq_zero_iff r q).mp (g.symm.trans ((ZMod.natCast_eq_zero_iff _ _).mpr hqt))))
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hqbig
  push_cast at hz
  have hpow : (-(x : ZMod q)) ^ r = 1 := by rw [oddr.neg_pow]; linear_combination -hz
  have horder : orderOf (-(x : ZMod q)) = r :=
    ((Nat.dvd_prime hr).mp (orderOf_dvd_of_pow_eq_one hpow)).resolve_left
      (fun h => hne (orderOf_eq_one_iff.mp h))
  have hz0 : -(x : ZMod q) ≠ 0 := by
    intro h
    simp [h, zero_pow hr.ne_zero] at hpow
  have hdiv : r ∣ q - 1 := horder ▸ ZMod.orderOf_dvd_card_sub_one hz0
  have := Nat.le_of_dvd (by have := hq.two_le; omega : 0 < q - 1) hdiv
  refine ⟨q, hq, by omega, hq3, hqbig, ?_⟩
  intro h
  have hzero := (ZMod.natCast_eq_zero_iff _ q).mpr h
  push_cast at hzero
  exact hne (by linear_combination -hzero)

/-- The prime found at stage j+1 did not divide any previous stage. -/
theorem count_layers {b r k : ℕ} {T : Finset ℕ} (hr : r.Prime) (hr3 : r % 3 = 2)
    (hrbig : 5 < r) (hb : b % 3 = 1) (hd : r ∣ b + 1)
    (capture : ∀ q : ℕ, q.Prime → r < q → q % 3 = 2 → q ∣ b ^ (r ^ k) + 1 → q ∈ T) :
    k ≤ T.card := by
  classical
  have oddr := hr.odd_of_ne_two (by omega)
  let X (j : ℕ) := b ^ (r ^ j)
  have chain {i j : ℕ} (h : i ≤ j) : X i + 1 ∣ X j + 1 := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
    simpa only [X, pow_add r, pow_mul, one_pow] using
      (oddr.pow (n := d)).nat_add_dvd_pow_add_pow (X i) 1
  have growing (j : ℕ) (hj : j < k) :
      (T.filter fun q => q ∣ X j + 1) ⊂ (T.filter fun q => q ∣ X (j+1) + 1) := by
    have dx : r ∣ X j + 1 := hd.trans (by simpa [X] using chain (i := 0) (Nat.zero_le j))
    have cx : X j % 3 = 1 := by
      simpa only [X, Nat.ModEq, one_pow, show 1 % 3 = 1 by decide] using (show b ≡ 1 [MOD 3] from hb).pow (r ^ j)
    obtain ⟨q, qp, qr, q3, qbig, qsmall⟩ := layer_prime hr hr3 hrbig cx dx
    have qnext : q ∣ X (j+1) + 1 := by simpa only [X, pow_succ r j, pow_mul] using qbig
    have qt := capture q qp qr q3 (qnext.trans (chain hj))
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨zt, zd⟩ := Finset.mem_filter.mp hz
      exact Finset.mem_filter.mpr ⟨zt, zd.trans (chain (Nat.le_succ j))⟩
    · intro h
      have qj : q ∈ T.filter (fun z => z ∣ X j + 1) := h ▸ Finset.mem_filter.mpr ⟨qt, qnext⟩
      exact qsmall (Finset.mem_filter.mp qj).2
  have bound (j : ℕ) (hj : j ≤ k) : j ≤ (T.filter fun q => q ∣ X j + 1).card := by
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih =>
      exact (ih (by omega)).trans_lt (Finset.card_lt_card (growing j hj))
  exact (bound k le_rfl).trans (Finset.card_filter_le _ _)

private theorem prime_F : Nat.Prime 65537 := by norm_num

/-- Compare the two product bounds at forty-five repeated primes. -/
theorem card_bound {S : Finset ℕ} (hl : ∀ z ∈ S, S.card + 3 ≤ z)
    (hw : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (hy : 5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ))) : S.card ≤ 44 := by
  by_contra! hc
  have hc' : (45 : ℚ) ≤ S.card := by exact_mod_cast (show 45 ≤ S.card by omega)
  have hp : ∏ z ∈ S, (1 + 48 / (z : ℚ)) ≤ 2101 / 2097 := by
    refine (Finset.prod_le_prod (fun _ _ => by positivity) (fun z hz => ?_)).trans hw
    have hz' : (S.card : ℚ) + 3 ≤ z := by exact_mod_cast hl z hz
    have hpos : (0 : ℚ) < z := by linarith
    have hd : 0 < (z : ℚ) - 2 - S.card := by linarith
    rw [le_div_iff₀ hd]
    have he := div_mul_cancel₀ (48 : ℚ) (ne_of_gt hpos)
    have hnn : 0 ≤ (48 / (z : ℚ)) * (2 + S.card) := by positivity
    nlinarith only [he, hnn, hc']
  have h := prod_one_add_mul_le S (fun z => 48 / (z : ℚ)) (5 / 48)
    (by norm_num) (by norm_num) (fun _ _ => by positivity)
  have eqn (z : ℕ) : (5 / 48 : ℚ) * (48 / (z : ℚ)) = 5 / z := by ring
  simp only [eqn] at h
  linarith

private theorem component_dvd {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p + 1 ∣ 2 * n := by
  rw [← prod_eq_two_mul hn, add_comm]
  exact Finset.dvd_prod_of_mem (fun t => 1 + t ^ n.factorization t) hp

private theorem exponent_one {n p : ℕ} (hn : n ≠ 0) (hp : p ∈ n.primeFactors)
    (hsq : ¬ p ^ 2 ∣ n) : n.factorization p = 1 := by
  have pp := Nat.prime_of_mem_primeFactors hp
  have := pp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hp)
  have := mt (pp.pow_dvd_iff_le_factorization hn).mpr hsq
  omega

/-- The component of 5 already supplies the sole factor 3 on the right. -/
private theorem three_saturated {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h3 : ¬ 3 ^ 2 ∣ n) (h5 : 5 ∣ n) (hs5 : ¬ 5 ^ 2 ∣ n)
    {p : ℕ} (hp : p ∈ n.primeFactors) (hne : p ≠ 5) :
    ¬ 3 ∣ p ^ n.factorization p + 1 := by
  intro hd
  have hm : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h5, hn.2.ne'⟩
  have hsub : ({p, 5} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact hp
    · simpa only [Finset.mem_singleton.mp ht] using hm
  have hprod := Finset.prod_dvd_prod_of_subset _ _ (fun t => 1 + t ^ n.factorization t) hsub
  rw [Finset.prod_pair hne, exponent_one hn.2.ne' hm hs5, pow_one, prod_eq_two_mul hn] at hprod
  have both : 3 * 3 ∣ 2 * n :=
    (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hd : 3 ∣ 1 + p ^ n.factorization p)
      (by decide : 3 ∣ 1 + 5)).trans hprod
  exact h3 ((by decide : Nat.Coprime (3 ^ 2) 2).dvd_of_dvd_mul_left both)

/-- A prime contributes to the lifting part of the 65537-adic valuation only
as many times as there are distinct large repeated primes in its component. -/
theorem lifting_budget {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (sat : ∀ u ∈ n.primeFactors, u ≠ 5 → ¬ 3 ∣ u ^ n.factorization u + 1)
    (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hd : 65537 ∣ p ^ n.factorization p + 1) :
    padicValNat 65537 (n.factorization p) ≤
      (((S.erase 65537).erase p).filter fun q =>
        65537 < q ∧ q % 3 = 2 ∧ q ∣ p ^ n.factorization p + 1).card := by
  classical
  let : Fact (Nat.Prime 65537) := ⟨prime_F⟩
  let e := n.factorization p
  let k := padicValNat 65537 e
  obtain ⟨m, hm⟩ : 65537 ^ k ∣ e := pow_padicValNat_dvd
  let b := p ^ m
  have ex : b ^ (65537 ^ k) = p ^ n.factorization p := by
    rw [← pow_mul, Nat.mul_comm m, ← hm]
  have hbF : 65537 ∣ b + 1 := by
    have h := (ZMod.natCast_eq_zero_iff _ 65537).mpr hd
    rw [← ex] at h
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    push_cast at h ⊢
    simpa only [ZMod.pow_card_pow] using h
  have oddF : Odd 65537 := by decide
  have db : b + 1 ∣ p ^ n.factorization p + 1 := by
    rw [← ex]
    simpa only [one_pow] using (oddF.pow (n := k)).nat_add_dvd_pow_add_pow b 1
  have pp := Nat.prime_of_mem_primeFactors hp
  have hb3 : b % 3 = 1 := by
    have h1 : ¬ 3 ∣ b := fun h => hp3 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) pp).mp
      ((by decide : Nat.Prime 3).dvd_of_dvd_pow h)).symm
    have h2 : ¬ 3 ∣ b + 1 := fun h => (sat p hp hp5) (h.trans db)
    omega
  apply count_layers prime_F (by decide) (by decide) hb3 hbF
  intro q qp hbig hq3 hqd
  rw [ex] at hqd
  have q2 : q ≠ 2 := by omega
  have qn := ((Nat.coprime_primes qp Nat.prime_two).mpr q2).dvd_of_dvd_mul_left
    (hqd.trans (component_dvd hn hp))
  have qm := Nat.mem_primeFactors.mpr ⟨qp, qn, hn.2.ne'⟩
  have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have qne : q ≠ p := by
    rintro rfl
    exact qp.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self q ep.ne')).mp hqd)
  have hsq : q ^ 2 ∣ n := by
    by_contra hs
    have hs' := sat q qm (by omega)
    rw [exponent_one hn.2.ne' qm hs, pow_one] at hs'
    omega
  exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨qne, Finset.mem_erase.mpr
    ⟨by omega, (hS q).mpr ⟨qp, q2, hsq⟩⟩⟩, hbig, hq3, hqd⟩

private theorem budget_le_erase {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (sat : ∀ u ∈ n.primeFactors, u ≠ 5 → ¬ 3 ∣ u ^ n.factorization u + 1)
    (hp : p ∈ n.primeFactors) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hd : 65537 ∣ p ^ n.factorization p + 1) :
    padicValNat 65537 (n.factorization p) ≤ ((S.erase 65537).erase p).card :=
  (lifting_budget hn hS sat hp hp3 hp5 hd).trans (Finset.card_filter_le _ _)

/-- Remove the lifting contribution of the exponent from a supplier's
valuation. The remaining term depends only on its residue modulo powers of r. -/
theorem supplier_valuation {r p e : ℕ} (rp : r.Prime) (hr : 2 < r) (hp : 1 < p)
    (he : 0 < e) (hd : r ∣ p ^ e + 1) :
    padicValNat r (p ^ e + 1) =
      padicValNat r (p ^ (r - 1) - 1) + padicValNat r e := by
  let : Fact r.Prime := ⟨rp⟩
  have hodd := rp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  have hrk : r - 1 = 2 * k := by omega
  have hk0 : k ≠ 0 := by omega
  have py : 1 < p ^ e := Nat.one_lt_pow he.ne' hp
  have pf : 1 < p ^ (r - 1) := Nat.one_lt_pow (by omega) hp
  have hneg := (ZMod.natCast_eq_zero_iff _ r).mpr hd
  push_cast at hneg
  have nz : (p : ZMod r) ≠ 0 := by
    intro h
    simp [h, zero_pow he.ne'] at hneg
  have flt : r ∣ p ^ (r - 1) - 1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    rw [Nat.cast_sub pf.le, Nat.cast_pow, Nat.cast_one, ZMod.pow_card_sub_one_eq_one nz, sub_self]
  have cp : ¬ r ∣ p := fun h => nz ((ZMod.natCast_eq_zero_iff _ _).mpr h)
  have diff : (p ^ e) ^ 2 - 1 = (p ^ e + 1) * (p ^ e - 1) := by
    simpa using Nat.pow_two_sub_pow_two (p ^ e) 1
  have nodiv : ¬ r ∣ p ^ e - 1 := by
    intro h
    have z := (ZMod.natCast_eq_zero_iff _ r).mpr h
    rw [Nat.cast_sub py.le, Nat.cast_pow, Nat.cast_one] at z
    have two : (2 : ZMod r) = 0 := by linear_combination hneg - z
    have d : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using two)
    exact (not_le_of_gt hr) (Nat.le_of_dvd (by decide) d)
  have h₁ := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega)) pf flt
    (fun h => cp (rp.dvd_of_dvd_pow h)) he.ne'
  have h₂ := padicValNat.pow_sub_pow (rp.odd_of_ne_two (by omega))
    (show 1 < (p ^ e) ^ 2 from Nat.one_lt_pow (by decide) py)
    (show r ∣ (p ^ e) ^ 2 - 1 by rw [diff]; exact dvd_mul_of_dvd_left hd _)
    (fun h => cp (rp.dvd_of_dvd_pow (rp.dvd_of_dvd_pow h))) hk0
  have nk : ¬ r ∣ k := fun h => by have := Nat.le_of_dvd (by omega : 0 < k) h; omega
  rw [one_pow] at h₁ h₂
  rw [diff, padicValNat.mul (by omega) (by omega), padicValNat.eq_zero_of_not_dvd nodiv,
    padicValNat.eq_zero_of_not_dvd nk, add_zero, add_zero] at h₂
  rw [← pow_mul] at h₁
  rw [← pow_mul, ← pow_mul] at h₂
  rw [show (r - 1) * e = e * (2 * k) by rw [hrk, Nat.mul_comm]] at h₁
  simpa only [Nat.mul_assoc] using h₂.symm.trans h₁

private theorem seed_valuation {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (sat : ∀ u ∈ n.primeFactors, u ≠ 5 → ¬ 3 ∣ u ^ n.factorization u + 1)
    (h2 : 2 ∈ n.primeFactors) (hF : 65537 ∈ S) (hc : S.card ≤ 44)
    (h32 : n.factorization 2 % 32 = 16) :
    (2 ^ n.factorization 2 + 1).factorization 65537 ≤ 44 := by
  let : Fact (Nat.Prime 65537) := ⟨prime_F⟩
  let m := 2 * (n.factorization 2 / 32) + 1
  have hm : Odd m := ⟨_, rfl⟩
  have he : n.factorization 2 = 16 * m := by dsimp [m]; omega
  have root : 65537 ∣ 2 ^ n.factorization 2 + 1 := by
    rw [he, pow_mul]
    apply (by decide : 65537 ∣ (2 : ℕ) ^ 16 + 1).trans
    simpa only [one_pow] using hm.nat_add_dvd_pow_add_pow (2 ^ 16) 1
  have b := budget_le_erase hn hS sat h2 (by decide) (by decide) root
  have hc' := Finset.card_le_card (Finset.erase_subset 2 (S.erase 65537))
  rw [Finset.card_erase_of_mem hF] at hc'
  have hm0 : m ≠ 0 := by dsimp [m]; omega
  have hv := padicValNat.pow_add_pow (p := 65537) (x := 2 ^ 16) (y := 1)
    (by decide) (by decide) (by decide) hm
  rw [one_pow, ← pow_mul, ← he, show 2 ^ 16 + 1 = 65537 by decide,
    padicValNat.self prime_F.one_lt] at hv
  have val : padicValNat 65537 (n.factorization 2) = padicValNat 65537 m := by
    rw [he, padicValNat.mul (by decide) hm0,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ 65537 ∣ 16), zero_add]
  rw [Nat.factorization_def _ prime_F, hv]
  omega

private theorem sum_indicator_le (P T : Finset ℕ) (v : ℕ) :
    (∑ p ∈ P, if p ∈ T then v else 0) ≤ T.card * v := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact Nat.mul_le_mul_right v (Finset.card_le_card (fun p hp => (Finset.mem_filter.mp hp).2))

private theorem valuation_sum {n r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hr : ¬ r ∣ 2) :
    ∑ p ∈ n.primeFactors, (p ^ n.factorization p + 1).factorization r = n.factorization r := by
  have bal := congrArg (fun m : ℕ => m.factorization r) (prod_eq_two_mul hn)
  simp only [Nat.factorization_prod_apply (show ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0
      by intros; positivity), Nat.factorization_mul (by decide : 2 ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hr, zero_add] at bal
  simpa only [Nat.add_comm 1] using bal

/-- An exponent of at least 8192 at 65537 forces a high congruence at a
repeated supplier, a high congruence at a simple supplier, or many simple suppliers. -/
theorem source_obstruction {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hl : ∀ q ∈ S, 128 ≤ q) (hc : S.card ≤ 44) (h5 : 5 ∣ n)
    (ha : n.factorization 2 % 32 = 16) (he : 8192 ≤ n.factorization 65537) :
    (∃ p ∈ S, p ≠ 65537 ∧ 65537 ∣ p ^ n.factorization p + 1 ∧
      65537 ^ 53 ∣ p ^ 65536 - 1) ∨
    (∃ p ∈ (n.primeFactors.filter fun p => n.factorization p = 1 ∧ 65537 ∣ p + 1), 65537 ^ 64 ∣ p + 1) ∨
    66 ≤ ((n.primeFactors.filter fun p => n.factorization p = 1 ∧ 65537 ∣ p + 1)).card := by
  classical
  let : Fact (Nat.Prime 65537) := ⟨prime_F⟩
  by_contra h
  push Not at h
  obtain ⟨noRepeat, noSimple, few⟩ := h
  have small {p : ℕ} (pp : p.Prime) (h2 : p ≠ 2) (lt : p < 128) : ¬ p ^ 2 ∣ n :=
    fun sq => (not_le_of_gt lt) (hl p ((hS p).mpr ⟨pp, h2, sq⟩))
  have sat (u : ℕ) (hu : u ∈ n.primeFactors) (hne : u ≠ 5) :
      ¬ 3 ∣ u ^ n.factorization u + 1 :=
    three_saturated hn (small (by decide) (by decide) (by decide)) h5
      (small (by decide) (by decide) (by decide)) hu hne
  have hF : 65537 ∈ S := (hS _).mpr ⟨prime_F, by decide,
    (prime_F.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
  let R := S.erase 65537
  let D := (n.primeFactors.filter fun p => n.factorization p = 1 ∧ 65537 ∣ p + 1)
  let v (p : ℕ) := (p ^ n.factorization p + 1).factorization 65537
  have rc : R.card ≤ 43 := by dsimp [R]; rw [Finset.card_erase_of_mem hF]; omega
  have local_bound (p : ℕ) (hp : p ∈ n.primeFactors) :
      v p ≤ (if p ∈ ({2} : Finset ℕ) then 44 else 0) +
        (if p ∈ R then 94 else 0) + (if p ∈ D then 63 else 0) := by
    have pp := Nat.prime_of_mem_primeFactors hp
    have ep := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
    by_cases hd : 65537 ∣ p ^ n.factorization p + 1
    · by_cases htwo : p = 2
      · subst p
        have hv := seed_valuation hn hS sat hp hF hc ha
        simp only [Finset.mem_singleton, if_true]
        dsimp [v]
        omega
      · by_cases mem : p ∈ S
        · have neF : p ≠ 65537 := by
            rintro rfl
            exact prime_F.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 65537 ep.ne')).mp hd)
          have pr : p ∈ R := Finset.mem_erase.mpr ⟨neF, mem⟩
          have pl := hl p mem
          have lift := budget_le_erase hn hS sat hp (by omega) (by omega) hd
          change padicValNat 65537 (n.factorization p) ≤ (R.erase p).card at lift
          rw [Finset.card_erase_of_mem pr] at lift
          have pos : 1 < p ^ 65536 := Nat.one_lt_pow (n := 65536) (a := p) (Nat.succ_ne_zero 65535) pp.one_lt
          have base : ¬ 53 ≤ padicValNat 65537 (p ^ 65536 - 1) :=
            fun high => noRepeat p mem neF hd ((padicValNat_dvd_iff_le (Nat.sub_ne_zero_of_lt pos)).mpr high)
          have val := supplier_valuation prime_F (by decide) pp.one_lt ep hd
          change padicValNat 65537 (p ^ n.factorization p + 1) =
            padicValNat 65537 (p ^ 65536 - 1) + _ at val
          simp only [v, Nat.factorization_def _ prime_F, pr, if_true]
          omega
        · have nsq : ¬ p ^ 2 ∣ n := fun sq => mem ((hS p).mpr ⟨pp, htwo, sq⟩)
          have once := exponent_one hn.2.ne' hp nsq
          rw [once, pow_one] at hd
          have pd : p ∈ D := Finset.mem_filter.mpr ⟨hp, once, hd⟩
          have low : ¬ 64 ≤ (p + 1).factorization 65537 := fun hh =>
            noSimple p pd ((prime_F.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr hh)
          simp only [v, once, pow_one, pd, if_true]
          omega
    · simp only [v, Nat.factorization_eq_zero_of_not_dvd hd]
      exact Nat.zero_le _
  have bal' : ∑ p ∈ n.primeFactors, v p = n.factorization 65537 :=
    valuation_sum hn (by decide)
  have total := Finset.sum_le_sum local_bound
  simp only [Finset.sum_add_distrib, bal'] at total
  have seed := sum_indicator_le n.primeFactors {2} 44
  rw [Finset.card_singleton, one_mul] at seed
  have rep := sum_indicator_le n.primeFactors R 94
  have simpSum := sum_indicator_le n.primeFactors D 63
  change D.card < 66 at few
  omega

/-- At large 2-adic valuation, exclude the high Fermat congruence at a repeated supplier. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ S, 65537 < p ∧ p%16384=1 ∧ p ∣ 65537^(n.factorization 65537)+1) →
    A < padicValNat 2 n →
    ∀ p ∈ S, p ≠ 65537 → 65537 ∣ p ^ n.factorization p + 1 → ¬ 65537 ^ 53 ∣ p ^ 65536 - 1

/-- At large 2-adic valuation, bound the valuation of each simple supplier's successor. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ S, 65537 < p ∧ p%16384=1 ∧ p ∣ 65537^(n.factorization 65537)+1) →
    A < padicValNat 2 n →
    ∀ p ∈ (n.primeFactors.filter fun p => n.factorization p = 1 ∧ 65537 ∣ p + 1), ¬ 65537 ^ 64 ∣ p + 1

/-- At large 2-adic valuation, bound the number of distinct simple suppliers. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    8192 ∣ n.factorization 65537 → 3 ≤ S.card →
    (∃ p ∈ S, 65537 < p ∧ p%16384=1 ∧ p ∣ 65537^(n.factorization 65537)+1) →
    A < padicValNat 2 n →
    ((n.primeFactors.filter fun p => n.factorization p = 1 ∧ 65537 ∣ p + 1)).card ≤ 65

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max A (max B C), ?_⟩
  intro n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hy h2 h32 hF h8192 hcard hd
  specialize hA n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hy h2 h32 hF h8192 hcard hd
  specialize hB n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hy h2 h32 hF h8192 hcard hd
  specialize hC n hn hns S hS hl hw h4 h3 h5 h7 h19 hN h16 h64 h31 hsmall h223 h607 h48 hy h2 h32 hF h8192 hcard hd
  by_contra above
  have large : max A (max B C) < padicValNat 2 n := lt_of_not_ge above
  have bound := card_bound (fun z hz => (hl z hz).2) hw hy
  have epos := (prime_F.pow_dvd_iff_le_factorization hn.2.ne').mp hF
  have e := Nat.le_of_dvd (lt_of_lt_of_le (by decide : 0 < 2) epos) h8192
  rw [← Nat.factorization_def _ Nat.prime_two] at h32
  rcases source_obstruction hn hS (fun z hz => (hl z hz).1) bound h5 h32 e with h | h | h
  · obtain ⟨p, hp, neF, supply, high⟩ := h
    exact (hA ((le_max_left _ _).trans_lt large) p hp neF supply) high
  · obtain ⟨p, hp, high⟩ := h
    exact (hB (((le_max_left B C).trans (le_max_right A _)).trans_lt large) p hp) high
  · have few := hC (((le_max_right B C).trans (le_max_right A _)).trans_lt large)
    exact (by decide : ¬ 66 ≤ 65) (h.trans few)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R3_H2_R1
