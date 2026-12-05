import OMAStatements.S_oeis_a138004
import Mathlib

/-!
# Translated roots for binary Ducci periods

A binary linear functional applied to successive powers of a root of unity
gives a configuration on the cyclic width. One Ducci update multiplies its
coefficient by one plus the root. Linear functionals separate field elements,
so a common period must equal the order of every such translate.

The finite field viewpoint appears in Breuer, Lötter and van der Merwe,
Ducci sequences and cyclotomic polynomials. The two hypotheses ask only
for witnesses inside a specified finite field.
-/

namespace OMA.R_oeis_a138004_R2

open OMA.S_oeis_a138004 Function

/-- At a prime square, separate a translated root from the common order
of all translated roots of prime order. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → Odd p →
    let r := orderOf (2 : ZMod p)
    Odd r → (∀ e : ℕ, 2 ≤ e → ¬ (2 ^ e - 1) ∣ p ^ 2) →
    ∀ m : ℕ, p ^ 2 ∣ m → m ∣ 2 ^ r - 1 →
    (∀ u : GaloisField 2 r, u ≠ 1 → u ^ p = 1 → orderOf (1 + u) = m) →
    ∃ b : GaloisField 2 r, b ≠ 1 ∧ b ^ (p ^ 2) = 1 ∧ orderOf (1 + b) ≠ m

/-- At a product of distinct odd primes of equal odd degree, separate a
translated root from the common order at the roots of either prime order. -/
def H2 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q → Odd p → Odd q →
    let r := orderOf (2 : ZMod p)
    orderOf (2 : ZMod q) = r → Odd r → (∀ e : ℕ, 2 ≤ e → ¬ (2 ^ e - 1) ∣ p * q) →
    ∀ m : ℕ, p * q ∣ m → m ∣ 2 ^ r - 1 →
    (∀ u : GaloisField 2 r, u ≠ 1 → u ^ p = 1 ∨ u ^ q = 1 → orderOf (1 + u) = m) →
    ∃ b : GaloisField 2 r, b ≠ 1 ∧ b ^ (p * q) = 1 ∧ orderOf (1 + b) ≠ m

variable {K : Type*} [Field K]

private theorem rotate_power {k : ℕ} (b : K) (hb : b ^ k = 1) (i : Fin k) :
    b ^ (finRotate k i).val = b ^ i.val * b := by
  cases k with
  | zero => exact i.elim0
  | succ n =>
    rw [coe_finRotate]
    split_ifs with h
    · subst i
      simpa [pow_succ] using hb.symm
    · exact pow_succ b _

variable [Algebra (ZMod 2) K]

private theorem wave_iterate {k : ℕ} (L : K →ₗ[ZMod 2] ZMod 2) (b : K)
    (hb : b ^ k = 1) (n : ℕ) (c : K) :
    ducci^[n] ((fun i : Fin k => L (c * b ^ i.val))) = (fun i : Fin k => L (((1 + b) ^ n * c) * b ^ i.val)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    funext i
    simp only [ducci, ← map_add, rotate_power b hb, pow_succ]
    congr 1
    ring

private theorem period_of_scalar {k : ℕ} (L : K →ₗ[ZMod 2] ZMod 2) (b : K)
    (hb : b ^ k = 1) {n : ℕ} (hn : (1 + b) ^ n = 1) :
    IsPeriodicPt ducci n ((fun i : Fin k => L (1 * b ^ i.val))) := by
  change ducci^[n] _ = _
  rw [wave_iterate L b hb, hn, one_mul]

private theorem uniform_period {k m : ℕ} (hu : nontrivialCycleLengths k = {m})
    {v : Fin k → ZMod 2} (hv : v ≠ 0) (hp : v ∈ periodicPts ducci) :
    minimalPeriod ducci v = m := by
  have h : minimalPeriod ducci v ∈ nontrivialCycleLengths k := ⟨v, hv, hp, rfl⟩
  simpa [hu] using h

theorem root_order {k m : ℕ} (hk : 0 < k) (hu : nontrivialCycleLengths k = {m})
    (b : K) (hb : b ^ k = 1) (ht : 0 < orderOf (1 + b)) : orderOf (1 + b) = m := by
  let i : Fin k := ⟨0, hk⟩
  have periodic (L : K →ₗ[ZMod 2] ZMod 2) :
      IsPeriodicPt ducci (orderOf (1 + b)) ((fun i : Fin k => L (1 * b ^ i.val))) :=
    period_of_scalar L b hb (pow_orderOf_eq_one _)
  have fixed (L : K →ₗ[ZMod 2] ZMod 2) : ducci^[m] ((fun i : Fin k => L (1 * b ^ i.val))) = (fun i : Fin k => L (1 * b ^ i.val)) := by
    by_cases hz : (fun i : Fin k => L (1 * b ^ i.val)) = 0
    · rw [hz]
      exact (show IsFixedPt (ducci (k := k)) 0 by funext j; simp [ducci]).iterate m
    · have he := uniform_period hu hz (mk_mem_periodicPts ht (periodic L))
      rw [← he]
      exact isPeriodicPt_minimalPeriod _ _
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    apply sub_eq_zero.mp
    apply (Module.forall_dual_apply_eq_zero_iff (ZMod 2) _).mp
    intro L
    have h := congrFun ((wave_iterate L b hb m 1).symm.trans (fixed L)) i
    simpa [i, map_sub, sub_eq_zero] using h
  · obtain ⟨L, hL⟩ := Module.Projective.exists_dual_ne_zero (ZMod 2) (one_ne_zero : (1 : K) ≠ 0)
    have hn : (fun i : Fin k => L (1 * b ^ i.val)) ≠ 0 := by
      intro h
      exact hL (by simpa [i] using congrFun h i)
    rw [← uniform_period hu hn (mk_mem_periodicPts ht (periodic L))]
    exact (periodic L).minimalPeriod_dvd

private theorem unit_of_order {F : Type*} [Field F] [Finite F] {a : ℕ}
    (ha : a ∣ Nat.card F - 1) : ∃ u : Fˣ, orderOf u = a := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  refine ⟨g ^ (orderOf g / a), orderOf_pow_orderOf_div (orderOf_pos g).ne' ?_⟩
  rwa [hg, Nat.card_units]

private theorem finite_root_order {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F]
    [CharP F 2] {k m : ℕ} (hk : 0 < k) (hu : nontrivialCycleLengths k = {m})
    {b : F} (hb : b ^ k = 1) (hne : b ≠ 1) : orderOf (1 + b) = m := by
  apply root_order hk hu b hb
  apply IsOfFinOrder.orderOf_pos
  apply IsUnit.isOfFinOrder
  apply isUnit_iff_ne_zero.mpr
  intro he
  apply hne
  calc
    b = 1 + (1 + b) := (CharTwo.add_cancel_left _ _).symm
    _ = 1 := by rw [he, add_zero]

theorem width_dvd_period {k m : ℕ} (ho : Odd k) (hu : nontrivialCycleLengths k = {m}) : k ∣ m := by
  by_cases h1 : k = 1
  · simp [h1]
  have hk := ho.pos
  have hphi : 0 < k.totient := Nat.totient_pos.mpr hk
  have cop : Nat.Coprime 2 k := (Nat.coprime_two_left).mpr ho
  have hd : k ∣ 2 ^ k.totient - 1 := (Nat.ModEq.pow_totient cop).symm.dvd'
  let F := GaloisField 2 k.totient
  obtain ⟨z, hz⟩ := unit_of_order (F := F) (a := k)
    (by change k ∣ Nat.card (GaloisField 2 k.totient) - 1; rwa [GaloisField.card 2 _ hphi.ne'])
  have he : orderOf (z : F) = k := (orderOf_units : orderOf (z : F) = orderOf z).trans hz
  have hzk : (z : F) ^ k = 1 := by
    exact (congrArg (fun a : ℕ => (z : F) ^ a) he).symm.trans (pow_orderOf_eq_one _)
  have hzne : (z : F) ≠ 1 := by
    intro h
    rw [h, orderOf_one] at he
    exact h1 he.symm
  have hpos := finite_root_order hk hu hzk hzne
  have hneg := finite_root_order hk hu
    (show ((z : F)⁻¹) ^ k = 1 by rw [inv_pow, hzk, inv_one])
    (show (z : F)⁻¹ ≠ 1 by simpa using hzne)
  have hp : (1 + (z : F)) ^ m = 1 := hpos ▸ pow_orderOf_eq_one _
  have hn : (1 + (z : F)⁻¹) ^ m = 1 := hneg ▸ pow_orderOf_eq_one _
  have mul : (z : F) * (1 + (z : F)⁻¹) = 1 + z := by
    rw [mul_add, mul_one, mul_inv_cancel₀ z.ne_zero, add_comm]
  rw [← mul, mul_pow, hn, mul_one] at hp
  exact he ▸ orderOf_dvd_of_pow_eq_one hp

theorem mersenne_obstruction {k m e : ℕ} (ho : Odd k) (hu : nontrivialCycleLengths k = {m})
    (he : 2 ≤ e) (hd : 2 ^ e - 1 ∣ k) : k.Prime := by
  let F := GaloisField 2 e
  let d := 2 ^ e - 1
  have hdlo : 1 < d := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) he
    dsimp [d]
    omega
  have hc : Nat.card F - 1 = d := by rw [GaloisField.card 2 e (by omega)]
  let q := d.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  obtain ⟨u, huq⟩ := unit_of_order (F := F) (a := q) (by rw [hc]; exact Nat.minFac_dvd d)
  have heq : orderOf (u : F) = q := orderOf_units.trans huq
  have hun : (u : F) ≠ 1 := by
    intro h
    rw [h, orderOf_one] at heq
    exact hq.ne_one heq.symm
  have han : 1 + (u : F) ≠ 0 := by
    intro h
    apply hun
    rw [← CharTwo.add_cancel_left (1 : F) (u : F), h, add_zero]
  let _ := Fintype.ofFinite F
  have had : (1 + (u : F)) ^ d = 1 := by
    rw [← hc, Nat.card_eq_fintype_card]
    exact FiniteField.pow_card_sub_one_eq_one _ han
  have hak : (1 + (u : F)) ^ k = 1 := by
    obtain ⟨t, ht⟩ := hd
    rw [ht, pow_mul, had, one_pow]
  have han1 : 1 + (u : F) ≠ 1 := by simp
  have hperiod := finite_root_order ho.pos hu hak han1
  rw [CharTwo.add_cancel_left, heq] at hperiod
  have hkd : k ∣ q := hperiod ▸ width_dvd_period ho hu
  have hk1 : 1 < k := hdlo.trans_le (Nat.le_of_dvd ho.pos hd)
  rcases hq.eq_one_or_self_of_dvd k hkd with hk | hk
  · omega
  · exact hk ▸ hq

private theorem period_divides_card {k m a t : ℕ} (ho : Odd k)
    (hu : nontrivialCycleLengths k = {m}) (ha : 1 < a) (hak : a ∣ k)
    (ht : t ≠ 0) (haq : a ∣ 2 ^ t - 1) : m ∣ 2 ^ t - 1 := by
  let F := GaloisField 2 t
  have hc : Nat.card F - 1 = 2 ^ t - 1 := by rw [GaloisField.card 2 t ht]
  obtain ⟨u, hur⟩ := unit_of_order (F := F) (a := a) (hc.symm ▸ haq)
  have he : orderOf (u : F) = a := orderOf_units.trans hur
  have huk : (u : F) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp (he.symm ▸ hak)
  have hu1 : (u : F) ≠ 1 := by
    intro h
    rw [h, orderOf_one] at he
    omega
  have heq := finite_root_order ho.pos hu huk hu1
  have hv : 1 + (u : F) ≠ 0 := by
    intro h
    apply hu1
    rw [← CharTwo.add_cancel_left (1 : F) (u : F), h, add_zero]
  let _ := Fintype.ofFinite F
  rw [← heq, orderOf_dvd_iff_pow_eq_one, ← hc, Nat.card_eq_fintype_card]
  exact FiniteField.pow_card_sub_one_eq_one _ hv

private theorem divides_mersenne_iff (a t : ℕ) :
    a ∣ 2 ^ t - 1 ↔ orderOf (2 : ZMod a) ∣ t := by
  rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_two_pow (n := t))]
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_two, Nat.cast_one, eq_comm]

private theorem degree_pos {a : ℕ} (ha : Odd a) : 0 < orderOf (2 : ZMod a) := by
  apply IsOfFinOrder.orderOf_pos
  apply isOfFinOrder_iff_pow_eq_one.mpr
  refine ⟨a.totient, Nat.totient_pos.mpr ha.pos, ?_⟩
  have hc := (Nat.ModEq.pow_totient (Nat.coprime_two_left.mpr ha)).symm.dvd'
  exact orderOf_dvd_iff_pow_eq_one.mp ((divides_mersenne_iff a _).mp hc)

private theorem degree_equal {k m a : ℕ} (ho : Odd k) (hu : nontrivialCycleLengths k = {m})
    (ha : 1 < a) (haodd : Odd a) (hak : a ∣ k) :
    orderOf (2 : ZMod k) = orderOf (2 : ZMod a) := by
  apply Nat.dvd_antisymm
  · apply (divides_mersenne_iff k _).mp
    exact (width_dvd_period ho hu).trans (period_divides_card ho hu ha hak (degree_pos haodd).ne'
      ((divides_mersenne_iff a _).mpr dvd_rfl))
  · apply (divides_mersenne_iff a _).mp
    exact hak.trans ((divides_mersenne_iff k _).mpr dvd_rfl)

private theorem pair_degree_odd {k m p q : ℕ} (ho : Odd k)
    (hu : nontrivialCycleLengths k = {m}) (hp : p.Prime) (hop : Odd p)
    (hpq : p * q ∣ k) (hsame : orderOf (2 : ZMod p) = orderOf (2 : ZMod q)) :
    Odd (orderOf (2 : ZMod p)) := by
  let r := orderOf (2 : ZMod p)
  have hr : 0 < r := degree_pos hop
  by_contra hodd
  obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hodd
  change r = t + t at ht
  have hshort : ¬ r ∣ t := fun h => by
    have htpos : 0 < t := by omega
    have := Nat.le_of_dvd htpos h
    omega
  let : Fact p.Prime := ⟨hp⟩
  have hs : ((2 : ZMod p) ^ t) ^ 2 = 1 := by
    rw [← pow_mul, show t * 2 = orderOf (2 : ZMod p) by omega]
    exact pow_orderOf_eq_one _
  have hminus : (2 : ZMod p) ^ t = -1 := (sq_eq_one_iff.mp hs).resolve_left
    (fun h => hshort (orderOf_dvd_of_pow_eq_one h))
  have hplus : p ∣ 2 ^ t + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    simp [hminus]
  let F := GaloisField 2 r
  have hc : Nat.card F - 1 = 2 ^ r - 1 := by rw [GaloisField.card 2 r hr.ne']
  obtain ⟨u, hur⟩ := unit_of_order (F := F) (a := p)
    (by rw [hc]; exact (divides_mersenne_iff p _).mpr dvd_rfl)
  have he : orderOf (u : F) = p := orderOf_units.trans hur
  have huk : (u : F) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp
    (he.symm ▸ (dvd_mul_right p q).trans hpq)
  have hu1 : (u : F) ≠ 1 := by
    intro h
    rw [h, orderOf_one] at he
    exact hp.ne_one he.symm
  have htne : 1 + (u : F) ≠ 0 := by
    intro h
    apply hu1
    rw [← CharTwo.add_cancel_left (1 : F) (u : F), h, add_zero]
  have hurpow : (u : F) ^ (2 ^ t + 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp (he.symm ▸ hplus)
  have hinv : (u : F) ^ (2 ^ t) = (u : F)⁻¹ := by
    apply mul_right_cancel₀ u.ne_zero
    rw [← pow_succ, hurpow, inv_mul_cancel₀ u.ne_zero]
  have hfrob : (1 + (u : F)) ^ (2 ^ t - 1) = (u : F)⁻¹ := by
    apply mul_right_cancel₀ htne
    rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_two_pow), add_pow_char_pow, one_pow, hinv,
      mul_add, mul_one, inv_mul_cancel₀ u.ne_zero, add_comm]
  have hbound : m ∣ p * (2 ^ t - 1) := by
    rw [← finite_root_order ho.pos hu huk hu1, orderOf_dvd_iff_pow_eq_one, mul_comm p,
      pow_mul, hfrob, inv_pow, ← he, pow_orderOf_eq_one, inv_one]
  have hq : q ∣ 2 ^ t - 1 := Nat.dvd_of_mul_dvd_mul_left hp.pos
    (hpq.trans ((width_dvd_period ho hu).trans hbound))
  apply hshort
  change orderOf (2 : ZMod p) ∣ t
  rw [hsame]
  exact (divides_mersenne_iff q t).mp hq

private theorem width_ne_one {k m : ℕ} (hu : nontrivialCycleLengths k = {m}) : k ≠ 1 := by
  rintro rfl
  have hm : m ∈ nontrivialCycleLengths 1 := by simp [hu]
  obtain ⟨x, hx, hp, _⟩ := hm
  obtain ⟨n, hn, hf⟩ := mem_periodicPts.mp hp
  cases n with
  | zero => omega
  | succ n =>
    have hz (y : Fin 1 → ZMod 2) : ducci y = 0 := by
      funext i
      simp [ducci, finRotate_one, CharTwo.add_self_eq_zero]
    change ducci^[n + 1] x = x at hf
    rw [iterate_succ_apply', hz] at hf
    exact hx hf.symm

private theorem order_for_divisor {k m d : ℕ} (ho : Odd k)
    (hu : nontrivialCycleLengths k = {m}) (hd : d ∣ k)
    {F : Type*} [Field F] [Finite F] [Algebra (ZMod 2) F] [CharP F 2]
    {b : F} (hb : b ≠ 1) (hpow : b ^ d = 1) : orderOf (1 + b) = m := by
  apply finite_root_order ho.pos hu _ hb
  obtain ⟨n, hn⟩ := hd
  rw [hn, pow_mul, hpow, one_pow]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a138004.main := by
  intro squareProduct distinctProduct k ho ⟨m, hu⟩
  by_contra hnp
  let p := k.minFac
  have hp : p.Prime := Nat.minFac_prime (width_ne_one hu)
  have hpk : p ∣ k := Nat.minFac_dvd k
  obtain ⟨a, ha⟩ := hpk
  have ha1 : a ≠ 1 := by
    intro h
    have he : k = p := by simpa [h] using ha
    exact hnp (he ▸ hp)
  let q := a.minFac
  have hq : q.Prime := Nat.minFac_prime ha1
  have hpqk : p * q ∣ k := by
    rw [ha]
    exact Nat.mul_dvd_mul_left p (Nat.minFac_dvd a)
  have hqk : q ∣ k := (dvd_mul_left q p).trans hpqk
  have hpk : p ∣ k := (dvd_mul_right p q).trans hpqk
  have hpq : p ≤ q := Nat.minFac_le_of_dvd hq.two_le hqk
  have oddDivisor {d : ℕ} (hd : d ∣ k) : Odd d :=
    Nat.coprime_two_left.mp (Nat.Coprime.of_dvd_right hd (Nat.coprime_two_left.mpr ho))
  have hop := oddDivisor hpk
  have hoq := oddDivisor hqk
  let r := orderOf (2 : ZMod p)
  have heq : r = orderOf (2 : ZMod q) :=
    (degree_equal ho hu hp.one_lt hop hpk).symm.trans (degree_equal ho hu hq.one_lt hoq hqk)
  have hr : Odd r := pair_degree_odd ho hu hp hop hpqk heq
  have noMersenne (e : ℕ) (he : 2 ≤ e) (hd : 2 ^ e - 1 ∣ p * q) : False :=
    hnp (mersenne_obstruction ho hu he (hd.trans hpqk))
  have hwidth := hpqk.trans (width_dvd_period ho hu)
  have hfield := period_divides_card ho hu hp.one_lt hpk (degree_pos hop).ne'
    ((divides_mersenne_iff p r).mpr dvd_rfl)
  rcases hpq.eq_or_lt with h | h
  · have hs : p ^ 2 = p * q := by rw [pow_two, ← h]
    obtain ⟨b, hb, hpow, hdiff⟩ := squareProduct p hp hop hr (hs.symm ▸ noMersenne)
      m (hs.symm ▸ hwidth) hfield (fun _ h1 hu' => order_for_divisor ho hu hpk h1 hu')
    exact hdiff (order_for_divisor ho hu (hs.symm ▸ hpqk) hb hpow)
  · have same (u : GaloisField 2 r) (h1 : u ≠ 1) (hroot : u ^ p = 1 ∨ u ^ q = 1) :
        orderOf (1 + u) = m := by
      rcases hroot with hw | hw
      · exact order_for_divisor ho hu hpk h1 hw
      · exact order_for_divisor ho hu hqk h1 hw
    obtain ⟨b, hb, hpow, hdiff⟩ := distinctProduct p q hp hq h hop hoq heq.symm hr
      noMersenne m hwidth hfield same
    exact hdiff (order_for_divisor ho hu hpqk hb hpow)

end OMA.R_oeis_a138004_R2
