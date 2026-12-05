import FormalConjectures.ErdosProblems.«16»
import Mathlib

/-!
Romanoff's theorem. Chebyshev bounds give the first moment, and a Selberg
upper bound for prime pairs and an average over multiplicative orders give
the second moment. The Cauchy–Schwarz reduction is due to @senamakel.
-/

open Finset Real Filter
open Nat (primesLE mem_primesLE)
open scoped Classical

noncomputable section
namespace Romanoff

private def primProd (s : Finset ℕ) : ℕ := ∏ p ∈ s, p

private lemma primProd_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    0 < primProd s := prod_pos fun p hp => (hs p hp).pos

private lemma primProd_inj {s t : Finset ℕ} (hs : ∀ p ∈ s, p.Prime)
    (ht : ∀ p ∈ t, p.Prime) (h : primProd s = primProd t) : s = t := by
  simpa [primProd, Nat.primeFactors_prod hs, Nat.primeFactors_prod ht]
    using congrArg Nat.primeFactors h

private def level (s : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  s.powerset.filter fun t => primProd t ≤ z

private lemma level_mem {s t : Finset ℕ} {z : ℕ} :
    t ∈ level s z ↔ t ⊆ s ∧ primProd t ≤ z := by simp [level]

private lemma level_inj {q : Finset ℕ} (hq : ∀ p ∈ q, p.Prime) (z : ℕ) :
    Set.InjOn primProd (level q z) :=
  fun _ ha _ hb => primProd_inj (fun p hp => hq p ((level_mem.mp ha).1 hp))
    (fun p hp => hq p ((level_mem.mp hb).1 hp))

private lemma level_image {q : Finset ℕ} (hq : ∀ p ∈ q, p.Prime) (z : ℕ) :
    (level q z).image primProd ⊆ Icc 1 z := by
  rintro n hn
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hn
  exact mem_Icc.mpr ⟨primProd_pos (fun p hp => hq p ((level_mem.mp hs).1 hp)), (level_mem.mp hs).2⟩

private lemma level_card {q : Finset ℕ} (hq : ∀ p ∈ q, p.Prime) (z : ℕ) :
    (level q z).card ≤ z := by
  rw [← card_image_of_injOn (level_inj hq z)]
  simpa using card_le_card (level_image hq z)

private lemma log_primes (y : ℕ) (hy : 2 ≤ y) :
    ∑ p ∈ primesLE y, log p / p ≤ 3 * log y := by
  have hyR : (0 : ℝ) < y := by positivity
  have hfac : log (y.factorial : ℝ) =
      ∑ p ∈ primesLE y, (y.factorial.factorization p : ℝ) * log p := by
    rw [Real.log_nat_eq_sum_factorization]
    apply Finsupp.sum_of_support_subset
    · intro p hp
      rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
      exact Nat.mem_primesLE.mpr ⟨(hp.1.dvd_factorial).mp hp.2.1, hp.1⟩
    · simp
  have hN := log_le_log (by positivity : (0 : ℝ) < y.factorial)
    (show (y.factorial : ℝ) ≤ (y : ℝ) ^ y by exact_mod_cast Nat.factorial_le_pow y)
  rw [log_pow, hfac] at hN
  have h := sum_le_sum (s := primesLE y) (f := fun p : ℕ => (y : ℝ) * (log p / p))
      (g := fun p => 2 * ((y.factorial.factorization p : ℝ) * log p)) (fun p hp => by
    obtain ⟨hpy, hpr⟩ := Nat.mem_primesLE.mp hp
    have hdiv : y / p ≤ y.factorial.factorization p := by
      rw [Nat.factorization_factorial hpr (Nat.lt_add_one (Nat.log p y))]
      have h1 : 1 ∈ Ico 1 (Nat.log p y + 1) := mem_Ico.mpr
        ⟨le_rfl, Nat.succ_lt_succ (Nat.log_pos hpr.one_lt hpy)⟩
      simpa using single_le_sum (f := fun i => y / p ^ i) (fun i _ => Nat.zero_le _) h1
    have h₁ : (1 : ℝ) ≤ y.factorial.factorization p := by
      exact_mod_cast (Nat.div_pos hpy hpr.pos).trans_le hdiv
    have h₂ : (y : ℝ) < ((y / p : ℕ) : ℝ) * p + p := by
      exact_mod_cast Nat.lt_div_mul_add (a := y) hpr.pos
    have hpR : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hf : ((y / p : ℕ) : ℝ) ≤ y.factorial.factorization p := by exact_mod_cast hdiv
    have hq : (y : ℝ) / p ≤ 2 * y.factorial.factorization p := by
      rw [div_le_iff₀ hpR]
      nlinarith [mul_le_mul_of_nonneg_right h₁ hpR.le, mul_le_mul_of_nonneg_right hf hpR.le]
    calc
      _ = ((y : ℝ) / p) * log p := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hq (log_natCast_nonneg p)).trans_eq (by ring))
  rw [← mul_sum, ← mul_sum] at h
  exact le_of_mul_le_mul_left (by nlinarith [log_natCast_nonneg y]) hyR

private def euler (s : Finset ℕ) (w : ℕ → ℝ) : ℝ := ∏ p ∈ s, (1 + w p)

-- The log-weighted mass controls the portion removed by the size cutoff.
private lemma log_mass {q : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ p ∈ q, 0 ≤ w p) :
    ∑ s ∈ q.powerset, (∏ p ∈ s, w p) * (∑ p ∈ s, log p)
      ≤ euler q w * ∑ p ∈ q, w p * log p := by
  induction q using Finset.induction_on with
  | empty => simp [euler]
  | insert p q hp ih =>
    rw [sum_powerset_insert hp]
    have hq : ∀ a ∈ q, 0 ≤ w a := fun a ha => hw a (mem_insert_of_mem ha)
    have hwp := hw p (mem_insert_self _ _)
    have he : 0 ≤ euler q w := prod_nonneg fun a ha => by linarith [hq a ha]
    have hlog := log_natCast_nonneg p
    have h : ∑ s ∈ q.powerset, (∏ a ∈ insert p s, w a) * (∑ a ∈ insert p s, log a)
        = w p * log p * euler q w +
          w p * ∑ s ∈ q.powerset, (∏ a ∈ s, w a) * (∑ a ∈ s, log a) := by
      rw [euler, prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun s hs => ?_
      have hs' : p ∉ s := fun h => hp (mem_powerset.mp hs h)
      rw [prod_insert hs', sum_insert hs']
      ring
    have hi : euler (insert p q) w = (1 + w p) * euler q w := prod_insert hp
    rw [h, hi, sum_insert hp]
    nlinarith [ih hq, mul_le_mul_of_nonneg_left (ih hq) hwp,
      mul_nonneg (mul_nonneg (sq_nonneg (w p)) hlog) he]

private lemma cutoff_mass {q : Finset ℕ} {w : ℕ → ℝ} {z : ℕ}
    (hq : ∀ p ∈ q, p.Prime) (hw : ∀ p ∈ q, 0 ≤ w p)
    (hz : 1 < z) (hlog : ∑ p ∈ q, w p * log p ≤ log z / 2) :
    euler q w ≤ 2 * ∑ s ∈ level q z, ∏ p ∈ s, w p := by
  have hzR : (1 : ℝ) < z := by exact_mod_cast hz
  have hl := log_pos hzR
  let v : Finset ℕ → ℝ := fun s => ∏ p ∈ s, w p
  have htail : log z * ∑ s ∈ q.powerset with ¬ primProd s ≤ z, v s ≤
      ∑ s ∈ q.powerset, v s * ∑ p ∈ s, log p := by
    rw [mul_sum]
    refine (sum_le_sum fun s hs => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun s hs _ => ?_)
    · obtain ⟨hsq, hsz⟩ := mem_filter.mp hs
      rw [mul_comm (log _), ← log_prod (f := fun p : ℕ => (p : ℝ)) (fun p hp => by
        exact_mod_cast (hq p (mem_powerset.mp hsq hp)).ne_zero), ← Nat.cast_prod]
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg fun p hp => hw p (mem_powerset.mp hsq hp))
      exact log_le_log (by positivity) (by exact_mod_cast (not_le.mp hsz).le)
    · exact mul_nonneg (prod_nonneg fun p hp => hw p (mem_powerset.mp hs hp))
        (sum_nonneg fun p _ => log_natCast_nonneg p)
  have he : 0 ≤ euler q w := prod_nonneg fun p hp => by linarith [hw p hp]
  have h := htail.trans ((log_mass hw).trans (mul_le_mul_of_nonneg_left hlog he))
  have hsplit : euler q w = (∑ s ∈ level q z, v s) +
      ∑ s ∈ q.powerset with ¬ primProd s ≤ z, v s := by
    rw [euler, prod_one_add]; exact (sum_filter_add_sum_filter_not _ _ _).symm
  have h' : (∑ s ∈ q.powerset with ¬ primProd s ≤ z, v s) ≤ euler q w / 2 := by
    apply le_of_mul_le_mul_left _ hl
    linarith
  linarith

private def invPrime (p : ℕ) : ℝ := (p : ℝ)⁻¹

private lemma euler_upper (y : ℕ) (hy : 2 ≤ y) :
    euler (primesLE y) invPrime ≤ 2 * (1 + 6 * log y) := by
  have hlog := log_primes y hy
  have h := cutoff_mass (q := primesLE y) (w := invPrime) (z := y ^ 6)
    (fun p hp => (mem_primesLE.mp hp).2) (fun p _ => by unfold invPrime; positivity)
    (one_lt_pow₀ (by omega) (by decide)) (by
      push_cast
      rw [log_pow]
      convert hlog using 1
      · simp [invPrime, div_eq_mul_inv, mul_comm]
      · ring)
  refine h.trans ?_
  have hsum : ∑ s ∈ level (primesLE y) (y ^ 6), ∏ p ∈ s, invPrime p
      ≤ (harmonic (y ^ 6) : ℝ) := by
    rw [harmonic_eq_sum_Icc, Rat.cast_sum]
    push_cast
    have hv (s : Finset ℕ) : (∏ p ∈ s, invPrime p) = ((primProd s : ℕ) : ℝ)⁻¹ := by
      simp only [invPrime, primProd, Nat.cast_prod, prod_inv_distrib]
    simp_rw [hv]
    have hpr (p : ℕ) (hp : p ∈ primesLE y) := (mem_primesLE.mp hp).2
    rw [← sum_image (f := fun n : ℕ => (n : ℝ)⁻¹) (level_inj hpr (y ^ 6))]
    exact sum_le_sum_of_subset_of_nonneg (level_image hpr _) (fun _ _ _ => by positivity)
  have hhar := harmonic_le_one_add_log (y ^ 6)
  push_cast at hhar
  rw [log_pow] at hhar
  exact mul_le_mul_of_nonneg_left (hsum.trans (by simpa using hhar)) (by norm_num)

private def eulerFactor (p : ℕ) : ℝ := (1 - invPrime p)⁻¹

private lemma eulerFactor_pos {p : ℕ} (hp : p.Prime) : 0 < 1 - invPrime p := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  exact sub_pos.mpr (inv_lt_one_of_one_lt₀ hpR)

private lemma one_le_eulerFactor {p : ℕ} (hp : p.Prime) : 1 ≤ eulerFactor p := by
  rw [eulerFactor, one_le_inv₀ (eulerFactor_pos hp)]
  have h : 0 ≤ invPrime p := by unfold invPrime; positivity
  linarith

private lemma euler_lower (y : ℕ) : log y ≤ ∏ p ∈ primesLE y, eulerFactor p := by
  let f : ℕ →* ℝ := (invMonoidHom : ℝ →* ℝ).comp (Nat.castRingHom ℝ).toMonoidHom
  have hf : ∀ {p : ℕ}, p.Prime → ‖f p‖ < 1 := by
    intro p hp
    have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    change ‖(p : ℝ)⁻¹‖ < 1
    simpa [Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)] using inv_lt_one_of_one_lt₀ hpR
  obtain ⟨_, h⟩ := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric hf (y + 1)
  change HasSum (fun n : (y + 1).smoothNumbers => (n.1 : ℝ)⁻¹)
    (∏ p ∈ primesLE y, eulerFactor p) at h
  let emb (i : {n // n ∈ Icc 1 y}) : (y + 1).smoothNumbers :=
    ⟨i.1, Nat.mem_smoothNumbers_of_lt (mem_Icc.mp i.2).1 (Nat.lt_succ_of_le (mem_Icc.mp i.2).2)⟩
  let s := (Icc 1 y).attach.image emb
  refine (log_le_harmonic_floor (y : ℝ) (by positivity)).trans ?_
  rw [Nat.floor_natCast, harmonic_eq_sum_Icc, Rat.cast_sum]
  push_cast
  have hs := h.summable.sum_le_tsum s (fun n _ => show 0 ≤ (n.1 : ℝ)⁻¹ by positivity)
  rw [h.tsum_eq] at hs
  unfold s at hs
  rw [sum_image (g := emb) (f := fun n : (y + 1).smoothNumbers => (n.1 : ℝ)⁻¹)
    (fun a _ b _ hab => Subtype.ext (congrArg (fun n : (y + 1).smoothNumbers => n.1) hab))] at hs
  exact (sum_attach (Icc 1 y) (fun n : ℕ => (n : ℝ)⁻¹)).symm.le.trans hs

private lemma zmod_sum (m : ℕ) [NeZero m] (f : ZMod m → ℝ) :
    ∑ n ∈ range m, f n = ∑ r : ZMod m, f r := by
  refine sum_nbij' (fun n => (n : ZMod m)) ZMod.val (by simp)
    (fun r _ => mem_range.mpr (ZMod.val_lt r)) ?_ (by simp) (by simp)
  intro n hn
  exact ZMod.val_natCast_of_lt (mem_range.mp hn)

-- Chinese remaindering makes averages of products factor over the primes.
private lemma crt_sum {q : Finset ℕ} (hq : ∀ p ∈ q, p.Prime) (f : ∀ p, ZMod p → ℝ) :
    (∑ n ∈ range (primProd q), ∏ p ∈ q, f p n) = ∏ p ∈ q, ∑ n ∈ range p, f p n := by
  induction q using Finset.induction_on with
  | empty => simp [primProd]
  | insert p q hp ih =>
    have hp' := hq p (mem_insert_self _ _)
    have hq' : ∀ a ∈ q, a.Prime := fun a ha => hq a (mem_insert_of_mem ha)
    let m := primProd q
    let : NeZero p := ⟨hp'.ne_zero⟩
    let : NeZero m := ⟨(primProd_pos hq').ne'⟩
    let : NeZero (p * m) := ⟨mul_ne_zero (NeZero.ne p) (NeZero.ne m)⟩
    have hcop : p.Coprime m := Nat.Coprime.prod_right fun a ha =>
      (Nat.coprime_primes hp' (hq' a ha)).mpr (fun e => hp (e ▸ ha))
    let e := ZMod.chineseRemainder hcop
    let g : ZMod p × ZMod m → ℝ := fun r => f p r.1 * ∏ a ∈ q, f a (ZMod.cast r.2)
    have hg (n : ℕ) : g (e (n : ZMod (p * m))) = f p n * ∏ a ∈ q, f a n := by
      rw [map_natCast]
      unfold g
      congr 1
      exact prod_congr rfl fun a ha => congrArg (f a) (ZMod.cast_natCast (dvd_prod_of_mem _ ha) n)
    have hg' (n : ℕ) : (∏ a ∈ q, f a (ZMod.cast (n : ZMod m))) = ∏ a ∈ q, f a n :=
      prod_congr rfl fun a ha => congrArg (f a) (ZMod.cast_natCast (dvd_prod_of_mem _ ha) n)
    have hm : primProd (insert p q) = p * m := prod_insert hp
    simp only [hm, prod_insert hp]
    calc
      _ = ∑ n ∈ range (p * m), g (e (n : ZMod (p * m))) :=
        sum_congr rfl fun n _ => (hg n).symm
      _ = ∑ r : ZMod p × ZMod m, g r := by
        exact (zmod_sum (p * m) (fun r => g (e r))).trans
          (Fintype.sum_equiv e.toEquiv (g ∘ e) g (fun _ => rfl))
      _ = (∑ n ∈ range p, f p n) * (∑ n ∈ range m, ∏ a ∈ q, f a n) := by
        rw [Fintype.sum_prod_type]
        simp only [g, ← mul_sum, ← sum_mul]
        rw [← zmod_sum p (f p), ← zmod_sum m (fun r => ∏ a ∈ q, f a (ZMod.cast r))]
        simp_rw [hg']
      _ = _ := by rw [ih hq']

private lemma periodic_sum_le {m x : ℕ} {f : ℕ → ℝ} {a : ℝ}
    (hm : 0 < m) (hf : ∀ n, f (m + n) = f n) (hf1 : ∀ n, f n ≤ 1)
    (ha : 0 ≤ a) (hs : ∑ n ∈ range m, f n = m * a) :
    ∑ n ∈ range x, f n ≤ x * a + m := by
  have hblock (k : ℕ) : ∑ n ∈ range (m * k), f n = (m * k : ℕ) * a := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, add_comm, sum_range_add, hs]
      simp_rw [hf, ih]
      push_cast
      ring
  have hx : m * (x / m) + x % m = x := by
    rw [add_comm, Nat.mod_add_div]
  have hle : ((m * (x / m) : ℕ) : ℝ) ≤ x := by exact_mod_cast (show m * (x / m) ≤ x by omega)
  have hmod : ((x % m : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.mod_lt x hm).le
  calc
    _ = ∑ n ∈ range (m * (x / m)), f n + ∑ n ∈ range (x % m), f (m * (x / m) + n) := by
      rw [← sum_range_add, hx]
    _ ≤ (m * (x / m) : ℕ) * a + (x % m : ℕ) := by
      rw [hblock]
      gcongr
      calc
        _ ≤ ∑ _n ∈ range (x % m), (1 : ℝ) := sum_le_sum fun n _ => hf1 _
        _ = _ := by simp
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hle ha) hmod

private def sievePrimes (y : ℕ) := (primesLE y).filter fun p => 3 < p

private lemma sievePrimes_mem {p y : ℕ} :
    p ∈ sievePrimes y ↔ p ≤ y ∧ p.Prime ∧ 3 < p := by
  simp [sievePrimes, mem_primesLE, and_assoc]

private def roots (d p : ℕ) : ℕ := if p ∣ d then 1 else 2

private def localWeight (d p : ℕ) : ℝ := (roots d p : ℝ) / (p - (roots d p : ℝ))

private def bad (d p : ℕ) : Finset (ZMod p) := {0, -(d : ZMod p)}

private def localValue (d p : ℕ) (r : ZMod p) : ℝ :=
  if r ∈ bad d p then -1 else localWeight d p

private lemma roots_bound (d p : ℕ) : 1 ≤ roots d p ∧ roots d p ≤ 2 := by
  unfold roots
  split_ifs <;> decide

private lemma localWeight_bounds (d : ℕ) {p : ℕ} (hp : 3 < p) :
    0 ≤ localWeight d p ∧ localWeight d p ≤ 4 * invPrime p ∧ localWeight d p ≤ 1 := by
  have hpR : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have hr := roots_bound d p
  have hr₁ : (1 : ℝ) ≤ roots d p := by exact_mod_cast hr.1
  have hr₂ : (roots d p : ℝ) ≤ 2 := by exact_mod_cast hr.2
  have hden : 0 < (p : ℝ) - roots d p := by linarith
  unfold localWeight invPrime
  refine ⟨by positivity, ?_, (div_le_one hden).mpr (by linarith)⟩
  rw [← div_eq_mul_inv, div_le_div_iff₀ hden (by positivity)]
  nlinarith [mul_nonneg (show 0 ≤ (2 : ℝ) - roots d p by linarith)
    (show 0 ≤ (p : ℝ) + 4 by positivity)]

private lemma local_abs (d : ℕ) {p : ℕ} (hp : 3 < p) (r : ZMod p) :
    |localValue d p r| ≤ 1 := by
  unfold localValue
  split_ifs
  · norm_num
  · exact (abs_of_nonneg (localWeight_bounds d hp).1).trans_le (localWeight_bounds d hp).2.2

private lemma local_sum (d : ℕ) {p : ℕ} (hp : 3 < p) (k : ℕ) :
    (∑ n ∈ range p, (localValue d p n) ^ k) =
      (roots d p : ℝ) * (-1) ^ k + (p - (roots d p : ℝ)) * localWeight d p ^ k := by
  let : NeZero p := ⟨by omega⟩
  have hcard : (bad d p).card = roots d p := by
    by_cases h : p ∣ d
    · have hd := (ZMod.natCast_eq_zero_iff d p).mpr h
      simp [bad, roots, h, hd]
    · have hd := mt (ZMod.natCast_eq_zero_iff d p).mp h
      simp [bad, roots, h, hd, card_insert_of_notMem]
  have hdiff : ((univ : Finset (ZMod p)) \ bad d p).card = p - roots d p := by
    simp [card_sdiff_of_subset, hcard]
  have hle : roots d p ≤ p := (roots_bound d p).2.trans (by omega)
  rw [zmod_sum p (fun n => localValue d p n ^ k)]
  simp only [localValue, apply_ite (fun r : ℝ => r ^ k), sum_ite, filter_mem_eq_inter, univ_inter,
    filter_notMem_eq_sdiff, sum_const, nsmul_eq_mul, hcard, hdiff, Nat.cast_sub hle]

private lemma local_moment (d : ℕ) {p : ℕ} (hp : 3 < p) (diag : Prop) [Decidable diag] :
    (∑ n ∈ range p, (localValue d p n) ^ (if diag then 2 else 1 : ℕ)) =
      (p : ℝ) * (if diag then localWeight d p else 0) := by
  have h₁ : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have h₂ : (roots d p : ℝ) ≤ 2 := by exact_mod_cast (roots_bound d p).2
  have hden : (p : ℝ) - roots d p ≠ 0 := by linarith
  rw [local_sum d hp]
  split_ifs <;> unfold localWeight <;> field_simp <;> ring

private def tensor (d : ℕ) (s : Finset ℕ) (n : ℕ) :=
  ∏ p ∈ s, localValue d p n

private lemma tensor_sum_le (d x : ℕ) {q a b : Finset ℕ}
    (hq : ∀ p ∈ q, p.Prime ∧ 3 < p) (ha : a ⊆ q) (hb : b ⊆ q) :
    ∑ n ∈ range x, tensor d a n * tensor d b n ≤
      x * (if a = b then ∏ p ∈ a, localWeight d p else 0) + primProd (a ∪ b) := by
  have hp (p : ℕ) (h : p ∈ a ∪ b) := hq p (union_subset ha hb h)
  let f (p : ℕ) (r : ZMod p) := (localValue d p r) ^ (if p ∈ a ∩ b then 2 else 1 : ℕ)
  have hprod (n : ℕ) : tensor d a n * tensor d b n = ∏ p ∈ a ∪ b, f p n := by
    rw [tensor, tensor, ← prod_union_inter]
    have he : (∏ p ∈ a ∩ b, localValue d p n) =
        ∏ p ∈ a ∪ b, if p ∈ a ∩ b then localValue d p n else 1 := by
      rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr (inter_subset_left.trans subset_union_left)]
    rw [he, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ => by unfold f; split_ifs <;> simp [pow_two]
  simp_rw [hprod]
  apply periodic_sum_le (primProd_pos fun p h => (hp p h).1)
  · intro n
    refine prod_congr rfl fun p h => congrArg (f p) ?_
    have hz : (primProd (a ∪ b) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_prod_of_mem _ h)
    simp [hz]
  · intro n
    refine (le_abs_self _).trans ?_
    rw [Finset.abs_prod]
    refine prod_le_one (fun _ _ => abs_nonneg _) fun p h => ?_
    exact (abs_pow _ _).trans_le (pow_le_one₀ (abs_nonneg _) (local_abs d (hp p h).2 _))
  · split_ifs
    · exact prod_nonneg fun p h => (localWeight_bounds d (hq p (ha h)).2).1
    · rfl
  · rw [crt_sum (fun p h => (hp p h).1) f,
      prod_congr rfl (fun p h => local_moment d (hp p h).2 (p ∈ a ∩ b)),
      prod_mul_distrib, ← Nat.cast_prod]
    change (primProd (a ∪ b) : ℝ) * _ = _
    congr 1
    by_cases h : a = b
    · subst b
      simp +contextual
    · rw [if_neg h]
      obtain ⟨p, h₁, h₂⟩ : ∃ p ∈ a ∪ b, p ∉ a ∩ b := by
        by_contra! hn
        exact h (Subset.antisymm
          (fun p h => (mem_inter.mp (hn p (mem_union_left _ h))).2)
          (fun p h => (mem_inter.mp (hn p (mem_union_right _ h))).1))
      exact prod_eq_zero h₁ (if_neg h₂)

private def sieveMass (d : ℕ) (q : Finset ℕ) (z : ℕ) : ℝ :=
  ∑ s ∈ level q z, ∏ p ∈ s, localWeight d p

private lemma sieveMass_one (d : ℕ) {q : Finset ℕ} (hq : ∀ p ∈ q, 3 < p) {z : ℕ}
    (hz : 1 ≤ z) : 1 ≤ sieveMass d q z := by
  have he : ∅ ∈ level q z := level_mem.mpr ⟨empty_subset _, by simpa [primProd]⟩
  simpa [sieveMass] using single_le_sum (f := fun s => ∏ p ∈ s, localWeight d p)
    (fun s hs => prod_nonneg fun p hp => (localWeight_bounds d (hq p ((level_mem.mp hs).1 hp))).1) he

private def sifted (d x : ℕ) (q : Finset ℕ) : Finset ℕ :=
  (range x).filter fun n => ∀ p ∈ q, (n : ZMod p) ∉ bad d p

private lemma sieve_bound (d x z : ℕ) (hz : 1 ≤ z) (hx : (z : ℝ) ^ 4 ≤ x) {q : Finset ℕ}
    (hq : ∀ p ∈ q, p.Prime ∧ 3 < p) :
    ((sifted d x q).card : ℝ) * sieveMass d q z ≤ 2 * x := by
  let G := sieveMass d q z
  let D := level q z
  have hG : 1 ≤ G := sieveMass_one d (fun p hp => (hq p hp).2) hz
  have hD : (D.card : ℝ) ≤ z := by exact_mod_cast level_card (fun p hp => (hq p hp).1) z
  have hpoint :
      ((sifted d x q).card : ℝ) * G ^ 2 ≤ ∑ n ∈ range x, (∑ a ∈ D, tensor d a n) ^ 2 := by
    rw [sifted, card_filter]
    push_cast
    rw [sum_mul]
    refine sum_le_sum fun n _ => ?_
    split_ifs with h
    · have he : ∑ a ∈ D, tensor d a n = G := by
        exact sum_congr rfl fun a ha => prod_congr rfl fun p hp =>
          if_neg (h p ((level_mem.mp ha).1 hp))
      simp [he]
    · simpa using sq_nonneg (∑ a ∈ D, tensor d a n)
  have hsum : ∑ n ∈ range x, (∑ a ∈ D, tensor d a n) ^ 2 =
      ∑ a ∈ D, ∑ b ∈ D, ∑ n ∈ range x, tensor d a n * tensor d b n := by
    simp only [sq, sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_comm
  have hmain : (∑ n ∈ range x, (∑ a ∈ D, tensor d a n) ^ 2) ≤ x * G + (z : ℝ) ^ 4 := by
    rw [hsum]
    calc
      _ ≤ ∑ a ∈ D, ∑ b ∈ D,
          (x * (if a = b then ∏ p ∈ a, localWeight d p else 0) + (z : ℝ) ^ 2) := by
        refine sum_le_sum fun a ha => sum_le_sum fun b hb => ?_
        obtain ⟨ha', hza⟩ := level_mem.mp ha
        obtain ⟨hb', hzb⟩ := level_mem.mp hb
        refine (tensor_sum_le d x hq ha' hb').trans (add_le_add_right ?_ _)
        have hu : primProd (a ∪ b) ≤ z * z := calc
          _ ≤ primProd (a ∪ b) * primProd (a ∩ b) := Nat.le_mul_of_pos_right _
            (primProd_pos fun p hp => (hq p (ha' (mem_inter.mp hp).1)).1)
          _ = primProd a * primProd b := prod_union_inter
          _ ≤ _ := Nat.mul_le_mul hza hzb
        exact_mod_cast (show primProd (a ∪ b) ≤ z ^ 2 by simpa [pow_two] using hu)
      _ = x * G + (D.card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp [sum_add_distrib, ← mul_sum, sum_ite_eq, G, sieveMass, D]
        ring
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hD 2)
          (sq_nonneg (z : ℝ))
        nlinarith
  change ((sifted d x q).card : ℝ) * G ≤ 2 * x
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le hG)
  have h := hpoint.trans hmain
  nlinarith [mul_le_mul_of_nonneg_left hG (Nat.cast_nonneg x : (0 : ℝ) ≤ x)]

private lemma avoids_bad {d n p : ℕ} (hn : n.Prime) (hd : (n + d).Prime)
    (hp : p.Prime) (hlt : p < n) : (n : ZMod p) ∉ bad d p := by
  intro h
  simp only [bad, mem_insert, mem_singleton] at h
  rcases h with h | h
  · exact (Nat.dvd_prime hn).mp ((ZMod.natCast_eq_zero_iff n p).mp h) |>.elim hp.ne_one hlt.ne
  · have hzero : ((n + d : ℕ) : ZMod p) = 0 := by push_cast; rw [h, neg_add_cancel]
    exact (Nat.dvd_prime hd).mp ((ZMod.natCast_eq_zero_iff _ p).mp hzero) |>.elim
      hp.ne_one (hlt.trans_le (Nat.le_add_right _ _)).ne

private def largeFactors (n : ℕ) := n.primeFactors.filter fun p => 3 < p

private def gapWeight (p : ℕ) : ℝ := 2 * invPrime p

private lemma gapWeight_nonneg (p : ℕ) : 0 ≤ gapWeight p := by
  unfold gapWeight invPrime
  positivity

private def singular (n : ℕ) : ℝ := euler (largeFactors n) gapWeight

private lemma singular_ge_one (n : ℕ) : 1 ≤ singular n := by
  unfold singular euler
  exact one_le_prod fun p _ => by linarith [gapWeight_nonneg p]

private lemma local_euler (d : ℕ) {p : ℕ} (hp : 3 < p) :
    eulerFactor p ^ 2 ≤ (if p ∣ d then 1 + gapWeight p else 1) * (1 + localWeight d p) := by
  have h₄ : (4 : ℝ) ≤ p := by exact_mod_cast hp
  have h₀ : (0 : ℝ) < p := by linarith
  have h₁ : 0 < (p : ℝ) - 1 := by linarith
  have h₂ : 0 < (p : ℝ) - 2 := by linarith
  have he : eulerFactor p = (p : ℝ) / (p - 1) := by
    unfold eulerFactor invPrime
    field_simp
  rw [he]
  unfold localWeight roots gapWeight invPrime
  by_cases h : p ∣ d
  · simp only [if_pos h, Nat.cast_one]
    rw [show 1 + (1 : ℝ) / (p - 1) = p / (p - 1) by field_simp; ring, sq]
    have h : (p : ℝ) / (p - 1) ≤ 1 + 2 * (p : ℝ)⁻¹ := by
      rw [← div_eq_mul_inv, show 1 + (2 : ℝ) / p = (p + 2) / p by field_simp,
        div_le_div_iff₀ h₁ h₀]
      nlinarith
    exact mul_le_mul_of_nonneg_right h (by positivity)
  · simp only [if_neg h, Nat.cast_ofNat, one_mul]
    rw [div_pow, show 1 + (2 : ℝ) / (p - 2) = p / (p - 2) by field_simp; ring,
      div_le_div_iff₀ (by positivity) h₂]
    nlinarith

private lemma mass_lower {d y : ℕ} (hd : d ≠ 0) (hy : 2 ≤ y) :
    log y ^ 2 ≤ 18 * singular d * sieveMass d (sievePrimes y) (y ^ 24) := by
  let q := sievePrimes y
  have hq (p : ℕ) (hp : p ∈ q) := sievePrimes_mem.mp hp
  have hlog := log_primes y hy
  have hweights : ∑ p ∈ q, localWeight d p * log p ≤ 12 * log y := by
    calc
      _ ≤ ∑ p ∈ q, 4 * (log p / (p : ℝ)) := by
        refine sum_le_sum fun p hp => ?_
        have h := mul_le_mul_of_nonneg_right (localWeight_bounds d (hq p hp).2.2).2.1
          (log_natCast_nonneg p)
        convert h using 1
        simp [invPrime, div_eq_mul_inv]
        ring
      _ ≤ ∑ p ∈ primesLE y, 4 * (log p / (p : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ ≤ _ := by rw [← mul_sum]; linarith
  have hcut := cutoff_mass (fun p hp => (hq p hp).2.1)
    (fun p hp => (localWeight_bounds d (hq p hp).2.2).1)
    (z := y ^ 24) (one_lt_pow₀ (by omega) (by decide)) (by
      push_cast; rw [log_pow]
      linarith)
  have hlower : log y ≤ 3 * (∏ p ∈ q, eulerFactor p) := by
    have hsmall : (primesLE y).filter (fun p => ¬ 3 < p) ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      have h := (mem_filter.mp hp).2
      have hp₂ := (mem_primesLE.mp (mem_filter.mp hp).1).2.two_le
      simp
      omega
    have h := prod_le_prod_of_subset_of_one_le (f := eulerFactor) hsmall
      (fun p hp => (one_le_eulerFactor (mem_primesLE.mp (mem_filter.mp hp).1).2).trans' zero_le_one)
      (fun p hp _ => by simp at hp; rcases hp with rfl | rfl <;> norm_num [eulerFactor, invPrime])
    have hh : ∏ p ∈ ({2, 3} : Finset ℕ), eulerFactor p = 3 := by norm_num [eulerFactor, invPrime]
    rw [hh] at h
    refine (euler_lower y).trans ?_
    rw [← prod_filter_mul_prod_filter_not (primesLE y) (fun p => 3 < p), mul_comm]
    exact mul_le_mul_of_nonneg_right h (prod_nonneg fun p hp =>
      (one_le_eulerFactor (hq p hp).2.1).trans' zero_le_one)
  have hcompare : (∏ p ∈ q, eulerFactor p) ^ 2 ≤ singular d * euler q (localWeight d) := by
    have hf : q.filter (fun p => p ∣ d) ⊆ largeFactors d := by
      intro p hp
      obtain ⟨hp, hpd⟩ := mem_filter.mp hp
      exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨(hq p hp).2.1, hpd, hd⟩, (hq p hp).2.2⟩
    rw [sq, ← prod_mul_distrib]
    calc
      _ ≤ ∏ p ∈ q, (if p ∣ d then 1 + gapWeight p else 1) * (1 + localWeight d p) := by
        refine prod_le_prod (fun _ _ => mul_self_nonneg _) fun p hp => ?_
        simpa [pow_two] using local_euler d (hq p hp).2.2
      _ = euler (q.filter fun p => p ∣ d) gapWeight * euler q (localWeight d) := by
        rw [prod_mul_distrib, euler, prod_filter]
        rfl
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (prod_le_prod_of_subset_of_one_le hf (fun p _ => by linarith [gapWeight_nonneg p])
          (fun p _ _ => by linarith [gapWeight_nonneg p]))
        (prod_nonneg fun p hp => by linarith [(localWeight_bounds d (hq p hp).2.2).1])
  have hG := mul_le_mul_of_nonneg_left hcut (zero_le_one.trans (singular_ge_one d))
  change log y ^ 2 ≤ 18 * singular d * sieveMass d q (y ^ 24)
  calc
    _ ≤ (3 * ∏ p ∈ q, eulerFactor p) ^ 2 :=
      pow_le_pow_left₀ (log_natCast_nonneg y) hlower 2
    _ = 9 * (∏ p ∈ q, eulerFactor p) ^ 2 := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left (hcompare.trans hG) (by norm_num)).trans_eq (by
      unfold sieveMass
      ring)

private def scale (j : ℕ) : ℕ := (2 ^ 100) ^ j

private lemma scale_eq (j : ℕ) : scale j = (2 ^ j) ^ 100 := by
  rw [scale, ← pow_mul, ← pow_mul, Nat.mul_comm]

private lemma scale_pos (j : ℕ) : 0 < scale j := by
  unfold scale
  positivity

private lemma log_scale (j : ℕ) : log (scale j) = (100 * log 2) * j := by
  rw [scale_eq, Nat.cast_pow, Nat.cast_pow, log_pow, log_pow]
  push_cast
  ring

private lemma two_le_pow {j : ℕ} (hj : 0 < j) : 2 ≤ (2 : ℕ) ^ j :=
  Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hj

private lemma pair_bound : ∃ C : ℝ, 0 < C ∧ ∀ d j : ℕ, d ≠ 0 → 0 < j →
    ((sifted d (scale j + 1) (sievePrimes (2 ^ j))).card : ℝ)
      ≤ C * ((scale j : ℝ) / (j : ℝ) ^ 2) * singular d := by
  have hl₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨72 / log 2 ^ 2, by positivity, fun d j hd hj => ?_⟩
  let y : ℕ := 2 ^ j
  let G := sieveMass d (sievePrimes y) (y ^ 24)
  let S := sifted d (scale j + 1) (sievePrimes y)
  have hsize : (((y ^ 24 : ℕ) : ℝ)) ^ 4 ≤ ((scale j + 1 : ℕ) : ℝ) := by
    have hs : scale j = y ^ 100 := scale_eq j
    rw [hs, Nat.cast_add, Nat.cast_one]
    simp only [Nat.cast_pow, ← pow_mul]
    have hy : (1 : ℝ) ≤ y := by exact_mod_cast (two_le_pow hj).trans' (by decide : 1 ≤ 2)
    exact (pow_le_pow_right₀ hy (by decide : 24 * 4 ≤ 100)).trans (le_add_of_nonneg_right zero_le_one)
  have hG : (S.card : ℝ) * G ≤ 4 * (scale j : ℝ) := by
    have h := sieve_bound (q := sievePrimes y) d (scale j + 1) (y ^ 24) (Nat.succ_le_of_lt (by positivity))
      hsize (fun p hp => (sievePrimes_mem.mp hp).2)
    have hx : (1 : ℝ) ≤ scale j := by exact_mod_cast scale_pos j
    change (S.card : ℝ) * G ≤ _ at h
    push_cast at h
    linarith
  have hmass : (j : ℝ) ^ 2 * log 2 ^ 2 ≤ 18 * singular d * G := by
    have h := mass_lower hd (two_le_pow hj)
    rw [Nat.cast_pow, log_pow, mul_pow] at h
    exact h
  have hF : 0 ≤ singular d := zero_le_one.trans (singular_ge_one d)
  rw [show (72 / log 2 ^ 2) * ((scale j : ℝ) / (j : ℝ) ^ 2) * singular d =
    (72 * scale j * singular d) / ((j : ℝ) ^ 2 * log 2 ^ 2) by ring,
    le_div_iff₀ (by positivity)]
  exact (mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg _)).trans
    (by nlinarith [mul_le_mul_of_nonneg_left hG (show 0 ≤ 18 * singular d by positivity)])

private lemma largeFactors_mem {n p : ℕ} :
    p ∈ largeFactors n ↔ p.Prime ∧ p ∣ n ∧ n ≠ 0 ∧ 3 < p := by
  simp only [largeFactors, mem_filter, Nat.mem_primeFactors, and_assoc]

private lemma singular_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    singular (2 ^ k * n) = singular n := by
  unfold singular
  congr 1
  ext p
  simp only [largeFactors_mem]
  constructor
  · rintro ⟨hp, hd, _, h₃⟩
    have hc := (Nat.coprime_primes hp Nat.prime_two).mpr (by omega)
    exact ⟨hp, (hc.pow_right k).dvd_of_dvd_mul_left hd, hn, h₃⟩
  · rintro ⟨hp, hd, _, h₃⟩
    exact ⟨hp, dvd_mul_of_dvd_right hd _, mul_ne_zero (by positivity) hn, h₃⟩

private lemma primProd_dvd {s : Finset ℕ} {n : ℕ} (hs : s ⊆ largeFactors n) :
    primProd s ∣ n :=
  (prod_dvd_prod_of_subset _ _ _ (hs.trans (filter_subset _ _))).trans (Nat.prod_primeFactors_dvd n)

private lemma singular_bound : ∃ A : ℝ, 0 < A ∧ ∀ n j : ℕ, 0 < n →
    n ≤ 2 ^ (4 ^ (j + 1)) → singular n ≤ A * ((j : ℝ) + 2) ^ 2 := by
  let L := 2 * (1 + 6 * log 4)
  have hL : 0 < L := by positivity
  refine ⟨exp 2 * L ^ 2, by positivity, fun n j hn hnj => ?_⟩
  let y : ℕ := 4 ^ (j + 1)
  have hy : 2 ≤ y := (show 2 ≤ 4 ^ (1 : ℕ) by decide).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  let s := largeFactors n
  let b := s.filter fun p => ¬ p ≤ y
  have hcard : b.card ≤ y := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ))).mp
    have h₂ : 2 ^ b.card ≤ primProd b := pow_card_le_prod _ _ _ fun p hp =>
      (largeFactors_mem.mp (mem_filter.mp hp).1).1.two_le
    exact h₂.trans ((Nat.le_of_dvd hn (primProd_dvd (filter_subset _ _))).trans hnj)
  have hbig : euler b gapWeight ≤ exp 2 := by
    have hsum : ∑ p ∈ b, gapWeight p ≤ 2 := by
      have hyR : (0 : ℝ) < y := by positivity
      calc
        _ ≤ ∑ _p ∈ b, 2 * invPrime y := by
          refine sum_le_sum fun p hp => ?_
          have hle : (y : ℝ) ≤ p := by exact_mod_cast (not_le.mp (mem_filter.mp hp).2).le
          exact mul_le_mul_of_nonneg_left (inv_anti₀ hyR hle) (by norm_num)
        _ = (b.card : ℝ) * (2 * invPrime y) := by simp
        _ ≤ (y : ℝ) * (2 * invPrime y) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (gapWeight_nonneg y)
        _ = _ := by unfold invPrime; field_simp
    exact (prod_one_add_le_exp_sum b gapWeight_nonneg).trans (exp_le_exp.mpr hsum)
  have hsmall : euler (s.filter (fun p => p ≤ y)) gapWeight ≤ (L * ((j : ℝ) + 2)) ^ 2 := by
    have hsub : s.filter (fun p => p ≤ y) ⊆ primesLE y := fun p hp =>
      mem_primesLE.mpr ⟨(mem_filter.mp hp).2, (largeFactors_mem.mp (mem_filter.mp hp).1).1⟩
    calc
      _ ≤ euler (primesLE y) gapWeight := prod_le_prod_of_subset_of_one_le hsub
        (fun p _ => by linarith [gapWeight_nonneg p]) (fun p _ _ => by linarith [gapWeight_nonneg p])
      _ ≤ euler (primesLE y) invPrime ^ 2 := by
        rw [euler, euler, sq, ← prod_mul_distrib]
        refine prod_le_prod (fun p _ => by linarith [gapWeight_nonneg p]) fun p _ => ?_
        unfold gapWeight
        nlinarith [sq_nonneg (invPrime p)]
      _ ≤ (2 * (1 + 6 * log y)) ^ 2 := by
        exact pow_le_pow_left₀ (prod_nonneg fun p _ => by unfold invPrime; positivity)
          (euler_upper y hy) 2
      _ ≤ _ := by
        apply pow_le_pow_left₀ (by positivity)
        rw [show log y = ((j : ℝ) + 1) * log 4 by
          simp [y, Nat.cast_pow, log_pow]]
        have hj : (0 : ℝ) ≤ j := by positivity
        dsimp [L]
        nlinarith [log_natCast_nonneg 4]
  have hsplit : singular n = euler (s.filter (fun p => p ≤ y)) gapWeight * euler b gapWeight :=
    by exact (prod_filter_mul_prod_filter_not s (fun p => p ≤ y)
      (fun p => 1 + gapWeight p)).symm
  rw [hsplit]
  exact (mul_le_mul hsmall hbig (prod_nonneg fun p _ => by linarith [gapWeight_nonneg p])
    (sq_nonneg _)).trans_eq (by ring)

private def order (s : Finset ℕ) := orderOf (2 : ZMod (primProd s))

private lemma order_pos {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 3 < p) : 0 < order s := by
  have hc : Nat.Coprime 2 (primProd s) := Nat.Coprime.prod_right fun p hp =>
    (Nat.coprime_primes Nat.prime_two (hs p hp).1).mpr (by have := (hs p hp).2; omega)
  have hp := primProd_pos (fun p hp => (hs p hp).1)
  refine orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨_, Nat.totient_pos.mpr hp, ?_⟩)
  simpa using (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (Nat.ModEq.pow_totient hc)

private lemma period_iff (s : Finset ℕ) (m : ℕ) :
    order s ∣ m ↔ primProd s ∣ 2 ^ m - 1 := by
  rw [order, orderOf_dvd_iff_pow_eq_one, ← sub_eq_zero, ← Nat.cast_ofNat, ← Nat.cast_pow,
    ← Nat.cast_one, ← Nat.cast_sub Nat.one_le_two_pow, ZMod.natCast_eq_zero_iff]

private def mersenneProd (Y : ℕ) : ℕ := ∏ m ∈ Ioc 0 Y, (2 ^ m - 1)

private lemma mersenneProd_pos (Y : ℕ) : 0 < mersenneProd Y :=
  prod_pos fun _ hm => Nat.sub_pos_of_lt (Nat.one_lt_two_pow (mem_Ioc.mp hm).1.ne')

private lemma mersenneProd_le (Y : ℕ) : mersenneProd Y ≤ 2 ^ (Y * Y) := by
  calc
    _ ≤ ∏ _m ∈ Ioc 0 Y, 2 ^ Y := prod_le_prod' fun _ hm =>
      (Nat.sub_le _ _).trans (Nat.pow_le_pow_right (by decide) (mem_Ioc.mp hm).2)
    _ = _ := by simp [prod_const, Nat.card_Ioc, pow_mul]

private def weight (s : Finset ℕ) : ℝ := ∏ p ∈ s, gapWeight p

private lemma weight_nonneg (s : Finset ℕ) : 0 ≤ weight s := prod_nonneg fun p _ => gapWeight_nonneg p

private lemma order_support {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime ∧ 3 < p)
    {Y : ℕ} (hY : order s ≤ Y) : s ⊆ largeFactors (mersenneProd Y) := by
  have hd := (period_iff s (order s)).mp dvd_rfl
  have hprod : primProd s ∣ mersenneProd Y :=
    hd.trans (dvd_prod_of_mem _ (mem_Ioc.mpr ⟨order_pos hs, hY⟩))
  exact fun p hp => largeFactors_mem.mpr ⟨(hs p hp).1, (dvd_prod_of_mem _ hp).trans hprod,
    (mersenneProd_pos _).ne', (hs p hp).2⟩

-- Group the reciprocal orders into dyadic intervals.
private lemma order_sum : ∃ B : ℝ, 0 < B ∧ ∀ u : Finset ℕ, (∀ p ∈ u, p.Prime ∧ 3 < p) →
    ∑ s ∈ u.powerset, weight s / order s ≤ B := by
  obtain ⟨A, hA, hF⟩ := singular_bound
  have hgeom : Summable (fun j : ℕ => ((j : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ j) := by
    have h := (summable_nat_add_iff (f := fun j : ℕ => (j : ℝ) ^ 2 * (1 / 2 : ℝ) ^ j) 2).2
      (summable_pow_mul_geometric_of_norm_lt_one 2 (by norm_num))
    refine (h.mul_left 4).congr fun j => ?_
    push_cast
    rw [pow_add]
    norm_num
    ring
  let B := ∑' j : ℕ, ((j : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ j
  have hB : 0 < B := by
    have h := hgeom.le_tsum 0 (fun _ _ => by positivity)
    norm_num at h
    linarith
  refine ⟨A * B, by positivity, fun u hu => ?_⟩
  let idx (s : Finset ℕ) := Nat.log 2 (order s)
  let M := u.powerset.sup idx + 1
  have hmaps : ∀ s ∈ u.powerset, idx s ∈ range M :=
    fun s hs => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := idx) hs))
  have hsub (j : ℕ) :
      u.powerset.filter (fun s => idx s = j) ⊆ (largeFactors (mersenneProd (2 ^ (j + 1)))).powerset := by
    intro s hs
    obtain ⟨hs, hj⟩ := mem_filter.mp hs
    have h := Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (order s)
    change order s < 2 ^ (idx s + 1) at h
    rw [hj] at h
    exact mem_powerset.mpr (order_support (fun p hp => hu p (mem_powerset.mp hs hp)) h.le)
  have hbin (j : ℕ) : ∑ s ∈ u.powerset with idx s = j, weight s ≤ A * ((j : ℝ) + 2) ^ 2 := by
    refine (sum_le_sum_of_subset_of_nonneg (hsub j) (fun s _ _ => weight_nonneg s)).trans ?_
    rw [show (∑ s ∈ (largeFactors (mersenneProd (2 ^ (j + 1)))).powerset, weight s) =
      singular (mersenneProd (2 ^ (j + 1))) from (prod_one_add _).symm]
    refine hF _ _ (mersenneProd_pos _) ((mersenneProd_le _).trans_eq ?_)
    rw [← pow_add, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul]
    congr 2
    omega
  calc
    _ ≤ ∑ s ∈ u.powerset, (1 / 2 : ℝ) ^ idx s * weight s := by
      refine sum_le_sum fun s hs => ?_
      have he := order_pos (fun p hp => hu p (mem_powerset.mp hs hp))
      have hs' : ((2 : ℝ) ^ idx s) ≤ order s := by
        exact_mod_cast Nat.pow_log_le_self 2 he.ne'
      rw [show (1 / 2 : ℝ) ^ idx s = 1 / 2 ^ idx s by rw [one_div, inv_pow, one_div],
        div_eq_mul_inv, mul_comm (1 / _) , one_div]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hs') (weight_nonneg s)
    _ = ∑ j ∈ range M, (1 / 2 : ℝ) ^ j * ∑ s ∈ u.powerset with idx s = j, weight s := by
      rw [← sum_fiberwise_of_maps_to (g := idx) hmaps]
      apply sum_congr rfl
      intro j _
      rw [mul_sum]
      exact sum_congr rfl fun s hs => by rw [(mem_filter.mp hs).2]
    _ ≤ ∑ j ∈ range M, (1 / 2 : ℝ) ^ j * (A * ((j : ℝ) + 2) ^ 2) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hbin j) (by positivity)
    _ = A * ∑ j ∈ range M, ((j : ℝ) + 2) ^ 2 * (1 / 2 : ℝ) ^ j := by
      rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (hgeom.sum_le_tsum _ (fun _ _ => by positivity)) hA.le

private def gapFactor (m : ℕ) : ℝ := if m = 0 then 0 else singular (2 ^ m - 1)

private lemma gapFactor_nonneg (m : ℕ) : 0 ≤ gapFactor m := by
  unfold gapFactor
  split_ifs
  · rfl
  · exact zero_le_one.trans (singular_ge_one _)

private lemma gapFactor_sum : ∃ B : ℝ, 0 < B ∧ ∀ K : ℕ,
    ∑ m ∈ Ioc 0 K, gapFactor m ≤ B * K := by
  obtain ⟨B, hB, horder⟩ := order_sum
  refine ⟨B, hB, fun K => ?_⟩
  let u := largeFactors (mersenneProd K)
  have hu (p : ℕ) (hp : p ∈ u) : p.Prime ∧ 3 < p :=
    ⟨(largeFactors_mem.mp hp).1, (largeFactors_mem.mp hp).2.2.2⟩
  let hits (s : Finset ℕ) := (Ioc 0 K).filter fun m => s ⊆ largeFactors (2 ^ m - 1)
  have hrow (m : ℕ) (hm : m ∈ Ioc 0 K) : gapFactor m =
      ∑ s ∈ u.powerset, if s ⊆ largeFactors (2 ^ m - 1) then weight s else 0 := by
    have hsub : largeFactors (2 ^ m - 1) ⊆ u := fun p hp => by
      obtain ⟨hp, hd, _, h₃⟩ := largeFactors_mem.mp hp
      exact largeFactors_mem.mpr ⟨hp, hd.trans (dvd_prod_of_mem _ hm), (mersenneProd_pos K).ne', h₃⟩
    rw [gapFactor, if_neg (mem_Ioc.mp hm).1.ne', singular, euler, prod_one_add, ← sum_filter]
    congr 1
    ext s
    simp only [mem_filter, mem_powerset]
    exact ⟨fun h => ⟨h.trans hsub, h⟩, And.right⟩
  have hcount (s : Finset ℕ) (hs : s ∈ u.powerset) : ((hits s).card : ℝ) ≤ K / order s := by
    have h : (hits s).card ≤ K / order s := by
      rw [← Nat.Ioc_filter_dvd_card_eq_div]
      exact card_le_card fun m hm => mem_filter.mpr
        ⟨(mem_filter.mp hm).1, (period_iff s m).mpr (primProd_dvd (mem_filter.mp hm).2)⟩
    exact (Nat.cast_le.mpr h).trans Nat.cast_div_le
  calc
    _ = ∑ s ∈ u.powerset, weight s * (hits s).card := by
      rw [sum_congr rfl hrow, sum_comm]
      exact sum_congr rfl fun s _ => by rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ s ∈ u.powerset, (K : ℝ) * (weight s / order s) := by
      refine sum_le_sum fun s hs => ?_
      exact (mul_le_mul_of_nonneg_left (hcount s hs) (weight_nonneg s)).trans_eq (by ring)
    _ ≤ _ := by rw [← mul_sum, mul_comm B]; gcongr; exact horder u hu


private def primes (j : ℕ) := (primesLE (scale j)).filter fun p => 2 ^ j < p

private def exponents (j : ℕ) := Ioc 0 j

private def representations (j : ℕ) := exponents j ×ˢ primes j

private def value (a : ℕ × ℕ) : ℕ := a.2 + 2 ^ a.1

private def collisions (j k l : ℕ) : ℝ :=
  ∑ p ∈ primes j, ∑ q ∈ primes j, if p + 2 ^ k = q + 2 ^ l then 1 else 0

private lemma collisions_symm (j k l : ℕ) : collisions j k l = collisions j l k := by
  unfold collisions
  rw [sum_comm]
  refine sum_congr rfl fun q _ => sum_congr rfl fun p _ => ?_
  simp only [eq_comm]

private lemma collisions_diag (j k : ℕ) : collisions j k k = (primes j).card := by
  simp +contextual [collisions, sum_ite_eq]

private lemma collisions_lt (j : ℕ) {k l : ℕ} (h : k < l) :
    collisions j k l ≤ ((sifted (2 ^ l - 2 ^ k) (scale j + 1) (sievePrimes (2 ^ j))).card : ℝ) := by
  let d : ℕ := 2 ^ l - 2 ^ k
  have hle : (2 : ℕ) ^ k ≤ 2 ^ l := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) h.le
  have he (p q : ℕ) : p + 2 ^ k = q + 2 ^ l ↔ p = q + d := by dsimp [d]; omega
  unfold collisions
  simp only [he]
  rw [sum_comm]
  simp only [sum_ite_eq']
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact_mod_cast (show ((primes j).filter fun q => q + d ∈ primes j).card ≤
      (sifted d (scale j + 1) (sievePrimes (2 ^ j))).card from card_le_card fun q hq => by
    obtain ⟨hq, hq'⟩ := mem_filter.mp hq
    have ⟨hqx, hqp⟩ := mem_primesLE.mp (mem_filter.mp hq).1
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hqx), fun p hp => ?_⟩
    have ⟨hpy, hpp, _⟩ := sievePrimes_mem.mp hp
    exact avoids_bad hqp (mem_primesLE.mp (mem_filter.mp hq').1).2 hpp
      (hpy.trans_lt (mem_filter.mp hq).2))

private lemma sub_sum (k j : ℕ) :
    ∑ l ∈ exponents j, gapFactor (l - k) ≤ ∑ m ∈ exponents j, gapFactor m := by
  have hzero : ∀ l ∈ exponents j, gapFactor (l - k) ≠ 0 → k < l := by
    intro l _ h
    by_contra! hl
    simp [gapFactor, Nat.sub_eq_zero_of_le hl] at h
  rw [← sum_filter_of_ne hzero]
  rw [← sum_image (g := fun l : ℕ => l - k) (f := gapFactor) (fun a ha b hb he => by
    have := (mem_filter.mp ha).2
    have := (mem_filter.mp hb).2
    change a - k = b - k at he
    omega)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun m _ _ => gapFactor_nonneg m)
  rintro m hm
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hm
  have ⟨hl₁, hl₂⟩ := mem_filter.mp hl
  have := mem_Ioc.mp hl₁
  exact mem_Ioc.mpr ⟨by omega, by omega⟩

private def energy {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) : ℝ :=
  ∑ a ∈ s, ∑ b ∈ s, if f a = f b then 1 else 0

private lemma image_energy {α β : Type*} [DecidableEq β] (s : Finset α) (f : α → β) :
    (s.card : ℝ) ^ 2 ≤ (s.image f).card * energy s f := by
  let r (v : β) : ℝ := (s.filter fun a => f a = v).card
  have hm : ∀ a ∈ s, f a ∈ s.image f := fun a ha => mem_image_of_mem f ha
  have hc : (s.card : ℝ) = ∑ v ∈ s.image f, r v := by
    dsimp [r]
    exact_mod_cast card_eq_sum_card_fiberwise hm
  have he : energy s f = ∑ v ∈ s.image f, r v ^ 2 := by
    unfold energy
    calc
      _ = ∑ a ∈ s, r (f a) := sum_congr rfl fun a _ => by simp [r, eq_comm]
      _ = _ := by
        rw [← sum_fiberwise_of_maps_to (g := f) hm]
        refine sum_congr rfl fun v _ => ?_
        have h : ∑ a ∈ s with f a = v, r (f a) = ∑ a ∈ s with f a = v, r v :=
          sum_congr rfl fun a ha => congrArg r (mem_filter.mp ha).2
        rw [h]
        simp [r, nsmul_eq_mul, pow_two]
  rw [hc, he]
  exact sq_sum_le_card_mul_sum_sq

private lemma energy_bound : ∃ D : ℝ, 0 < D ∧ ∀ j : ℕ, 0 < j →
    energy (representations j) value ≤ (j : ℝ) * (primes j).card + D * scale j := by
  obtain ⟨C, hC, hC'⟩ := pair_bound
  obtain ⟨B, hB, hB'⟩ := gapFactor_sum
  refine ⟨2 * C * B, by positivity, fun j hj => ?_⟩
  let x := scale j
  let M : ℝ := C * ((x : ℝ) / (j : ℝ) ^ 2)
  have hM : 0 ≤ M := by positivity
  have hlt (k l : ℕ) (hkl : k < l) : collisions j k l ≤ M * gapFactor (l - k) := by
    have hd : 0 < (2 : ℕ) ^ l - 2 ^ k :=
      Nat.sub_pos_of_lt (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hkl)
    have hdiff : (2 : ℕ) ^ l - 2 ^ k = 2 ^ k * (2 ^ (l - k) - 1) := by
      rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' hkl.le]
    have hprod : singular (2 ^ l - 2 ^ k) = gapFactor (l - k) := by
      rw [hdiff, singular_two_pow k (Nat.sub_pos_of_lt
        (Nat.one_lt_two_pow (by omega))).ne', gapFactor, if_neg (by omega)]
    exact (collisions_lt j hkl).trans (hprod ▸ hC' _ j hd.ne' hj)
  have hpair (k l : ℕ) :
      collisions j k l ≤ (if k = l then ((primes j).card : ℝ) else 0) +
        M * gapFactor (l - k) + M * gapFactor (k - l) := by
    rcases lt_trichotomy k l with h | rfl | h
    · simpa [h.ne, Nat.sub_eq_zero_of_le h.le, gapFactor] using hlt k l h
    · simp [collisions_diag, gapFactor]
    · simpa [collisions_symm j l k, h.ne', Nat.sub_eq_zero_of_le h.le, gapFactor] using hlt l k h
  have hrows : (∑ k ∈ exponents j, ∑ l ∈ exponents j, gapFactor (l - k)) ≤ (j : ℝ) * (B * j) := by
    calc
      _ ≤ ∑ _k ∈ exponents j, B * j :=
        sum_le_sum fun k _ => (sub_sum k j).trans (hB' j)
      _ = _ := by simp [exponents, Nat.card_Ioc]
  have he : energy (representations j) value =
      ∑ k ∈ exponents j, ∑ l ∈ exponents j, collisions j k l := by
    simp only [energy, representations, sum_product, collisions, value]
    refine sum_congr rfl fun k _ => ?_
    exact sum_comm
  rw [he]
  calc
    _ ≤ ∑ k ∈ exponents j, ∑ l ∈ exponents j,
        ((if k = l then ((primes j).card : ℝ) else 0) +
          M * gapFactor (l - k) + M * gapFactor (k - l)) :=
      sum_le_sum fun k _ => sum_le_sum fun l _ => hpair k l
    _ = (j : ℝ) * (primes j).card +
        M * (∑ k ∈ exponents j, ∑ l ∈ exponents j, gapFactor (l - k)) +
        M * (∑ k ∈ exponents j, ∑ l ∈ exponents j, gapFactor (k - l)) := by
      simp only [sum_add_distrib, ← mul_sum, sum_ite_eq]
      rw [sum_congr rfl (fun k hk => if_pos hk), sum_const, nsmul_eq_mul]
      simp [exponents]
    _ ≤ (j : ℝ) * (primes j).card + M * (j * (B * j)) + M * (j * (B * j)) := by
      have hswap : ∑ k ∈ exponents j, ∑ l ∈ exponents j, gapFactor (k - l) =
          ∑ k ∈ exponents j, ∑ l ∈ exponents j, gapFactor (l - k) := sum_comm
      rw [hswap]
      gcongr
    _ = _ := by
      have hjR : (j : ℝ) ≠ 0 := by positivity
      unfold M x
      field_simp
      ring

private lemma scale_large {j : ℕ} (hj : 0 < j) : 400 * ((2 : ℕ) ^ j) ^ 2 ≤ scale j := by
  rw [scale_eq, show (100 : ℕ) = 98 + 2 by decide, pow_add]
  exact Nat.mul_le_mul_right _ ((by decide : 400 ≤ 2 ^ (98 : ℕ)).trans
    (Nat.pow_le_pow_left (two_le_pow hj) 98))

private lemma reps_lower {j : ℕ} (hj : 0 < j) : (scale j : ℝ) / 400 ≤ (representations j).card := by
  let x := scale j
  let y : ℕ := 2 ^ j
  have hx : (0 : ℝ) < x := by exact_mod_cast scale_pos j
  have hx₁ : (1 : ℝ) ≤ x := by exact_mod_cast scale_pos j
  have hxy : (400 : ℝ) * (y : ℝ) ^ 2 ≤ x := by exact_mod_cast scale_large hj
  have hjR : (1 : ℝ) ≤ j := by exact_mod_cast hj
  have hjy : (j : ℝ) ≤ y := by exact_mod_cast (Nat.lt_two_pow_self (n := j)).le
  have hy : (1 : ℝ) ≤ y := hjR.trans hjy
  have hl₂ : 0 < log 2 := log_pos (by norm_num)
  have hlog : log ((x : ℝ) + 1) ≤ (100 * (j : ℝ) + 1) * log 2 := by
    calc
      _ ≤ log (2 * (x : ℝ)) := log_le_log (by positivity) (by linarith)
      _ = _ := by rw [log_mul (by norm_num) hx.ne', log_scale]; ring
  have hπ := (Chebyshev.psi_ge x).trans (Chebyshev.psi_le_primeCounting_mul_log x)
  rw [← Nat.primesLE_card_eq_primeCounting, log_scale] at hπ
  have hπ' : (x : ℝ) / 200 ≤ ((primesLE x).card : ℝ) * j := by
    apply le_of_mul_le_mul_right _ (show 0 < 100 * log 2 by positivity)
    have hhalf : 100 * (j : ℝ) + 1 ≤ x / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right (hjR.trans hjy) (by positivity : 0 ≤ (y : ℝ))]
    nlinarith [mul_le_mul_of_nonneg_right hhalf hl₂.le]
  let small := (primesLE x).filter fun p => ¬ y < p
  have hsmall : small.card ≤ y := by
    refine (card_le_card (t := Icc 1 y) (s := small) fun p hp => ?_).trans_eq (by simp)
    exact mem_Icc.mpr ⟨(mem_primesLE.mp (mem_filter.mp hp).1).2.pos, not_lt.mp (mem_filter.mp hp).2⟩
  have hcard : ((primes j).card : ℝ) + (small.card : ℝ) = (primesLE x).card := by
    exact_mod_cast card_filter_add_card_filter_not (s := primesLE x) (fun p => y < p)
  have hjSmall : (small.card : ℝ) * j ≤ (y : ℝ) ^ 2 := by
    rw [sq]
    gcongr
  simp only [representations, card_product, exponents, Nat.card_Ioc, Nat.sub_zero, Nat.cast_mul]
  rw [← hcard] at hπ'
  nlinarith

private lemma reps_upper : ∃ A : ℝ, 0 < A ∧ ∀ᶠ j : ℕ in atTop,
    (j : ℝ) * (primes j).card ≤ A * scale j := by
  have hl₂ : 0 < log 2 := log_pos (by norm_num)
  refine ⟨(log 4 + 1) / (100 * log 2), by positivity, ?_⟩
  have ht : Tendsto (fun j : ℕ => (scale j : ℝ)) atTop atTop := by
    simpa only [scale, Nat.cast_pow, Nat.cast_ofNat] using
      (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 ^ (100 : ℕ) by norm_num))
  filter_upwards [ht.eventually (Chebyshev.eventually_primeCounting_le (ε := 1) (by norm_num)),
    eventually_ge_atTop 1] with j h hj
  have hjR : (0 : ℝ) < j := by positivity
  rw [Nat.floor_natCast, ← Nat.primesLE_card_eq_primeCounting, log_scale,
    le_div_iff₀ (by positivity)] at h
  have hcard : ((primes j).card : ℝ) ≤ (primesLE (scale j)).card := by
    exact_mod_cast card_filter_le (primesLE (scale j)) (fun p => 2 ^ j < p)
  refine (mul_le_mul_of_nonneg_left hcard hjR.le).trans ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith [show (j : ℝ) * (primesLE (scale j)).card * (100 * log 2) =
    (primesLE (scale j)).card * (100 * log 2 * j) by ring]

private lemma positive_density : type_of% @Erdos16.erdos_16.variant.romanoff := by
  intro S
  unfold Erdos16.positive_lower_density
  obtain ⟨D, hD, hE⟩ := energy_bound
  obtain ⟨A, hA, hUpper⟩ := reps_upper
  obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp hUpper
  let J := max j₀ 1
  let b : ℕ := 2 ^ 100
  let c : ℝ := 1 / 400
  let δ : ℝ := c ^ 2 / ((A + D) * (2 * b))
  have hb : 1 < b := by decide
  have hδ : 0 < δ := by unfold δ c; positivity
  have hd : ∀ᶠ n : ℕ in atTop,
      (δ : EReal) ≤ ((Nat.count (· ∈ S) n : ℝ) : EReal) / ((n : ℝ) : EReal) := by
    refine eventually_atTop.mpr ⟨2 * scale J, fun n hn => ?_⟩
    let j := Nat.log b (n / 2)
    let x := scale j
    have hJ : J ≤ j := Nat.le_log_of_pow_le hb (Nat.le_div_iff_mul_le (by decide) |>.mpr (by
      rw [Nat.mul_comm]; exact hn))
    have hj : 0 < j := (le_max_right _ _).trans hJ
    have hn2 : 0 < n / 2 := (scale_pos J).trans_le (Nat.le_div_iff_mul_le (by decide) |>.mpr (by
      rw [Nat.mul_comm]; exact hn))
    have hxn : 2 * x ≤ n := by
      have h := Nat.pow_log_le_self b hn2.ne'
      change x ≤ n / 2 at h
      omega
    have hnx : n ≤ 2 * b * x := by
      have h := Nat.lt_pow_succ_log_self hb (n / 2)
      change n / 2 < b ^ (j + 1) at h
      rw [pow_succ, mul_comm] at h
      change n / 2 < b * x at h
      rw [mul_assoc]
      omega
    have hx : (0 : ℝ) < x := by exact_mod_cast scale_pos j
    have hnR : (0 : ℝ) < n := by
      have := scale_pos j
      exact_mod_cast (show 0 < n by omega)
    have hnxR : (n : ℝ) ≤ 2 * b * x := by exact_mod_cast hnx
    let R := (representations j).image value
    have hcount : R.card ≤ Nat.count (· ∈ S) n := by
      rw [Nat.count_eq_card_filter_range]
      refine card_le_card ?_
      rintro m hm
      obtain ⟨⟨k, p⟩, hrep, rfl⟩ := mem_image.mp hm
      have ⟨hk, hp⟩ := mem_product.mp hrep
      have ⟨hk₀, hkJ⟩ := mem_Ioc.mp hk
      have ⟨hp, hpy⟩ := mem_filter.mp hp
      have hp₂ : p ≠ 2 := (lt_of_le_of_lt (two_le_pow hj) hpy).ne'
      have ⟨hpX, hpr⟩ := mem_primesLE.mp hp
      have hkX : (2 : ℕ) ^ k < x :=
        ((Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hkJ).trans_lt hpy).trans_le hpX
      refine mem_filter.mpr ⟨mem_range.mpr (by unfold value; dsimp; omega), ?_⟩
      exact ⟨(hpr.odd_of_ne_two hp₂).add_even (Nat.even_pow.mpr ⟨even_two, hk₀.ne'⟩),
        k, p, hpr, Nat.add_comm _ _⟩
    have he : energy (representations j) value ≤ (A + D) * x := by
      have h := hj₀ j ((le_max_left _ _).trans hJ)
      linarith [hE j hj]
    have hs : (c * x) ^ 2 ≤ (R.card : ℝ) * ((A + D) * x) := calc
      _ ≤ ((representations j).card : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by unfold c; positivity) (by simpa [c, x, div_eq_mul_inv, mul_comm] using reps_lower hj) 2
      _ ≤ (R.card : ℝ) * energy (representations j) value := image_energy _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
    have hlow : c ^ 2 * x ≤ (R.card : ℝ) * (A + D) := by
      apply le_of_mul_le_mul_right _ hx
      nlinarith
    rw [← EReal.coe_div, EReal.coe_le_coe_iff, le_div_iff₀ hnR]
    have hcR : (R.card : ℝ) ≤ Nat.count (· ∈ S) n := by exact_mod_cast hcount
    calc
      _ ≤ δ * (2 * b * x) := mul_le_mul_of_nonneg_left hnxR hδ.le
      _ = c ^ 2 * x / (A + D) := by
        unfold δ
        field_simp
      _ ≤ _ := ((div_le_iff₀ (by positivity)).mpr hlow).trans hcR
  exact (EReal.coe_pos.2 hδ).trans_le (by
    convert Filter.le_liminf_of_le (by isBoundedDefault) hd)

end Romanoff

theorem OMA.solution : type_of% @Erdos16.erdos_16.variant.romanoff :=
  Romanoff.positive_density
