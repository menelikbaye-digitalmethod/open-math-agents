import FormalConjectures.ErdosProblems.«975»
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues

/-!
# Divisors of squares plus one

We pair complementary divisors and count roots of `a ^ 2 + 1` in each
modulus. The root count is a convolution of the character modulo four,
the constant-one function, and the Möbius function supported on squares.
Weighting by the reciprocal of the index lets us use the Leibniz and
harmonic series estimates directly. The Basel sum gives the final constant.

The divisor pairing and residue count follow the approach of the previous
proof, adapted from green-notes PR 2825.
-/

open Finset Real Filter ArithmeticFunction Asymptotics Polynomial
open scoped ArithmeticFunction.sigma ArithmeticFunction.zeta ArithmeticFunction.Moebius Topology

namespace Erdos975Proof

private def roots (d : ℕ) [NeZero d] : Finset (ZMod d) :=
  univ.filter fun a ↦ a ^ 2 + 1 = 0

private noncomputable def rho (d : ℕ) : ℕ :=
  if h : d = 0 then 0 else letI : NeZero d := ⟨h⟩; (roots d).card

private lemma rho_eq {d : ℕ} [NeZero d] : rho d = (roots d).card := by
  simp [rho, NeZero.ne d]

private lemma mem_roots {d n : ℕ} [NeZero d] :
    (n : ZMod d) ∈ roots d ↔ d ∣ n ^ 2 + 1 := by
  have hc : ((n ^ 2 + 1 : ℕ) : ZMod d) = (n : ZMod d) ^ 2 + 1 := by push_cast; rfl
  simp only [roots, mem_filter, mem_univ, true_and, ← hc, ZMod.natCast_eq_zero_iff]

private noncomputable def rhoAF : ArithmeticFunction ℝ :=
  ⟨fun n ↦ rho n, by simp [rho]⟩

private lemma rho_mult : rhoAF.IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨?_, ?_⟩
  · change (rho 1 : ℝ) = 1
    rw [rho_eq, show roots 1 = univ from filter_eq_self.mpr fun _ _ ↦ Subsingleton.elim _ _]
    simp
  · intro m n hm hn h
    let : NeZero m := ⟨hm⟩
    let : NeZero n := ⟨hn⟩
    let : NeZero (m * n) := ⟨mul_ne_zero hm hn⟩
    change (rho (m * n) : ℝ) = (rho m : ℝ) * rho n
    rw [rho_eq, rho_eq, rho_eq, ← Nat.cast_mul, Nat.cast_inj, ← card_product]
    let e := ZMod.chineseRemainder h
    have he (a : ZMod (m * n)) : a ∈ roots (m * n) ↔ e a ∈ roots m ×ˢ roots n := by
      simp only [roots, mem_filter, mem_univ, true_and, mem_product]
      rw [← e.injective.eq_iff, map_add, map_pow, map_one, _root_.map_zero, Prod.ext_iff]
      rfl
    exact card_bij (fun a _ ↦ e a) (fun a ha ↦ (he a).mp ha)
      (fun _ _ _ _ hab ↦ e.injective hab) (fun b hb ↦
        ⟨e.symm b, (he _).mpr (by simpa only [e.apply_symm_apply] using hb), e.apply_symm_apply _⟩)

private lemma root_mod {m d : ℕ} (h : m ∣ d) {a : ZMod d} (ha : a ^ 2 + 1 = 0) :
    (ZMod.castHom h (ZMod m) a) ^ 2 + 1 = 0 := by
  simpa only [map_add, map_pow, map_one, _root_.map_zero] using congrArg (ZMod.castHom h (ZMod m)) ha

private lemma rho_two (e : ℕ) : rho (2 ^ (e + 1)) = if e = 0 then 1 else 0 := by
  cases e with
  | zero => rw [pow_one, rho_eq]; decide
  | succ e =>
    let : NeZero (2 ^ (e + 1 + 1)) := ⟨by positivity⟩
    rw [rho_eq, if_neg (Nat.succ_ne_zero _), card_eq_zero, roots, filter_eq_empty_iff]
    intro a _ ha
    have hd : 4 ∣ 2 ^ (e + 1 + 1) := pow_dvd_pow 2 (by omega : 2 ≤ e + 1 + 1)
    exact (by decide : ∀ b : ZMod 4, b ^ 2 + 1 ≠ 0) _ (root_mod hd ha)

private lemma rho_three {p : ℕ} (hp : p.Prime) (h : p % 4 = 3) (e : ℕ) :
    rho (p ^ (e + 1)) = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [rho_eq, card_eq_zero, roots, filter_eq_empty_iff]
  intro a _ ha
  let b := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p) a
  have hb : b ^ 2 + 1 = 0 := root_mod _ ha
  exact ZMod.exists_sq_eq_neg_one_iff.mp ⟨b, by linear_combination -hb⟩ h

private lemma lift_root {p : ℕ} [hp : Fact p.Prime] (hp2 : (2 : ZMod p) ≠ 0)
    (h : p % 4 = 1) (k : ℕ) : ∃ r : ℤ, (p : ℤ) ^ (k + 1) ∣ r ^ 2 + 1 := by
  induction k with
  | zero =>
    obtain ⟨a, ha⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by omega)
    obtain ⟨r, rfl⟩ := ZMod.intCast_surjective a
    refine ⟨r, ?_⟩
    rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    linear_combination -ha
  | succ k ih =>
    obtain ⟨r, q, hq⟩ := ih
    have hr : (r : ZMod p) ^ 2 + 1 = 0 := by
      have hd : (p : ℤ) ∣ r ^ 2 + 1 :=
        (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero k)).trans ⟨q, hq⟩
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 + 1) p).mpr hd
    have hr0 : (r : ZMod p) ≠ 0 := by
      intro hz
      simp [hz] at hr
    have hd0 := mul_ne_zero hp2 hr0
    obtain ⟨t, ht⟩ := ZMod.intCast_surjective (-(q : ZMod p) / (2 * (r : ZMod p)))
    have ht' : (p : ℤ) ∣ q + 2 * r * t := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ht, ← mul_div_assoc, mul_comm (2 * (r : ZMod p)), mul_div_assoc,
        div_self hd0, mul_one, add_neg_cancel]
    refine ⟨r + (p : ℤ) ^ (k + 1) * t, ?_⟩
    rw [show (r + (p : ℤ) ^ (k + 1) * t) ^ 2 + 1 =
      (p : ℤ) ^ (k + 1) * (q + 2 * r * t) + ((p : ℤ) ^ (k + 1)) ^ 2 * t ^ 2
      by linear_combination hq]
    exact dvd_add (by rw [pow_succ]; exact mul_dvd_mul_left _ ht')
      (dvd_mul_of_dvd_left (by rw [← pow_mul]; exact pow_dvd_pow _ (by omega)) _)

private lemma rho_one_mod_four {p : ℕ} (hp : p.Prime) (h : p % 4 = 1) (e : ℕ) :
    rho (p ^ (e + 1)) = 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero (p ^ (e + 1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have hp2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_two, ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun hd ↦ by have := Nat.le_of_dvd (by decide : 0 < 2) hd; have := hp.two_le; omega
  obtain ⟨r, hr⟩ := lift_root hp2 h e
  let b : ZMod (p ^ (e + 1)) := r
  have hb : b ^ 2 + 1 = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd (r ^ 2 + 1) (p ^ (e + 1))).mpr
      (by push_cast; exact hr)
    push_cast at hz
    exact hz
  let red := ZMod.castHom (dvd_pow_self p (Nat.succ_ne_zero e)) (ZMod p)
  have hb0 : red b ≠ 0 := by
    have hh : red b ^ 2 + 1 = 0 := root_mod _ hb
    intro hz
    simp [hz] at hh
  have unit_of_nonzero (a : ZMod (p ^ (e + 1))) (ha : red a ≠ 0) : IsUnit a := by
    rw [← ZMod.natCast_zmod_val a, ZMod.isUnit_natCast_iff_not_dvd_pow hp (Nat.succ_pos _)]
    rwa [← ZMod.natCast_zmod_val a, map_natCast, ne_eq, ZMod.natCast_eq_zero_iff] at ha
  have hbne : b ≠ -b := by
    intro he
    have hz := congrArg red he
    rw [map_neg] at hz
    exact mul_ne_zero hp2 hb0 (by rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr hz)
  have hs : roots (p ^ (e + 1)) = {b, -b} := by
    ext a
    simp only [roots, mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    constructor
    · intro ha
      have hz : (a - b) * (a + b) = 0 := by linear_combination ha - hb
      by_cases hh : red (a - b) = 0
      · have hu : red (a + b) ≠ 0 := by
          intro hh'
          rw [map_sub, sub_eq_zero] at hh
          rw [map_add, hh, ← two_mul] at hh'
          exact mul_ne_zero hp2 hb0 hh'
        exact Or.inl (sub_eq_zero.mp ((unit_of_nonzero _ hu).mul_right_cancel (by simpa using hz)))
      · exact Or.inr (eq_neg_of_add_eq_zero_left
          ((unit_of_nonzero _ hh).mul_left_cancel (by simpa using hz)))
    · rintro (rfl | rfl) <;> simpa only [neg_sq] using hb
  rw [rho_eq, hs, card_pair hbne]

-- Removing square factors from the divisor sum of the character gives the root count.
private def chi : ArithmeticFunction ℝ :=
  ⟨fun n ↦ ZMod.χ₄ n, by simp⟩

private lemma chi_eq (n : ℕ) : chi n = (ZMod.χ₄ n : ℝ) := rfl

private lemma chi_mult : chi.IsMultiplicative := by
  refine ⟨by simp [chi], ?_⟩
  intro m n _
  rw [chi_eq, chi_eq, chi_eq, Nat.cast_mul, map_mul, Int.cast_mul]

private lemma chi_pow (p e : ℕ) : chi (p ^ e) = chi p ^ e := by
  rw [chi_eq, chi_eq, Nat.cast_pow, map_pow, Int.cast_pow]

private lemma square_factors {n : ℕ} (hn : n ≠ 0) :
    IsSquare n ↔ ∀ p, Even (n.factorization p) := by
  constructor
  · rintro ⟨a, rfl⟩ p
    have ha : a ≠ 0 := by aesop
    rw [Nat.factorization_mul ha ha, Finsupp.add_apply]
    exact ⟨_, rfl⟩
  · intro h
    refine ⟨∏ p ∈ n.primeFactors, p ^ (n.factorization p / 2), ?_⟩
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn]
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun p _ ↦ ?_
    obtain ⟨k, hk⟩ := h p
    change p ^ n.factorization p = _
    rw [hk, show (k + k) / 2 = k by omega, pow_add]

private lemma square_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (h : m.Coprime n) :
    IsSquare (m * n) ↔ IsSquare m ∧ IsSquare n := by
  rw [square_factors hm, square_factors hn, square_factors (mul_ne_zero hm hn), ← forall_and]
  apply forall_congr'
  intro p
  rw [Nat.factorization_mul hm hn, Finsupp.add_apply]
  by_cases hp : p ∈ m.primeFactors
  · have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (fun hpn ↦ Finset.disjoint_left.mp h.disjoint_primeFactors hp hpn)
    simp [hz]
  · have hz : m.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
    simp [hz]

private noncomputable def sqLift (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if IsSquare n then f n.sqrt else 0, by simp⟩

private lemma sqLift_sq (f : ArithmeticFunction ℝ) (n : ℕ) : sqLift f (n ^ 2) = f n := by
  simp [sqLift, Nat.sqrt_eq', show IsSquare (n ^ 2) from ⟨n, pow_two n⟩]

private lemma sqLift_mult {f : ArithmeticFunction ℝ} (hf : f.IsMultiplicative) :
    (sqLift f).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.mpr ⟨by simpa [sqLift] using hf.1, ?_⟩
  intro m n hm hn h
  by_cases h1 : IsSquare m <;> by_cases h2 : IsSquare n
  · obtain ⟨a, rfl⟩ := h1
    obtain ⟨b, rfl⟩ := h2
    have hab : a.Coprime b :=
      Nat.Coprime.coprime_dvd_left (dvd_mul_left a a)
        (Nat.Coprime.coprime_dvd_right (dvd_mul_left b b) h)
    rw [show (a * a) * (b * b) = (a * b) ^ 2 by ring, ← pow_two a, ← pow_two b,
      sqLift_sq, sqLift_sq, sqLift_sq, hf.map_mul_of_coprime hab]
  all_goals simp [sqLift, square_mul hm hn h, h1, h2]

private lemma sq_mu_prime {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sqLift (μ : ArithmeticFunction ℝ) (p ^ e) =
      if e = 0 then 1 else if e = 2 then -1 else 0 := by
  by_cases hs : IsSquare (p ^ e)
  · have hev : Even e := by
      simpa [Nat.factorization_pow, hp.factorization_self] using
        (square_factors (pow_ne_zero e hp.ne_zero)).mp hs p
    obtain ⟨k, rfl⟩ := hev
    rw [← two_mul, mul_comm 2 k, pow_mul, sqLift_sq]
    rcases k with _ | _ | k <;> simp [moebius_apply_prime, moebius_apply_prime_pow, hp]
  · have h0 : e ≠ 0 := by rintro rfl; exact hs (by simp)
    have h2 : e ≠ 2 := by rintro rfl; exact hs ⟨p, pow_two p⟩
    simp [sqLift, hs, h0, h2]

private noncomputable def hChi : ArithmeticFunction ℝ := chi * ζ

private lemma hChi_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    hChi (p ^ e) = ∑ i ∈ range (e + 1), chi p ^ i := by
  rw [hChi, coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hp]
  simp_rw [chi_pow]

private lemma conv_pow (f g : ArithmeticFunction ℝ) {p : ℕ} (hp : p.Prime) (e : ℕ) :
    (f * g) (p ^ e) = ∑ i ∈ range (e + 1), f (p ^ i) * g (p ^ (e - i)) := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun a b ↦ f a * g b), Nat.sum_divisors_prime_pow hp]
  exact sum_congr rfl fun i hi ↦ by rw [Nat.pow_div (by simpa using hi) hp.pos]

private lemma rho_convolution : rhoAF = sqLift (μ : ArithmeticFunction ℝ) * hChi := by
  have hm : (sqLift (μ : ArithmeticFunction ℝ) * hChi).IsMultiplicative := (sqLift_mult isMultiplicative_moebius.intCast).mul
    (chi_mult.mul isMultiplicative_zeta.natCast)
  apply (IsMultiplicative.eq_iff_eq_on_prime_powers _ rho_mult _ hm).mpr
  intro p e hp
  cases e with
  | zero => simp [rho_mult.map_one, hm.map_one]
  | succ e =>
    have hc : (sqLift (μ : ArithmeticFunction ℝ) * hChi) (p ^ (e + 1)) =
        chi p ^ (e + 1) + chi p ^ e := by
      rw [conv_pow _ _ hp]
      simp_rw [sq_mu_prime hp]
      have ht (i : ℕ) :
          (if i = 0 then 1 else if i = 2 then -1 else 0) * hChi (p ^ (e + 1 - i)) =
            (if i = 0 then hChi (p ^ (e + 1)) else 0) +
              (if i = 2 then -hChi (p ^ (e + 1 - 2)) else 0) := by
        split_ifs <;> simp_all
      simp_rw [ht, sum_add_distrib, sum_ite_eq', mem_range]
      cases e with
      | zero =>
        rw [if_pos (by decide), if_neg (by decide), hChi_pow hp]
        simp [sum_range_succ, add_comm]
      | succ e =>
        rw [if_pos (by omega), if_pos (by omega), show e + 1 + 1 - 2 = e by omega,
          hChi_pow hp, hChi_pow hp, sum_range_succ, sum_range_succ]
        ring
    change (rho (p ^ (e + 1)) : ℝ) = (sqLift (μ : ArithmeticFunction ℝ) * hChi) (p ^ (e + 1))
    rw [hc]
    rcases hp.eq_two_or_odd with rfl | ho
    · rw [rho_two]
      have hz : chi 2 = 0 := by simp [chi]
      cases e <;> simp [hz]
    · rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h | h
      · have hc' : chi p = 1 := by rw [chi_eq, ZMod.χ₄_nat_one_mod_four h, Int.cast_one]
        norm_num [rho_one_mod_four hp h, hc']
      · have hc' : chi p = -1 := by rw [chi_eq, ZMod.χ₄_nat_three_mod_four h]; norm_num
        rw [rho_three hp h, hc', pow_succ]
        push_cast
        ring

private noncomputable def part (f : ArithmeticFunction ℝ) (N : ℕ) : ℝ :=
  ∑ n ∈ Ioc 0 N, f n

private lemma part_mul (f g : ArithmeticFunction ℝ) (N : ℕ) :
    part (f * g) N = ∑ n ∈ Ioc 0 N, f n * part g (N / n) :=
  sum_Ioc_mul_eq_sum_sum f g N

private lemma part_sq_mul (f g : ArithmeticFunction ℝ) (N : ℕ) :
    part (sqLift f * g) N = ∑ u ∈ Ioc 0 N.sqrt, f u * part g (N / u ^ 2) := by
  rw [part_mul]
  have hs : ∑ n ∈ Ioc 0 N, sqLift f n * part g (N / n) =
      ∑ n ∈ (Ioc 0 N).filter IsSquare, f n.sqrt * part g (N / n) := by
    rw [sum_filter]
    exact sum_congr rfl fun n _ ↦ by by_cases h : IsSquare n <;> simp [sqLift, h]
  rw [hs]
  symm
  refine sum_nbij' (· ^ 2) Nat.sqrt ?_ ?_ ?_ ?_ ?_
  · intro u hu
    simp only [mem_Ioc, mem_filter] at hu ⊢
    exact ⟨⟨pow_pos hu.1 _, Nat.le_sqrt'.mp hu.2⟩, ⟨u, pow_two u⟩⟩
  · intro n hn
    simp only [mem_Ioc, mem_filter] at hn ⊢
    exact ⟨Nat.sqrt_pos.mpr hn.1.1, Nat.sqrt_le_sqrt hn.1.2⟩
  · intro u _
    exact Nat.sqrt_eq' u
  · intro n hn
    obtain ⟨u, rfl⟩ := (mem_filter.mp hn).2
    rw [Nat.sqrt_eq, pow_two]
  · intro u _
    rw [Nat.sqrt_eq']

private noncomputable def weight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ f n / n, by simp⟩

private lemma weight_mul (f g : ArithmeticFunction ℝ) : weight (f * g) = weight f * weight g := by
  apply ArithmeticFunction.ext
  intro n
  change (f * g) n / (n : ℝ) = _
  rw [mul_apply, sum_div, mul_apply]
  refine sum_congr rfl fun a ha ↦ ?_
  change f a.1 * g a.2 / (n : ℝ) = (f a.1 / a.1) * (g a.2 / a.2)
  rw [← (Nat.mem_divisorsAntidiagonal.mp ha).1, Nat.cast_mul, div_mul_div_comm]

private noncomputable def squareWeight (f : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ f n / (n : ℝ) ^ 2, by simp⟩

private lemma weight_sqLift (f : ArithmeticFunction ℝ) :
    weight (sqLift f) = sqLift (squareWeight f) := by
  apply ArithmeticFunction.ext
  intro n
  by_cases hn : IsSquare n
  · obtain ⟨u, rfl⟩ := hn
    rw [← pow_two u, weight]
    change sqLift f (u ^ 2) / (↑(u ^ 2) : ℝ) = _
    rw [sqLift_sq, sqLift_sq, Nat.cast_pow]
    rfl
  · simp [weight, sqLift, hn]

private lemma abs_sum_bound {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (h : ∀ i ∈ s, |f i| ≤ g i) : |∑ i ∈ s, f i| ≤ ∑ i ∈ s, g i :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum h)

private lemma chi_pair (f : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Ioc 0 N, chi n * f n =
      ∑ i ∈ range ((N + 1) / 2), (-1 : ℝ) ^ i * f (2 * i + 1) := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le n), ih]
    by_cases h : (n + 1) % 2 = 0
    · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 by omega]
      simp only [chi_eq, ZMod.χ₄_nat_eq_if_mod_four, h, if_true, Int.cast_zero, zero_mul, add_zero]
    · rw [show (n + 1 + 1) / 2 = (n + 1) / 2 + 1 by omega, sum_range_succ]
      congr 1
      have hc : chi (n + 1) = (-1 : ℝ) ^ ((n + 1) / 2) := by
        change (ZMod.χ₄ (n + 1 : ℕ) : ℝ) = _
        exact_mod_cast ZMod.χ₄_eq_neg_one_pow (by omega : (n + 1) % 2 = 1)
      rw [hc, show 2 * ((n + 1) / 2) + 1 = n + 1 by omega]

private lemma chi_bounded (N : ℕ) : |part chi N| ≤ 1 := by
  have he := chi_pair (fun _ ↦ 1) N
  simp only [mul_one] at he
  rw [part, he]
  have hg := geom_sum_mul_neg (-1 : ℝ) ((N + 1) / 2)
  have hh : |(-1 : ℝ) ^ ((N + 1) / 2)| ≤ 1 := by simp [abs_pow]
  rw [abs_le] at hh ⊢
  constructor <;> linarith

private lemma leibniz_error (n : ℕ) :
    |∑ i ∈ range n, (-1 : ℝ) ^ i * (2 * (i : ℝ) + 1)⁻¹ - π / 4| ≤
      (2 * (n : ℝ) + 1)⁻¹ := by
  let f (i : ℕ) : ℝ := (2 * (i : ℝ) + 1)⁻¹
  have hf : Antitone f := fun i j hij ↦ by dsimp [f]; gcongr
  have hl : Tendsto (fun k ↦ ∑ i ∈ range k, (-1 : ℝ) ^ i * f i) atTop (𝓝 (π / 4)) := by
    simpa only [f, div_eq_mul_inv] using Real.tendsto_sum_pi_div_four
  change |∑ i ∈ range n, (-1 : ℝ) ^ i * f i - π / 4| ≤ f n
  rw [abs_le]
  rcases Nat.even_or_odd n with h | h
  · obtain ⟨k, rfl⟩ := even_iff_exists_two_mul.mp h
    have h₁ := hf.alternating_series_le_tendsto hl k
    have h₂ := hf.tendsto_le_alternating_series hl k
    simp only [sum_range_succ, pow_mul, neg_one_sq, one_pow, one_mul] at h₂
    have : 0 ≤ f (2 * k) := by dsimp [f]; positivity
    constructor <;> linarith
  · obtain ⟨k, rfl⟩ := h
    have h₁ := hf.alternating_series_le_tendsto hl (k + 1)
    have h₂ := hf.tendsto_le_alternating_series hl k
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ] at h₁
    rw [show (-1 : ℝ) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul]; norm_num, neg_one_mul] at h₁
    have : 0 ≤ f (2 * k + 1) := by dsimp [f]; positivity
    constructor <;> linarith

private lemma chi_weight_error (N : ℕ) : |part (weight chi) N - π / 4| ≤ (N + 1 : ℝ)⁻¹ := by
  have he := chi_pair (fun n ↦ (n : ℝ)⁻¹) N
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] at he
  simp only [part, weight, coe_mk, div_eq_mul_inv, he]
  refine (leibniz_error _).trans ?_
  have h : N + 1 ≤ 2 * ((N + 1) / 2) + 1 := by omega
  apply inv_anti₀ (by positivity)
  exact_mod_cast h

private lemma hChi_bounded (N : ℕ) : |part hChi N| ≤ N := by
  rw [hChi, mul_comm, part_mul]
  calc
    _ ≤ ∑ _n ∈ Ioc 0 N, (1 : ℝ) := abs_sum_bound _ fun n hn ↦ by
      simpa [zeta_apply_ne (mem_Ioc.mp hn).1.ne'] using chi_bounded (N / n)
    _ = _ := by simp

private lemma hChi_weight_error (N : ℕ) (hN : 0 < N) :
    |part (weight hChi) N - π / 4 * Real.log N| ≤ 2 := by
  have hp : (0 : ℝ) < N := by positivity
  have hz (n : ℕ) (hn : n ∈ Ioc 0 N) : weight (ζ : ArithmeticFunction ℝ) n = (n : ℝ)⁻¹ := by
    simp [weight, (mem_Ioc.mp hn).1.ne']
  have hh : ∑ n ∈ Ioc 0 N, (n : ℝ)⁻¹ = (harmonic N : ℝ) := by
    simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
    rfl
  have hd : |part (weight hChi) N - π / 4 * (harmonic N : ℝ)| ≤ 1 := by
    rw [hChi, weight_mul, mul_comm, part_mul, ← hh, mul_sum, ← sum_sub_distrib]
    calc
      _ ≤ ∑ _n ∈ Ioc 0 N, (N : ℝ)⁻¹ := abs_sum_bound _ fun n hn ↦ by
        have hn' : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
        have hfloor : (N : ℝ) / n < (↑(N / n : ℕ) : ℝ) + 1 := by
          simpa only [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / n)
        rw [hz _ hn, mul_comm (π / 4), ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hn')]
        refine (mul_le_mul_of_nonneg_left (chi_weight_error _) (by positivity)).trans ?_
        rw [← mul_inv, inv_le_inv₀ (by positivity) hp]
        exact (div_lt_iff₀ hn').mp hfloor |>.le.trans_eq (mul_comm _ _)
      _ = _ := by simp [hp.ne']
  have hlower : Real.log N ≤ (harmonic N : ℝ) := by
    simpa using log_le_harmonic_floor (N : ℝ) (by positivity)
  have hu : |π / 4 * ((harmonic N : ℝ) - Real.log N)| ≤ 1 := by
    rw [abs_of_nonneg (mul_nonneg (by positivity : 0 ≤ π / 4) (sub_nonneg.mpr hlower))]
    have h₁ : (harmonic N : ℝ) - Real.log N ≤ 1 := by linarith [harmonic_le_one_add_log N]
    calc
      _ ≤ π / 4 * 1 := mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ ≤ _ := by linarith [Real.pi_lt_four]
  rw [show part (weight hChi) N - π / 4 * Real.log N =
    (part (weight hChi) N - π / 4 * (harmonic N : ℝ)) +
      π / 4 * ((harmonic N : ℝ) - Real.log N) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma moebius_bound (u : ℕ) : |(μ u : ℝ)| ≤ 1 := by
  exact_mod_cast (abs_moebius_le_one (n := u))

private lemma inv_sq_summable : Summable (fun u : ℕ ↦ (1 : ℝ) / (u : ℝ) ^ 2) :=
  Real.summable_one_div_nat_pow.mpr (by norm_num)

private lemma rho_linear (N : ℕ) :
    part rhoAF N ≤ (∑' u : ℕ, (1 : ℝ) / (u : ℝ) ^ 2) * N := by
  rw [rho_convolution, part_sq_mul, ← tsum_mul_right]
  refine (le_abs_self _).trans ((abs_sum_bound _ ?_).trans
    ((inv_sq_summable.mul_right (N : ℝ)).sum_le_tsum _ (fun _ _ ↦ by positivity)))
  intro u _
  rw [abs_mul, intCoe_apply]
  calc
    _ ≤ 1 * (↑(N / u ^ 2 : ℕ) : ℝ) :=
      mul_le_mul (moebius_bound _) (hChi_bounded _) (abs_nonneg _) zero_le_one
    _ ≤ _ := by
      simp only [one_mul, one_div, inv_mul_eq_div]
      have h := Nat.floor_le (show 0 ≤ (N : ℝ) / ↑(u ^ 2) by positivity)
      rw [Nat.floor_div_eq_div] at h
      simpa only [Nat.cast_pow] using h

private noncomputable def muTerm (u : ℕ) : ℝ := (μ u : ℝ) / (u : ℝ) ^ 2

private lemma muTerm_bound (u : ℕ) : |muTerm u| ≤ (1 : ℝ) / (u : ℝ) ^ 2 := by
  rw [muTerm, abs_div, abs_of_nonneg (by positivity : 0 ≤ (u : ℝ) ^ 2)]
  exact div_le_div_of_nonneg_right (moebius_bound u) (by positivity)

private noncomputable def density : ℝ := π / 4 * ∑' u, muTerm u

private lemma leading_constant : 2 * density = 3 / π := by
  have hs : 1 < (2 : ℂ).re := by norm_num
  have h := LSeries_one_mul_Lseries_moebius hs
  have hm : LSeries (fun n ↦ (μ n : ℂ)) 2 = ((∑' n, muTerm n : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum, LSeries]
    refine tsum_congr fun n ↦ ?_
    by_cases hn : n = 0 <;> simp [LSeries.term, hn, muTerm, Complex.cpow_ofNat]
  rw [LSeries_one_eq_riemannZeta hs, riemannZeta_two, hm] at h
  have hr : π ^ 2 / 6 * (∑' n, muTerm n) = 1 := by exact_mod_cast h
  rw [eq_div_iff Real.pi_ne_zero, density]
  nlinarith

-- The error after rescaling by a square grows at most logarithmically in that square.
private lemma rescale_error {N u : ℕ} (hN : 0 < N) (hu : 0 < u) :
    |part (weight hChi) (N / u ^ 2) - π / 4 * Real.log N| ≤ 7 * (u : ℝ) ^ (1 / 2 : ℝ) := by
  let q := N / u ^ 2
  let Q : ℕ := max 1 q
  have hQ : 1 ≤ Q := le_max_left _ _
  have hqQ : q ≤ Q := le_max_right _ _
  have hQN : Q ≤ N := max_le hN (Nat.div_le_self _ _)
  have hQ' : (1 : ℝ) ≤ Q := by exact_mod_cast hQ
  have hU : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hq : Real.log q = Real.log Q := by
    rcases eq_or_ne q 0 with h | h
    · simp [Q, h]
    · rw [show Q = q from max_eq_right (Nat.one_le_iff_ne_zero.mpr h)]
  have hH : |part (weight hChi) q - π / 4 * Real.log Q| ≤ 2 := by
    rw [← hq]
    by_cases h : q = 0
    · simp [h, part]
    · exact hChi_weight_error _ (Nat.pos_of_ne_zero h)
  have hfloor : (N : ℝ) / ↑(u ^ 2) < (q : ℝ) + 1 := by
    simpa only [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((N : ℝ) / ↑(u ^ 2))
  have hratio : (N : ℝ) ≤ 2 * (Q : ℝ) * (u : ℝ) ^ 2 := by
    push_cast at hfloor
    refine ((div_lt_iff₀ (by positivity : 0 < (u : ℝ) ^ 2)).mp hfloor).le.trans ?_
    gcongr
    have : (q : ℝ) ≤ Q := by exact_mod_cast hqQ
    linarith
  have hlog := Real.log_le_log (show (0 : ℝ) < N by positivity) hratio
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow] at hlog
  have hgap : 0 ≤ Real.log N - Real.log Q :=
    sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast hQN))
  have hs : 1 ≤ (u : ℝ) ^ (1/2 : ℝ) := Real.one_le_rpow hU (by norm_num)
  have hl : Real.log u ≤ (u : ℝ) ^ (1/2 : ℝ) / (1/2) :=
    Real.log_le_rpow_div (by positivity) (by norm_num)
  have ht : |π / 4 * (Real.log Q - Real.log N)| ≤ 1 + 4 * (u : ℝ) ^ (1/2 : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < π / 4), abs_of_nonpos (by linarith : Real.log Q - Real.log N ≤ 0)]
    rw [neg_sub]
    refine (mul_le_mul_of_nonneg_right (show π / 4 ≤ 1 by linarith [Real.pi_lt_four]) hgap).trans ?_
    norm_num at hlog ⊢
    linarith [Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))]
  rw [show part (weight hChi) q - π / 4 * Real.log N =
    (part (weight hChi) q - π / 4 * Real.log Q) + π / 4 * (Real.log Q - Real.log N) by ring]
  exact (abs_add_le _ _).trans (by linarith)

private lemma weighted_rho_error :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ N : ℕ, 0 < N →
      |part (weight rhoAF) N - density * Real.log N| ≤ B := by
  let major (u : ℕ) : ℝ := 7 * (u : ℝ) ^ (-3 / 2 : ℝ)
  have hm : Summable major := (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 7
  refine ⟨∑' u, major u, tsum_nonneg (fun _ ↦ by dsimp [major]; positivity), ?_⟩
  intro N hN
  let F (u : ℕ) := muTerm u * part (weight hChi) (N / u ^ 2)
  have hF : HasSum F (part (weight rhoAF) N) := by
    rw [rho_convolution, weight_mul, weight_sqLift, part_sq_mul]
    change HasSum F (∑ u ∈ Ioc 0 N.sqrt, F u)
    refine hasSum_sum_of_ne_finset_zero fun u hu ↦ ?_
    by_cases hz : u = 0
    · simp [F, hz, muTerm]
    have hlt : N < u ^ 2 := Nat.sqrt_lt'.mp (by simp [mem_Ioc, Nat.pos_of_ne_zero hz] at hu; omega)
    simp [F, Nat.div_eq_of_lt hlt, part]
  have hmu : Summable muTerm := Summable.of_norm_bounded inv_sq_summable (fun u ↦ by
    simpa only [Real.norm_eq_abs] using muTerm_bound u)
  let E (u : ℕ) := muTerm u * (part (weight hChi) (N / u ^ 2) - π / 4 * Real.log N)
  have hE : HasSum E (part (weight rhoAF) N - density * Real.log N) := by
    have h := hF.sub (hmu.hasSum.mul_right (π / 4 * Real.log N))
    simpa only [E, F, mul_sub, density, mul_assoc, mul_left_comm] using h
  have hbound (u : ℕ) : |E u| ≤ major u := by
    by_cases hu : u = 0
    · simp [E, hu, muTerm, major]
    have hp : (0 : ℝ) < u := by exact_mod_cast Nat.pos_of_ne_zero hu
    dsimp only [E]
    rw [abs_mul]
    calc
      _ ≤ (1 / (u : ℝ) ^ 2) * (7 * (u : ℝ) ^ (1/2 : ℝ)) :=
        mul_le_mul (muTerm_bound u) (rescale_error hN (Nat.pos_of_ne_zero hu))
          (abs_nonneg _) (by positivity)
      _ = _ := by
        dsimp only [major]
        rw [show (-3 / 2 : ℝ) = 1/2 - 2 by norm_num, Real.rpow_sub hp, Real.rpow_two]
        ring
  have habs : Summable (fun u ↦ |E u|) := hm.of_nonneg_of_le (fun _ ↦ abs_nonneg _) hbound
  rw [← hE.tsum_eq, ← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using habs)).trans ?_
  simpa only [Real.norm_eq_abs] using habs.tsum_le_tsum hbound hm

-- Each full residue class contributes its length divided by the modulus, up to a bounded error.
private lemma residue_range {d : ℕ} [NeZero d] (a : ZMod d) (M : ℕ) :
    ((range M).filter fun (n : ℕ) ↦ (n : ZMod d) = a).card =
      M / d + if a.val % d < M % d then 1 else 0 := by
  have he (n : ℕ) : (n : ZMod d) = a ↔ n ≡ a.val [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
  simp_rw [he, ← Nat.count_eq_card_filter_range]
  exact Nat.count_modEq_card M (Nat.pos_of_ne_zero (NeZero.ne d)) _

private lemma residue_interval {d N : ℕ} [NeZero d] (hdN : d ≤ N) (a : ZMod d) :
    |(((Icc d N).filter fun (n : ℕ) ↦ (n : ZMod d) = a).card : ℝ) - (N : ℝ) / d| ≤ 2 := by
  let P : ℕ → Prop := fun n ↦ (n : ZMod d) = a
  have hd : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hpart : range (N + 1) = range d ∪ Icc d N := by
    ext n
    simp only [mem_range, mem_union, mem_Icc]
    omega
  have hdis : Disjoint (range d) (Icc d N) := by
    rw [Finset.disjoint_left]
    simp only [mem_range, mem_Icc]
    omega
  have hc : ((range d).filter P).card = 1 := by
    simp only [P, residue_range, Nat.div_self hd, Nat.mod_self, Nat.not_lt_zero, if_false, add_zero]
  have he := residue_range a (N + 1)
  change ((range (N + 1)).filter P).card = _ at he
  rw [hpart, filter_union, card_union_of_disjoint (disjoint_filter_filter hdis), hc] at he
  have hq : (N : ℝ) / d ≤ (↑((N + 1) / d : ℕ) : ℝ) + 1 := calc
    _ ≤ ((N + 1 : ℕ) : ℝ) / d := by gcongr; omega
    _ ≤ _ := by
      simpa only [Nat.floor_div_eq_div] using (Nat.lt_floor_add_one (((N + 1 : ℕ) : ℝ) / d)).le
  have hq' : (↑((N + 1) / d : ℕ) : ℝ) ≤ (N : ℝ) / d + 1 := calc
    _ ≤ ((N + 1 : ℕ) : ℝ) / d := by
      simpa only [Nat.floor_div_eq_div] using
        (Nat.floor_le (show 0 ≤ ((N + 1 : ℕ) : ℝ) / d by positivity))
    _ ≤ _ := by
      rw [Nat.cast_add, add_div, Nat.cast_one]
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
      exact add_le_add (le_refl _) ((div_le_one hd').mpr hd₁)
  change |(((Icc d N).filter P).card : ℝ) - (N : ℝ) / d| ≤ 2
  have he' := congrArg (fun k : ℕ ↦ (k : ℝ)) he
  push_cast at he'
  rw [abs_le]
  split_ifs at he' <;> norm_num at he' <;> constructor <;> linarith

private def rootCount (d N : ℕ) : ℕ :=
  ((Icc d N).filter fun n ↦ d ∣ n ^ 2 + 1).card

private lemma rootCount_error {d N : ℕ} (hd : 0 < d) (hdN : d ≤ N) :
    |(rootCount d N : ℝ) - (N : ℝ) / d * (rho d : ℝ)| ≤ 2 * (rho d : ℝ) := by
  let : NeZero d := ⟨hd.ne'⟩
  let f (a : ZMod d) := ((Icc d N).filter fun (n : ℕ) ↦ (n : ZMod d) = a).card
  have he : rootCount d N = ∑ a ∈ roots d, f a := by
    simp only [rootCount, f, sum_card_fiberwise_eq_card_filter, mem_roots]
  have hm : (N : ℝ) / d * (rho d : ℝ) = ∑ _a ∈ roots d, (N : ℝ) / d := by
    simp [rho_eq, mul_comm]
  rw [he, Nat.cast_sum, hm, ← sum_sub_distrib]
  simpa [rho_eq, mul_comm] using
    (abs_sum_bound (roots d) (g := fun _ ↦ 2) fun a _ ↦ residue_interval hdN a)

-- Complementary divisors lie on opposite sides of the cutoff n.
private lemma divisor_pair (n : ℕ) (hn : 0 < n) :
    σ 0 (n ^ 2 + 1) = 2 * ((Ioc 0 n).filter fun d ↦ d ∣ n ^ 2 + 1).card := by
  let m := n ^ 2 + 1
  have hm : 0 < m := by dsimp [m]; positivity
  let S := m.divisors
  have hs : S.filter (· ≤ n) = (Ioc 0 n).filter (· ∣ m) := by
    ext d
    simp only [S, mem_filter, Nat.mem_divisors, mem_Ioc]
    exact ⟨fun ⟨⟨hd, _⟩, h⟩ ↦ ⟨⟨Nat.pos_of_dvd_of_pos hd hm, h⟩, hd⟩,
      fun ⟨⟨_, h⟩, hd⟩ ↦ ⟨⟨hd, hm.ne'⟩, h⟩⟩
  have hpair : (S.filter (· ≤ n)).card = (S.filter (fun d ↦ ¬d ≤ n)).card := by
    refine card_nbij' (m / ·) (m / ·) ?_ ?_ ?_ ?_
    · intro d hd
      simp only [mem_coe, mem_filter, S, Nat.mem_divisors] at hd ⊢
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hm.ne'⟩, fun hl ↦ ?_⟩
      have hh := Nat.mul_le_mul hd.2 hl
      rw [Nat.mul_div_cancel' hd.1.1] at hh
      dsimp [m] at hh
      nlinarith
    · intro d hd
      simp only [mem_coe, mem_filter, S, Nat.mem_divisors] at hd ⊢
      refine ⟨⟨Nat.div_dvd_of_dvd hd.1.1, hm.ne'⟩, ?_⟩
      by_contra! hl
      have hh := Nat.mul_le_mul (Nat.lt_of_not_ge hd.2) hl
      rw [Nat.mul_div_cancel' hd.1.1] at hh
      dsimp [m] at hh
      nlinarith
    all_goals
      intro d hd
      rw [mem_coe, mem_filter, Nat.mem_divisors] at hd
      exact Nat.div_div_self hd.1.1 hm.ne'
  change σ 0 m = _
  rw [sigma_zero_apply, ← card_filter_add_card_filter_not (s := S) (· ≤ n), ← hpair, hs, two_mul]

private lemma erdos_sum (x : ℝ) :
    Erdos975.Erdos975Sum (X ^ 2 + 1) x =
      1 + 2 * ∑ d ∈ Ioc 0 ⌊x⌋₊, (rootCount d ⌊x⌋₊ : ℝ) := by
  let N := ⌊x⌋₊
  have heval (n : ℕ) : ⌊((X ^ 2 + 1 : ℤ[X]).eval (n : ℤ))⌋₊ = n ^ 2 + 1 := by
    rw [eval_add, eval_pow, eval_X, eval_one, ← Nat.cast_one, ← Nat.cast_pow, ← Nat.cast_add,
      Nat.floor_natCast]
  unfold Erdos975.Erdos975Sum
  simp_rw [heval]
  have hs : Iic N = insert 0 (Ioc 0 N) := by
    ext n
    simp only [mem_Iic, mem_insert, mem_Ioc]
    omega
  rw [hs, sum_insert (by simp)]
  simp only [zero_pow (by decide : 2 ≠ 0), zero_add, sigma_one, Nat.cast_one]
  congr 1
  have ht (n : ℕ) (hn : n ∈ Ioc 0 N) : (σ 0 (n ^ 2 + 1) : ℝ) =
      2 * ∑ d ∈ Ioc 0 N, if d ≤ n ∧ d ∣ n ^ 2 + 1 then (1 : ℝ) else 0 := by
    rw [divisor_pair n (mem_Ioc.mp hn).1, Nat.cast_mul, Nat.cast_two, ← sum_filter, sum_const,
      nsmul_eq_mul, mul_one]
    have hf : (Ioc 0 n).filter (fun d ↦ d ∣ n ^ 2 + 1) =
        (Ioc 0 N).filter (fun d ↦ d ≤ n ∧ d ∣ n ^ 2 + 1) := by
      ext d
      simp only [mem_filter, mem_Ioc]
      have := (mem_Ioc.mp hn).2
      omega
    rw [hf]
  rw [sum_congr rfl ht, ← mul_sum, sum_comm]
  congr 1
  refine sum_congr rfl fun d hd ↦ ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one, rootCount]
  congr 2
  ext n
  simp only [mem_filter, mem_Ioc, mem_Icc]
  have := (mem_Ioc.mp hd).1
  omega

private lemma erdos_error (x : ℝ) :
    |Erdos975.Erdos975Sum (X ^ 2 + 1) x - 2 * (⌊x⌋₊ : ℝ) * part (weight rhoAF) ⌊x⌋₊| ≤
      1 + 4 * part rhoAF ⌊x⌋₊ := by
  let N := ⌊x⌋₊
  have hf : (N : ℝ) * part (weight rhoAF) N =
      ∑ d ∈ Ioc 0 N, (N : ℝ) / d * (rho d : ℝ) := by
    rw [part, mul_sum]
    exact sum_congr rfl fun d _ ↦ by change (N : ℝ) * (rho d / (d : ℝ)) = _; ring
  rw [erdos_sum, mul_assoc, hf, show (1 + 2 * ∑ d ∈ Ioc 0 N, (rootCount d N : ℝ)) -
      2 * (∑ d ∈ Ioc 0 N, (N : ℝ) / d * (rho d : ℝ)) =
      1 + 2 * (∑ d ∈ Ioc 0 N, ((rootCount d N : ℝ) - (N : ℝ) / d * (rho d : ℝ))) by
        rw [sum_sub_distrib]; ring]
  have hb := abs_sum_bound (Ioc 0 N) fun d hd ↦
    rootCount_error (mem_Ioc.mp hd).1 (mem_Ioc.mp hd).2
  rw [← mul_sum] at hb
  refine (abs_add_le _ _).trans ?_
  rw [abs_one, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
  change _ ≤ 1 + 4 * ∑ d ∈ Ioc 0 N, (rho d : ℝ)
  linarith

private lemma floor_log_error (x : ℝ) (hx : 1 ≤ x) :
    |(⌊x⌋₊ : ℝ) * Real.log ⌊x⌋₊ - x * Real.log x| ≤ 2 * x := by
  let N : ℝ := ⌊x⌋₊
  have hn : 1 ≤ N := by
    dsimp only [N]
    exact_mod_cast (Nat.le_floor (by simpa using hx) : 1 ≤ ⌊x⌋₊)
  have hp : 0 < N := by linarith
  have hnx : N ≤ x := Nat.floor_le (by linarith)
  have hgap : x - N ≤ 1 := by have := Nat.sub_one_lt_floor x; dsimp [N]; linarith
  have hl : Real.log N ≤ Real.log x := Real.log_le_log hp hnx
  have hlog : Real.log x - Real.log N ≤ x / N - 1 := by
    rw [← Real.log_div (by linarith) hp.ne']
    exact Real.log_le_sub_one_of_pos (by positivity)
  have hround : N * (Real.log x - Real.log N) ≤ x - N := by
    calc
      _ ≤ N * (x / N - 1) := mul_le_mul_of_nonneg_left hlog hp.le
      _ = _ := by field_simp
  change |N * Real.log N - x * Real.log x| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr (mul_le_mul hnx hl (Real.log_nonneg hn) (by linarith)))]
  have := mul_le_mul_of_nonneg_right hgap (Real.log_nonneg hx)
  nlinarith [Real.log_le_sub_one_of_pos (show 0 < x by linarith)]

end Erdos975Proof

open Erdos975Proof in
theorem OMA.solution : type_of% @Erdos975.erdos_975.variants.n2_plus_1_strong := by
  obtain ⟨B, hB, hS⟩ := weighted_rho_error
  let K := ∑' u : ℕ, (1 : ℝ) / (u : ℝ) ^ 2
  have hK : 0 ≤ K := tsum_nonneg fun _ ↦ by positivity
  refine isBigO_iff.mpr ⟨1 + 4 * K + 2 * B + 4 * |density|, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  let N := ⌊x⌋₊
  have hn : 0 < N := Nat.floor_pos.mpr hx
  have hnx : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hR : part rhoAF N ≤ K * x :=
    (rho_linear N).trans (mul_le_mul_of_nonneg_left hnx hK)
  have h₁ := erdos_error x
  change |Erdos975.Erdos975Sum (X ^ 2 + 1) x - 2 * (N : ℝ) * part (weight rhoAF) N| ≤
    1 + 4 * part rhoAF N at h₁
  have h₂ : |2 * (N : ℝ) * (part (weight rhoAF) N - density * Real.log N)| ≤ 2 * B * x := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (N : ℝ))]
    calc
      _ ≤ 2 * (N : ℝ) * B := mul_le_mul_of_nonneg_left (hS N hn) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right hnx hB]
  have h₃ : |2 * density * ((N : ℝ) * Real.log N - x * Real.log x)| ≤ 4 * |density| * x := by
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 * |density|) * (2 * x) := mul_le_mul_of_nonneg_left (floor_log_error x hx) (by positivity)
      _ = _ := by ring
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg (by linarith : 0 ≤ x)]
  rw [← leading_constant]
  calc
    _ = |(Erdos975.Erdos975Sum (X ^ 2 + 1) x - 2 * (N : ℝ) * part (weight rhoAF) N +
          2 * N * (part (weight rhoAF) N - density * Real.log N)) +
          2 * density * ((N : ℝ) * Real.log N - x * Real.log x)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans (by nlinarith))
