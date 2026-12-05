import OMAReductions.R_oeis_a002893_R1
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Mirror
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Data.Int.GCD
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- Sun's conjecture in degrees one more than a power of two.
-- Source: https://oeis.org/A002893

namespace OMA.BarrucandTwoPower

private theorem val_two_of_odd {n : ℕ} (hn : n % 2 = 1) : padicValNat 2 n = 0 := by
  apply padicValNat.eq_zero_of_not_dvd
  rw [Nat.dvd_iff_mod_eq_zero, hn]
  decide

private theorem val_two_of_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    1 ≤ padicValNat 2 n := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact (padicValNat_dvd_iff_le hn.ne').mp (by
    simpa only [pow_one] using (Nat.dvd_iff_mod_eq_zero.mpr he : 2 ∣ n))

private theorem twice_le_two_pow (u : ℕ) : 2 * u ≤ 2 ^ u := by
  induction u with
  | zero => decide
  | succ u ih =>
    by_cases hu : u = 0
    · subst u
      decide
    · rw [pow_succ]
      omega

private theorem twice_val_le {u : ℕ} (hu : 0 < u) : 2 * padicValNat 2 u ≤ u :=
  (twice_le_two_pow _).trans (Nat.le_of_dvd hu pow_padicValNat_dvd)

private theorem val_choose_two_power_add_bit (r u e : ℕ) (hu : 0 < u)
    (he : e < 2) (hbound : 2 * u ≤ 2 ^ r) :
    padicValNat 2 ((2 ^ r + 1).choose (2 * u + e)) + 1 + padicValNat 2 u = r := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : ℕ := 2 ^ r
  have hN : 0 < N := by positivity
  have hr : r ≠ 0 := by
    intro hz
    simp [hz] at hbound
    omega
  have hNodd : (N + 1) % 2 = 1 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    simp [N, pow_succ, Nat.add_mod, Nat.mul_mod]
  have htwice : padicValNat 2 (2 * u) = 1 + padicValNat 2 u := by
    rw [padicValNat.mul (by decide : (2 : ℕ) ≠ 0) hu.ne', padicValNat_self]
  have hpower : padicValNat 2 (N.choose (2 * u)) + (1 + padicValNat 2 u) = r := by
    have h := Nat.factorization_choose_prime_pow_add_factorization Nat.prime_two hbound
      (show 2 * u ≠ 0 by omega)
    rw [Nat.factorization_def _ Nat.prime_two, Nat.factorization_def _ Nat.prime_two, htwice] at h
    exact h
  have hcoef : padicValNat 2 ((N + 1).choose (2 * u + e)) =
      padicValNat 2 (N.choose (2 * u)) := by
    have hp : N.choose (2 * u) ≠ 0 := (Nat.choose_pos hbound).ne'
    have hnew : (N + 1).choose (2 * u + e) ≠ 0 :=
      (Nat.choose_pos (by omega : 2 * u + e ≤ N + 1)).ne'
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · simp only [add_zero] at hnew ⊢
      have h := Nat.choose_mul_succ_eq N (2 * u)
      have hlast : 0 < N + 1 - 2 * u := by omega
      have hodd : (N + 1 - 2 * u) % 2 = 1 := by omega
      have hv := congrArg (padicValNat 2) h
      rw [padicValNat.mul hp (by omega : N + 1 ≠ 0),
        padicValNat.mul hnew hlast.ne', val_two_of_odd hNodd, val_two_of_odd hodd] at hv
      omega
    · have h := Nat.add_one_mul_choose_eq N (2 * u)
      have hv := congrArg (padicValNat 2) h
      rw [padicValNat.mul (by omega : N + 1 ≠ 0) hp,
        padicValNat.mul hnew (by omega : 2 * u + 1 ≠ 0), val_two_of_odd hNodd,
        val_two_of_odd (by omega : (2 * u + 1) % 2 = 1)] at hv
      omega
  change padicValNat 2 ((N + 1).choose (2 * u + e)) + 1 + padicValNat 2 u = r
  omega

theorem val_central_step (k : ℕ) (hk : 0 < k) :
    padicValNat 2 k + padicValNat 2 (Nat.centralBinom k) =
      1 + padicValNat 2 (Nat.centralBinom (k - 1)) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one]
  have h := congrArg (padicValNat 2) (Nat.succ_mul_centralBinom_succ t)
  rw [padicValNat.mul (by omega : t + 1 ≠ 0) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by omega : 2 * (2 * t + 1) ≠ 0) (Nat.centralBinom_ne_zero _),
    padicValNat.mul (by decide : (2 : ℕ) ≠ 0) (by omega : 2 * t + 1 ≠ 0),
    padicValNat_self, val_two_of_odd (by omega : (2 * t + 1) % 2 = 1), add_zero] at h
  exact h

theorem val_central_two_pow (r : ℕ) :
    padicValNat 2 (Nat.centralBinom (2 ^ r)) = 1 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := OMA.R_oeis_a002893_R1.PrimePower.centralChoose_cast Nat.prime_two r
  change ((Nat.centralBinom (2 ^ r) : ℕ) : ZMod 4) = 2 at h
  have hmod : Nat.centralBinom (2 ^ r) ≡ 2 [MOD 4] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using h)
  have h4 : ¬ (2 : ℕ) ^ 2 ∣ Nat.centralBinom (2 ^ r) := by
    rw [show (2 : ℕ) ^ 2 = 4 by decide, Nat.dvd_iff_mod_eq_zero]
    change Nat.centralBinom (2 ^ r) % 4 = 2 % 4 at hmod
    omega
  have h2 : 2 ∣ Nat.centralBinom (2 ^ r) :=
    Nat.two_dvd_centralBinom_of_one_le (Nat.one_le_pow _ _ (by decide))
  have hl := (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _)).mp
    (by simpa only [pow_one] using h2 : (2 : ℕ) ^ 1 ∣ Nat.centralBinom (2 ^ r))
  have hu := mt (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero _)).mpr h4
  omega

theorem val_central_two_pow_add_one (r : ℕ) (hr : r ≠ 0) :
    padicValNat 2 (Nat.centralBinom (2 ^ r + 1)) = 2 := by
  have h := val_central_step (2 ^ r + 1) (by positivity)
  rw [Nat.add_sub_cancel, val_central_two_pow] at h
  have ho : (2 ^ r + 1) % 2 = 1 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr
    simp [pow_succ, Nat.add_mod, Nat.mul_mod]
  rw [val_two_of_odd ho, zero_add] at h
  exact h

private theorem val_central_two_pow_sub_one (r : ℕ) :
    padicValNat 2 (Nat.centralBinom (2 ^ r - 1)) = r := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h := val_central_step (2 ^ r) (by positivity)
  rw [padicValNat.prime_pow, val_central_two_pow] at h
  omega

private theorem val_central_drop_pair {N : ℕ} (hN : N % 2 = 0) (t : ℕ)
    (ht : 2 * t + 1 < N) :
    padicValNat 2 (Nat.centralBinom (N - 1 - 2 * t)) + t ≥
      padicValNat 2 (Nat.centralBinom (N - 1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hi := ih (by omega)
    let k := N - 1 - 2 * t
    have hk : 2 < k := by dsimp [k]; omega
    have hs := val_central_step k (by omega)
    have hs' := val_central_step (k - 1) (by omega)
    have hke : (k - 1) % 2 = 0 := by dsimp [k]; omega
    have he := val_two_of_even (by omega : 0 < k - 1) hke
    change padicValNat 2 (Nat.centralBinom k) + t ≥ _ at hi
    rw [show N - 1 - 2 * (t + 1) = k - 1 - 1 by dsimp [k]; omega]
    omega

/-- The terms beyond the first two in the reciprocal evaluation at an even integer
vanish modulo the indicated power of two. -/
theorem two_pow_dvd_tail (r m j : ℕ) (hr : 4 ≤ r) (hm : 0 < m) (hme : 2 ∣ m)
    (hj : 2 ≤ j) (hjn : j ≤ 2 ^ r + 1) :
    2 ^ (3 * r - 1) ∣ ((2 ^ r + 1).choose (2 ^ r + 1 - j)) ^ 2 *
      Nat.centralBinom (2 ^ r + 1 - j) * m ^ j := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : ℕ := 2 ^ r
  change _ ∣ ((N + 1).choose (N + 1 - j)) ^ 2 * Nat.centralBinom (N + 1 - j) * m ^ j
  have hN : 0 < N := by positivity
  have hNe : N % 2 = 0 := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    simp [N, pow_succ, Nat.mul_mod]
  have hchoosePos : (N + 1).choose (N + 1 - j) ≠ 0 :=
    (Nat.choose_pos (Nat.sub_le _ _)).ne'
  have hmval : 1 ≤ padicValNat 2 m :=
    (padicValNat_dvd_iff_le hm.ne').mp (by simpa only [pow_one] using hme)
  have hmj : j ≤ padicValNat 2 (m ^ j) := by
    rw [padicValNat.pow]
    simpa only [mul_one] using Nat.mul_le_mul_left j hmval
  apply (padicValNat_dvd_iff_le (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ hchoosePos) (Nat.centralBinom_ne_zero _))
    (pow_ne_zero _ hm.ne'))).mpr
  rw [padicValNat.mul (mul_ne_zero (pow_ne_zero _ hchoosePos) (Nat.centralBinom_ne_zero _))
    (pow_ne_zero _ hm.ne'), padicValNat.mul (pow_ne_zero _ hchoosePos) (Nat.centralBinom_ne_zero _),
    padicValNat.pow]
  by_cases hTop : j < N
  · let u := j / 2
    let e := j % 2
    have hu : 0 < u := by dsimp [u]; omega
    have he : e < 2 := Nat.mod_lt _ (by decide)
    have hje : j = 2 * u + e := by dsimp [u, e]; omega
    have h2u : 2 * u ≤ N := by omega
    have hvChoose := val_choose_two_power_add_bit r u e hu he h2u
    rw [← hje] at hvChoose
    rw [Nat.choose_symm hjn]
    have hvLower := val_central_drop_pair hNe (u - 1) (by omega)
    have hNval : padicValNat 2 (Nat.centralBinom (N - 1)) = r :=
      val_central_two_pow_sub_one r
    rw [hNval] at hvLower
    have hk : N - 1 - 2 * (u - 1) = N + 1 - 2 * u := by omega
    rw [hk] at hvLower
    have hvCentral : r ≤ padicValNat 2 (Nat.centralBinom (N + 1 - j)) + (u - 1) + e := by
      rcases (by omega : e = 0 ∨ e = 1) with he0 | he1
      · rw [show N + 1 - j = N + 1 - 2 * u by omega, he0, add_zero]
        exact hvLower
      · have hs := val_central_step (N + 1 - 2 * u) (by omega)
        rw [show N + 1 - 2 * u - 1 = N + 1 - j by omega] at hs
        omega
    have htwice := twice_val_le hu
    omega
  · have hbig : 3 * r - 1 ≤ N := by
      have grow : ∀ t : ℕ, 3 * (4 + t) ≤ (2 : ℕ) ^ (4 + t) := by
        intro t
        induction t with
        | zero => decide
        | succ t ih =>
          rw [show 4 + (t + 1) = 4 + t + 1 by omega, pow_succ]
          omega
      have h := grow (r - 4)
      rw [show 4 + (r - 4) = r by omega] at h
      omega
    omega

end OMA.BarrucandTwoPower

open Polynomial

namespace OMA.BarrucandTwoPower

/-- A monic polynomial that reduces to a power of X modulo two can have no
factorization into two nonlinear factors if its linear coefficient is nonzero mod four. -/
theorem irreducible_of_mod_two_monomial {f : ℤ[X]} (hmonic : f.Monic)
    (hdeg : 0 < f.natDegree) (hmod : f.map (Int.castRingHom (ZMod 2)) = X ^ f.natDegree)
    (hlinear : ¬ (4 : ℤ) ∣ f.coeff 1) (hroot : ∀ x : ℤ, f.eval x ≠ 0) :
    Irreducible f := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨not_isUnit_of_natDegree_pos f hdeg, ?_⟩
  intro g h he
  by_contra! hnon
  have hgdvd : g ∣ f := ⟨h, he⟩
  have hhdvd : h ∣ f := ⟨g, he.trans (mul_comm g h)⟩
  have hgd : 0 < g.natDegree := natDegree_pos_of_not_isUnit_of_dvd_monic hmonic hnon.1 hgdvd
  have hhd : 0 < h.natDegree := natDegree_pos_of_not_isUnit_of_dvd_monic hmonic hnon.2 hhdvd
  have hgLead : IsUnit g.leadingCoeff :=
    isUnit_of_dvd_one (by simpa only [hmonic.leadingCoeff] using leadingCoeff_dvd_leadingCoeff hgdvd)
  have hhLead : IsUnit h.leadingCoeff :=
    isUnit_of_dvd_one (by simpa only [hmonic.leadingCoeff] using leadingCoeff_dvd_leadingCoeff hhdvd)
  have hprodLead : g.leadingCoeff * h.leadingCoeff = 1 := by
    rw [← leadingCoeff_mul, ← he, hmonic.leadingCoeff]
  have no_linear (p q : ℤ[X]) (hpq : f = p * q)
      (hunit : p.leadingCoeff * q.leadingCoeff = 1) (hp : p.natDegree = 1) : False := by
    have hcoeff : p.coeff 1 = p.leadingCoeff := by simpa only [hp] using (coeff_natDegree (p := p))
    have hpform := eq_X_add_C_of_natDegree_le_one hp.le
    let x : ℤ := -(q.leadingCoeff * p.coeff 0)
    have hz : p.eval x = 0 := by
      rw [hpform]
      simp only [eval_add, eval_mul, eval_C, eval_X]
      rw [hcoeff]
      dsimp [x]
      linear_combination -(p.coeff 0) * hunit
    apply hroot x
    rw [hpq, eval_mul, hz, zero_mul]
  have hg₂ : 2 ≤ g.natDegree := by
    by_contra! hg
    exact no_linear g h he hprodLead (by omega)
  have hh₂ : 2 ≤ h.natDegree := by
    by_contra! hh
    exact no_linear h g (he.trans (mul_comm g h))
      (by simpa only [mul_comm] using hprodLead) (by omega)
  let φ := Int.castRingHom (ZMod 2)
  have hgDegree : (g.map φ).natDegree = g.natDegree :=
    natDegree_map_eq_of_isUnit_leadingCoeff φ hgLead
  have hhDegree : (h.map φ).natDegree = h.natDegree :=
    natDegree_map_eq_of_isUnit_leadingCoeff φ hhLead
  have hg₀ : g.map φ ≠ 0 := by
    intro hg
    rw [hg, natDegree_zero] at hgDegree
    omega
  have hh₀ : h.map φ ≠ 0 := by
    intro hh
    rw [hh, natDegree_zero] at hhDegree
    omega
  have hproduct : g.map φ * h.map φ = X ^ f.natDegree := by
    rw [← Polynomial.map_mul, ← he]
    exact hmod
  have htail := congrArg natTrailingDegree hproduct
  rw [natTrailingDegree_mul hg₀ hh₀, natTrailingDegree_X_pow] at htail
  have htop := congrArg natDegree hproduct
  rw [natDegree_mul hg₀ hh₀, natDegree_X_pow] at htop
  have hgt := natTrailingDegree_le_natDegree (g.map φ)
  have hht := natTrailingDegree_le_natDegree (h.map φ)
  have hgdiv (i : ℕ) (hi : i < 2) : (2 : ℤ) ∣ g.coeff i := by
    have hz := coeff_eq_zero_of_lt_natTrailingDegree
      (p := g.map φ) (show i < (g.map φ).natTrailingDegree by omega)
    rw [coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have hhdiv (i : ℕ) (hi : i < 2) : (2 : ℤ) ∣ h.coeff i := by
    have hz := coeff_eq_zero_of_lt_natTrailingDegree
      (p := h.map φ) (show i < (h.map φ).natTrailingDegree by omega)
    rw [coeff_map] at hz
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  apply hlinear
  rw [he, mul_coeff_one]
  exact dvd_add (by simpa using mul_dvd_mul (hgdiv _ (by decide)) (hhdiv _ (by decide)))
    (by simpa using mul_dvd_mul (hgdiv _ (by decide)) (hhdiv _ (by decide)))

end OMA.BarrucandTwoPower

namespace OMA.BarrucandTwoPower

/-- The constant and linear terms force an even reciprocal root into one residue class. -/
theorem reciprocal_congruence (r m : ℕ) (hr : 4 ≤ r)
    (h : (2 : ℤ) ^ (3 * r - 1) ∣
      (Nat.centralBinom (2 ^ r + 1) : ℤ) -
        (m : ℤ) * ((2 : ℤ) ^ r + 1) ^ 2 * (Nat.centralBinom (2 ^ r) : ℤ)) :
    (2 : ℤ) ^ (3 * r - 2) ∣ (m : ℤ) + 2 * (2 : ℤ) ^ r - 2 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let N : ℕ := 2 ^ r
  let Q : ℕ := 2 ^ (3 * r - 2)
  have hN : 1 ≤ N := Nat.one_le_pow _ _ (by decide)
  have hNe : N % 2 = 0 := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    simp [N, pow_succ, Nat.mul_mod]
  obtain ⟨b, hb⟩ := Nat.two_dvd_centralBinom_of_one_le hN
  have hbOdd : Odd b := by
    by_contra hnot
    have he : 2 ∣ b := by
      rw [← even_iff_two_dvd]
      exact (Nat.even_or_odd b).resolve_right hnot
    have hv := (padicValNat_dvd_iff_le (Nat.centralBinom_ne_zero N)).mp
      (show 2 ^ (2 : ℕ) ∣ Nat.centralBinom N by
        rw [hb, pow_succ, pow_one]
        exact mul_dvd_mul_left _ he)
    have hval : padicValNat 2 (Nat.centralBinom N) = 1 := val_central_two_pow r
    omega
  have hbZ : (Nat.centralBinom N : ℤ) = 2 * (b : ℤ) := by exact_mod_cast hb
  have hrec : ((N : ℤ) + 1) * (Nat.centralBinom (N + 1) : ℤ) =
        2 * (2 * (N : ℤ) + 1) * (Nat.centralBinom N : ℤ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ N
  have hQpow : (2 : ℤ) ^ (3 * r - 1) = 2 * (Q : ℤ) := by
    simp only [Q, Nat.cast_pow, Nat.cast_ofNat]
    rw [show 3 * r - 1 = (3 * r - 2) + 1 by omega, pow_succ']
  have hNz : ((2 : ℤ) ^ r) = (N : ℤ) := by simp [N]
  rw [hNz, hQpow] at h
  change 2 * (Q : ℤ) ∣ (Nat.centralBinom (N + 1) : ℤ) -
    (m : ℤ) * ((N : ℤ) + 1) ^ 2 * (Nat.centralBinom N : ℤ) at h
  have hscaled := dvd_mul_of_dvd_right h ((N : ℤ) + 1)
  have hprod : 2 * (Q : ℤ) ∣ 2 *
      ((b : ℤ) * (2 * (2 * (N : ℤ) + 1) - (m : ℤ) * ((N : ℤ) + 1) ^ 3)) := by
    have heq : ((N : ℤ) + 1) * ((Nat.centralBinom (N + 1) : ℤ) -
        (m : ℤ) * ((N : ℤ) + 1) ^ 2 * (Nat.centralBinom N : ℤ)) =
        2 * ((b : ℤ) * (2 * (2 * (N : ℤ) + 1) - (m : ℤ) * ((N : ℤ) + 1) ^ 3)) := by
      rw [mul_sub, hrec, hbZ]
      ring
    rwa [← heq]
  have hbmod : (Q : ℤ) ∣
      (b : ℤ) * (2 * (2 * (N : ℤ) + 1) - (m : ℤ) * ((N : ℤ) + 1) ^ 3) :=
    Int.dvd_of_mul_dvd_mul_left (by decide : (2 : ℤ) ≠ 0) hprod
  have hbCoprime : Q.Coprime b := (Nat.coprime_two_left.mpr hbOdd).pow_left _
  have hbGcd : Int.gcd (Q : ℤ) (b : ℤ) = 1 := by simpa using hbCoprime.gcd_eq_one
  have hmod : (Q : ℤ) ∣ 2 * (2 * (N : ℤ) + 1) - (m : ℤ) * ((N : ℤ) + 1) ^ 3 :=
    Int.dvd_of_dvd_mul_right_of_gcd_one hbmod hbGcd
  have hdN : (Q : ℤ) ∣ (N : ℤ) ^ 3 := by
    rw [← hNz]
    simp only [Q, Nat.cast_pow, Nat.cast_ofNat, ← pow_mul]
    exact pow_dvd_pow _ (by omega)
  have hid : 2 * (2 * (N : ℤ) + 1) - ((N : ℤ) + 1) ^ 3 * (2 - 2 * (N : ℤ)) =
      (N : ℤ) ^ 3 * (2 * ((N : ℤ) + 2)) := by ring
  have hbase : (Q : ℤ) ∣ 2 * (2 * (N : ℤ) + 1) -
      ((N : ℤ) + 1) ^ 3 * (2 - 2 * (N : ℤ)) := by
    rw [hid]
    exact dvd_mul_of_dvd_left hdN _
  have hmul : (Q : ℤ) ∣ ((N : ℤ) + 1) ^ 3 * ((m : ℤ) + 2 * (N : ℤ) - 2) := by
    convert Int.dvd_sub hbase hmod using 1 <;> ring
  have hoddN : Odd (N + 1) := by
    refine ⟨N / 2, ?_⟩
    omega
  have hc : Q.Coprime ((N + 1) ^ 3) :=
    ((Nat.coprime_two_left.mpr hoddN).pow_right 3).pow_left _
  have hGcd : Int.gcd (Q : ℤ) (((N : ℤ) + 1) ^ 3) = 1 := by
    exact_mod_cast hc.gcd_eq_one
  rw [hNz]
  change (Q : ℤ) ∣ (m : ℤ) + 2 * (N : ℤ) - 2
  exact Int.dvd_of_dvd_mul_right_of_gcd_one hmul hGcd

/-- The forced congruence rules out a positive reciprocal root below the elementary bound. -/
theorem not_dvd_of_small (r m : ℕ) (hr : 4 ≤ r) (hm : 0 < m)
    (hsmall : m ≤ 2 * (2 ^ r + 1) ^ 2) :
    ¬ (2 : ℤ) ^ (3 * r - 2) ∣ (m : ℤ) + 2 * (2 : ℤ) ^ r - 2 := by
  let N : ℤ := 2 ^ r
  let Q : ℤ := 2 ^ (3 * r - 2)
  have hN : 16 ≤ N := by
    dsimp [N]
    exact (show (16 : ℤ) = 2 ^ (4 : ℕ) by decide) ▸
      pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hr
  have hQ : 4 * Q = N ^ 3 := by
    dsimp [N, Q]
    rw [← pow_mul, show (4 : ℤ) = 2 ^ (2 : ℕ) by decide, ← pow_add]
    congr 1
    omega
  have hmZ : 0 < (m : ℤ) := by exact_mod_cast hm
  have hh : (m : ℤ) ≤ 2 * (N + 1) ^ 2 := by
    dsimp [N]
    exact_mod_cast hsmall
  have hcut : (m : ℤ) + 2 * N - 2 < Q := by
    have hprod : 0 < N * (N * (N - 8) - 24) := by
      have hfac : 16 * 8 ≤ N * (N - 8) :=
        mul_le_mul (by omega) (by omega) (by omega) (by omega)
      exact mul_pos (by omega) (by omega)
    nlinarith only [hprod, hQ, hh]
  intro hd
  have hge := Int.le_of_dvd (show 0 < (m : ℤ) + 2 * N - 2 by omega) hd
  omega

end OMA.BarrucandTwoPower

open Finset Polynomial

namespace OMA.BarrucandTwoPower

private theorem a_pos {n k : ℕ} (hk : k ≤ n) : 0 < (((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) :=
  Nat.mul_pos (pow_pos (Nat.choose_pos hk) _) (Nat.centralBinom_pos k)

private theorem a_step (n k : ℕ) (hk : 0 < k) (hkn : k ≤ n) :
    (((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) * k ^ 3 = 2 * (2 * k - 1) * (n - k + 1) ^ 2 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1)) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hc := Nat.choose_succ_right_eq n t
  have hb := Nat.succ_mul_centralBinom_succ t
  have hsub : n - (t + 1) + 1 = n - t := by omega
  have ht : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, hsub, ht]
  calc
    _ = ((n.choose (t + 1)) * (t + 1)) ^ 2 *
          ((t + 1) * Nat.centralBinom (t + 1)) := by ring
    _ = _ := by rw [hc, hb]; ring

private theorem a_step_lt {n k d : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    (hd : 2 * n ^ 2 < d) : (((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) < d * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1)) := by
  have hk3 : 2 * k - 1 ≤ k ^ 3 := by
    have hk2 : 2 * k - 1 ≤ k ^ 2 := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
      rw [show 2 * (t + 1) - 1 = 2 * t + 1 by omega]
      nlinarith only [sq_nonneg t]
    exact hk2.trans (Nat.pow_le_pow_right hk (by decide))
  have hwidth : (n - k + 1) ^ 2 ≤ n ^ 2 :=
    Nat.pow_le_pow_left (by omega) _
  have ha := a_pos (show k - 1 ≤ n by omega)
  apply Nat.lt_of_mul_lt_mul_right
  calc
    _ = 2 * (2 * k - 1) * (n - k + 1) ^ 2 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1)) := a_step n k hk hkn
    _ ≤ 2 * k ^ 3 * n ^ 2 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1)) := by gcongr
    _ = (2 * n ^ 2) * (k ^ 3 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1))) := by ring
    _ < d * (k ^ 3 * (((n : ℕ).choose (k - 1)) ^ 2 * Nat.centralBinom (k - 1))) :=
      Nat.mul_lt_mul_of_pos_right hd (Nat.mul_pos (pow_pos hk _) ha)
    _ = _ := by ring

private theorem sum_pairs (f : ℕ → ℤ) (q : ℕ) :
    ∑ j ∈ range (2 * q), f j = ∑ i ∈ range q, (f (2 * i) + f (2 * i + 1)) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show 2 * (q + 1) = (2 * q + 1) + 1 by omega, sum_range_succ, sum_range_succ, ih,
      sum_range_succ]
    ac_rfl

private theorem negative_reciprocal_eval_of_large {n m : ℕ} (ho : Odd n)
    (hm : 2 * n ^ 2 < m) :
    ∑ j ∈ range (n + 1), ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j < 0 := by
  obtain ⟨q, hq⟩ := ho
  have hn : n + 1 = 2 * (q + 1) := by omega
  let term := fun j : ℕ => ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j
  change (∑ j ∈ range (n + 1), term j) < 0
  rw [hn, sum_pairs]
  apply sum_neg
  · intro i hi
    have hi' : i < q + 1 := mem_range.mp hi
    have hk : 0 < n - 2 * i := by omega
    have hstep : ((((n : ℕ).choose (n - 2 * i)) ^ 2 * Nat.centralBinom (n - 2 * i)) : ℤ) < (m : ℤ) * ((((n : ℕ).choose (n - (2 * i + 1))) ^ 2 * Nat.centralBinom (n - (2 * i + 1))) : ℤ) := by
      exact_mod_cast (show (((n : ℕ).choose (n - 2 * i)) ^ 2 * Nat.centralBinom (n - 2 * i)) < m * (((n : ℕ).choose (n - (2 * i + 1))) ^ 2 * Nat.centralBinom (n - (2 * i + 1))) by
        rw [show n - (2 * i + 1) = (n - 2 * i) - 1 by omega]
        exact a_step_lt hk (Nat.sub_le _ _) hm)
    have hm' : 0 < (m : ℤ) := by exact_mod_cast (show 0 < m by omega)
    have hfactor : 0 < (m : ℤ) ^ (2 * i) := pow_pos hm' _
    have heven : Even (2 * i) := ⟨i, by omega⟩
    have hoddPow : (-(m : ℤ)) ^ (2 * i + 1) = -((m : ℤ) ^ (2 * i) * m) := by
      rw [pow_succ, heven.neg_pow, mul_neg]
    dsimp [term]
    rw [hoddPow, heven.neg_pow]
    calc
      _ = (((((n : ℕ).choose (n - 2 * i)) ^ 2 * Nat.centralBinom (n - 2 * i)) : ℤ) - (m : ℤ) * ((((n : ℕ).choose (n - (2 * i + 1))) ^ 2 * Nat.centralBinom (n - (2 * i + 1))) : ℤ)) *
          (m : ℤ) ^ (2 * i) := by push_cast; ring
      _ < _ := mul_neg_of_neg_of_pos (sub_neg.mpr hstep) hfactor
  · exact ⟨0, by simp⟩

private theorem f_coeff (n j : ℕ) : ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).coeff j = if j ≤ n then ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) else 0 := by
  simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  simp [Finset.mem_range]

private theorem f_degree (n : ℕ) : ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).natDegree = n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.mpr fun j hj => by rw [f_coeff, if_neg hj.not_ge]) ?_
  rw [f_coeff]
  simp

private theorem f_monic (n : ℕ) : ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).Monic := by
  rw [Monic, ← coeff_natDegree, f_degree, f_coeff]
  simp

private theorem f_mod_two (n : ℕ) :
    ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).map (Int.castRingHom (ZMod 2)) = X ^ n := by
  ext j
  rw [coeff_map, f_coeff, coeff_X_pow]
  by_cases hj : j = n
  · subst j
    simp
  by_cases hjn : j ≤ n
  · have he : 2 ∣ (((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) :=
      dvd_mul_of_dvd_right (Nat.two_dvd_centralBinom_of_one_le (by omega)) _
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr he
    simpa [hjn, hj, eq_comm] using hz
  · simp [hjn, hj, Ne.symm hj]

private theorem no_integer_root (r : ℕ) (hr : 4 ≤ r) (x : ℤ) :
    ((∑ j ∈ range ((2 ^ r + 1) + 1), C ((((2 ^ r + 1 : ℕ).choose ((2 ^ r + 1) - j)) ^ 2 * Nat.centralBinom ((2 ^ r + 1) - j)) : ℤ) * X ^ j)).eval x ≠ 0 := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  intro hzero
  let n : ℕ := 2 ^ r + 1
  have hn : 0 < n := by positivity
  have hodd : Odd n := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
    exact ⟨2 ^ s, by simp [n, pow_succ, Nat.mul_comm]⟩
  have hnneg : x < 0 := by
    by_contra! hx
    have hpos : 0 < ∑ j ∈ range (n + 1), ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * x ^ j := by
      apply sum_pos'
      · intro i hi
        exact mul_nonneg (Int.natCast_nonneg _) (pow_nonneg hx _)
      · refine ⟨0, by simp, ?_⟩
        simpa using (show 0 < ((((n : ℕ).choose (n)) ^ 2 * Nat.centralBinom (n)) : ℤ) by exact_mod_cast a_pos (Nat.le_refl n))
    exact hpos.ne' (by simpa [eval_finsetSum] using hzero)
  let m := (-x).toNat
  have hmZ : (m : ℤ) = -x := Int.toNat_of_nonneg (by omega)
  have hx : x = -(m : ℤ) := by omega
  have hm : 0 < m := by exact_mod_cast (show (0 : ℤ) < m by omega)
  have hE : (∑ j ∈ range (n + 1), ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j) = 0 := by
    simpa [hx, eval_finsetSum] using hzero
  have hsmall : m ≤ 2 * n ^ 2 := by
    by_contra! hl
    exact (negative_reciprocal_eval_of_large hodd hl).ne hE
  have hxe : (x : ZMod 2) = 0 := by
    have h := congrArg (fun p : (ZMod 2)[X] => p.eval (x : ZMod 2)) (f_mod_two n)
    change eval ((Int.castRingHom (ZMod 2)) x) (((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).map (Int.castRingHom (ZMod 2))) =
      eval (x : ZMod 2) (X ^ n) at h
    rw [eval_map_apply, eval_pow, eval_X] at h
    change (Int.castRingHom (ZMod 2)) (((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).eval x) = _ at h
    rw [hzero, map_zero] at h
    by_contra hnz
    exact (pow_ne_zero n hnz) h.symm
  have hme : 2 ∣ m := by
    have hmzero : (m : ZMod 2) = 0 := by
      have h := congrArg (fun z : ℤ => (z : ZMod 2)) hmZ
      simpa [hxe] using h
    exact (ZMod.natCast_eq_zero_iff _ _).mp hmzero
  have hrest : (2 : ℤ) ^ (3 * r - 1) ∣
      ∑ j ∈ range (n - 1), ((((n : ℕ).choose (n - (2 + j))) ^ 2 * Nat.centralBinom (n - (2 + j))) : ℤ) * (-(m : ℤ)) ^ (2 + j) := by
    apply dvd_sum
    intro j hj
    have hj' : j < n - 1 := mem_range.mp hj
    have hd := two_pow_dvd_tail r m (2 + j) hr hm hme (by omega)
      (show 2 + j ≤ n by omega)
    have hz : (2 : ℤ) ^ (3 * r - 1) ∣
        ((((n : ℕ).choose (n - (2 + j))) ^ 2 * Nat.centralBinom (n - (2 + j))) : ℤ) * (m : ℤ) ^ (2 + j) := by exact_mod_cast hd
    rw [neg_pow, ← mul_assoc, mul_right_comm]
    exact dvd_mul_of_dvd_left hz _
  rw [show n + 1 = 2 + (n - 1) by omega, sum_range_add] at hE
  have hfirst : (2 : ℤ) ^ (3 * r - 1) ∣
      (Nat.centralBinom (2 ^ r + 1) : ℤ) -
        (m : ℤ) * ((2 : ℤ) ^ r + 1) ^ 2 * (Nat.centralBinom (2 ^ r) : ℤ) := by
    have hsmall : (∑ j ∈ range 2, ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j) =
        -(∑ j ∈ range (n - 1), ((((n : ℕ).choose (n - (2 + j))) ^ 2 * Nat.centralBinom (n - (2 + j))) : ℤ) * (-(m : ℤ)) ^ (2 + j)) := by
      linarith only [hE]
    have hd : (2 : ℤ) ^ (3 * r - 1) ∣
        ∑ j ∈ range 2, ((((n : ℕ).choose (n - j)) ^ 2 * Nat.centralBinom (n - j)) : ℤ) * (-(m : ℤ)) ^ j := by
      rw [hsmall]
      exact dvd_neg.mpr hrest
    simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, mul_one, pow_one,
      Nat.sub_zero, Nat.choose_self, one_pow, one_mul] at hd
    convert hd using 1
    simp [n, Nat.cast_pow, Nat.cast_mul]
    ring
  exact not_dvd_of_small r m hr hm hsmall (reciprocal_congruence r m hr hfirst)

theorem irreducible_two_pow_add_one_large (r : ℕ) (hr : 4 ≤ r) :
    Irreducible (OMA.S_oeis_a002893.g (2 ^ r + 1)) := by
  let n : ℕ := 2 ^ r + 1
  have hlin : ¬ (4 : ℤ) ∣ ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).coeff 1 := by
    have hn : 0 < n := by positivity
    rw [f_coeff, if_pos (show 1 ≤ n by omega)]
    have hv : padicValNat 2 ((((n : ℕ).choose (n - 1)) ^ 2 * Nat.centralBinom (n - 1))) = 1 := by
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      have hodd : ¬ 2 ∣ n := by
        obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
        simp [n, pow_succ, Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod]
      rw [show n - 1 = 2 ^ r by simp [n], show n.choose (2 ^ r) = n by simp [n],
        padicValNat.mul (by positivity) (Nat.centralBinom_ne_zero _), padicValNat.pow,
        padicValNat.eq_zero_of_not_dvd hodd, val_central_two_pow]
    intro hd
    letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdN : (2 : ℕ) ^ 2 ∣ (((n : ℕ).choose (n - 1)) ^ 2 * Nat.centralBinom (n - 1)) := by exact_mod_cast hd
    have hl := (padicValNat_dvd_iff_le (a_pos (Nat.sub_le n 1)).ne').mp hdN
    omega
  have hi : Irreducible ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)) :=
    irreducible_of_mod_two_monomial (f_monic n) (by rw [f_degree]; positivity)
      (by rw [f_degree]; exact f_mod_two n) hlin (no_integer_root r hr)
  have hQ := (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (f_monic n).isPrimitive).mp hi
  apply OMA.R_oeis_a002893_R1.PrimePower.irreducible_of_reciprocal n (fun k => (((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)))
    (by simp) (a_pos (Nat.le_refl n)).ne'
  have heq : (∑ k ∈ range (n + 1), C (((((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) : ℕ) : ℚ) * X ^ (n - k)) =
      ((∑ j ∈ range ((n) + 1), C ((((n : ℕ).choose ((n) - j)) ^ 2 * Nat.centralBinom ((n) - j)) : ℤ) * X ^ j)).map (Int.castRingHom ℚ) := by
    rw [← Finset.sum_range_reflect (fun k => C (((((n : ℕ).choose (k)) ^ 2 * Nat.centralBinom (k)) : ℕ) : ℚ) * X ^ (n - k)) (n + 1)]
    simp only [Polynomial.map_sum, Nat.add_sub_cancel]
    refine Finset.sum_congr rfl ?_
    intro k hk
    rw [Nat.sub_sub_self (show k ≤ n by simpa using hk), Polynomial.map_mul,
      Polynomial.map_pow, map_X, map_C]
    simp only [eq_intCast, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
      Nat.cast_mul, Nat.cast_pow]
  rwa [heq]


end OMA.BarrucandTwoPower

/-!
Sun's conjecture in composite degrees. The degrees one above a power of two
are settled using the first two coefficients and a higher 2-adic congruence
for the positive integral reciprocal-root candidate.
-/

open OMA.S_oeis_a002893

namespace OMA.R_oeis_a002893_R1_H2_R2

/-- The odd mixed-prime degrees outside the family one above a power of two. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → Odd n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    (∀ r : ℕ, n ≠ 2 ^ r + 1) → Irreducible (g n)

/-- The even mixed-prime degrees. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → Even n → (∀ p r : ℕ, p.Prime → n ≠ p ^ (r + 1)) →
    Irreducible (g n)

theorem main : H1 → H2 → OMA.R_oeis_a002893_R1.H2 := by
  intro hOdd hEven n hn hMix
  by_cases hf : ∃ r : ℕ, n = 2 ^ r + 1
  · obtain ⟨r, rfl⟩ := hf
    have hlarge : 4 ≤ r := by
      by_contra! hlt
      interval_cases r
      · exact hMix 2 0 (by decide) (by decide)
      · exact hMix 3 0 (by decide) (by decide)
      · exact hMix 5 0 (by decide) (by decide)
      · exact hMix 3 1 (by decide) (by decide)
    exact OMA.BarrucandTwoPower.irreducible_two_pow_add_one_large r hlarge
  · rcases Nat.even_or_odd n with he | ho
    · exact hEven n hn he hMix
    · exact hOdd n hn ho hMix (fun r h => hf ⟨r, h⟩)

end OMA.R_oeis_a002893_R1_H2_R2
