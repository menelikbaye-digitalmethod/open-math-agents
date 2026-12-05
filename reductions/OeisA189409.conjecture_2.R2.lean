import FormalConjectures.OEIS.«189409»

/-! A base-two Euler screen and a shortened odd-order primality certificate. -/

-- Credit: @perturbedmuffin
namespace OMA.R_OeisA189409_conjecture_2_R2

open OeisA189409

/-- Infinitely many positive indices pass the base-two Euler test.
Every prime term passes because the primorial is twice an odd number
and its square plus one is therefore five modulo eight. -/
def H1 : Prop := Set.Infinite {n : ℕ | 1 ≤ n ∧
  (2 : ZMod (a n)) ^ ((Nat.kthPrimorial n)^2 / 2) = -1}

/-- Only finitely many Euler passes lack an odd-order certificate. Tests run over the
prime factors of half the primorial, and the certificate base may depend on the index. -/
def H2 : Prop := Set.Finite {n : ℕ | 1 ≤ n ∧
  (2 : ZMod (a n)) ^ ((Nat.kthPrimorial n)^2 / 2) = -1 ∧
  ¬ ∃ w : ZMod (a n), w^(Nat.kthPrimorial n / 2) = 1 ∧
    ∀ q : ℕ, q.Prime → q ∣ Nat.kthPrimorial n / 2 →
      IsUnit (w^((Nat.kthPrimorial n / 2)/q)-1)}

theorem odd_half {n : ℕ} (hn : 1 ≤ n) :
    ∃ u : ℕ, Odd u ∧ Nat.kthPrimorial n = 2 * u := by
  induction n, hn using Nat.le_induction with
  | base =>
    exact ⟨1, odd_one, by simp⟩
  | succ n hn ih =>
    obtain ⟨u, hu, hprod⟩ := ih
    have hp : (Nat.nth Nat.Prime n).Prime := Nat.prime_nth_prime _
    have hp2 : Nat.nth Nat.Prime n ≠ 2 := by
      have := Nat.add_two_le_nth_prime n
      omega
    refine ⟨u * Nat.nth Nat.Prime n, hu.mul (hp.odd_of_ne_two hp2), ?_⟩
    rw [Nat.kthPrimorial_succ, hprod]
    ac_rfl

/-- An odd prime divisor of a square plus one is one modulo four. -/
theorem four_dvd_sub_one_of_dvd_sq_add_one {x r : ℕ} (hr : r.Prime) (hr2 : 2 < r)
    (hd : r ∣ x ^ 2 + 1) : 4 ∣ r - 1 := by
  have : Fact r.Prime := ⟨hr⟩
  have : Fact (2 < r) := ⟨hr2⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let y : ZMod r := x
  have hy : y ^ 2 = -1 := by
    have h := (ZMod.natCast_eq_zero_iff (x ^ 2 + 1) r).mpr hd
    push_cast at h
    change y ^ 2 + 1 = 0 at h
    exact eq_neg_of_add_eq_zero_left h
  have hy0 : y ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0)] at hy
    exact neg_ne_zero.mpr one_ne_zero hy.symm
  have hnot : y ^ 2 ≠ 1 := hy.trans_ne ZMod.neg_one_ne_one
  have hpow : y ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hy]
    norm_num
  have horder : orderOf y = 4 := by
    simpa using (orderOf_eq_prime_pow (p := 2) (n := 1)
      (by simpa using hnot) (by norm_num; exact hpow))
  have hdiv := ZMod.orderOf_dvd_card_sub_one hy0
  rwa [horder] at hdiv

/-- Every prime divisor of an even square plus one is one modulo four. -/
theorem four_dvd_sub_one_of_even_sq_add_one {x r : ℕ} (hx : Even x) (hr : r.Prime)
    (hd : r ∣ x ^ 2 + 1) : 4 ∣ r - 1 := by
  apply four_dvd_sub_one_of_dvd_sq_add_one hr _ hd
  by_contra! hn
  have eq : r = 2 := le_antisymm hn hr.two_le
  have hxd : 2 ∣ x ^ 2 := dvd_trans (even_iff_two_dvd.mp hx) (dvd_pow_self x (by decide : 2 ≠ 0))
  have h2 : 2 ∣ x ^ 2 + 1 := eq ▸ hd
  have h1 : 2 ∣ (1 : ℕ) := (Nat.dvd_add_iff_right hxd).mpr h2
  omega


/-- An odd-order certificate, together with the built-in fourth root of unity,
forces all prime factors to exceed the square root. -/
theorem prime_of_odd_certificate {F : ℕ} (hF : Odd F) (w : ZMod ((2*F)^2+1))
    (hpower : w^F = 1)
    (htest : ∀ q : ℕ, q.Prime → q ∣ F → IsUnit (w^(F/q)-1)) :
    ((2*F)^2+1).Prime := by
  have hFpos : 0 < F := by
    obtain ⟨m, hm⟩ := hF
    omega
  let N := (2*F)^2+1
  change N.Prime
  by_contra hN
  have hNpos : 0 < N := by dsimp [N]; positivity
  have hN1 : N ≠ 1 := by
    have hsq : 0 < (2*F)^2 := by positivity
    dsimp [N]
    omega
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime hN1
  have hrdvd : r ∣ N := Nat.minFac_dvd N
  have hrSq : r^2 ≤ N := Nat.minFac_sq_le_self hNpos hN
  have h4 : 4 ∣ r-1 :=
    four_dvd_sub_one_of_even_sq_add_one (by exact even_two_mul F) hr hrdvd
  let : Fact r.Prime := ⟨hr⟩
  let φ := ZMod.castHom hrdvd (ZMod r)
  have hrPower : (φ w)^F = 1 := by rw [← map_pow, hpower, map_one]
  have hrOrder : orderOf (φ w) = F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hFpos hrPower
    intro q hq hqd heq
    have hunit := (htest q hq hqd).map φ
    rw [map_sub, map_pow, heq, map_one, sub_self] at hunit
    exact not_isUnit_zero hunit
  have hrNonzero : φ w ≠ 0 := by
    intro h
    rw [h, zero_pow hFpos.ne'] at hrPower
    exact zero_ne_one hrPower
  have hFdiv : F ∣ r-1 := by
    rw [← hrOrder]
    exact ZMod.orderOf_dvd_card_sub_one hrNonzero
  have hcf : Nat.Coprime 4 F := by
    simpa using (hF.coprime_two_left.pow_left 2)
  have hbound : 4*F ≤ r-1 :=
    Nat.le_of_dvd (by have := hr.two_le; omega) (hcf.mul_dvd_of_dvd_of_dvd h4 hFdiv)
  have hbigSquare : (4*F+1)^2 ≤ r^2 := Nat.pow_le_pow_left (by omega) 2
  have hsmaller : N < (4*F+1)^2 := by
    dsimp [N]
    nlinarith [Nat.zero_le (F*F)]
  omega

theorem main : H1 → H2 → type_of% @OeisA189409.conjecture_2 := by
  classical
  intro euler exceptions
  change Set.Infinite _ at euler
  change Set.Finite _ at exceptions
  refine (euler.sdiff exceptions).mono ?_
  intro n hn
  obtain ⟨⟨hn1, hEuler⟩, hgood⟩ := hn
  have hw : ∃ w : ZMod (a n), w^(Nat.kthPrimorial n / 2) = 1 ∧
      ∀ q : ℕ, q.Prime → q ∣ Nat.kthPrimorial n / 2 →
        IsUnit (w^((Nat.kthPrimorial n / 2)/q)-1) := by
    by_contra h
    exact hgood ⟨hn1, hEuler, h⟩
  obtain ⟨F, hF, hprod⟩ := odd_half hn1
  have hF_eq : Nat.kthPrimorial n / 2 = F := by omega
  have hN : a n = (2*F)^2+1 := by rw [a, hprod]
  rw [hF_eq, hN] at hw
  obtain ⟨w, hp, ht⟩ := hw
  change (a n).Prime
  rw [hN]
  exact prime_of_odd_certificate hF w hp ht

end OMA.R_OeisA189409_conjecture_2_R2
