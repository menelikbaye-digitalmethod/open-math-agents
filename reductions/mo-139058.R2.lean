import OMAStatements.S_mo_139058
import Mathlib

/-!
# Growth of gaps under the prime-pair map

The operation takes the first two primes in the reciprocal residue class
modulo the current gap. Every image is already the first prime and its next
translate in its own class modulo its own gap. Consequently a plateau after
the first image forces a two-step return. On a nonrepeating orbit the gap
multipliers are integers at least two. Under `H1`, multipliers greater than
two can occur only finitely often.

In a tail with gaps `D, 2D, 4D, ...`, each smaller prime two steps later is
one of the two old endpoints. The endpoint bound makes each new inverse the
least nonnegative residue after a finite prefix. A change of endpoint gives
three primes at offsets `0, D, 5D`, which excludes an infinite tail with
`3 ∤ D`. Euler's theorem also excludes a prime that stays fixed on one parity.
The remaining arithmetic problem `H2` concerns the unique sequence of modular
inverses determined by a starting modulus and residue. The converse below
recovers an actual nonrepeating orbit from a sequence passing all its tests.

The original question and the observation on cycle lengths are due to
MathOverflow user yberman (https://mathoverflow.net/questions/139058).
The Bézout description of the progression is also used in the upstream
proof of `mo-139058.R1.H1`. Dirichlet's theorem on primes in arithmetic
progressions and the Fermat–Euler theorem are supplied by Mathlib.
-/

namespace OMA.R_mo_139058_R2

open OMA.S_mo_139058

/-- The orbit gap has a dyadic upper bound along an unbounded subsequence. -/
def H1 : Prop :=
  ∀ p q : ℕ, p.Prime → q.Prime → p < q →
    ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N,
      (f^[n] (p, q)).2 - (f^[n] (p, q)).1 ≤ C * 2 ^ n

/-- Start with a reduced residue and take the least nonnegative reciprocal
modulo successively doubled moduli. If both parity subsequences keep increasing,
the endpoint and midpoint primality tests cannot all hold. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → 6 ∣ d → ∀ a : ℕ → ℕ, a 0 < d →
    (∀ n, a (n + 1) < 2 ^ n * d ∧ a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d]) →
    (∀ n, ∃ k, a n < a (n + 2 * k)) →
    ¬ (∀ n, (a n).Prime ∧ (a n + 2 ^ n * d).Prime ∧ ¬ (a (n + 1) + 2 ^ n * d).Prime)

-- The Bézout calculation also occurs in the upstream proof of mo-139058.R1.H1.
theorem mem_progression {p q s : ℕ} (hpq : p ≤ q) :
    (s : ℤ) ∈ A p q ↔ s * p ≡ 1 [MOD q - p] := by
  rw [Nat.modEq_iff_dvd, Int.ofNat_sub hpq]
  push_cast
  constructor
  · rintro ⟨m, n, h, hs⟩
    refine ⟨n, ?_⟩
    rw [hs]
    linear_combination -h
  · rintro ⟨n, hn⟩
    exact ⟨s - n, n, by linear_combination -hn, by ring⟩

private theorem same_inverse {x y b d : ℕ}
    (hx : x * b ≡ 1 [MOD d]) (hy : y * b ≡ 1 [MOD d]) : x ≡ y [MOD d] := by
  have hb : b.Coprime d := Nat.coprime_of_mul_modEq_one x (by rwa [mul_comm])
  exact Nat.ModEq.cancel_right_of_coprime hb.symm (hx.trans hy.symm)

private theorem primes_above {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) (N : ℕ) :
    ∃ s > N, s.Prime ∧ (s : ℤ) ∈ A p q := by
  let d := q - p
  have hd : d ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hlt)
  let : NeZero d := ⟨hd⟩
  have hcop : p.Coprime d := (Nat.coprime_sub_self_right hlt.le).mpr
    ((Nat.coprime_primes hp hq).mpr hlt.ne)
  let u := ZMod.unitOfCoprime p hcop
  obtain ⟨s, hs, hprime, hres⟩ := Nat.forall_exists_prime_gt_and_eq_mod u⁻¹.isUnit N
  refine ⟨s, hs, hprime, (mem_progression hlt.le).mpr ?_⟩
  apply (ZMod.natCast_eq_natCast_iff (s * p) 1 d).mp
  rw [Nat.cast_mul, Nat.cast_one, hres, ← ZMod.coe_unitOfCoprime p hcop]
  exact Units.inv_mul u

private theorem step {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    let y := f (p, q)
    y.1.Prime ∧ y.2.Prime ∧ y.1 < y.2 ∧
    y.1 * p ≡ 1 [MOD q - p] ∧ y.2 * p ≡ 1 [MOD q - p] ∧
    (∀ z : ℕ, z.Prime → z * p ≡ 1 [MOD q - p] → y.1 ≤ z) ∧
    (∀ z : ℕ, z.Prime → z * p ≡ 1 [MOD q - p] → y.1 < z → y.2 ≤ z) := by
  obtain ⟨u, _, hup, hua⟩ := primes_above hp hq hlt 0
  have ha : (first p q).Prime ∧ (first p q : ℤ) ∈ A p q :=
    Nat.sInf_mem (show {x : ℕ | x.Prime ∧ (x : ℤ) ∈ A p q}.Nonempty from ⟨u, hup, hua⟩)
  obtain ⟨v, hv, hvp, hva⟩ := primes_above hp hq hlt (first p q)
  have hb : (second p q).Prime ∧ (second p q : ℤ) ∈ A p q ∧ first p q < second p q :=
    Nat.sInf_mem (show {x : ℕ | x.Prime ∧ (x : ℤ) ∈ A p q ∧ first p q < x}.Nonempty from
      ⟨v, hvp, hva, hv⟩)
  exact ⟨ha.1, hb.1, hb.2.2, (mem_progression hlt.le).mp ha.2,
    (mem_progression hlt.le).mp hb.2.1,
    fun z hz hr => Nat.sInf_le (show z.Prime ∧ (z : ℤ) ∈ A p q from
      ⟨hz, (mem_progression hlt.le).mpr hr⟩),
    fun z hz hr h => Nat.sInf_le (show z.Prime ∧ (z : ℤ) ∈ A p q ∧ first p q < z from
      ⟨hz, (mem_progression hlt.le).mpr hr, h⟩)⟩

theorem refinement {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    let y := f (p, q)
    (q - p) ∣ (y.2 - y.1) ∧
      ∀ z : ℕ, z.Prime → z ≡ y.1 [MOD y.2 - y.1] → y.1 ≤ z := by
  obtain ⟨_, _, h, hr, hs, hmin, _⟩ := step hp hq hlt
  have hd := (Nat.modEq_iff_dvd' h.le).mp (same_inverse hr hs)
  exact ⟨hd, fun z hz he => hmin z hz (((he.of_dvd hd).mul_right p).trans hr)⟩

private theorem two_lifts {a b d : ℕ} (hab : a ≤ b) (h : a ≡ b [MOD d]) :
    b ≡ a [MOD 2 * d] ∨ b ≡ a + d [MOD 2 * d] := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).mp h
  have hb : b = a + d * k := by omega
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    rw [hb, ht, Nat.add_modEq_left_iff]
    exact ⟨t, by ring⟩
  · right
    rw [show b = (a + d) + (2 * d) * t by rw [hb, ht]; ring, Nat.add_modEq_left_iff]
    exact dvd_mul_right _ _

/-- A gap plateau gives an immediate two-step return from a canonical pair.
On doubling, both possible lifts already have a prime representative in the old pair. -/
theorem local_rules {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q)
    (hcanonical : ∀ z : ℕ, z.Prime → z ≡ p [MOD q - p] → p ≤ z) :
    let y := f (p, q)
    let z := f y
    (y.2 - y.1 = q - p → z = (p, q)) ∧
    (y.2 - y.1 = 2 * (q - p) → z.1 = p ∨ z.1 = q) ∧
    (q - p < y.2 - y.1 → ¬ (y.1 + (q - p)).Prime) := by
  let y := f (p, q)
  let z := f y
  change (y.2 - y.1 = q - p → z = (p, q)) ∧
    (y.2 - y.1 = 2 * (q - p) → z.1 = p ∨ z.1 = q) ∧
    (q - p < y.2 - y.1 → ¬ (y.1 + (q - p)).Prime)
  obtain ⟨hr, hs, hrs, hrp, _, _, hsecond⟩ := step hp hq hlt
  obtain ⟨hu, _, huv, hur, _, hmin, hnext⟩ := step hr hs hrs
  obtain ⟨hd, _⟩ := refinement hp hq hlt
  obtain ⟨he, _⟩ := refinement hr hs hrs
  have hpr : p * y.1 ≡ 1 [MOD q - p] := by simpa only [mul_comm] using hrp
  have hclass : z.1 ≡ p [MOD q - p] := same_inverse (hur.of_dvd hd) hpr
  have hlo : p ≤ z.1 := hcanonical _ hu hclass
  have hpq : q ≡ p [MOD q - p] := Nat.modEq_sub hlt.le
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hr' : p * y.1 ≡ 1 [MOD y.2 - y.1] := h ▸ hpr
    have hfst : z.1 = p := le_antisymm (hmin p hp hr') hlo
    have hqr : q * y.1 ≡ 1 [MOD y.2 - y.1] := h ▸ ((hpq.mul_right y.1).trans hpr)
    have hupper : z.2 ≤ q := hnext q hq hqr (by change z.1 < q; rwa [hfst])
    have hgap : y.2 - y.1 ≤ z.2 - z.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt huv) he
    exact Prod.ext hfst (by omega)
  · intro h
    have hupper : z.1 ≤ q := by
      rcases two_lifts hlo hclass.symm with h₁ | h₂
      · have hm : p ≡ z.1 [MOD y.2 - y.1] := h ▸ h₁.symm
        exact (hmin p hp ((hm.mul_right y.1).trans hur)).trans hlt.le
      · have hm : q ≡ z.1 [MOD y.2 - y.1] := by simpa only [h, Nat.add_sub_of_le hlt.le] using h₂.symm
        exact hmin q hq ((hm.mul_right y.1).trans hur)
    by_cases heq : z.1 = q
    · exact Or.inr heq
    · left
      exact hclass.eq_of_abs_lt (by rw [abs_lt, Int.ofNat_sub hlt.le]; omega)
  · intro hg hprime
    have hm : y.1 + (q - p) ≡ y.1 [MOD q - p] := Nat.add_modEq_left_iff.mpr dvd_rfl
    have hb := hsecond _ hprime ((hm.mul_right p).trans hrp) (by dsimp [y]; omega)
    change y.2 ≤ y.1 + (q - p) at hb
    omega

private theorem gap_multipliers {a b : ℕ} (hab : a < b) (hd : a ∣ b) :
    2 * a ≤ b ∧ (b = 2 * a ∨ 3 * a ≤ b) := by
  obtain ⟨k, rfl⟩ := hd
  have hk : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp_all
  constructor
  · simpa [mul_comm] using Nat.mul_le_mul_left a hk
  · rcases eq_or_lt_of_le hk with e | h
    · left
      simp [← e, mul_comm]
    · right
      simpa [mul_comm] using Nat.mul_le_mul_left a (show 3 ≤ k by omega)

/-- Every factor of at least three increases twice the normalized gap by at
least one. Boundedness on a subsequence therefore forces a tail of doublings. -/
theorem doubling_tail {d : ℕ → ℕ} (hpos : ∀ n, 0 < d n)
    (hstrict : ∀ n, d n < d (n + 1)) (hdiv : ∀ n, d n ∣ d (n + 1))
    (hsmall : ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, d n ≤ C * 2 ^ n) :
    ∃ N, ∀ k, d (N + k) = 2 ^ k * d N := by
  have hm n := gap_multipliers (hstrict n) (hdiv n)
  have base n : 2 ^ n ≤ d n := by
    induction n with
    | zero => simpa only [pow_zero] using (show 1 ≤ d 0 from hpos 0)
    | succ n ih =>
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 ih).trans (hm n).1
  have propagate {c i : ℕ} (hi : c * 2 ^ i ≤ 2 * d i) (n : ℕ) (hin : i ≤ n) :
      c * 2 ^ n ≤ 2 * d n := by
    induction n, hin using Nat.le_induction with
    | base => exact hi
    | succ n _ ih =>
      rw [pow_succ, ← mul_assoc]
      have := (hm n).1
      omega
  suffices hs : ∃ N, ∀ n ≥ N, d (n + 1) = 2 * d n by
    obtain ⟨N, hN⟩ := hs
    refine ⟨N, fun k => ?_⟩
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, hN _ (by omega), ih, pow_succ']
      ac_rfl
  by_contra! h
  have large (c : ℕ) : ∃ i, c * 2 ^ i ≤ 2 * d i := by
    induction c with
    | zero => exact ⟨0, by simp⟩
    | succ c ih =>
      obtain ⟨i, hi⟩ := ih
      obtain ⟨n, hn, hne⟩ := h i
      have hj := (hm n).2.resolve_left hne
      have ht := propagate hi n hn
      have hp := base n
      refine ⟨n + 1, ?_⟩
      rw [pow_succ, ← mul_assoc, Nat.succ_mul]
      omega
  obtain ⟨C, hC⟩ := hsmall
  obtain ⟨i, hi⟩ := large (2 * C + 1)
  obtain ⟨n, hn, hbound⟩ := hC i
  have contra := propagate hi n hn
  rw [add_mul, one_mul, mul_assoc] at contra
  have hpow : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
  omega

private theorem eventually_constant {g : ℕ → ℕ}
    (h : ∀ n, g (n + 1) = g n ∨ (g n = 3 ∧ 3 < g (n + 1))) :
    ∃ N, ∀ k ≥ N, g k = g N := by
  by_cases hlarge : ∃ n, 3 < g n
  · obtain ⟨N, hN⟩ := hlarge
    refine ⟨N, fun k hk => ?_⟩
    induction k, hk using Nat.le_induction with
    | base => rfl
    | succ k _ ih =>
      rcases h k with he | ⟨he, _⟩ <;> omega
  · push Not at hlarge
    refine ⟨0, fun k _ => ?_⟩
    induction k with
    | zero => rfl
    | succ k ih =>
      rcases h k with he | ⟨_, he⟩
      · exact he.trans (ih (Nat.zero_le _))
      · exact False.elim ((hlarge _).not_gt he)

/-- A nonconstant endpoint lift exhibits three primes congruent to x, x+D,
and x+5D. When 3 does not divide D, one of those primes has to equal 3. -/
theorem three_dvd_of_doubling {d : ℕ} (hd : 3 < d) {a : ℕ → ℕ}
    (hlift : ∀ n, a (n + 2) = a n ∨ a (n + 2) = a n + 2 ^ n * d)
    (hrec : ∀ n, a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d])
    (hprime : ∀ n, (a n).Prime ∧ (a n + 2 ^ n * d).Prime) : 3 ∣ d := by
  by_contra hthree
  have move (n : ℕ) : a (n + 2) = a n ∨ (a n = 3 ∧ 3 < a (n + 2)) := by
    rcases hlift n with he | he
    · exact Or.inl he
    right
    let D := 2 ^ n * d
    have hD : 3 < D := lt_of_lt_of_le hd (Nat.le_mul_of_pos_left _ (pow_pos (by decide) _))
    have hnot : ¬ 3 ∣ D := by
      intro hh
      rcases Nat.prime_three.dvd_mul.mp hh with h | h
      · have := Nat.prime_three.dvd_of_dvd_pow h
        omega
      · exact hthree h
    have hp := (hprime n).1
    have hq : (a n + D).Prime := (hprime n).2
    have hr : (a n + 5 * D).Prime := by
      convert (hprime (n + 2)).2 using 1
      rw [he, pow_add]
      dsimp [D]
      ring
    have hnq : ¬ 3 ∣ a n + D := fun h => by
      have := (Nat.dvd_prime hq).mp h
      omega
    have hnr : ¬ 3 ∣ a n + 5 * D := fun h => by
      have := (Nat.dvd_prime hr).mp h
      omega
    have hap : 3 ∣ a n := by
      by_contra hn
      have h₁ : a n % 3 = 1 ∨ a n % 3 = 2 := by omega
      have h₂ : D % 3 = 1 ∨ D % 3 = 2 := by omega
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod] at hnq
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mul_mod] at hnr
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp [h₁, h₂] at hnq hnr
    have := (Nat.dvd_prime hp).mp hap
    change a (n + 2) = a n + D at he
    omega
  obtain ⟨i, hi⟩ := eventually_constant (g := fun n => a (2 * n))
    (fun n => by simpa [Nat.mul_add] using move (2 * n))
  obtain ⟨j, hj⟩ := eventually_constant (g := fun n => a (2 * n + 1))
    (fun n => by
      simpa only [show 2 * (n + 1) + 1 = 2 * n + 1 + 2 by omega] using move (2 * n + 1))
  let P := a (2 * i) * a (2 * j + 1)
  let n := i + j + P
  have hprod : a (2 * n) * a (2 * n + 1) = P :=
    congrArg₂ (· * ·) (hi n (by dsimp [n]; omega)) (hj n (by dsimp [n]; omega))
  have hcon := hrec (2 * n)
  rw [hprod] at hcon
  have hP : 1 < P := by
    have h₁ := (hprime (2 * i)).1.two_le
    have h₂ := (hprime (2 * j + 1)).1.two_le
    dsimp [P]
    nlinarith
  have hbound := Nat.le_of_dvd (show 0 < P - 1 by omega)
    ((Nat.modEq_iff_dvd' hP.le).mp hcon.symm)
  have hbig := (2 * n).lt_two_pow_self
  have hle : 2 ^ (2 * n) ≤ 2 ^ (2 * n) * d := Nat.le_mul_of_pos_right _ (by omega)
  dsimp [n] at hbig hle hbound
  omega

private theorem least_residues_eventually {d : ℕ} (hd : 0 < d) {a : ℕ → ℕ}
    (hlift : ∀ n, a (n + 2) = a n ∨ a (n + 2) = a n + 2 ^ n * d) :
    ∃ l, a l < 2 ^ l * d ∧ ∀ n ≥ l, a (n + 1) < 2 ^ n * d := by
  let C := 3 * (a 0 + a 1) + 1
  have bound n : 3 * a n ≤ C + 2 ^ n * d := by
    induction n using Nat.twoStepInduction with
    | zero => dsimp [C]; omega
    | one => dsimp [C]; omega
    | more n hn _ =>
      have hstep := hlift n
      rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide]
      have he : 2 ^ n * 4 * d = 4 * (2 ^ n * d) := by ring
      omega
  have hC : C < 2 ^ C * d := C.lt_two_pow_self.trans_le (Nat.le_mul_of_pos_right _ hd)
  refine ⟨C, by have := bound C; omega, ?_⟩
  intro n hn
  have hm : 2 ^ C * d ≤ 2 ^ n * d :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hn)
  have hb := bound (n + 1)
  rw [pow_succ', mul_assoc] at hb
  omega

/-- If the multiplier u is 1 modulo pr, the lifted inverse of p from modulus
m to um is divisible by the old inverse r. Its explicit value is
r(1+k(pr-1)), where u=1+kpr. -/
private theorem composite_inverse_lift {p r s m u : ℕ} (hp : 1 < p) (hr : 1 < r)
    (hrm : r < m) (hu : 1 < u) (hsm : s < u * m) (hs : s.Prime)
    (hpr : p * r ≡ 1 [MOD m]) (hps : p * s ≡ 1 [MOD u * m])
    (hupr : u ≡ 1 [MOD p * r]) : False := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hu.le).mp hupr.symm
  have he : u = 1 + p * r * k := by omega
  have hkpos : 0 < k := by
    by_contra! hz
    simp_all
  let t := p * r - 1
  have hprod : 1 < p * r := Nat.one_lt_mul_iff.mpr ⟨by omega, by omega, Or.inl hp⟩
  have ht : t + 1 = p * r := Nat.sub_add_cancel hprod.le
  let b := r * (1 + k * t)
  have hfactor : p * b = 1 + u * t := by
    dsimp [b]
    rw [← Nat.mul_assoc, ← ht, he, ← ht]
    ring
  have htdiv : m ∣ t := (Nat.modEq_iff_dvd' hprod.le).mp hpr.symm
  have hbmod : p * b ≡ 1 [MOD u * m] := by
    rw [hfactor, Nat.add_modEq_left_iff]
    exact Nat.mul_dvd_mul_left _ htdiv
  have hbu : b ≤ r * u := by
    apply Nat.mul_le_mul_left
    have := Nat.mul_le_mul_left k (show t ≤ p * r by omega)
    rw [Nat.mul_comm k (p * r)] at this
    omega
  have hbm : b < u * m := hbu.trans_lt (by
    rw [mul_comm u m]
    exact Nat.mul_lt_mul_of_pos_right hrm (by omega))
  have hbs : b = s := (same_inverse (by simpa [mul_comm] using hbmod)
    (by simpa [mul_comm] using hps)).eq_of_lt_of_lt hbm hsm
  have hrb : r < b := by
    have := Nat.mul_pos hkpos (show 0 < t by omega)
    calc
      r = r * 1 := by simp
      _ < b := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
  have hdiv : r ∣ s := hbs ▸ dvd_mul_right _ (1 + k * t)
  have := (Nat.dvd_prime hs).mp hdiv
  omega

/-- Euler's theorem supplies an explicit later index at which the smaller
prime on the same parity must have changed. -/
theorem parity_grows {d : ℕ} (heven : 2 ∣ d) {a : ℕ → ℕ}
    (hlift : ∀ n, a (n + 2) = a n ∨ a (n + 2) = a n + 2 ^ n * d)
    (hrec : ∀ n, a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d])
    (hsmall : ∀ n, a (n + 1) < 2 ^ n * d) (hprime : ∀ n, (a n).Prime) (n : ℕ) :
    ∃ k, a n < a (n + 2 * k) := by
  let p := a n
  let r := a (n + 1)
  let m := 2 ^ n * d
  let k := (p * r).totient
  let u := 2 ^ (2 * k)
  have hp : 1 < p := (hprime n).one_lt
  have hr : 1 < r := (hprime (n + 1)).one_lt
  have hk : 0 < k := Nat.totient_pos.mpr (Nat.mul_pos (by omega) (by omega))
  have hu : 1 < u := Nat.one_lt_two_pow (by omega)
  have hupr : u ≡ 1 [MOD p * r] := by
    have hm : 2 ∣ m := dvd_mul_of_dvd_right heven _
    have hodd : p * r ≡ 1 [MOD 2] := (hrec n).of_dvd hm
    have hcop : Nat.Coprime 2 (p * r) := Nat.coprime_two_left.mpr (by
      rw [Nat.odd_iff]
      exact hodd)
    dsimp only [u]
    rw [mul_comm 2 k, pow_mul]
    simpa [k] using (Nat.ModEq.pow_totient hcop).pow 2
  have hmono j : a n ≤ a (n + 2 * j) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc]
      rcases hlift (n + 2 * j) with h | h <;> omega
  refine ⟨k, lt_of_le_of_ne (hmono k) ?_⟩
  intro hsame
  have hmod : 2 ^ (n + 2 * k) * d = u * m := by dsimp [u, m]; rw [pow_add]; ring
  apply composite_inverse_lift hp hr (hsmall n) hu (s := a ((n + 2 * k) + 1))
    (hmod ▸ hsmall (n + 2 * k)) (hprime _) (hrec n) _ hupr
  simpa only [hmod, ← hsame] using hrec (n + 2 * k)

private theorem exclude_doubling (hlifts : H2) {d : ℕ} (hd : 3 < d) (heven : 2 ∣ d)
    {a : ℕ → ℕ} (hlift : ∀ n, a (n + 2) = a n ∨ a (n + 2) = a n + 2 ^ n * d)
    (hrec : ∀ n, a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d])
    (ht : ∀ n, (a n).Prime ∧ (a n + 2 ^ n * d).Prime ∧ ¬ (a (n + 1) + 2 ^ n * d).Prime) :
    False := by
  have hthree := three_dvd_of_doubling hd hlift hrec (fun n => ⟨(ht n).1, (ht n).2.1⟩)
  obtain ⟨l, hl, hs⟩ := least_residues_eventually (by omega : 0 < d) hlift
  let D := 2 ^ l * d
  let b (n : ℕ) := a (l + n)
  have hpos : 0 < D := Nat.mul_pos (pow_pos (by decide) _) (by omega)
  have h₆ : 6 ∣ D := dvd_mul_of_dvd_right (by omega : 6 ∣ d) _
  have moduli n : 2 ^ (l + n) * d = 2 ^ n * D := by dsimp [D]; rw [pow_add]; ring
  have bounds n : b (n + 1) < 2 ^ n * D := by
    simpa only [b, ← Nat.add_assoc, moduli] using hs (l + n) (by omega)
  have inverses n : b n * b (n + 1) ≡ 1 [MOD 2 ^ n * D] := by
    simpa only [b, ← Nat.add_assoc, moduli] using hrec (l + n)
  have lifts n : b (n + 2) = b n ∨ b (n + 2) = b n + 2 ^ n * D := by
    simpa only [b, ← Nat.add_assoc, moduli] using hlift (l + n)
  apply hlifts D hpos h₆ b (by simpa [b, D] using hl) (fun n => ⟨bounds n, inverses n⟩)
    (parity_grows ((by decide : 2 ∣ 6).trans h₆) lifts inverses bounds (fun n => (ht _).1))
  intro n
  simpa only [b, ← Nat.add_assoc, moduli] using ht (l + n)

private theorem image_repeats (hgrowth : H1) (hlifts : H2) {p q : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    ∃ i j : ℕ, i < j ∧ f^[i] (f (p, q)) = f^[j] (f (p, q)) := by
  let x (n : ℕ) := f^[n] (f (p, q))
  let d (n : ℕ) := (x n).2 - (x n).1
  have sx (n : ℕ) : x (n + 1) = f (x n) := Function.iterate_succ_apply' _ _ _
  have good n : (x n).1.Prime ∧ (x n).2.Prime ∧ (x n).1 < (x n).2 := by
    induction n with
    | zero =>
      obtain ⟨ha, hb, hab, _⟩ := step hp hq hlt
      exact ⟨ha, hb, hab⟩
    | succ n ih =>
      obtain ⟨ha, hb, hab, _⟩ := step ih.1 ih.2.1 ih.2.2
      rw [sx]
      exact ⟨ha, hb, hab⟩
  have canonical n : ∀ z : ℕ, z.Prime → z ≡ (x n).1 [MOD d n] → (x n).1 ≤ z := by
    cases n with
    | zero => exact (refinement hp hq hlt).2
    | succ n =>
      simpa only [d, sx] using (refinement (good n).1 (good n).2.1 (good n).2.2).2
  have divs n : d n ∣ d (n + 1) := by
    simpa only [d, sx] using (refinement (good n).1 (good n).2.1 (good n).2.2).1
  have invs n : (x n).1 * (x (n + 1)).1 ≡ 1 [MOD d n] := by
    simpa only [d, sx, mul_comm] using (step (good n).1 (good n).2.1 (good n).2.2).2.2.2.1
  have rules n :
      (d (n + 1) = d n → x (n + 2) = x n) ∧
      (d (n + 1) = 2 * d n → (x (n + 2)).1 = (x n).1 ∨ (x (n + 2)).1 = (x n).2) ∧
      (d n < d (n + 1) → ¬ ((x (n + 1)).1 + d n).Prime) := by
    simpa only [d, show n + 2 = (n + 1) + 1 by rfl, sx, Prod.mk.eta] using
      local_rules (good n).1 (good n).2.1 (good n).2.2 (canonical n)
  change ∃ i j, i < j ∧ x i = x j
  by_contra noRepeat
  have pos n : 0 < d n := Nat.sub_pos_of_lt (good n).2.2
  have strict n : d n < d (n + 1) := by
    refine lt_of_le_of_ne (Nat.le_of_dvd (pos _) (divs n)) ?_
    exact fun he => noRepeat ⟨n, n + 2, by omega, ((rules n).1 he.symm).symm⟩
  have small : ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N, d n ≤ C * 2 ^ n :=
    hgrowth _ _ (good 0).1 (good 0).2.1 (good 0).2.2
  obtain ⟨N, hN⟩ := doubling_tail pos strict divs small
  let L := N + 3
  let D := d L
  let a (n : ℕ) := (x (L + n)).1
  have hD : D = 8 * d N := by simpa [D, L] using hN 3
  have hgap n : d (L + n) = 2 ^ n * D := by
    dsimp only [L]
    rw [Nat.add_assoc, hN, pow_add, hD]
    ring
  have endpt n : (x n).1 + d n = (x n).2 := Nat.add_sub_of_le (good n).2.2.le
  have lift n : a (n + 2) = a n ∨ a (n + 2) = a n + 2 ^ n * D := by
    have hdouble : d ((L + n) + 1) = 2 * d (L + n) := by
      rw [Nat.add_assoc, hgap, hgap, pow_succ']
      ac_rfl
    have h := (rules (L + n)).2.1 hdouble
    simpa only [a, ← Nat.add_assoc, ← hgap, endpt] using h
  have recips n : a n * a (n + 1) ≡ 1 [MOD 2 ^ n * D] := by
    simpa only [a, ← Nat.add_assoc, ← hgap] using invs (L + n)
  have tests n : (a n).Prime ∧ (a n + 2 ^ n * D).Prime ∧ ¬ (a (n + 1) + 2 ^ n * D).Prime := by
    simpa only [a, ← Nat.add_assoc, ← hgap, endpt] using
      And.intro (good (L + n)).1
        (And.intro (good (L + n)).2.1 ((rules (L + n)).2.2 (strict (L + n))))
  exact exclude_doubling hlifts (by have := pos N; omega : 3 < D) (by omega) lift recips tests

private theorem swap (p q : ℕ) : f (p, q) = f (q, p) := by
  have comm (a b : ℕ) : A a b ⊆ A b a := by
    rintro s ⟨m, n, h, rfl⟩
    exact ⟨n, m, by rwa [add_comm], add_comm ..⟩
  have he := Set.Subset.antisymm (comm p q) (comm q p)
  simp only [f, first, second, he]

theorem main : H1 → H2 → type_of% @OMA.S_mo_139058.main := by
  intro hgrowth hlifts p q hp hq hpq
  have h : ∃ i j : ℕ, i < j ∧ f^[i] (f (p, q)) = f^[j] (f (p, q)) := by
    rcases lt_or_gt_of_ne hpq with h | h
    · exact image_repeats hgrowth hlifts hp hq h
    · rw [swap p q]
      exact image_repeats hgrowth hlifts hq hp h
  obtain ⟨i, j, hij, he⟩ := h
  exact ⟨i + 1, j + 1, by omega, by simpa only [Function.iterate_succ_apply] using he⟩

/-- The three tests in a reciprocal class determine the actual next pair. -/
theorem prime_triple_step {p r d : ℕ} (hd : 0 < d) (hp : p.Prime) (hq : (p + d).Prime)
    (hr : r.Prime) (hmid : ¬ (r + d).Prime) (hs : (r + 2 * d).Prime)
    (hrd : r < d) (hinv : p * r ≡ 1 [MOD d]) : f (p, p + d) = (r, r + 2 * d) := by
  let y := f (p, p + d)
  have hpq : p < p + d := Nat.lt_add_of_pos_right hd
  obtain ⟨_, hv, hlt, hu, _, hlo, hhi⟩ := step hp hq hpq
  obtain ⟨hdiv, _⟩ := refinement hp hq hpq
  have hgap : p + d - p = d := by omega
  rw [hgap] at hu hlo hhi hdiv
  have hrp : r * p ≡ 1 [MOD d] := by simpa [mul_comm] using hinv
  have hfst : y.1 = r := (same_inverse hu hrp).eq_of_lt_of_lt ((hlo r hr hrp).trans_lt hrd) hrd
  have hclass : r + 2 * d ≡ r [MOD d] := Nat.add_modEq_left_iff.mpr (dvd_mul_left _ _)
  have hub : y.2 ≤ r + 2 * d := hhi _ hs ((hclass.mul_right p).trans hrp)
    (by change y.1 < r + 2 * d; omega)
  change y.1 < y.2 at hlt
  change d ∣ y.2 - y.1 at hdiv
  have hle := Nat.le_of_dvd (Nat.sub_pos_of_lt hlt) hdiv
  have hne : d ≠ y.2 - y.1 := by
    intro he
    have hval : y.2 = r + d := by omega
    exact hmid (hval ▸ hv)
  have hdbl := (gap_multipliers (lt_of_le_of_ne hle hne) hdiv).1
  exact Prod.ext hfst (by change y.2 = r + 2 * d; omega)

/-- A reciprocal sequence passing every primality test is an orbit with
strictly doubling gaps. -/
theorem iterates_of_prime_triples {d : ℕ} (hd : 0 < d) {a : ℕ → ℕ}
    (hr : ∀ n, a (n + 1) < 2 ^ n * d ∧ a n * a (n + 1) ≡ 1 [MOD 2 ^ n * d])
    (ht : ∀ n, (a n).Prime ∧ (a n + 2 ^ n * d).Prime ∧ ¬ (a (n + 1) + 2 ^ n * d).Prime)
    (n : ℕ) : f^[n] (a 0, a 0 + d) = (a n, a n + 2 ^ n * d) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ', mul_assoc]
    apply prime_triple_step (Nat.mul_pos (pow_pos (by decide) _) hd) (ht n).1 (ht n).2.1
      (ht (n + 1)).1 (ht n).2.2 _ (hr n).1 (hr n).2
    simpa only [pow_succ', mul_assoc] using (ht (n + 1)).2.1

/-- Both conditions in the reduction are necessary for universal repetition. -/
theorem necessary (h : type_of% @OMA.S_mo_139058.main) : H1 ∧ H2 := by
  constructor
  · intro p q hp hq hpq
    obtain ⟨i, j, hij, he⟩ := h p q hp hq hpq.ne
    let x := (p, q)
    have hper : Function.IsPeriodicPt f (j - i) (f^[i] x) := by
      change f^[j - i] (f^[i] x) = f^[i] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel hij.le]
      exact he.symm
    refine ⟨(f^[i] x).2 - (f^[i] x).1, fun N => ?_⟩
    let n := N * (j - i) + i
    have hN : N ≤ N * (j - i) := Nat.le_mul_of_pos_right _ (by omega)
    have hn : f^[n] (p, q) = f^[i] x := by
      rw [show n = N * (j - i) + i by rfl, Function.iterate_add_apply]
      exact (hper.const_mul N).eq
    exact ⟨n, by dsimp [n]; omega, by rw [hn]; exact Nat.le_mul_of_pos_right _ (pow_pos (by decide) _)⟩
  · intro d hd _ a _ hr _ ht
    obtain ⟨i, j, hij, he⟩ := h (a 0) (a 0 + d) (ht 0).1 (by simpa using (ht 0).2.1) (by omega)
    rw [iterates_of_prime_triples hd hr ht i, iterates_of_prime_triples hd hr ht j] at he
    have hf := congrArg Prod.fst he
    have hs := congrArg Prod.snd he
    change a i = a j at hf
    change a i + 2 ^ i * d = a j + 2 ^ j * d at hs
    have hlt := Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) hij) hd
    omega

end OMA.R_mo_139058_R2
