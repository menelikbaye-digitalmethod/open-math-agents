import OMAStatements.S_oeis_a347770

/-!
# A347770: an aliquot cycle of mixed parity needs an odd square and an even square or twice a square

Source: https://oeis.org/A347770

Let `s(m) = sigma(m) - m` be the sum of the proper divisors of `m`. The conjecture says that the
members of an aliquot cycle (perfect, amicable or sociable numbers) all have the same parity.

This file proves the classical parity theorem for `sigma` and uses it to pin down the only way a
cycle could change parity.

* **Divisor pairing.** For `m > 0` that is not a perfect square, `d ↦ m / d` is an involution of
  the divisors of `m` without fixed points. If `m` is odd, every divisor is odd, so the divisors
  cancel in pairs modulo `2` and `sigma(m)` is even (`sigma_even`). For an odd square `m = r ^ 2`
  the pairing has the single fixed point `r`, so `sigma(m)` is odd (`sigma_odd_of_odd_sq`).
* **Odd part.** The odd divisors of `2 ^ a * u` (`u` odd) are the divisors of `u`
  (`odd_divisors`), so `sigma(2 ^ a * u) ≡ sigma(u) (mod 2)` (`sigma_cast`).
* **Parity theorem.** Together: for `e > 0`, `sigma(e)` is odd if and only if `e` is a perfect
  square or twice a perfect square (`sigma_odd_iff`).
* **Leaving the odd numbers.** `s(m) = sigma(m) - m`, so an odd `m` has an even successor exactly
  when `m` is a square (`s_odd`, `s_even_of_odd_sq`).
* **Coming back.** An even `e > 0` has an odd successor only if `e` is a square or twice a square
  (`even_form`).
* **Absorption.** On a cycle with no odd square, *odd* is an absorbing state (`odd_forward`); every
  member of a cycle is reached from every other member, so the parity is constant
  (`parity_const`). On a cycle through an odd square `x`, the successor of `x` is even and the
  cycle returns to the odd number `x`, so some even member has an odd successor (`exists_turn`).

So a cycle of mixed parity contains an odd square and an even number that is a square or twice a
square. The hypotheses say that this does not happen, split by the length of the cycle:

* `H1`: there is no amicable pair `(m, s(m))` in which `m` is an odd square and `s(m)` is a square
  or twice a square. This is the classical open question whether an amicable pair of opposite
  parity exists, in the sharp form given by the parity theorem.
* `H2`: a longer cycle (sociable numbers of order at least `3`) through an odd square has no even
  member that is a square or twice a square.

The reduction loses nothing: the conjecture implies both hypotheses (`sharp`), because an odd
square on a cycle is itself a change of parity.
-/

namespace OMA.R_oeis_a347770_R1

def H1 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m →
    (IsSquare (OMA.S_oeis_a347770.s m) ∨ ∃ q : ℕ, OMA.S_oeis_a347770.s m = 2 * q ^ 2) →
    OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s m) ≠ m

def H2 : Prop :=
  ∀ n k j : ℕ, 1 ≤ k → OMA.S_oeis_a347770.s^[k] n = n →
    OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s n) ≠ n → Odd n → IsSquare n →
    Even (OMA.S_oeis_a347770.s^[j] n) →
    ¬ (IsSquare (OMA.S_oeis_a347770.s^[j] n) ∨ ∃ q : ℕ, OMA.S_oeis_a347770.s^[j] n = 2 * q ^ 2)

/-- A divisor of an odd number has residue `1` in `ZMod 2`. -/
theorem cast_divisor {m d : ℕ} (hm : Odd m) (hd : d ∈ m.divisors) : (d : ZMod 2) = 1 := by
  have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
  exact ZMod.natCast_eq_one_iff_odd.mpr (Odd.of_dvd_nat hm hdvd)

/-- Divisor pairing: an odd number that is not a perfect square has an even sum of divisors. -/
theorem sigma_even {m : ℕ} (hm : Odd m) (hsq : ¬ IsSquare m) : Even (∑ d ∈ m.divisors, d) := by
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hsq ⟨0, rfl⟩
  have key : ∑ d ∈ m.divisors, ((d : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ ?_ ?_
    · intro d hd
      have hd' : m / d ∈ m.divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
      rw [cast_divisor hm hd, cast_divisor hm hd']
      decide
    · intro d hd _ heq
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      apply hsq
      refine ⟨d, ?_⟩
      have h1 : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have heq' : m / d = d := heq
      rw [heq'] at h1
      exact h1.symm
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm0⟩
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hm0
  have key' : ((∑ d ∈ m.divisors, d : ℕ) : ZMod 2) = 0 := by
    rw [Nat.cast_sum]
    exact key
  exact ZMod.natCast_eq_zero_iff_even.mp key'

/-- `sigma(m) = s(m) + m`. -/
theorem sigma_eq (m : ℕ) : ∑ d ∈ m.divisors, d = OMA.S_oeis_a347770.s m + m :=
  Nat.sum_divisors_eq_sum_properDivisors_add_self

/-- An odd number that is not a perfect square has an odd sum of proper divisors. -/
theorem s_odd {m : ℕ} (hm : Odd m) (hsq : ¬ IsSquare m) : Odd (OMA.S_oeis_a347770.s m) := by
  have h := sigma_even hm hsq
  rw [sigma_eq] at h
  rcases Nat.even_or_odd (OMA.S_oeis_a347770.s m) with he | ho
  · exact absurd h (Nat.not_even_iff_odd.mpr (he.add_odd hm))
  · exact ho

/-- Sharpness: an odd perfect square has an odd sum of divisors (the pairing fixes the root). -/
theorem sigma_odd_of_odd_sq {m : ℕ} (hm : Odd m) (hsq : IsSquare m) :
    Odd (∑ d ∈ m.divisors, d) := by
  obtain ⟨r, hr⟩ := hsq
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact absurd hm (by decide)
  have hr0 : r ≠ 0 := by
    rintro rfl
    exact hm0 (by simpa using hr)
  have hrm : r ∈ m.divisors := Nat.mem_divisors.mpr ⟨⟨r, hr⟩, hm0⟩
  have hdiv : ∀ d ∈ m.divisors.erase r, m / d ∈ m.divisors.erase r := by
    intro d hd
    have hd' : d ∈ m.divisors := Finset.mem_of_mem_erase hd
    have hdvd : d ∣ m := Nat.dvd_of_mem_divisors hd'
    refine Finset.mem_erase.mpr ⟨?_, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0⟩⟩
    intro heq
    have h1 : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    rw [heq, hr] at h1
    exact (Finset.mem_erase.mp hd).1 (Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hr0) h1)
  have key : ∑ d ∈ m.divisors.erase r, ((d : ℕ) : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun d _ => m / d) ?_ ?_ hdiv ?_
    · intro d hd
      rw [cast_divisor hm (Finset.mem_of_mem_erase hd),
        cast_divisor hm (Finset.mem_of_mem_erase (hdiv d hd))]
      decide
    · intro d hd _ heq
      have hdvd : d ∣ m := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)
      have h1 : d * (m / d) = m := Nat.mul_div_cancel' hdvd
      have heq' : m / d = d := heq
      rw [heq', hr] at h1
      exact (Finset.mem_erase.mp hd).1 (Nat.mul_self_inj.mp h1)
    · intro d hd
      exact Nat.div_div_self (Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase hd)) hm0
  have key' : ((∑ d ∈ m.divisors, d : ℕ) : ZMod 2) = 1 := by
    rw [Nat.cast_sum, ← Finset.add_sum_erase _ _ hrm, key, add_zero]
    exact cast_divisor hm hrm
  exact ZMod.natCast_eq_one_iff_odd.mp key'

/-- Sharpness: an odd perfect square has an even sum of proper divisors. -/
theorem s_even_of_odd_sq {m : ℕ} (hm : Odd m) (hsq : IsSquare m) :
    Even (OMA.S_oeis_a347770.s m) := by
  have h := sigma_odd_of_odd_sq hm hsq
  rw [sigma_eq] at h
  rcases Nat.even_or_odd (OMA.S_oeis_a347770.s m) with he | ho
  · exact he
  · exact absurd h (Nat.not_odd_iff_even.mpr (ho.add_odd hm))

/-- The odd divisors of `2 ^ a * u`, with `u` odd, are the divisors of `u`. -/
theorem odd_divisors (a : ℕ) {u : ℕ} (hu : Odd u) :
    (2 ^ a * u).divisors.filter (fun d => Odd d) = u.divisors := by
  have hu0 : u ≠ 0 := by
    rintro rfl
    exact absurd hu (by decide)
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, _⟩, hodd⟩
    have hcop : Nat.Coprime d (2 ^ a) := Nat.Coprime.pow_right a (Nat.coprime_two_right.mpr hodd)
    exact ⟨hcop.dvd_of_dvd_mul_left hd, hu0⟩
  · rintro ⟨hd, _⟩
    exact ⟨⟨Dvd.dvd.mul_left hd (2 ^ a), Nat.mul_ne_zero (pow_ne_zero a (by decide)) hu0⟩,
      Odd.of_dvd_nat hu hd⟩

/-- Modulo `2`, the sum of divisors only sees the odd part. -/
theorem sigma_cast (a : ℕ) {u : ℕ} (hu : Odd u) :
    ((∑ d ∈ (2 ^ a * u).divisors, d : ℕ) : ZMod 2) = ((∑ d ∈ u.divisors, d : ℕ) : ZMod 2) := by
  rw [Nat.cast_sum, Nat.cast_sum, ← odd_divisors a hu, Finset.sum_filter]
  refine Finset.sum_congr rfl ?_
  intro d _
  by_cases hd : Odd d
  · rw [if_pos hd]
  · rw [if_neg hd]
    exact ZMod.natCast_eq_zero_iff_even.mpr (Nat.not_odd_iff_even.mp hd)

/-- If the sum of divisors of `e > 0` is odd, then `e` is a square or twice a square. -/
theorem form_of_sigma_odd {e : ℕ} (he : e ≠ 0) (hodd : Odd (∑ d ∈ e.divisors, d)) :
    IsSquare e ∨ ∃ q : ℕ, e = 2 * q ^ 2 := by
  obtain ⟨a, u, hu, rfl⟩ := Nat.exists_eq_two_pow_mul_odd he
  have hsu : Odd (∑ d ∈ u.divisors, d) := by
    have h1 := ZMod.natCast_eq_one_iff_odd.mpr hodd
    rw [sigma_cast a hu] at h1
    exact ZMod.natCast_eq_one_iff_odd.mp h1
  have husq : IsSquare u := by
    by_contra hns
    exact Nat.not_even_iff_odd.mpr hsu (sigma_even hu hns)
  obtain ⟨r, rfl⟩ := husq
  rcases Nat.even_or_odd a with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · left
    exact ⟨2 ^ b * r, by ring⟩
  · right
    exact ⟨2 ^ b * r, by ring⟩

/-- A square or twice a square has an odd sum of divisors. -/
theorem sigma_odd_of_form {e : ℕ} (he : e ≠ 0) (h : IsSquare e ∨ ∃ q : ℕ, e = 2 * q ^ 2) :
    Odd (∑ d ∈ e.divisors, d) := by
  have aux : ∀ a r : ℕ, Odd r → Odd (∑ d ∈ (2 ^ a * (r * r)).divisors, d) := by
    intro a r hr
    have hrr : Odd (r * r) := hr.mul hr
    apply ZMod.natCast_eq_one_iff_odd.mp
    rw [sigma_cast a hrr]
    exact ZMod.natCast_eq_one_iff_odd.mpr (sigma_odd_of_odd_sq hrr ⟨r, rfl⟩)
  rcases h with ⟨x, rfl⟩ | ⟨q, rfl⟩
  · have hx : x ≠ 0 := by
      rintro rfl
      exact he rfl
    obtain ⟨b, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hx
    have hre : 2 ^ b * r * (2 ^ b * r) = 2 ^ (2 * b) * (r * r) := by ring
    rw [hre]
    exact aux _ r hr
  · have hq : q ≠ 0 := by
      rintro rfl
      exact he rfl
    obtain ⟨b, r, hr, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hq
    have hre : 2 * (2 ^ b * r) ^ 2 = 2 ^ (2 * b + 1) * (r * r) := by ring
    rw [hre]
    exact aux _ r hr

/-- The parity theorem: for `e > 0`, the sum of divisors of `e` is odd exactly when `e` is a
square or twice a square. -/
theorem sigma_odd_iff {e : ℕ} (he : e ≠ 0) :
    Odd (∑ d ∈ e.divisors, d) ↔ (IsSquare e ∨ ∃ q : ℕ, e = 2 * q ^ 2) :=
  ⟨form_of_sigma_odd he, sigma_odd_of_form he⟩

/-- An even positive number with an odd sum of proper divisors is a square or twice a square. -/
theorem even_form {e : ℕ} (he : 0 < e) (hev : Even e) (hs : Odd (OMA.S_oeis_a347770.s e)) :
    IsSquare e ∨ ∃ q : ℕ, e = 2 * q ^ 2 := by
  refine form_of_sigma_odd (Nat.pos_iff_ne_zero.mp he) ?_
  rw [sigma_eq]
  exact hs.add_even hev

/-- On a cycle through an odd number with an even successor, some even member has an odd
successor. -/
theorem exists_turn {x k : ℕ} (hk1 : 1 ≤ k) (hk : OMA.S_oeis_a347770.s^[k] x = x) (hx : Odd x)
    (h1 : Even (OMA.S_oeis_a347770.s x)) :
    ∃ j : ℕ, Even (OMA.S_oeis_a347770.s^[j] x) ∧ Odd (OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s^[j] x)) := by
  by_contra hcon
  have hall : ∀ j : ℕ, Even (OMA.S_oeis_a347770.s^[j + 1] x) := by
    intro j
    induction j with
    | zero =>
      rw [Nat.zero_add, Function.iterate_one]
      exact h1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases Nat.even_or_odd (OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s^[j + 1] x)) with he | ho
      · exact he
      · exact absurd ⟨j + 1, ih, ho⟩ hcon
  have h := hall (k - 1)
  rw [Nat.sub_add_cancel hk1, hk] at h
  exact Nat.not_even_iff_odd.mpr hx h

theorem s_zero : OMA.S_oeis_a347770.s 0 = 0 := by
  simp [OMA.S_oeis_a347770.s]

theorem iterate_s_zero (j : ℕ) : OMA.S_oeis_a347770.s^[j] 0 = 0 :=
  Function.iterate_fixed s_zero j

/-- Going `k * i` steps around a cycle of length `k` returns to the start. -/
theorem cycle_mul {n k : ℕ} (hk : OMA.S_oeis_a347770.s^[k] n = n) (i : ℕ) :
    OMA.S_oeis_a347770.s^[k * i] n = n := by
  have h : Function.IsPeriodicPt OMA.S_oeis_a347770.s k n := hk
  exact h.mul_const i

/-- Every member of a cycle lies on a cycle of the same length. -/
theorem cycle_member {n k : ℕ} (hk : OMA.S_oeis_a347770.s^[k] n = n) (i : ℕ) :
    OMA.S_oeis_a347770.s^[k] (OMA.S_oeis_a347770.s^[i] n) = OMA.S_oeis_a347770.s^[i] n := by
  have h : Function.IsPeriodicPt OMA.S_oeis_a347770.s k n := hk
  exact h.apply_iterate i

/-- From member `i` one returns to the start after `k * i - i` further steps. -/
theorem cycle_return {n k : ℕ} (hk1 : 1 ≤ k) (hk : OMA.S_oeis_a347770.s^[k] n = n) (i : ℕ) :
    OMA.S_oeis_a347770.s^[k * i - i] (OMA.S_oeis_a347770.s^[i] n) = n := by
  have hle : i ≤ k * i := Nat.le_mul_of_pos_left i hk1
  rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle]
  exact cycle_mul hk i

/-- The members of a cycle through a positive number are positive. -/
theorem cycle_pos {n k : ℕ} (hn : 0 < n) (hk1 : 1 ≤ k) (hk : OMA.S_oeis_a347770.s^[k] n = n)
    (i : ℕ) : 0 < OMA.S_oeis_a347770.s^[i] n := by
  rcases Nat.eq_zero_or_pos (OMA.S_oeis_a347770.s^[i] n) with h0 | hpos
  · have h := cycle_return hk1 hk i
    rw [h0, iterate_s_zero] at h
    omega
  · exact hpos

/-- Absorption: if no member of the orbit is an odd square, an odd member is followed by odd
members only. -/
theorem odd_forward {x : ℕ}
    (hns : ∀ j : ℕ, ¬ (Odd (OMA.S_oeis_a347770.s^[j] x) ∧ IsSquare (OMA.S_oeis_a347770.s^[j] x)))
    (hx : Odd x) : ∀ j : ℕ, Odd (OMA.S_oeis_a347770.s^[j] x) := by
  intro j
  induction j with
  | zero => exact hx
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact s_odd ih (fun hsq => hns j ⟨ih, hsq⟩)

/-- A cycle through a positive number with no odd square among its members has constant
parity. -/
theorem parity_const {n k : ℕ} (hk1 : 1 ≤ k) (hk : OMA.S_oeis_a347770.s^[k] n = n)
    (hns : ∀ j : ℕ, ¬ (Odd (OMA.S_oeis_a347770.s^[j] n) ∧ IsSquare (OMA.S_oeis_a347770.s^[j] n)))
    (i : ℕ) : OMA.S_oeis_a347770.s^[i] n % 2 = n % 2 := by
  rcases Nat.even_or_odd n with hev | hodd
  · rcases Nat.even_or_odd (OMA.S_oeis_a347770.s^[i] n) with hie | hio
    · rw [Nat.even_iff.mp hie, Nat.even_iff.mp hev]
    · exfalso
      have hns' : ∀ j : ℕ, ¬ (Odd (OMA.S_oeis_a347770.s^[j] (OMA.S_oeis_a347770.s^[i] n)) ∧
          IsSquare (OMA.S_oeis_a347770.s^[j] (OMA.S_oeis_a347770.s^[i] n))) := by
        intro j
        rw [← Function.iterate_add_apply]
        exact hns (j + i)
      have h := odd_forward hns' hio (k * i - i)
      rw [cycle_return hk1 hk i] at h
      exact Nat.not_even_iff_odd.mpr h hev
  · rw [Nat.odd_iff.mp (odd_forward hns hodd i), Nat.odd_iff.mp hodd]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a347770.main := by
  intro h1 h2 n k hn hk1 hk i
  refine parity_const hk1 hk ?_ i
  rintro j ⟨hodd, hsq⟩
  have hpos := cycle_pos hn hk1 hk j
  have hcyc := cycle_member hk j
  have hev := s_even_of_odd_sq hodd hsq
  by_cases h : OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s^[j] n)) = OMA.S_oeis_a347770.s^[j] n
  · have hpos1 := cycle_pos hn hk1 hk (j + 1)
    rw [Function.iterate_succ_apply'] at hpos1
    have hs : Odd (OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s (OMA.S_oeis_a347770.s^[j] n))) := by
      rw [h]
      exact hodd
    exact h1 _ hodd hsq (even_form hpos1 hev hs) h
  · obtain ⟨t, hte, hto⟩ := exists_turn hk1 hcyc hodd hev
    have hpost := cycle_pos hpos hk1 hcyc t
    exact h2 _ k t hk1 hcyc h hodd hsq hte (even_form hpost hte hto)

/-- The reduction loses nothing: constant parity on every aliquot cycle keeps odd squares off
every cycle, which gives both hypotheses. -/
theorem sharp
    (hmain : ∀ n k : ℕ, 0 < n → 1 ≤ k → OMA.S_oeis_a347770.s^[k] n = n →
      ∀ i : ℕ, OMA.S_oeis_a347770.s^[i] n % 2 = n % 2) : H1 ∧ H2 := by
  have hall : ∀ n k : ℕ, 1 ≤ k → OMA.S_oeis_a347770.s^[k] n = n → Odd n → IsSquare n → False := by
    intro n k hk1 hk hodd hsq
    have h := hmain n k hodd.pos hk1 hk 1
    rw [Function.iterate_one, Nat.even_iff.mp (s_even_of_odd_sq hodd hsq),
      Nat.odd_iff.mp hodd] at h
    exact absurd h (by decide)
  refine ⟨?_, ?_⟩
  · intro m hodd hsq _ h
    exact hall m 2 (by decide) h hodd hsq
  · intro n k j hk1 hk _ hodd hsq _ _
    exact hall n k hk1 hk hodd hsq

end OMA.R_oeis_a347770_R1
