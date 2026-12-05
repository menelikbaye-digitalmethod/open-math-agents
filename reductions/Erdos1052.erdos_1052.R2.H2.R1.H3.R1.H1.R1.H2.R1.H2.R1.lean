import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1

/-!
# Exact reconstruction of a marked non-Mersenne shifted prime

Remove the marked prime p and write U for the remaining simple primes. Set
C = q^j times the product of U, B = the product of odd parts of r+1 over U,
and s = k-1 plus the sum of their dyadic valuations. The odd part u of p+1
has the form q^e times the product of a subset D of U. Its complementary
divisor is w = C/u.

The balance and its inverse are equivalent to the single odd-part check
C = 2^s B + oddpart(B+w). It determines b = v₂(B+w), p = 2^b u - 1 and
a = s+b, so the children need only the unmarked U, the finite exponent e,
and, in the second case, a nonempty child subset D. The theorem parent_iff
also proves the converse implication for the full two-child reduction.

The parent balance, dyadic conservation and odd-divisor closure are from
tsik2011-dev's #54559. The successor closure used in the converse is
reproduced here because the corresponding parent lemma is private.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

open Finset

private theorem odd_tail {x b d : ℕ} (pos : 0 < d) (odd : Odd d) (eq : x = 2 ^ b * d) :
    x.factorization 2 = b ∧ ordCompl[2] x = d := by
  have nd : ¬ 2 ∣ d := by rw [Nat.odd_iff] at odd; omega
  have val : x.factorization 2 = b := by
    rw [eq, Nat.factorization_mul (pow_ne_zero _ (by decide)) pos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd nd, add_zero]
  have h := Nat.ordProj_mul_ordCompl_eq_self x 2
  change 2 ^ x.factorization 2 * ordCompl[2] x = x at h
  rw [val] at h
  refine ⟨val, ?_⟩
  rw [val]
  exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos b) (h.trans eq)

/-- A single stripped balance is equivalent to a divisor test and two
explicit conditions on the odd cofactor. -/
theorem insertion_iff {s b B C u p : ℕ} (sp : 0 < s) (Bp : 0 < B) (Co : Odd C) (up : 0 < u)
    (form : p + 1 = 2 ^ b * u) :
    (2 ^ (s + b) + 1) * B * u = C * p ↔
      u ∣ C ∧ b = (B + C / u).factorization 2 ∧ C = 2 ^ s * B + ordCompl[2] (B + C / u) := by
  constructor
  · intro bal
    have dv : u ∣ C := by
      have d1 : u ∣ C * (p + 1) := by rw [form]; exact dvd_mul_of_dvd_right (dvd_mul_left _ _) C
      have d2 : u ∣ C * p := by rw [← bal]; exact dvd_mul_left _ _
      have sub := Nat.dvd_sub d1 d2
      simpa [mul_add] using sub
    let w := C / u
    have cw : u * w = C := Nat.mul_div_cancel' dv
    have small : (2 ^ (s + b) + 1) * B = w * p := by
      apply Nat.eq_of_mul_eq_mul_left up
      calc u * ((2 ^ (s + b) + 1) * B) = C * p := by simpa [mul_comm] using bal
           _ = u * (w * p) := by rw [←cw]; ring
    have rel : 2 ^ b * C = 2 ^ b * (2 ^ s * B) + (B + w) := by
      calc 2 ^ b * C = w * (p + 1) := by rw [form, ←cw]; ring
           _ = (2 ^ (s + b) + 1) * B + w := by rw [small]; ring
           _ = _ := by rw [pow_add]; ring
    have lt : 2 ^ s * B < C := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2 ^ b)
      rw [rel]
      exact Nat.lt_add_of_pos_right (Nat.add_pos_left Bp w)
    obtain ⟨D, dc⟩ := Nat.exists_eq_add_of_le lt.le
    have even : 2 ∣ 2 ^ s * B := dvd_mul_of_dvd_left (dvd_pow_self 2 sp.ne') B
    have od : Odd D := by rw [Nat.odd_iff] at Co ⊢; omega
    have split : B + w = 2 ^ b * D := by
      exact Nat.add_left_cancel (show 2 ^ b * (2 ^ s * B) + (B + w) = 2 ^ b * (2 ^ s * B) + 2 ^ b * D from
        rel.symm.trans (by rw [dc, Nat.mul_add]))
    obtain ⟨val, tail⟩ := odd_tail od.pos od split
    exact ⟨dv, val.symm, dc.trans (congrArg (2 ^ s * B + ·) tail.symm)⟩
  · rintro ⟨dv, val, body⟩
    let w := C / u
    have cw : u * w = C := Nat.mul_div_cancel' dv
    have canonical := Nat.ordProj_mul_ordCompl_eq_self (B + w) 2
    change 2 ^ (B + w).factorization 2 * ordCompl[2] (B + w) = B + w at canonical
    change b = (B + w).factorization 2 at val
    have can : 2 ^ b * ordCompl[2] (B + w) = B + w :=
      (congrArg (fun i => 2 ^ i * ordCompl[2] (B + w)) val).trans canonical
    have rel : 2 ^ b * C = (2 ^ (s + b) + 1) * B + w := by
      calc 2 ^ b * C = 2 ^ b * (2 ^ s * B + ordCompl[2] (B + w)) := by exact congrArg (2 ^ b * ·) body
           _ = 2 ^ b * (2 ^ s * B) + (B + w) := by rw [Nat.mul_add, can]
           _ = _ := by rw [pow_add]; ring
    apply Nat.add_right_cancel (m := C)
    calc (2 ^ (s + b) + 1) * B * u + C = ((2 ^ (s + b) + 1) * B + w) * u := by rw [←cw]; ring
         _ = C * (p + 1) := by rw [←rel, form]; ring
         _ = C * p + C := by ring

private theorem odd_product {S : Finset ℕ} {f : ℕ → ℕ} (odd : ∀ r ∈ S, Odd (f r)) : Odd (∏ r ∈ S, f r) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert r S hr ih =>
    rw [prod_insert hr]
    exact (odd r (mem_insert_self _ _)).mul (ih (fun t ht => odd t (mem_insert_of_mem ht)))

private theorem shifts (U : Finset ℕ) :
    ∏ r ∈ U, (1 + r) = 2 ^ (∑ r ∈ U, (r + 1).factorization 2) * ∏ r ∈ U, ordCompl[2] (r + 1) := by
  calc ∏ r ∈ U, (1 + r) = ∏ r ∈ U, (2 ^ (r + 1).factorization 2 * ordCompl[2] (r + 1)) := by
         apply prod_congr rfl
         intro r _
         simpa only [add_comm 1 r] using (Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2).symm
       _ = _ := by rw [prod_mul_distrib, prod_pow_eq_pow_sum]

private theorem odd_parts (U : Finset ℕ) : Odd (∏ r ∈ U, ordCompl[2] (r + 1)) := by
  apply odd_product
  intro r _
  have h := Nat.not_dvd_ordCompl Nat.prime_two (by omega : r + 1 ≠ 0)
  rw [Nat.odd_iff]
  omega

/-- For a prescribed unmarked set U and candidate p, its dyadic power
and the binary exponent have no independent freedom. This equivalence
also checks that any proposed reinsertion is an actual balance. -/
theorem marked_iff {q j k p : ℕ} {U : Finset ℕ} (qodd : Odd q) (k2 : 2 ≤ k)
    (uo : ∀ r ∈ U, Odd r) (fresh : p ∉ U) :
    let t := ∑ r ∈ U, (r + 1).factorization 2
    let B := ∏ r ∈ U, ordCompl[2] (r + 1)
    let C := q ^ j * ∏ r ∈ U, r
    let s := k - 1 + t
    let b := (p + 1).factorization 2
    let u := ordCompl[2] (p + 1)
    (2 ^ (s + b) + 1) * (∏ r ∈ insert p U, (1 + r)) = 2 ^ (s + b + 1 - k) * q ^ j * ∏ r ∈ insert p U, r ↔
      u ∣ C ∧ b = (B + C / u).factorization 2 ∧ C = 2 ^ s * B + ordCompl[2] (B + C / u) := by
  let t := ∑ r ∈ U, (r + 1).factorization 2
  let B := ∏ r ∈ U, ordCompl[2] (r + 1)
  let C := q ^ j * ∏ r ∈ U, r
  let s := k - 1 + t
  let b := (p + 1).factorization 2
  let u := ordCompl[2] (p + 1)
  have sp : 0 < s := by dsimp [s]; omega
  have Bo : Odd B := odd_parts U
  have Co : Odd C := (qodd.pow (n := j)).mul (odd_product uo)
  have canon : 2 ^ b * u = p + 1 := Nat.ordProj_mul_ordCompl_eq_self _ _
  have up : 0 < u := Nat.pos_of_ne_zero (fun z => by
    rw [z, mul_zero] at canon
    omega)
  have off : s + b + 1 - k = t + b := by dsimp [s]; omega
  change _ ↔ u ∣ C ∧ b = (B + C / u).factorization 2 ∧ C = 2 ^ s * B + ordCompl[2] (B + C / u)
  rw [←insertion_iff sp Bo.pos Co up canon.symm, prod_insert fresh, prod_insert fresh]
  have shift : (∏ r ∈ U, (1 + r)) = 2 ^ t * B := shifts U
  change ((2 ^ (s + b) + 1) * ((1 + p) * (∏ r ∈ U, (1 + r))) =
    2 ^ (s + b + 1 - k) * q ^ j * (p * (∏ r ∈ U, r))) ↔ _
  rw [off, shift, add_comm 1 p, ←canon, pow_add (2:ℕ) t b]
  let E := 2 ^ t * 2 ^ b
  have fac : 0 < E := by dsimp [E]; positivity
  have L : (2 ^ (s + b) + 1) * (2 ^ b * u * (2 ^ t * B)) = E * ((2 ^ (s + b) + 1) * B * u) := by dsimp [E]; ring
  have R : 2 ^ t * 2 ^ b * q ^ j * (p * ∏ r ∈ U, r) = E * (C * p) := by dsimp [E, C]; ring
  rw [L, R]
  exact ⟨Nat.eq_of_mul_eq_mul_left fac, congrArg (E * ·)⟩

private theorem divisor_part {q j : ℕ} (qp : q.Prime) (U : Finset ℕ)
    (prime : ∀ r ∈ U, r.Prime) {u : ℕ} (div : u ∣ q ^ j * ∏ r ∈ U, r) :
    ∃ e ≤ j, ∃ D ⊆ U, u = q ^ e * ∏ r ∈ D, r := by
  classical
  induction U using Finset.induction_on generalizing u with
  | empty =>
    have dv : u ∣ q ^ j := by simpa using div
    obtain ⟨e, le, eq⟩ := (Nat.dvd_prime_pow qp).mp dv
    exact ⟨e, le, ∅, Finset.empty_subset _, by simpa using eq⟩
  | insert z U missing ih =>
    have zp := prime z (mem_insert_self z U)
    have primes : ∀ r ∈ U, r.Prime := fun r hr => prime r (mem_insert_of_mem hr)
    have dv : u ∣ z * (q ^ j * ∏ r ∈ U, r) := by simpa [prod_insert missing, mul_left_comm] using div
    by_cases dz : z ∣ u
    · obtain ⟨v, uv⟩ := dz
      rw [uv] at dv
      obtain ⟨e, ej, D, sub, eq⟩ := ih primes (Nat.dvd_of_mul_dvd_mul_left zp.pos dv)
      refine ⟨e, ej, insert z D, Finset.insert_subset_insert z sub, ?_⟩
      rw [uv, eq, prod_insert (fun h => missing (sub h))]
      ring
    · have dp := (zp.coprime_iff_not_dvd.mpr dz).symm.dvd_of_dvd_mul_left dv
      obtain ⟨e, ej, D, sub, eq⟩ := ih primes dp
      exact ⟨e, ej, D, sub.trans (subset_insert z U), eq⟩

private theorem complementary {q e j : ℕ} {D U : Finset ℕ} (le : e ≤ j) (sub : D ⊆ U) :
    (q ^ e * ∏ r ∈ D, r) * (q ^ (j - e) * ∏ r ∈ U \ D, r) = q ^ j * ∏ r ∈ U, r := by
  have pw : q ^ e * q ^ (j - e) = q ^ j := by rw [← pow_add, Nat.add_sub_of_le le]
  have prod := Finset.prod_sdiff (f := fun r : ℕ => r) sub
  calc _ = (q ^ e * q ^ (j - e)) * ((∏ r ∈ U \ D, r) * ∏ r ∈ D, r) := by ring
       _ = _ := by rw [pw, prod]

/-- The exact inverse for each fixed e and child subset D. A single odd
part check decides the balance for the reconstructed pair (a,p). -/
theorem reconstruction {q j k e : ℕ} {U D : Finset ℕ} (qo : Odd q) (k2 : 2 ≤ k)
    (uo : ∀ r ∈ U, Odd r) (le : e ≤ j) (sub : D ⊆ U) :
    let B := ∏ r ∈ U, ordCompl[2] (r + 1)
    let C := q ^ j * ∏ r ∈ U, r
    let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
    let u := q ^ e * ∏ r ∈ D, r
    let w := q ^ (j - e) * ∏ r ∈ U \ D, r
    let b := (B + w).factorization 2
    let p := 2 ^ b * u - 1
    p ∉ U →
    ((p + 1).factorization 2 = b ∧ ordCompl[2] (p + 1) = u) ∧
    ((2 ^ (s + b) + 1) * (∏ r ∈ insert p U, (1 + r)) = 2 ^ (s + b + 1 - k) * q ^ j * ∏ r ∈ insert p U, r ↔
      C = 2 ^ s * B + ordCompl[2] (B + w)) := by
  let B := ∏ r ∈ U, ordCompl[2] (r + 1)
  let C := q ^ j * ∏ r ∈ U, r
  let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
  let u := q ^ e * ∏ r ∈ D, r
  let w := q ^ (j - e) * ∏ r ∈ U \ D, r
  let b := (B + w).factorization 2
  let p := 2 ^ b * u - 1
  change p ∉ U → ((p + 1).factorization 2 = b ∧ ordCompl[2] (p + 1) = u) ∧
    ((2 ^ (s + b) + 1) * (∏ r ∈ insert p U, (1 + r)) = 2 ^ (s + b + 1 - k) * q ^ j * ∏ r ∈ insert p U, r ↔
      C = 2 ^ s * B + ordCompl[2] (B + w))
  intro fresh
  have uodd : Odd u := (qo.pow (n := e)).mul (odd_product (fun r hr => uo r (sub hr)))
  have cw : u * w = C := complementary le sub
  have form : p + 1 = 2 ^ b * u := Nat.sub_add_cancel (Nat.mul_pos (Nat.two_pow_pos _) uodd.pos)
  obtain ⟨bv, uv⟩ := odd_tail uodd.pos uodd form
  refine ⟨⟨bv, uv⟩, ?_⟩
  have eq := marked_iff (j := j) qo k2 uo fresh
  change (_ ↔ ordCompl[2] (p + 1) ∣ C ∧ (p + 1).factorization 2 = (B + C / ordCompl[2] (p + 1)).factorization 2 ∧
    C = 2 ^ s * B + ordCompl[2] (B + C / ordCompl[2] (p + 1))) at eq
  change ((2 ^ (s + b) + 1) * (∏ r ∈ insert p U, (1 + r)) = 2 ^ (s + b + 1 - k) * q ^ j * ∏ r ∈ insert p U, r ↔ _)
  change ((2 ^ (s + (p + 1).factorization 2) + 1) * (∏ r ∈ insert p U, (1 + r)) =
    2 ^ (s + (p + 1).factorization 2 + 1 - k) * q ^ j * ∏ r ∈ insert p U, r ↔ _) at eq
  have dw : C / u = w := by rw [←cw, Nat.mul_div_cancel_left _ uodd.pos]
  have du : u ∣ C := ⟨w, cw.symm⟩
  rw [uv, bv, dw] at eq
  simpa [du, b] using eq

/-- Deletion maps any balanced marked instance to a divisor of the one
fixed-prime part and a subset of the remaining simple primes. -/
theorem extract {q j k a p : ℕ} {T : Finset ℕ} (qp : q.Prime) (q2 : q ≠ 2) (k2 : 2 ≤ k)
    (ka : k ≤ a) (prime : ∀r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q) (pm : p ∈ T)
    (balance : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r)
    (size : ∑ r ∈ T, (r + 1).factorization 2 = a + 1 - k) :
    let U := T.erase p
    let B := ∏ r ∈ U, ordCompl[2] (r + 1)
    let C := q ^ j * ∏ r ∈ U, r
    let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
    let b := (p + 1).factorization 2
    let u := ordCompl[2] (p + 1)
    ∃e ≤ j, ∃D ⊆ U,
      let w := q ^ (j - e) * ∏ r ∈ U \ D, r
      u = q ^ e * ∏ r ∈ D, r ∧ b = (B + w).factorization 2 ∧ C = 2 ^ s * B + ordCompl[2] (B + w) ∧
        a = s + b ∧ p = 2 ^ b * u - 1 := by
  let U := T.erase p
  let B := ∏ r ∈ U, ordCompl[2] (r + 1)
  let C := q ^ j * ∏ r ∈ U, r
  let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
  let b := (p + 1).factorization 2
  let u := ordCompl[2] (p + 1)
  have ko : Odd q := qp.odd_of_ne_two q2
  have ur (r : ℕ) (hr : r ∈ U) := prime r (Finset.mem_of_mem_erase hr)
  have uo (r : ℕ) (hr : r ∈ U) := (ur r hr).1.odd_of_ne_two (ur r hr).2.1
  have fresh : p ∉ U := Finset.notMem_erase p T
  have ae : a = s + b := by
    have h := Finset.sum_erase_add T (fun r => (r + 1).factorization 2) pm
    change (∑ r ∈ U, (r + 1).factorization 2) + b = _ at h
    dsimp only [s]
    omega
  have mark := marked_iff (j := j) ko k2 uo fresh
  have ds : u ∣ C ∧ b = (B + C / u).factorization 2 ∧ C = 2 ^ s * B + ordCompl[2] (B + C / u) := by
    apply mark.mp
    change (2 ^ (s + b) + 1) * (∏ r ∈ insert p U, (1 + r)) = 2 ^ (s + b + 1 - k) * q ^ j * ∏ r ∈ insert p U, r
    rw [←ae, show insert p U = T from Finset.insert_erase pm]
    exact balance
  obtain ⟨e, le, D, sub, form⟩ := divisor_part qp U (fun r hr => (ur r hr).1) ds.1
  let w := q ^ (j - e) * ∏ r ∈ U \ D, r
  have cw : u * w = C := by rw [form]; exact complementary le sub
  have du : C / u = w := (Nat.eq_div_of_mul_eq_left (by
    intro z
    have canon := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    change 2 ^ b * u = p + 1 at canon
    rw [z, mul_zero] at canon
    omega) (by simpa [mul_comm] using cw)).symm
  obtain ⟨eq1, eq2⟩ := ds.2
  rw [du] at eq1 eq2
  have pf : p = 2 ^ b * u - 1 := by
    have done := Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2
    change 2 ^ b * u = p + 1 at done
    omega
  exact ⟨e, le, D, sub, form, eq1, eq2, ae, pf⟩
private theorem k_ge_two {q j k : ℕ} (qp : q.Prime) (jpos : 1 ≤ j) (lo : q ^ j < 2 ^ k) : 2 ≤ k := by
  have pbound := Nat.one_lt_pow (show j ≠ 0 by omega) qp.one_lt
  by_contra bad
  have oform : k = 0 ∨ k = 1 := by omega
  rcases oform with rfl|rfl
  · change q ^ j < 1 at lo
    omega
  · change q ^ j < 2 at lo
    omega


/-- The marked prime's odd successor part is a power of the fixed core
prime. Fix its exponent before choosing a bound. -/
def H1 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) → ∀ e : Fin (j + 1), ∃ J : ℕ, ∀ U : Finset ℕ,
    (∀ r ∈ U, r.Prime ∧ r ≠ 2 ∧ r ≠ q) →
    let B := ∏ r ∈ U, ordCompl[2] (r + 1)
    let C := q ^ j * ∏ r ∈ U, r
    let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
    let u := q ^ e.val
    let w := q ^ (j - e.val) * ∏ r ∈ U, r
    let b := (B + w).factorization 2
    let p := 2 ^ b * u - 1
    1 < u → max 5 k ≤ s + b → p ∉ U → p.Prime ∧ p ≠ 2 ∧ p ≠ q →
      C = 2 ^ s * B + ordCompl[2] (B + w) → b ≤ J

/-- The odd successor part also contains a nonempty subset of the
remaining simple primes. Their complementary product determines the jump. -/
def H2 : Prop :=
  ∀ q j k : ℕ, q.Prime → q ≠ 2 → 1 ≤ j → q ^ j < 2 ^ k → 2 ^ k < 2 * q ^ j →
    2 ^ k * q ≠ q ^ j * (q + 1) → ∀ e : Fin (j + 1), ∃ J : ℕ, ∀ U : Finset ℕ,
    (∀ r ∈ U, r.Prime ∧ r ≠ 2 ∧ r ≠ q) →
    ∀ D : Finset ℕ, D ⊆ U → D.Nonempty →
    let B := ∏ r ∈ U, ordCompl[2] (r + 1)
    let C := q ^ j * ∏ r ∈ U, r
    let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
    let u := q ^ e.val * ∏ r ∈ D, r
    let w := q ^ (j - e.val) * ∏ r ∈ U \ D, r
    let b := (B + w).factorization 2
    let p := 2 ^ b * u - 1
    1 < u → max 5 k ≤ s + b → p ∉ U → p.Prime ∧ p ≠ 2 ∧ p ≠ q →
      C = 2 ^ s * B + ordCompl[2] (B + w) → b ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
  classical
  intro one many q j k qp q2 jpos lo hi nong
  choose J₁ h₁ using one q j k qp q2 jpos lo hi nong
  choose J₂ h₂ using many q j k qp q2 jpos lo hi nong
  refine ⟨max (Finset.univ.sup J₁) (Finset.univ.sup J₂), ?_⟩
  intro a T big tr bal size _ p pm notM
  let U := T.erase p
  let B := ∏ r ∈ U, ordCompl[2] (r + 1)
  let C := q ^ j * ∏ r ∈ U, r
  let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
  let b := (p + 1).factorization 2
  let u := ordCompl[2] (p + 1)
  have fresh : p ∉ U := Finset.notMem_erase p T
  have udata (r : ℕ) (hr : r ∈ U) := tr r (Finset.mem_of_mem_erase hr)
  have upr : 1 < u := by
    have nd := Nat.not_dvd_ordCompl Nat.prime_two (by omega : p + 1 ≠ 0)
    change ¬ 2 ∣ u at nd
    change u ≠ 1 at notM
    have un : u ≠ 0 := fun z => nd (z ▸ dvd_zero 2)
    exact lt_of_le_of_ne (Nat.pos_of_ne_zero un) (Ne.symm notM)
  have ext := extract qp q2 (k_ge_two qp jpos lo) ((le_max_right 5 k).trans big) tr pm bal size
  change ∃ e ≤ j, ∃D ⊆ U, u = q ^ e * ∏ r ∈ D, r ∧ b = (B + q ^ (j - e) * ∏ r ∈ U \ D, r).factorization 2 ∧
    C = 2 ^ s * B + ordCompl[2] (B + q ^ (j - e) * ∏ r ∈ U \ D, r) ∧ a = s + b ∧ p = 2 ^ b * u - 1 at ext
  obtain ⟨e, le, D, sub, ef, eb, ec, ea, ep⟩ := ext
  let idx : Fin (j + 1) := ⟨e, by omega⟩
  have pcand : 2 ^ ((B + q ^ (j - e) * ∏ r ∈ U \ D, r).factorization 2) * (q ^ e * ∏ r ∈ D, r) - 1 = p := by
    rw [←eb, ←ef, ←ep]
  by_cases empty : D = ∅
  · subst D
    simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty] at ef eb ec pcand
    let w := q ^ (j - e) * ∏ r ∈ U, r
    let h := (B + w).factorization 2
    have cap := h₁ idx U udata
    change 1 < q ^ e → max 5 k ≤ s + h → 2 ^ h * q ^ e - 1 ∉ U →
      (2 ^ h * q ^ e - 1).Prime ∧ 2 ^ h * q ^ e - 1 ≠ 2 ∧ 2 ^ h * q ^ e - 1 ≠ q →
      C = 2 ^ s * B + ordCompl[2] (B + w) → h ≤ J₁ idx at cap
    change 2 ^ h * q ^ e - 1 = p at pcand
    change b = h at eb
    rw [pcand, ←eb, ←ea, ←ef] at cap
    exact (cap upr big fresh (tr p pm) ec).trans
      ((Finset.le_sup (f := J₁) (Finset.mem_univ idx)).trans (le_max_left _ _))
  · let V := q ^ e * ∏ r ∈ D, r
    let w := q ^ (j - e) * ∏ r ∈ U \ D, r
    let h := (B + w).factorization 2
    have cap := h₂ idx U udata D sub (Finset.nonempty_iff_ne_empty.mpr empty)
    change 1 < V → max 5 k ≤ s + h → 2 ^ h * V - 1 ∉ U →
      (2 ^ h * V - 1).Prime ∧ 2 ^ h * V - 1 ≠ 2 ∧ 2 ^ h * V - 1 ≠ q →
      C = 2 ^ s * B + ordCompl[2] (B + w) → h ≤ J₂ idx at cap
    change 2 ^ h * V - 1 = p at pcand
    change b = h at eb
    change u = V at ef
    rw [pcand, ←eb, ←ea, ←ef] at cap
    exact (cap upr big fresh (tr p pm) ec).trans
      ((Finset.le_sup (f := J₂) (Finset.mem_univ idx)).trans (le_max_right _ _))

private theorem successor_cover {q j k a : ℕ} {T : Finset ℕ} (qp : q.Prime)
    (prime : ∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q)
    (bal : (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r) :
    ∀ r ∈ T, ordCompl[2] (r + 1) ≠ 1 → q ∣ r + 1 ∨ ∃ l ∈ T, l ∣ r + 1 := by
  intro r rm notone
  obtain ⟨l, lp, ld⟩ := Nat.exists_prime_and_dvd notone
  have l2 : l ≠ 2 := fun e => Nat.not_dvd_ordCompl Nat.prime_two (by omega : r + 1 ≠ 0) (e ▸ ld)
  have lr : l ∣ r + 1 := by
    rw [← Nat.ordProj_mul_ordCompl_eq_self (r + 1) 2]
    exact dvd_mul_of_dvd_right ld _
  by_cases lq : l = q
  · exact Or.inl (lq ▸ lr)
  · have total : l ∣ 2 ^ (a + 1 - k) * q ^ j * ∏ z ∈ T, z := by
      rw [← bal]
      exact dvd_mul_of_dvd_right ((by simpa [add_comm] using lr : l ∣ 1 + r).trans
        (dvd_prod_of_mem (fun z => 1 + z) rm)) _
    have cop : l.Coprime (2 ^ (a + 1 - k) * q ^ j) :=
      (((Nat.coprime_primes lp Nat.prime_two).mpr l2).pow_right _).mul_right
        (((Nat.coprime_primes lp qp).mpr lq).pow_right _)
    obtain ⟨z, zm, lz⟩ := (lp.prime.dvd_finsetProd_iff _).mp (cop.dvd_of_dvd_mul_left total)
    have eq := (Nat.prime_dvd_prime_iff_eq lp (prime z zm).1).mp lz
    exact Or.inr ⟨z, zm, eq ▸ lr⟩

private theorem bound_reconstructed {q j k J e : ℕ}
    (qp : q.Prime) (q2 : q ≠ 2) (k2 : 2 ≤ k) (le : e ≤ j)
    (bound : ∀ (a : ℕ) (T : Finset ℕ), max 5 k ≤ a →
      (∀ r ∈ T, r.Prime ∧ r ≠ 2 ∧ r ≠ q) →
      (2 ^ a + 1) * (∏ r ∈ T, (1 + r)) = 2 ^ (a + 1 - k) * q ^ j * ∏ r ∈ T, r →
      (∑ r ∈ T, (r + 1).factorization 2) = a + 1 - k →
      (∀ r ∈ T, ordCompl[2] (r + 1) ≠ 1 → q ∣ r + 1 ∨ ∃ l ∈ T, l ∣ r + 1) →
      ∀ r ∈ T, ordCompl[2] (r + 1) ≠ 1 → (r + 1).factorization 2 ≤ J)
    (U D : Finset ℕ) (ud : ∀ r ∈ U, r.Prime ∧ r ≠ 2 ∧ r ≠ q) (sub : D ⊆ U) :
    let B := ∏ r ∈ U, ordCompl[2] (r + 1)
    let C := q ^ j * ∏ r ∈ U, r
    let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
    let u := q ^ e * ∏ r ∈ D, r
    let w := q ^ (j - e) * ∏ r ∈ U \ D, r
    let b := (B + w).factorization 2
    let p := 2 ^ b * u - 1
    1 < u → max 5 k ≤ s + b → p ∉ U → p.Prime ∧ p ≠ 2 ∧ p ≠ q →
      C = 2 ^ s * B + ordCompl[2] (B + w) → b ≤ J := by
  let B := ∏ r ∈ U, ordCompl[2] (r + 1)
  let C := q ^ j * ∏ r ∈ U, r
  let s := k - 1 + ∑ r ∈ U, (r + 1).factorization 2
  let u := q ^ e * ∏ r ∈ D, r
  let w := q ^ (j - e) * ∏ r ∈ U \ D, r
  let b := (B + w).factorization 2
  let p := 2 ^ b * u - 1
  change 1 < u → max 5 k ≤ s + b → p ∉ U → p.Prime ∧ p ≠ 2 ∧ p ≠ q →
    C = 2 ^ s * B + ordCompl[2] (B + w) → b ≤ J
  intro non big fresh pr cond
  have uo (r : ℕ) (hr : r ∈ U) := (ud r hr).1.odd_of_ne_two (ud r hr).2.1
  have inv := reconstruction (qp.odd_of_ne_two q2) k2 uo le sub fresh
  obtain ⟨⟨bv, uv⟩, equiv⟩ := inv
  change (p + 1).factorization 2 = b at bv
  change ordCompl[2] (p + 1) = u at uv
  have bal : (2 ^ (s + b) + 1) * (∏ r ∈ insert p U, (1 + r)) = 2 ^ (s + b + 1 - k) * q ^ j * ∏ r ∈ insert p U, r := equiv.mpr cond
  have data (r : ℕ) (hr : r ∈ insert p U) : r.Prime ∧ r ≠ 2 ∧ r ≠ q := by
    rcases mem_insert.mp hr with rfl|m
    · exact pr
    · exact ud r m
  have sz : (∑ r ∈ insert p U, (r + 1).factorization 2) = s + b + 1 - k := by
    rw [sum_insert fresh, bv]
    dsimp only [s]
    omega
  have cov := successor_cover qp data bal
  have nz : ordCompl[2] (p + 1) ≠ 1 := fun eq => (Nat.ne_of_gt non) (uv.symm.trans eq)
  have h := bound (s + b) (insert p U) big data bal sz cov p (mem_insert_self _ _) nz
  rw [← bv]
  exact h

/-- The two fixed-cofactor goals are collectively equivalent to the
parent. Every eligible test value reconstructs a genuine balanced instance. -/
theorem parent_iff : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro parent
    constructor
    · intro q j k qp q2 jp lo hi nong e
      obtain ⟨J, bound⟩ := parent q j k qp q2 jp lo hi nong
      refine ⟨J, fun U ud => ?_⟩
      have h := bound_reconstructed qp q2 (k_ge_two qp jp lo) (show e.val ≤ j by omega)
        bound U ∅ ud (empty_subset U)
      simpa only [Finset.prod_empty, mul_one, Finset.sdiff_empty] using h
    · intro q j k qp q2 jp lo hi nong e
      obtain ⟨J, bound⟩ := parent q j k qp q2 jp lo hi nong
      exact ⟨J, fun U ud D sub _ => bound_reconstructed qp q2 (k_ge_two qp jp lo)
        (show e.val ≤ j by omega) bound U D ud sub⟩
  · rintro ⟨one, many⟩
    exact main one many

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1
