import OMAStatements.S_oeis_a400171
import Mathlib.Tactic.Ring

-- Credit: @nickLayman
namespace OMA.R_oeis_a400171_R1
open OMA.S_oeis_a400171 Finset

/-- The missing-prime product m is bounded. For each largest prime q, rule out
integer multipliers of at least two in the complement product-rule identity. -/
def H1 : Prop := ∀ q m u : ℕ, q.Prime → m ∣ primorial q → ¬q ∣ m → 2 ≤ u →
    m*u ≤ arithmeticDerivative (primorial q) / primorial (q-1) →
    arithmeticDerivative (primorial q) ≠
      (primorial q / m) * arithmeticDerivative m +
      m * (u * (primorialLog (primorial q) - primorialLog m))

/-- Extract the largest-prime digit of a derivative. The smaller-prime part r
contributes the low digits. For a repeated top digit there is at most one
residue choice for a because its primorial weight is a unit modulo q. -/
def H2 : Prop := ∀ q r a : ℕ, q.Prime → r ≠ 0 → 0 < a → a < q →
    (∀ p ∈ r.primeFactors, p < q ∧ r.factorization p < p) →
    (2 ≤ a → q ∣ primorialLog r + a*primorial (q-1)) →
    let w := primorial (q-1)
    let d := q^a * arithmeticDerivative r + r * (a * q^(a-1))
    d % w = primorialLog r → d / w = a → a = 1 ∧ Squarefree r

theorem extend_sum {n : ℕ} {s : Finset ℕ} (hs : n.primeFactors ⊆ s) (f : ℕ → ℕ) :
    ∑ p ∈ n.primeFactors, n.factorization p * f p = ∑ p ∈ s, n.factorization p * f p := by
  apply Finset.sum_subset hs
  intro p _ h
  have hz : n.factorization p = 0 := by
    by_contra! hn
    exact h (Finsupp.mem_support_iff.mpr hn)
  simp [hz]

theorem log_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    primorialLog (a*b) = primorialLog a + primorialLog b := by
  unfold primorialLog
  rw [extend_sum (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
    extend_sum (n:=b) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by simp [add_mul])

theorem distribute_term (a b p : ℕ) :
    a.factorization p * (a*b/p) = b * (a.factorization p * (a/p)) := by
  by_cases h : p ∣ a
  · rw [Nat.mul_comm a b, Nat.mul_div_assoc b h]
    ac_rfl
  · simp [Nat.factorization_eq_zero_of_not_dvd h]

theorem derivative_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    arithmeticDerivative (a*b) = b * arithmeticDerivative a + a * arithmeticDerivative b := by
  unfold arithmeticDerivative
  rw [extend_sum (n:=a) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_left,
    extend_sum (n:=b) (s:=a.primeFactors ∪ b.primeFactors) Finset.subset_union_right,
    Nat.primeFactors_mul ha hb, Nat.factorization_mul ha hb, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finsupp.add_apply, add_mul, distribute_term a b p]
  exact congrArg (_ + ·) (by simpa only [Nat.mul_comm b a] using distribute_term b a p)

theorem squarefree_dvd_primorial_of_bound {k q : ℕ} (sf : Squarefree k)
    (largest : ∀ p ∈ k.primeFactors, p ≤ q) : k ∣ primorial q := by
  have sub : k.primeFactors ⊆ q.primesLE := fun p hp =>
    Nat.mem_primesLE.mpr ⟨largest p hp, Nat.prime_of_mem_primeFactors hp⟩
  have h := Finset.prod_dvd_prod_of_subset _ _ id sub
  simpa [primorial_eq_prod_primesLE, Nat.prod_primeFactors_of_squarefree sf] using h

/-- If m is the product of the omitted primes and Q is the quotient, then mQ
is bounded by a single integer depending only on the largest prime q. -/
theorem omitted_product_bound {k q : ℕ} (sf : Squarefree k) (hq : q ∈ k.primeFactors)
    (largest : ∀ p ∈ k.primeFactors, p ≤ q) (hd : primorialLog k ∣ arithmeticDerivative k) :
    (primorial q / k) * (arithmeticDerivative k / primorialLog k) ≤
      arithmeticDerivative (primorial q) / primorial (q-1) := by
  let m := primorial q / k
  let Q := arithmeticDerivative k / primorialLog k
  have d := squarefree_dvd_primorial_of_bound sf largest
  have hm : k*m = primorial q := Nat.mul_div_cancel' d
  have m0 : m ≠ 0 := right_ne_zero_of_mul (show k*m ≠ 0 by rw [hm]; exact primorial_ne_zero q)
  have der := derivative_mul sf.ne_zero m0
  rw [hm] at der
  have logbound : primorial (q-1) ≤ primorialLog k := by
    have exp := Nat.factorization_eq_one_of_squarefree sf (Nat.prime_of_mem_primeFactors hq)
      (Nat.dvd_of_mem_primeFactors hq)
    have H := Finset.single_le_sum (f:=fun p => k.factorization p * primorial (p-1))
      (fun _ _ => Nat.zero_le _) hq
    simpa only [primorialLog, exp, one_mul] using H
  apply (Nat.le_div_iff_mul_le (primorial_pos _)).mpr
  change (m*Q)*primorial (q-1) ≤ _
  calc
    _ ≤ (m*Q)*primorialLog k := Nat.mul_le_mul_left _ logbound
    _ = m*arithmeticDerivative k := by rw [Nat.mul_assoc, Nat.div_mul_cancel hd]
    _ ≤ arithmeticDerivative (primorial q) := by omega

theorem derivative_prime {p : ℕ} (hp : p.Prime) : arithmeticDerivative p = 1 := by
  simp [arithmeticDerivative, hp, Nat.div_self hp.pos]

theorem derivative_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    arithmeticDerivative (p^e) = e*p^(e-1) := by
  induction e with
  | zero => simp [arithmeticDerivative]
  | succ n ih =>
    rw [pow_succ, derivative_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero, derivative_prime hp, ih]
    cases n with
    | zero => simp
    | succ a => simp [pow_succ, Nat.add_mul]; ring

theorem radix_step {n : ℕ} (hn : 0 < n) :
    primorial n = if n.Prime then primorial (n-1) * n else primorial (n-1) := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [Nat.add_one_sub_one]
  rw [primorial_eq_prod_primesLE, Nat.primesLE_succ, primorial_eq_prod_primesLE]
  by_cases hp : (n+1).Prime
  · have hn : n+1 ∉ n.primesLE := by simp [Nat.mem_primesLE]
    simp only [if_pos hp, Finset.prod_insert hn, Nat.mul_comm (n+1)]
  · simp only [if_neg hp]

theorem log_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    primorialLog (p^e) = e * primorial (p-1) := by
  induction e with
  | zero => simp [primorialLog]
  | succ n ih =>
    rw [pow_succ, log_mul (pow_ne_zero _ hp.ne_zero) hp.ne_zero, ih, Nat.succ_mul]
    simp [primorialLog, hp]

/-- All lower digits of an admissible smaller-prime part fit below the next weight. -/
theorem lower_digits_lt {r q : ℕ}
    (hr : ∀ p ∈ r.primeFactors, p < q ∧ r.factorization p < p) :
    primorialLog r < primorial (q-1) := by
  have bound (n : ℕ) : (∑ p ∈ range n, r.factorization p * primorial (p-1)) < primorial (n-1) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_one_sub_one]
      rcases eq_or_ne n 0 with rfl|hn
      · simp
      rw [radix_step (by omega : 0 < n)]
      by_cases pp : n.Prime
      · rw [if_pos pp]
        have cap : r.factorization n < n := by
          by_cases h : n ∈ r.primeFactors
          · exact (hr n h).2
          · have hz : r.factorization n = 0 := by
              by_contra! v
              exact h (Finsupp.mem_support_iff.mpr v)
            omega
        calc
          _ < primorial (n-1) + r.factorization n * primorial (n-1) := Nat.add_lt_add_right ih _
          _ = (r.factorization n + 1) * primorial (n-1) := by rw [Nat.succ_mul, add_comm]
          _ ≤ n * primorial (n-1) := Nat.mul_le_mul_right _ cap
          _ = _ := Nat.mul_comm _ _
      · simpa [pp, Nat.factorization_eq_zero_of_not_prime r pp] using ih
  unfold primorialLog
  rw [extend_sum (s:=range q) (fun p h => Finset.mem_range.mpr (hr p h).1)]
  exact bound q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a400171.main := by
  intro hmiss hdigit k hk cap hd
  have hk0 : k ≠ 0 := by omega
  have ne := Nat.nonempty_primeFactors.mpr hk
  let q := k.primeFactors.max' ne
  have qm : q ∈ k.primeFactors := Finset.max'_mem _ _
  obtain ⟨qp,qk,_⟩ := Nat.mem_primeFactors.mp qm
  have largest (p : ℕ) (hp : p ∈ k.primeFactors) : p ≤ q := Finset.le_max' _ _ hp
  constructor
  · intro one
    let a := k.factorization q
    let r := k / q^a
    have pos : 0 < a := qp.factorization_pos_of_dvd hk0 qk
    have small : a < q := lt_of_not_ge (mt (qp.pow_dvd_iff_le_factorization hk0).mpr (cap q qp))
    have r0 : r ≠ 0 := (Nat.ordCompl_pos q hk0).ne'
    have prod : r*q^a = k := Nat.div_mul_cancel (Nat.ordProj_dvd k q)
    have miss : ¬q ∣ r := Nat.not_dvd_ordCompl qp hk0
    have dr : r ∣ k := Nat.ordCompl_dvd k q
    have rest (p : ℕ) (h : p ∈ r.primeFactors) : p < q ∧ r.factorization p < p := by
      have pk := Nat.primeFactors_mono dr hk0 h
      have pp := Nat.prime_of_mem_primeFactors h
      have pq : p ≠ q := fun e => miss (e ▸ Nat.dvd_of_mem_primeFactors h)
      have cle := (Nat.factorization_le_iff_dvd r0 hk0).mpr dr
      exact ⟨lt_of_le_of_ne (largest p pk) pq, lt_of_le_of_lt (cle p)
        (lt_of_not_ge (mt (pp.pow_dvd_iff_le_factorization hk0).mpr (cap p pp)))⟩
    have derv := derivative_mul r0 (pow_ne_zero a qp.ne_zero)
    rw [prod, derivative_prime_pow qp] at derv
    have logs := log_mul r0 (pow_ne_zero a qp.ne_zero)
    rw [prod, log_prime_pow qp] at logs
    have equal : arithmeticDerivative k = primorialLog k := by
      have h := Nat.mul_div_cancel' hd
      rwa [one, mul_one, eq_comm] at h
    have split : q^a * arithmeticDerivative r + r * (a*q^(a-1)) =
        primorialLog r + a*primorial (q-1) := derv.symm.trans (equal.trans logs)
    have lo := lower_digits_lt rest
    have repeated (h : 2 ≤ a) : q ∣ primorialLog r + a*primorial (q-1) := by
      rw [← split]
      exact dvd_add (dvd_mul_of_dvd_left (dvd_pow_self q pos.ne') _)
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_pow_self q (by omega : a-1 ≠ 0)) _) _)
    obtain ⟨single,sf⟩ := hdigit q r a qp r0 pos small rest repeated
      (by rw [split, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt lo])
      (by rw [split, Nat.add_mul_div_right _ _ (primorial_pos _), Nat.div_eq_of_lt lo, zero_add])
    rw [← prod, single, pow_one]
    exact (Nat.squarefree_mul (qp.coprime_iff_not_dvd.mpr miss).symm).mpr ⟨sf,qp.squarefree⟩
  · intro sf
    let m := primorial q / k
    let u := arithmeticDerivative k / primorialLog k
    have dv := squarefree_dvd_primorial_of_bound sf largest
    have km : k*m = primorial q := Nat.mul_div_cancel' dv
    have m0 : m ≠ 0 := right_ne_zero_of_mul (km.symm ▸ primorial_ne_zero q)
    have mk : primorial q / m = k := Nat.div_eq_of_eq_mul_left (Nat.pos_of_ne_zero m0) km.symm
    have md : m ∣ primorial q := Nat.div_dvd_of_dvd dv
    have cop := Nat.coprime_of_squarefree_mul (km.symm ▸ squarefree_primorial q)
    have no : ¬q ∣ m := fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨q,qp,qk,h⟩) cop
    have logsum := log_mul hk0 m0
    rw [km] at logsum
    have sub : primorialLog (primorial q) - primorialLog m = primorialLog k := by omega
    have ds := derivative_mul hk0 m0
    rw [km] at ds
    have qu : u * primorialLog k = arithmeticDerivative k := Nat.div_mul_cancel hd
    have lhs : 0 < arithmeticDerivative k := by
      exact lt_of_lt_of_le (Nat.mul_pos (qp.factorization_pos_of_dvd hk0 qk)
        (Nat.div_pos (Nat.le_of_dvd (by omega) qk) qp.pos))
        (Finset.single_le_sum (f:=fun p => k.factorization p*(k/p)) (fun _ _ => Nat.zero_le _) qm)
    have upos : u ≠ 0 := left_ne_zero_of_mul (show u * primorialLog k ≠ 0 by rw [qu]; omega)
    change u = 1
    by_contra fail
    have nonunit (n : ℕ) (h0 : n ≠ 0) (h1 : n ≠ 1) : 2 ≤ n := by omega
    apply hmiss q m u qp md no (nonunit u upos fail) (omitted_product_bound sf qm largest hd)
    rw [mk,sub,qu,ds,add_comm]

end OMA.R_oeis_a400171_R1
