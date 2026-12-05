import OMAStatements.S_oeis_a384537

/-!
# Separate the remaining Davis bases by their last token

Prime powers and p²q with p < q prime have at most one base.
Restricted exponent profiles, including squarefree composites and 4 times
an odd squarefree number, cannot be Davis numbers. For the remaining canonical factorizations the
last token is either the greatest prime factor or its exponent. The two
hypotheses address those distinct terminal divisibility regimes. A collision
must also change the width of some tail token between the two bases.
The proof also resolves p*q^e, the large-final-prime case of p^e*q, and
odd squares with an even number of distinct prime factors. If the target
exceeds a positional bound in terms of the tail tokens, both bases must
also exceed every tail token, making a collision impossible. A collision
for p^e*q must have two bases on opposite sides of q, with both greater
than e, and the smaller prime is odd and does not divide e. The lower
base has exactly two digits for q and its square divides p^e - 1. The
lower base is composite. For e = 3 its prime factors are less than p.
For e at least four, a lower base coprime to
e is not a prime power and must share a nontrivial factor with the other base.
The last prime divides the larger base exactly when e is at least five.
In the other case the bases are congruent modulo q, the smaller base
is less than m², and the multiplier satisfies further divisibilities.
The remaining multiple-base cases at e = 5 and e = 6 are impossible.
At e = 3 or 4 the smaller prime must exceed 256 in a collision, and
between two repeated primes the case 2 ≤ a ≤ q and 4 ≤ e ≤ q is settled.
The families 3^e*q and 5^e*q are settled. With last exponent three,
the two-prime case is also settled when 2 ≤ a ≤ q and a ≡ 1 mod 3.
At last exponent two, the sharper size inequality (p+1)q² ≤ p^a suffices.
For last exponents two or three, only the last prime can change width.
At e = 7 in the single repeated-prime case, any collision needs t > 20.
When q divides the larger base, its multiplier and the associated
quotient satisfy a power identity and additional divisibilities.
-/


namespace DavisPower

private lemma quadratic_lt_two_pow {e : ℕ} (he : 7 ≤ e) :
    e ^ 2 + e < 2 ^ (e - 1) := by
  have h (k : ℕ) : (7 + k) ^ 2 + (7 + k) < (2 : ℕ) ^ (6 + k) := by
    induction k with
    | zero => decide
    | succ k ih =>
      change (7 + k + 1) ^ 2 + (7 + k + 1) < 2 ^ (6 + k + 1)
      rw [pow_succ (2 : ℕ) (6 + k), Nat.mul_comm _ 2]
      refine lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_left ih (by decide))
      have hmul := Nat.mul_le_mul_right (7 + k) (show 2 ≤ 7 + k by omega)
      nlinarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [show 7 + k - 1 = 6 + k by omega]
  exact h k

set_option maxRecDepth 4096 in
private lemma exclude_small :
    ∀ p e b : Fin 7, p.val.Prime → 2 ≤ e.val → 2 ≤ b.val → b.val ≤ e.val →
      p.val * b.val ^ (Nat.digits b.val e.val).length + e.val ≠ p.val ^ e.val := by
  decide +kernel

theorem exponent_lt_base {p e b : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hb : 2 ≤ b)
    (h : p * b ^ (Nat.digits b e).length + e = p ^ e) :
    e < b := by
  by_contra! heb
  by_cases heLarge : 7 ≤ e
  · have hdigits : b ^ (Nat.digits b e).length ≤ b * e :=
      Nat.base_pow_length_digits_le b e (by omega) (by omega)
    have hbe : b * e ≤ e ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right e heb
    have hpe : e ≤ p * e := by
      simpa only [one_mul] using Nat.mul_le_mul_right e (show 1 ≤ p from hp.one_lt.le)
    have hgrowth : e ^ 2 + e < p ^ (e - 1) :=
      (quadratic_lt_two_pow heLarge).trans_le (Nat.pow_le_pow_left hp.two_le _)
    have hlt : p * b ^ (Nat.digits b e).length + e < p ^ e := by
      calc
        p * b ^ (Nat.digits b e).length + e ≤ p * e ^ 2 + p * e :=
          Nat.add_le_add (Nat.mul_le_mul_left p (hdigits.trans hbe)) hpe
        _ = p * (e ^ 2 + e) := (Nat.mul_add p (e ^ 2) e).symm
        _ < p * p ^ (e - 1) := Nat.mul_lt_mul_of_pos_left hgrowth hp.pos
        _ = p ^ e := by
          rw [Nat.mul_comm, ← pow_succ, show e - 1 + 1 = e by omega]
    exact (ne_of_lt hlt) h
  · have hpow : p ∣ p ^ e := dvd_pow_self p (by omega)
    have hsum : p ∣ p * b ^ (Nat.digits b e).length + e := h.symm ▸ hpow
    have hpDvd : p ∣ e := by
      have hdiff := Nat.dvd_sub hsum (dvd_mul_right p (b ^ (Nat.digits b e).length))
      simpa only [Nat.add_sub_cancel_left] using hdiff
    have hple : p ≤ e := Nat.le_of_dvd (by omega) hpDvd
    exact exclude_small ⟨p, by omega⟩ ⟨e, by omega⟩ ⟨b, by omega⟩ hp he hb heb h

theorem unique_base {p e b c : ℕ} (hp : p.Prime) (he : 2 ≤ e) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hB : p * b ^ (Nat.digits b e).length + e = p ^ e)
    (hC : p * c ^ (Nat.digits c e).length + e = p ^ e) :
    b = c := by
  have hblt := exponent_lt_base hp he hb hB
  have hclt := exponent_lt_base hp he hc hC
  rw [Nat.digits_of_lt b e (by omega) hblt, List.length_singleton, pow_one] at hB
  rw [Nat.digits_of_lt c e (by omega) hclt, List.length_singleton, pow_one] at hC
  exact Nat.eq_of_mul_eq_mul_left hp.pos (by omega)

end DavisPower


namespace DavisPower

open OMA.S_oeis_a384537

theorem factorTokens_prime_pow {p e : ℕ} (hp : p.Prime) (he : 2 ≤ e) :
    factorTokens (p ^ e) = [p, e] := by
  simp [factorTokens, Nat.primeFactors_pow p (show e ≠ 0 by omega),
    hp.primeFactors, hp.factorization_self, show 1 < e by omega]

theorem equation_of_davis_prime_pow {p e b : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (h : IsDavisIn (p ^ e) b) :
    p * b ^ (Nat.digits b e).length + e = p ^ e := by
  simpa [concatenate, factorTokens_prime_pow hp he] using h.2.2.2

end DavisPower

namespace OMA.DavisSquarefree

open OMA.S_oeis_a384537

/-- A base with room for the digits of a token has a positional multiplier
larger than that token. -/
lemma token_lt_place {b : ℕ} (hb : 1 < b) (t : ℕ) :
    t < b ^ (Nat.digits b t).length :=
  (Nat.digits_length_le_iff hb t).mp le_rfl

/-- A strict inequality between accumulators persists when the left one
multiplies the remaining positive tokens and the right one appends them. -/
lemma foldl_prod_lt {b : ℕ} (hb : 1 < b) (tokens : List ℕ)
    (hpos : ∀ t ∈ tokens, 0 < t) {a c : ℕ} (hac : a < c) :
    a * tokens.prod <
      tokens.foldl (fun acc t => acc * b ^ (Nat.digits b t).length + t) c := by
  induction tokens generalizing a c with
  | nil => simpa using hac
  | cons t ts ih =>
    have ht : 0 < t := hpos t List.mem_cons_self
    have hts : ∀ x ∈ ts, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    simp only [List.prod_cons, ← Nat.mul_assoc, List.foldl_cons]
    apply ih hts
    calc
      a * t < c * t := Nat.mul_lt_mul_of_pos_right hac ht
      _ ≤ c * b ^ (Nat.digits b t).length := Nat.mul_le_mul_left c (token_lt_place hb t).le
      _ ≤ c * b ^ (Nat.digits b t).length + t := Nat.le_add_right _ _

/-- Concatenating two or more positive tokens strictly exceeds their product. -/
lemma prod_lt_concatenate {b : ℕ} (hb : 1 < b) {tokens : List ℕ}
    (hlength : 2 ≤ tokens.length) (hpos : ∀ t ∈ tokens, 0 < t) :
    tokens.prod < concatenate b tokens := by
  rcases tokens with _ | ⟨a, _ | ⟨t, ts⟩⟩
  · simp at hlength
  · simp at hlength
  have ha : 0 < a := hpos a List.mem_cons_self
  have hts : ∀ x ∈ ts, 0 < x := fun x hx =>
    hpos x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))
  simp only [concatenate, List.prod_cons, ← Nat.mul_assoc, List.foldl_cons, Nat.zero_mul,
    Nat.zero_add]
  apply foldl_prod_lt hb ts hts
  calc
    a * t < a * b ^ (Nat.digits b t).length := Nat.mul_lt_mul_of_pos_left (token_lt_place hb t) ha
    _ ≤ a * b ^ (Nat.digits b t).length + t := Nat.le_add_right _ _

lemma factorTokens_eq_sorted_primeFactors {n : ℕ} (hn : Squarefree n) :
    factorTokens n = n.primeFactors.sort (· ≤ ·) := by
  unfold factorTokens
  calc
    _ = (n.primeFactors.sort (· ≤ ·)).flatMap (fun p => [p]) := by
      apply List.flatMap_congr
      intro p _
      simp [not_lt_of_ge (hn.natFactorization_le_one p)]
    _ = _ := List.flatMap_singleton' _

lemma factorTokens_prod_eq {n : ℕ} (hn : Squarefree n) : (factorTokens n).prod = n := by
  calc
    (factorTokens n).prod = ∏ p ∈ n.primeFactors, p := by
      rw [factorTokens_eq_sorted_primeFactors hn]
      simpa using (List.prod_toFinset (fun p : ℕ => p)
        (n.primeFactors.sort_nodup (· ≤ ·))).symm
    _ = n := Nat.prod_primeFactors_of_squarefree hn

lemma factorTokens_prime {n p : ℕ} (hn : Squarefree n) (hp : p ∈ factorTokens n) : p.Prime := by
  rw [factorTokens_eq_sorted_primeFactors hn] at hp
  exact Nat.prime_of_mem_primeFactors ((Finset.mem_sort (· ≤ ·)).mp hp)

lemma factorTokens_two_le_length {n : ℕ} (hn : Squarefree n) (hgt : 1 < n)
    (hnp : ¬ n.Prime) : 2 ≤ (factorTokens n).length := by
  have hprod := factorTokens_prod_eq hn
  cases h : factorTokens n with
  | nil => simp [h] at hprod; omega
  | cons p tail =>
    cases htail : tail with
    | nil =>
      have hp : p ∈ factorTokens n := by simp [h, htail]
      have hpn : p = n := by simpa [h, htail] using hprod
      exact (hnp (hpn ▸ factorTokens_prime hn hp)).elim
    | cons q qs => simp

/-- A squarefree composite cannot be a Davis number in any base. -/
lemma not_squarefree_davis {n b : ℕ} (hn : Squarefree n) : ¬ IsDavisIn n b := by
  rintro ⟨hb, hgt, hnp, hconcat⟩
  have hlength := factorTokens_two_le_length hn hgt hnp
  have hpos : ∀ p ∈ factorTokens n, 0 < p := fun _ hp => (factorTokens_prime hn hp).pos
  have hlt := prod_lt_concatenate (by omega : 1 < b) hlength hpos
  simp only [factorTokens_prod_eq hn, hconcat, lt_self_iff_false] at hlt

end OMA.DavisSquarefree



namespace OMA.DavisWidth

open OMA.S_oeis_a384537

/-- Equal token widths preserve a strict comparison between the accumulators. -/
private theorem foldl_lt_of_same_widths {b c : ℕ} (hbc : b < c)
    (tokens : List ℕ) {a d : ℕ} (had : a < d)
    (widths : ∀ t ∈ tokens, (Nat.digits b t).length = (Nat.digits c t).length) :
    tokens.foldl (fun acc t => acc * b ^ (Nat.digits b t).length + t) a <
    tokens.foldl (fun acc t => acc * c ^ (Nat.digits c t).length + t) d := by
  induction tokens generalizing a d with
  | nil => exact had
  | cons t tokens ih =>
      simp only [List.foldl_cons]
      apply ih
      · rw [widths t (by simp)]
        apply Nat.add_lt_add_right
        exact (Nat.mul_le_mul_left a (Nat.pow_le_pow_left hbc.le _)).trans_lt
          (Nat.mul_lt_mul_of_pos_right had (pow_pos (by omega) _))
      · intro t ht
        exact widths t (List.mem_cons_of_mem _ ht)

/-- With a positive head and a positive token in the tail, increasing the base
strictly increases the concatenation if the tail token widths stay fixed. -/
theorem concatenate_lt_of_same_tail_widths {b c head : ℕ} (hbc : b < c)
    (hhead : 0 < head) (tail : List ℕ)
    (hpos : ∃ t ∈ tail, 0 < t)
    (widths : ∀ t ∈ tail, (Nat.digits b t).length = (Nat.digits c t).length) :
    concatenate b (head :: tail) < concatenate c (head :: tail) := by
  induction tail with
  | nil => simp at hpos
  | cons t tail ih =>
      have hwidth (x : ℕ) (hx : x ∈ tail) := widths x (List.mem_cons_of_mem _ hx)
      by_cases ht : t = 0
      · subst t
        have hrest : ∃ x ∈ tail, 0 < x := by
          obtain ⟨x, hx, hxpos⟩ := hpos
          rcases List.mem_cons.mp hx with rfl | hx
          · omega
          · exact ⟨x, hx, hxpos⟩
        simpa only [concatenate, List.foldl_cons, zero_mul, zero_add, Nat.digits_zero,
          List.length_nil, pow_zero, mul_one, add_zero] using ih hrest hwidth
      · have hlen : (Nat.digits c t).length ≠ 0 :=
          (List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr ht)).ne'
        have hinitial :
            head * b ^ (Nat.digits b t).length + t <
              head * c ^ (Nat.digits c t).length + t := by
          rw [widths t (by simp)]
          apply Nat.add_lt_add_right
          exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hbc hlen) hhead
        simpa only [concatenate, List.foldl_cons, zero_mul, zero_add] using
          foldl_lt_of_same_widths hbc tail hinitial hwidth

/-- Two bases with the same tail widths cannot give the same concatenation. -/
theorem base_eq_of_same_tail_widths {b c head : ℕ} (hhead : 0 < head)
    (tail : List ℕ) (hpos : ∃ t ∈ tail, 0 < t)
    (widths : ∀ t ∈ tail, (Nat.digits b t).length = (Nat.digits c t).length)
    (hvalue : concatenate b (head :: tail) = concatenate c (head :: tail)) : b = c := by
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact False.elim ((concatenate_lt_of_same_tail_widths hbc hhead tail hpos widths).ne hvalue)
  · exact hbc
  · exact False.elim ((concatenate_lt_of_same_tail_widths hcb hhead tail hpos
      (fun t ht => (widths t ht).symm)).ne hvalue.symm)

end OMA.DavisWidth


namespace OMA.DavisWidth

open OMA.S_oeis_a384537

/-- A number greater than one which is not a prime power has at least two
factor tokens, because every distinct prime contributes a token. -/
theorem factorTokens_two_le_length_of_not_isPrimePow {n : ℕ} (hn : 1 < n)
    (hpow : ¬ IsPrimePow n) : 2 ≤ (factorTokens n).length := by
  have hcard : 2 ≤ n.primeFactors.card :=
    Finset.one_lt_card_iff_nontrivial.mpr
      ((Nat.not_isPrimePow_iff_nontrivial_of_two_le hn).mp hpow)
  have length_le (primes : List ℕ) :
      primes.length ≤ (primes.flatMap fun p =>
        if 1 < n.factorization p then [p, n.factorization p] else [p]).length := by
    induction primes with
    | nil => simp
    | cons p primes ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      split <;> simp_all <;> omega
  unfold factorTokens
  exact (by simpa only [Finset.length_sort] using hcard :
      2 ≤ (n.primeFactors.sort (· ≤ ·)).length).trans (length_le _)

end OMA.DavisWidth


namespace OMA.DavisWidth

open OMA.S_oeis_a384537

private theorem factorToken_pos {n t : ℕ} (ht : t ∈ factorTokens n) : 0 < t := by
  unfold factorTokens at ht
  obtain ⟨p, hp, ht⟩ := List.mem_flatMap.mp ht
  have hprime : p.Prime := Nat.prime_of_mem_primeFactors (by simpa using hp)
  change t ∈ (if 1 < n.factorization p then [p, n.factorization p] else [p]) at ht
  by_cases he : 1 < n.factorization p
  · rw [if_pos he] at ht
    rcases List.mem_cons.mp ht with rfl | ht
    · exact hprime.pos
    · have htEq : t = n.factorization p := by simpa using ht
      omega
  · rw [if_neg he] at ht
    have htEq : t = p := by simpa using ht
    simpa [htEq] using hprime.pos

/-- Distinct Davis bases for the same number must assign different widths to some tail token. -/
theorem exists_changed_tail_width {n b c : ℕ} (hb : IsDavisIn n b) (hc : IsDavisIn n c)
    (hLen : 2 ≤ (factorTokens n).length) (hne : b ≠ c) :
    ∃ t ∈ (factorTokens n).tail, (Nat.digits b t).length ≠ (Nat.digits c t).length := by
  by_contra! same
  cases hTokens : factorTokens n with
  | nil => simp [hTokens] at hLen
  | cons head tail =>
      have hhead : 0 < head := factorToken_pos (by rw [hTokens]; simp)
      have htail : ∃ t ∈ tail, 0 < t := by
        cases tail with
        | nil => simp [hTokens] at hLen
        | cons next rest =>
            exact ⟨next, by simp, factorToken_pos (by rw [hTokens]; simp)⟩
      have hEq : concatenate b (head :: tail) = concatenate c (head :: tail) := by
        simpa only [hTokens] using hb.2.2.2.trans hc.2.2.2.symm
      have hWidths : ∀ t ∈ tail, (Nat.digits b t).length = (Nat.digits c t).length := by
        simpa only [hTokens, List.tail_cons] using same
      exact hne (base_eq_of_same_tail_widths hhead tail htail hWidths hEq)

end OMA.DavisWidth

namespace OMA.DavisSquarefree

open OMA.S_oeis_a384537

/-- A single prime token has value p, and the two tokens [2, 2] have
product 2². Under the stated exponent restriction these are all the blocks. -/
lemma factorTokens_prod_eq_of_restricted_exponents {n : ℕ} (hn : n ≠ 0)
    (hexponents : ∀ p ∈ n.primeFactors,
      n.factorization p = 1 ∨ p = 2 ∧ n.factorization p = 2) :
    (factorTokens n).prod = n := by
  let block (p : ℕ) := if 1 < n.factorization p then [p, n.factorization p] else [p]
  let value (p : ℕ) := p ^ n.factorization p
  have hblock (p : ℕ) (hp : p ∈ n.primeFactors) : (block p).prod = value p := by
    rcases hexponents p hp with he | ⟨rfl, he⟩
    · simp [block, value, he]
    · norm_num [block, value, he]
  have hlist (ps : List ℕ) (hmem : ∀ p ∈ ps, p ∈ n.primeFactors) :
      (ps.flatMap block).prod = (ps.map value).prod := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.prod_append, List.map_cons, List.prod_cons,
        hblock p (hmem p List.mem_cons_self), ih (fun q hq => hmem q (List.mem_cons_of_mem _ hq))]
  calc
    (factorTokens n).prod = ((n.primeFactors.sort (· ≤ ·)).map value).prod :=
      hlist _ (fun _ hp => (Finset.mem_sort (· ≤ ·)).mp hp)
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      simpa [value] using (List.prod_toFinset value (n.primeFactors.sort_nodup (· ≤ ·))).symm
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

/-- The restricted prime exponent profiles cannot yield a Davis concatenation
when there are at least two tokens. -/
lemma not_davis_of_restricted_exponents {n b : ℕ} (hlength : 2 ≤ (factorTokens n).length)
    (hexponents : ∀ p ∈ n.primeFactors,
      n.factorization p = 1 ∨ p = 2 ∧ n.factorization p = 2) : ¬ IsDavisIn n b := by
  rintro ⟨hb, hgt, _, hconcat⟩
  have hn0 := Nat.zero_lt_of_lt hgt
  have hprod := factorTokens_prod_eq_of_restricted_exponents hn0.ne' hexponents
  have hpos : ∀ p ∈ factorTokens n, 0 < p :=
    List.prod_pos_iff_forall_pos_nat.mp (hprod.symm ▸ hn0)
  have hlt := prod_lt_concatenate (show 1 < b from hb) hlength hpos
  rw [hprod, hconcat] at hlt
  exact (lt_irrefl n) hlt

end OMA.DavisSquarefree



namespace OMA.DavisWidth

open OMA.S_oeis_a384537

/-- Canonical factor tokens for two different primes with positive exponents. -/
theorem factorTokens_two_prime_powers {p q a e : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 0 < a) (he : 0 < e) :
    factorTokens (p ^ a * q ^ e) =
      (if 1 < a then [p, a] else [p]) ++ (if 1 < e then [q, e] else [q]) := by
  have hs : ((p ^ a * q ^ e).primeFactors).sort (· ≤ ·) = [p, q] := by
    rw [Nat.primeFactors_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero e hq.ne_zero),
      Nat.primeFactors_pow p ha.ne', Nat.primeFactors_pow q he.ne',
      hp.primeFactors, hq.primeFactors]
    have hpair : ({p} ∪ {q} : Finset ℕ) = insert p ({q} : Finset ℕ) := by
      ext x
      simp
    have hfirst : ∀ x ∈ ({q} : Finset ℕ), p ≤ x := by
      intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact hpq.le
    have hnot : p ∉ ({q} : Finset ℕ) := by simp [hpq.ne]
    rw [hpair, Finset.sort_insert (fun a b : ℕ => a ≤ b) hfirst hnot, Finset.sort_singleton]
  have hmul := Nat.factorization_mul (pow_ne_zero a hp.ne_zero) (pow_ne_zero e hq.ne_zero)
  have hpExp : (p ^ a * q ^ e).factorization p = a := by
    rw [hmul, Finsupp.add_apply, Nat.factorization_pow_self hp, hq.factorization_pow]
    simp [hpq.ne]
  have hqExp : (p ^ a * q ^ e).factorization q = e := by
    rw [hmul, Finsupp.add_apply, hp.factorization_pow, Nat.factorization_pow_self hq]
    simp [hpq.ne']
  simp [factorTokens, hs, hpExp, hqExp]

end OMA.DavisWidth

namespace OMA.DavisPrimePowerTimesPrime

open OMA.S_oeis_a384537

/-- The canonical token list for p^e times a larger prime q. -/
theorem factorTokens_pow_mul_prime {p e q : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hq : q.Prime) (hpq : p < q) : factorTokens (p ^ e * q) = [p, e, q] := by
  simpa [show 1 < e by omega] using OMA.DavisWidth.factorTokens_two_prime_powers
    (a := e) (e := 1) hp hq hpq (by omega) (by decide)

theorem equation_of_davis_pow_mul_prime {p e q b : ℕ} (hp : p.Prime) (he : 2 ≤ e)
    (hq : q.Prime) (hpq : p < q) (h : IsDavisIn (p ^ e * q) b) :
    (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q := by
  simpa [concatenate, factorTokens_pow_mul_prime hp he hq hpq] using h.2.2.2

end OMA.DavisPrimePowerTimesPrime


namespace OMA.DavisSquareTimesPrime

private lemma three_dvd_square_sub_one {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    3 ∣ p ^ 2 - 1 := by
  have h0 : p % 3 ≠ 0 := by
    intro h
    have hpEq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    exact hp3 hpEq.symm
  have hr : p % 3 = 1 ∨ p % 3 = 2 := by omega
  have hs : p ^ 2 % 3 = 1 := by
    rw [pow_two, Nat.mul_mod]
    rcases hr with hr | hr <;> norm_num [hr]
  refine ⟨p ^ 2 / 3, ?_⟩
  have h := Nat.mod_add_div (p ^ 2) 3
  omega

/-- With final token a larger prime, the first-block equation excludes bases
at least the smaller prime, and also excludes the exceptional radix two. -/
theorem base_bounds_and_congruence {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hb : 2 ≤ b)
    (h : (p * b ^ (Nat.digits b 2).length + 2) * b ^ (Nat.digits b q).length =
      (p ^ 2 - 1) * q) :
    2 < b ∧ b < p ∧ q ∣ p * b + 2 := by
  let B := b ^ (Nat.digits b 2).length
  let U := b ^ (Nat.digits b q).length
  change (p * B + 2) * U = (p ^ 2 - 1) * q at h
  have hu : q < U := Nat.lt_base_pow_length_digits (by omega)
  have hdigits : Nat.digits b 2 ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by decide)
  have hB : b ≤ B := Nat.le_self_pow (List.length_pos_iff.mpr hdigits).ne' b
  have hbp : b < p := by
    by_contra! hpb
    have hpp : p ^ 2 ≤ p * B := by
      rw [pow_two]
      exact Nat.mul_le_mul_left p (hpb.trans hB)
    have hlt : p ^ 2 - 1 < p * B + 2 := by omega
    have hsmall := (Nat.mul_le_mul_left (p ^ 2 - 1) hu.le).trans_lt
      (Nat.mul_lt_mul_of_pos_right hlt (hq.pos.trans hu))
    exact (ne_of_gt hsmall) h
  have hqcoeff : q ∣ p * B + 2 := by
    have hprod : q ∣ (p * B + 2) * U := by
      rw [h]
      exact Nat.dvd_mul_left q _
    refine (hq.dvd_mul.mp hprod).resolve_right ?_
    intro hU
    have hqb : q ∣ b := hq.dvd_of_dvd_pow hU
    exact (not_le_of_gt (hbp.trans hpq)) (Nat.le_of_dvd (by omega) hqb)
  have hb2 : 2 < b := by
    by_contra! hble
    have hbeq : b = 2 := by omega
    subst b
    have hBB : B = 4 := by decide
    rw [hBB] at h hqcoeff
    have htwodp : q ∣ 2 * (2 * p + 1) := by
      rw [show 2 * (2 * p + 1) = p * 4 + 2 by omega]
      exact hqcoeff
    have hqNotTwo : ¬ q ∣ 2 := by
      intro hd
      have := Nat.le_of_dvd (by decide : 0 < 2) hd
      have hp2 := hp.two_le
      omega
    have hqDvd : q ∣ 2 * p + 1 := (hq.dvd_mul.mp htwodp).resolve_left hqNotTwo
    obtain ⟨k, hk⟩ := hqDvd
    have hkpos : 0 < k := by
      by_contra! hzero
      have hk0 : k = 0 := by omega
      simp [hk0] at hk
    have hk1 : k = 1 := by
      by_contra hne
      have hle := Nat.mul_le_mul_left q (show 2 ≤ k by omega)
      omega
    have hqEq : 2 * p + 1 = q := by simpa [hk1] using hk
    have hcut : 2 * U = p ^ 2 - 1 := by
      apply Nat.eq_of_mul_eq_mul_right hq.pos
      calc
        (2 * U) * q = (p * 4 + 2) * U := by rw [← hqEq]; ring
        _ = _ := h
    have hp3 : p = 3 := by
      by_contra hne
      have hd3 := three_dvd_square_sub_one hp hne
      rw [← hcut] at hd3
      have hU3 : 3 ∣ U := (Nat.prime_three.dvd_mul.mp hd3).resolve_left (by decide)
      exact (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hU3)
    rw [hp3] at hcut hqEq
    norm_num at hcut hqEq
    omega
  have hB_eq : B = b := by
    simp [B, Nat.digits_of_lt b 2 (by decide) hb2]
  refine ⟨hb2, hbp, ?_⟩
  rwa [hB_eq] at hqcoeff

theorem unique_base {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hB : (p * b ^ (Nat.digits b 2).length + 2) * b ^ (Nat.digits b q).length =
      (p ^ 2 - 1) * q)
    (hC : (p * c ^ (Nat.digits c 2).length + 2) * c ^ (Nat.digits c q).length =
      (p ^ 2 - 1) * q) :
    b = c := by
  obtain ⟨_, hbp, hqb⟩ := base_bounds_and_congruence hp hq hpq hb hB
  obtain ⟨_, hcp, hqc⟩ := base_bounds_and_congruence hp hq hpq hc hC
  have h_not_dvd : ¬ q ∣ p := fun hd => hpq.not_ge (Nat.le_of_dvd hp.pos hd)
  have impossible {x y : ℕ} (hxy : x < y) (hyq : y < q)
      (hx : q ∣ p * x + 2) (hy : q ∣ p * y + 2) : False := by
    have hd := Nat.dvd_sub hy hx
    rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] at hd
    have hdy := (hq.dvd_mul.mp hd).resolve_left h_not_dvd
    have hle := Nat.le_of_dvd (show 0 < y - x by omega) hdy
    omega
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (impossible hbc (hcp.trans hpq) hqb hqc).elim
  · exact hbc
  · exact (impossible hcb (hbp.trans hpq) hqc hqb).elim

end OMA.DavisSquareTimesPrime

namespace OMA.DavisSquareTimesPrime

open OMA.S_oeis_a384537

theorem equation_of_davis_sq_mul_prime {p q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (h : IsDavisIn (p ^ 2 * q) b) :
    (p * b ^ (Nat.digits b 2).length + 2) * b ^ (Nat.digits b q).length =
      (p ^ 2 - 1) * q := by
  have heq : (p * b ^ (Nat.digits b 2).length + 2) * b ^ (Nat.digits b q).length + q =
      p ^ 2 * q := by
    exact OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp
      (by decide : 2 ≤ (2 : ℕ)) hq hpq h
  have hp2 : 1 ≤ p ^ 2 := Nat.succ_le_of_lt (pow_pos hp.pos _)
  have hr : (p ^ 2 - 1) * q + q = p ^ 2 * q := by
    calc
      (p ^ 2 - 1) * q + q = (p ^ 2 - 1) * q + 1 * q := by rw [one_mul]
      _ = (p ^ 2 - 1 + 1) * q := by rw [Nat.add_mul]
      _ = p ^ 2 * q := by rw [Nat.sub_add_cancel hp2]
  omega

end OMA.DavisSquareTimesPrime

namespace OMA.DavisSquareTimesPrime

open OMA.S_oeis_a384537

theorem unique_base_of_davis {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hB : IsDavisIn (p ^ 2 * q) b) (hC : IsDavisIn (p ^ 2 * q) c) :
    b = c :=
  unique_base hp hq hpq hB.1 hC.1
    (equation_of_davis_sq_mul_prime hp hq hpq hB)
    (equation_of_davis_sq_mul_prime hp hq hpq hC)

end OMA.DavisSquareTimesPrime


namespace OMA.DavisReducedBound

/-- Once a power exceeds the quadratic, each increase of the exponent
preserves the inequality because the quadratic at most doubles. -/
private lemma quadratic_lt_pow_from {p e₀ k₀ : ℕ}
    (hp : 2 ≤ p) (he₀ : 2 ≤ e₀) (h₀ : e₀ ^ 2 + e₀ < p ^ k₀)
    (d : ℕ) : (e₀ + d) ^ 2 + (e₀ + d) < p ^ (k₀ + d) := by
  induction d with
  | zero => simpa using h₀
  | succ d ih =>
    have hmul := Nat.mul_le_mul_right (e₀ + d) (show 2 ≤ e₀ + d by omega)
    calc
      (e₀ + (d + 1)) ^ 2 + (e₀ + (d + 1)) ≤ 2 * ((e₀ + d) ^ 2 + (e₀ + d)) := by
        simp only [← Nat.add_assoc]
        nlinarith
      _ ≤ p * ((e₀ + d) ^ 2 + (e₀ + d)) := Nat.mul_le_mul_right _ hp
      _ < p * p ^ (k₀ + d) := Nat.mul_lt_mul_of_pos_left ih (by omega)
      _ = p ^ (k₀ + (d + 1)) := by
        rw [← Nat.add_assoc, pow_succ p (k₀ + d), Nat.mul_comm]

private lemma exponent_cutoff {p e : ℕ} (hp : 2 ≤ p) (he : 9 ≤ e) :
    e ^ 2 + e < p ^ (e - 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [show 9 + d - 2 = 7 + d by omega]
  exact (quadratic_lt_pow_from (p := 2) (e₀ := 9) (k₀ := 7)
    (by decide) (by decide) (by decide) d).trans_le (Nat.pow_le_pow_left hp _)

private lemma prime_cutoff {p e : ℕ} (hp : 13 ≤ p) (he : 3 ≤ e) :
    e ^ 2 + e < p ^ (e - 2) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [show 3 + d - 2 = 1 + d by omega]
  have h₀ : (3 : ℕ) ^ 2 + 3 < p ^ 1 := by
    norm_num
    omega
  exact quadratic_lt_pow_from (p := p) (e₀ := 3) (k₀ := 1) (by omega) (by decide) h₀ d

/- A short base leaves the prefix divisible by the last prime. Instead of
enumerating those primes, enumerate the bounded positive quotient of the prefix. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 1000000 in
private lemma exclude_small_base :
    ∀ (p : Fin 13) (e b : Fin 9) (t : Fin 13),
      p.val.Prime → 3 ≤ e.val → 2 ≤ b.val → b.val ≤ e.val →
      0 < t.val → t.val < p.val →
      let headValue := p.val * b.val ^ (Nat.digits b.val e.val).length + e.val
      let q := headValue / t.val
      q.Prime → p.val < q → p.val ^ (e.val - 1) ≤ q →
      headValue < p.val ^ e.val → headValue = q * t.val →
      headValue * b.val ^ (Nat.digits b.val q).length + q ≠ p.val ^ e.val * q := by
  decide +kernel

/-- The final prime bounds the base, and the exponent token fits in one digit. -/
theorem base_bounds_and_congruence {p e q b : ℕ} (hp : p.Prime) (he : 3 ≤ e)
    (hq : q.Prime) (hpq : p < q) (hqPower : p ^ (e - 1) ≤ q) (hb : 2 ≤ b)
    (h : (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q) :
    e < b ∧ b < q ∧ q ∣ p * b + e := by
  let B := b ^ (Nat.digits b e).length
  let U := b ^ (Nat.digits b q).length
  change (p * B + e) * U + q = p ^ e * q at h
  have hU : q < U := Nat.lt_base_pow_length_digits (by omega)
  have hcoeffPos : 0 < p * B + e := by omega
  have hcoeff : p * B + e < p ^ e := by
    have hsmall : (p * B + e) * q < p ^ e * q :=
      (Nat.mul_lt_mul_of_pos_left hU hcoeffPos).trans_le (by omega)
    exact Nat.lt_of_mul_lt_mul_right hsmall
  have hB : b ≤ B := by
    have hdigits : Nat.digits b e ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
    exact Nat.le_self_pow (List.length_pos_iff.mpr hdigits).ne' b
  have hpow : p * p ^ (e - 1) = p ^ e := by
    rw [Nat.mul_comm, ← pow_succ, show e - 1 + 1 = e by omega]
  have hBlt : B < p ^ (e - 1) := by
    have hlt : p * B < p * p ^ (e - 1) := by
      rw [hpow]
      omega
    exact Nat.lt_of_mul_lt_mul_left hlt
  have hbq : b < q := (hB.trans_lt hBlt).trans_le hqPower
  have hqCoeff : q ∣ p * B + e := by
    have hsum : q ∣ (p * B + e) * U + q := by
      rw [h]
      exact Nat.dvd_mul_left q _
    have hprod : q ∣ (p * B + e) * U := by
      simpa only [Nat.add_sub_cancel] using Nat.dvd_sub hsum (dvd_refl q)
    refine (hq.dvd_mul.mp hprod).resolve_right ?_
    intro hqU
    have hqb : q ∣ b := hq.dvd_of_dvd_pow hqU
    exact hbq.not_ge (Nat.le_of_dvd (by omega) hqb)
  have heb : e < b := by
    by_contra! hbe
    have hdigits : B ≤ b * e := Nat.base_pow_length_digits_le b e (by omega) (by omega)
    have hsq : b * e ≤ e ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right e hbe
    have hqSmall : q ≤ p * e ^ 2 + e :=
      (Nat.le_of_dvd hcoeffPos hqCoeff).trans
        (Nat.add_le_add_right (Nat.mul_le_mul_left p (hdigits.trans hsq)) e)
    have impossible (hquad : e ^ 2 + e < p ^ (e - 2)) : False := by
      have hscale : p * e ^ 2 + e ≤ p * (e ^ 2 + e) := by
        have hpe : e ≤ p * e := by
          simpa only [one_mul] using Nat.mul_le_mul_right e hp.one_lt.le
        rw [Nat.mul_add]
        exact Nat.add_le_add_left hpe _
      have hpow' : p * p ^ (e - 2) = p ^ (e - 1) := by
        rw [Nat.mul_comm, ← pow_succ, show e - 2 + 1 = e - 1 by omega]
      have hcut : p * e ^ 2 + e < p ^ (e - 1) := by
        rw [← hpow']
        exact hscale.trans_lt (Nat.mul_lt_mul_of_pos_left hquad hp.pos)
      exact hcut.not_ge (hqPower.trans hqSmall)
    have he8 : e ≤ 8 := by
      by_contra! he9
      exact impossible (exponent_cutoff hp.two_le (by omega))
    have hp12 : p ≤ 12 := by
      by_contra! hp13
      exact impossible (prime_cutoff (by omega) he)
    obtain ⟨t, ht⟩ := hqCoeff
    have htPos : 0 < t := by
      by_contra! hzero
      rw [show t = 0 by omega, Nat.mul_zero] at ht
      omega
    have htP : t < p := by
      have hbound : p ^ e ≤ q * p := by
        rw [← hpow, Nat.mul_comm q p]
        exact Nat.mul_le_mul_left p hqPower
      exact Nat.lt_of_mul_lt_mul_left ((ht.symm.trans_lt hcoeff).trans_le hbound)
    have hqEq : q = (p * B + e) / t := by rw [ht, Nat.mul_div_cancel _ htPos]
    have hnot := exclude_small_base
      ⟨p, by omega⟩ ⟨e, by omega⟩ ⟨b, by omega⟩ ⟨t, by omega⟩ hp he hb hbe htPos htP
    try dsimp only at hnot
    rw [← hqEq] at hnot
    exact hnot hq hpq hqPower hcoeff ht h
  have hB_eq : B = b := by simp [B, Nat.digits_of_lt b e (by omega) heb]
  refine ⟨heb, hbq, ?_⟩
  rwa [hB_eq] at hqCoeff

theorem unique_base {p e q b c : ℕ} (hp : p.Prime) (he : 3 ≤ e) (hq : q.Prime)
    (hpq : p < q) (hqPower : p ^ (e - 1) ≤ q)
    (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hB : (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q)
    (hC : (p * c ^ (Nat.digits c e).length + e) * c ^ (Nat.digits c q).length + q =
      p ^ e * q) :
    b = c := by
  obtain ⟨_, hbq, hqb⟩ := base_bounds_and_congruence hp he hq hpq hqPower hb hB
  obtain ⟨_, hcq, hqc⟩ := base_bounds_and_congruence hp he hq hpq hqPower hc hC
  have hNotDvd : ¬ q ∣ p := fun hd => hpq.not_ge (Nat.le_of_dvd hp.pos hd)
  have impossible {x y : ℕ} (hxy : x < y) (hyq : y < q)
      (hx : q ∣ p * x + e) (hy : q ∣ p * y + e) : False := by
    have hd := Nat.dvd_sub hy hx
    rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] at hd
    have hdy := (hq.dvd_mul.mp hd).resolve_left hNotDvd
    have hle := Nat.le_of_dvd (show 0 < y - x by omega) hdy
    omega
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (impossible hbc hcq hqb hqc).elim
  · exact hbc
  · exact (impossible hcb hbq hqc hqb).elim

end OMA.DavisReducedBound

namespace OMA.DavisReducedBound

open OMA.S_oeis_a384537

theorem unique_base_of_davis {p e q b c : ℕ} (hp : p.Prime) (he : 3 ≤ e)
    (hq : q.Prime) (hpq : p < q) (hqPower : p ^ (e - 1) ≤ q)
    (hb : IsDavisIn (p ^ e * q) b) (hc : IsDavisIn (p ^ e * q) c) : b = c :=
  unique_base hp he hq hpq hqPower hb.1 hc.1
    (OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp (by omega) hq hpq hb)
    (OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp (by omega) hq hpq hc)

end OMA.DavisReducedBound


namespace OMA.DavisWidth

open OMA.S_oeis_a384537

/-- Appending one token shifts the already-concatenated prefix by that token's width. -/
theorem concatenate_append_singleton (b : ℕ) (init : List ℕ) (t : ℕ) :
    concatenate b (init ++ [t]) =
      concatenate b init * b ^ (Nat.digits b t).length + t := by
  simp only [concatenate, List.foldl_append, List.foldl_cons, List.foldl_nil]


end OMA.DavisWidth


namespace OMA.DavisWidth

open OMA.S_oeis_a384537

/-- An even base makes the concatenation have the parity of its positive last token. -/
theorem concatenate_mod_two_of_even_base {b t : ℕ}
    (hb : b % 2 = 0) (init : List ℕ) (ht : 0 < t) :
    concatenate b (init ++ [t]) % 2 = t % 2 := by
  have hwidth : (Nat.digits b t).length ≠ 0 :=
    (List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr ht.ne')).ne'
  have hshift : b ^ (Nat.digits b t).length % 2 = 0 := by
    rw [Nat.pow_mod, hb, zero_pow hwidth, Nat.zero_mod]
  have hprefix : (concatenate b init * b ^ (Nat.digits b t).length) % 2 = 0 := by
    rw [Nat.mul_mod, hshift, Nat.mul_zero, Nat.zero_mod]
  rw [concatenate_append_singleton, Nat.add_mod, hprefix, Nat.zero_add, Nat.mod_mod]

/-- An odd base makes the concatenation have the parity of the token sum. -/
theorem concatenate_mod_two_of_odd_base {b : ℕ} (hb : b % 2 = 1)
    (tokens : List ℕ) : concatenate b tokens % 2 = tokens.sum % 2 := by
  induction tokens using List.reverseRecOn with
  | nil => rfl
  | append_singleton init t ih =>
    have hshift : b ^ (Nat.digits b t).length % 2 = 1 := by
      rw [Nat.pow_mod, hb, one_pow]
      decide
    have hprefix : (concatenate b init * b ^ (Nat.digits b t).length) % 2 =
        concatenate b init % 2 := by
      rw [Nat.mul_mod, hshift, Nat.mul_one, Nat.mod_mod]
    calc
      concatenate b (init ++ [t]) % 2 =
          (concatenate b init % 2 + t % 2) % 2 := by
        rw [concatenate_append_singleton, Nat.add_mod, hprefix]
      _ = (init.sum + t) % 2 := by rw [ih, Nat.add_mod init.sum t 2]
      _ = (init ++ [t]).sum % 2 := by simp

/-- An odd value cannot come from a positive even last token and an even token sum. -/
theorem concatenate_ne_of_odd_even_last_even_sum {b n t : ℕ} {tokens init : List ℕ}
    (hsuffix : tokens = init ++ [t]) (ht : 0 < t)
    (hn : n % 2 = 1) (htEven : t % 2 = 0) (hsum : tokens.sum % 2 = 0) :
    concatenate b tokens ≠ n := by
  intro heq
  rcases Nat.mod_two_eq_zero_or_one b with hb | hb
  · have h := concatenate_mod_two_of_even_base hb init ht
    rw [← hsuffix, heq, hn, htEven] at h
    exact Nat.one_ne_zero h
  · have h := concatenate_mod_two_of_odd_base hb tokens
    rw [heq, hn, hsum] at h
    exact Nat.one_ne_zero h

theorem not_davis_of_even_last_even_sum {b n t : ℕ} {init : List ℕ}
    (hsuffix : factorTokens n = init ++ [t]) (ht : 0 < t)
    (hn : Odd n) (htEven : Even t) (hsum : Even (factorTokens n).sum) :
    ¬ IsDavisIn n b := by
  intro h
  exact concatenate_ne_of_odd_even_last_even_sum hsuffix ht (Nat.odd_iff.mp hn)
    (Nat.dvd_iff_mod_eq_zero.mp htEven.two_dvd)
    (Nat.dvd_iff_mod_eq_zero.mp hsum.two_dvd) h.2.2.2

end OMA.DavisWidth

namespace OMA.DavisWidth

open OMA.S_oeis_a384537

/-- If an odd number has only even prime exponents, every displayed exponent
is even. Thus an even number of distinct primes rules out a Davis base. -/
theorem not_davis_of_even_exponents {n b : ℕ} (hn : Odd n)
    (hCount : Even n.primeFactors.card)
    (hEven : ∀ p ∈ n.primeFactors, Even (n.factorization p)) : ¬ IsDavisIn n b := by
  intro hDavis
  have hn0 : n ≠ 0 := by have := hDavis.2.1; omega
  let primes := n.primeFactors.sort (· ≤ ·)
  let block (p : ℕ) := [p, n.factorization p]
  have exponent_positive {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.mem_primeFactors.mp hp).1.factorization_pos_of_dvd hn0 (Nat.mem_primeFactors.mp hp).2.1
  have prime_odd {p : ℕ} (hp : p ∈ n.primeFactors) : Odd p := by
    obtain ⟨hPrime, hDvd, _⟩ := Nat.mem_primeFactors.mp hp
    apply hPrime.odd_of_ne_two
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr hDvd)
  have exp_gt_one {p : ℕ} (hp : p ∈ n.primeFactors) : 1 < n.factorization p := by
    have hpos := exponent_positive hp
    have hmod := Nat.dvd_iff_mod_eq_zero.mp (hEven p hp).two_dvd
    omega
  have only_prime {p : ℕ} (hp : p ∈ primes) : p ∈ n.primeFactors := by
    simpa [primes] using hp
  have token_width (ps : List ℕ) (hMem : ∀ p ∈ ps, p ∈ n.primeFactors) :
      (ps.flatMap fun p => if 1 < n.factorization p then block p else [p]) = ps.flatMap block := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      rw [List.flatMap_cons, List.flatMap_cons, if_pos (exp_gt_one (hMem p (by simp))),
        ih (fun q hq => hMem q (List.mem_cons_of_mem _ hq))]
  have hTokens : factorTokens n = primes.flatMap block := token_width primes (fun _ => only_prime)
  have tokens_sum_mod (ps : List ℕ) (hMem : ∀ p ∈ ps, p ∈ n.primeFactors) :
      (ps.flatMap block).sum % 2 = ps.length % 2 := by
    induction ps with
    | nil => rfl
    | cons p ps ih =>
      have hp := hMem p (by simp)
      have hodd := Nat.odd_iff.mp (prime_odd hp)
      have heven := Nat.dvd_iff_mod_eq_zero.mp (hEven p hp).two_dvd
      have htail := ih (fun q hq => hMem q (List.mem_cons_of_mem _ hq))
      simp only [block] at htail
      simp only [List.flatMap_cons, List.sum_append, block, List.sum_cons, List.sum_nil, Nat.add_zero,
        List.length_cons]
      omega
  have hSum : Even (factorTokens n).sum := by
    apply even_iff_two_dvd.mpr
    apply Nat.dvd_iff_mod_eq_zero.mpr
    rw [hTokens, tokens_sum_mod primes (fun _ => only_prime)]
    simpa only [primes, Finset.length_sort] using Nat.dvd_iff_mod_eq_zero.mp hCount.two_dvd
  cases hList : primes.reverse with
  | nil =>
      have hnil : primes = [] := by simpa using congrArg List.reverse hList
      have hv := hDavis.2.2.2
      simp [hTokens, hnil, concatenate] at hv
      exact hn0 hv.symm
  | cons q rest =>
      have hParts : primes = rest.reverse ++ [q] := by simpa using congrArg List.reverse hList
      have hq : q ∈ n.primeFactors := only_prime (by rw [hParts]; simp)
      have hSuffix : factorTokens n = (rest.reverse.flatMap block ++ [q]) ++ [n.factorization q] := by
        rw [hTokens, hParts, List.flatMap_append]
        simp [block, List.append_assoc]
      exact not_davis_of_even_last_even_sum hSuffix (exponent_positive hq) hn (hEven q hq) hSum hDavis

/-- An odd square with an even number of distinct prime factors is never a Davis number. -/
theorem not_davis_of_odd_square_even_prime_count {n b : ℕ} (hn : Odd n) (hsq : IsSquare n)
    (hCount : Even n.primeFactors.card) : ¬ IsDavisIn n b := by
  obtain ⟨m, rfl⟩ := hsq
  have hm : m ≠ 0 := by
    rintro rfl
    simp at hn
  apply not_davis_of_even_exponents hn hCount
  intro p _
  rw [Nat.factorization_mul hm hm, Finsupp.add_apply]
  exact ⟨m.factorization p, rfl⟩

end OMA.DavisWidth

namespace OMA.DavisWidth

open OMA.S_oeis_a384537

/-- For two odd primes, an even exponent at the last prime excludes every
Davis base when the first exponent is omitted or even. -/
theorem not_davis_two_odd_prime_powers {p q a e b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpOdd : Odd p) (hqOdd : Odd q)
    (ha : 0 < a) (haShape : a = 1 ∨ Even a) (he : 0 < e) (heEven : Even e) :
    ¬ IsDavisIn (p ^ a * q ^ e) b := by
  have heOne : 1 < e := by
    have hmod := Nat.dvd_iff_mod_eq_zero.mp heEven.two_dvd
    omega
  have hTokens := factorTokens_two_prime_powers hp hq hpq ha he
  rw [if_pos heOne] at hTokens
  have hSuffix : factorTokens (p ^ a * q ^ e) =
      ((if 1 < a then [p, a] else [p]) ++ [q]) ++ [e] := by
    simpa only [List.append_assoc, List.cons_append, List.nil_append] using hTokens
  have hn : Odd (p ^ a * q ^ e) := hpOdd.pow.mul hqOdd.pow
  have hSum : Even (factorTokens (p ^ a * q ^ e)).sum := by
    rw [hTokens]
    rcases haShape with haOne | haEven
    · rw [if_neg (by omega)]
      simpa only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc] using (hpOdd.add_odd hqOdd).add heEven
    · have haOne : 1 < a := by
        have hmod := Nat.dvd_iff_mod_eq_zero.mp haEven.two_dvd
        omega
      rw [if_pos haOne]
      simpa only [List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero, Nat.add_assoc] using
        ((hpOdd.add_even haEven).add_odd hqOdd).add heEven
  exact not_davis_of_even_last_even_sum hSuffix he hn heEven hSum

end OMA.DavisWidth

namespace OMA.DavisTwicePrimeSquare

/-- In the token equation for `[2,q,2]`, an odd q forces an even base and
an even width of the middle token. The discriminant lies strictly between
consecutive squares if the middle width is odd. -/
theorem base_even_lt_and_width_even {q b : ℕ} (hq : Odd q) (hb : 2 ≤ b)
    (heq : (2 * b ^ (Nat.digits b q).length + q) * b ^ (Nat.digits b 2).length + 2 = 2 * q ^ 2) :
    Even b ∧ 2 < b ∧ b < q ∧ Even (Nat.digits b q).length := by
  have hqpos : 0 < q := by obtain ⟨s, hs⟩ := hq; omega
  have hbne : b ≠ 2 := by
    rintro rfl
    rw [show (2 : ℕ) ^ (Nat.digits 2 2).length = 4 by decide] at heq
    obtain ⟨s, hs⟩ := hq
    have hr : 2 * q ^ 2 = 8 * (s ^ 2 + s) + 2 := by rw [hs]; ring
    omega
  have hdigits : Nat.digits b 2 = [2] := Nat.digits_of_lt b 2 (by omega) (by omega)
  let k := (Nat.digits b q).length
  let u := b ^ k
  have hEq : (2 * u + q) * b + 2 = 2 * q ^ 2 := by
    simpa [u, k, hdigits] using heq
  have hEvenB : Even b := by
    by_contra h
    have hOddB := Nat.not_even_iff_odd.mp h
    have hOddC : Odd (2 * u + q) := by
      obtain ⟨v, hv⟩ := hq
      exact ⟨u + v, by omega⟩
    have hOddLeft : Odd ((2 * u + q) * b + 2) :=
      (hOddC.mul hOddB).add_even (by decide)
    exact (Nat.not_even_iff_odd.mpr (hEq ▸ hOddLeft)) ⟨q ^ 2, by ring⟩
  have hqu : q < u := Nat.lt_base_pow_length_digits (by omega)
  have hbq : b < q := by
    by_contra! hqb
    have hl := Nat.mul_lt_mul_of_pos_right (show 2 * q < 2 * u + q by omega) hqpos
    have hr := Nat.mul_le_mul_left (2 * u + q) hqb
    nlinarith only [hl, hr, hEq]
  have hkpos : 0 < k := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hqpos.ne')
  have hk2 : 2 ≤ k := by
    by_contra! hk
    have hk1 : k = 1 := by omega
    have hu : u = b := by simp [u, hk1]
    omega
  refine ⟨hEvenB, by omega, hbq, ?_⟩
  by_contra hkEven
  obtain ⟨t, ht⟩ := Nat.not_even_iff_odd.mp hkEven
  let s := 4 * b ^ (t + 1)
  let z := 4 * q - b
  have hz : z + b = 4 * q := Nat.sub_add_cancel (by omega)
  have hzSq := congrArg (fun w : ℕ => w ^ 2) hz
  have hzMul := congrArg (fun w : ℕ => w * b) hz
  have huSq : b * u = (b ^ (t + 1)) ^ 2 := by
    change b * b ^ k = (b ^ (t + 1)) ^ 2
    rw [← pow_succ' b k, show k + 1 = (t + 1) * 2 by omega, pow_mul]
  have hsSq : s ^ 2 = 16 * (b ^ (t + 1)) ^ 2 := by dsimp [s]; ring
  have hdisc : z ^ 2 = s ^ 2 + b ^ 2 + 16 := by
    nlinarith only [hEq, hzSq, hzMul, huSq, hsSq]
  have hsLarge : 4 * b ^ 2 ≤ s :=
    Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) (by omega))
  have hbSq : 4 ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
  have hsl : s ^ 2 < z ^ 2 := by rw [hdisc]; omega
  have hzr : z ^ 2 < (s + 1) ^ 2 := by nlinarith only [hdisc, hsLarge, hbSq]
  have hsz : s < z := lt_of_not_ge fun h => hsl.not_ge (Nat.pow_le_pow_left h 2)
  have hzs : z < s + 1 := lt_of_not_ge fun h => hzr.not_ge (Nat.pow_le_pow_left h 2)
  omega

end OMA.DavisTwicePrimeSquare


namespace OMA.DavisTwicePrimeSquare

/-- The even-width token equation cannot occur when the number is twice
the square of an odd prime. -/
theorem impossible_even_width_equation {q b : ℕ} (hq : q.Prime) (hqOdd : Odd q)
    (hb : 2 ≤ b) (hbEven : Even b) (hbq : b < q)
    (hrEven : Even (Nat.digits b q).length)
    (heq : (2 * b ^ (Nat.digits b q).length + q) * b + 2 = 2 * q ^ 2) : False := by
  obtain ⟨w, hw⟩ := hbEven
  have hbEq : b = 2 * w := by omega
  have hwp : 0 < w := by omega
  let r := (Nat.digits b q).length
  have hr2 : 2 ≤ r := by
    exact (Nat.lt_digits_length_iff (k := 1) (by omega : 1 < b) q).mpr
      (by simpa only [pow_one] using hbq.le)
  have hbMul := congrArg (fun x : ℕ => x * q) hbEq
  have hForm : q ^ 2 = b ^ (r + 1) + w * q + 1 := by
    change (2 * b ^ r + q) * b + 2 = 2 * q ^ 2 at heq
    rw [pow_succ b r]
    nlinarith only [heq, hbMul]
  have hb8 : 8 ≤ b := by
    have h4Square : 4 ∣ b ^ 2 := ⟨w ^ 2, by rw [hbEq]; ring⟩
    have h4Power : 4 ∣ b ^ (r + 1) :=
      h4Square.trans (Nat.pow_dvd_pow b (by omega))
    have h4Sum : 4 ∣ b ^ (r + 1) + w * q := by
      obtain ⟨s, hs⟩ := hqOdd
      have hsq : q ^ 2 = 4 * (s ^ 2 + s) + 1 := by rw [hs]; ring
      exact ⟨s ^ 2 + s, by omega⟩
    have h4Mul : 4 ∣ w * q := by
      simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub h4Sum h4Power
    have hNoTwo : ¬ 2 ∣ q := fun h => (Nat.not_even_iff_odd.mpr hqOdd) (even_iff_two_dvd.mpr h)
    have hCoprime : Nat.Coprime 4 q := by
      simpa using (Nat.prime_two.coprime_iff_not_dvd.mpr hNoTwo).pow_left 2
    have hw4 := Nat.le_of_dvd hwp (hCoprime.dvd_of_dvd_mul_right h4Mul)
    omega
  have hrLt4 : r < 4 := by
    by_contra! hr4
    have hqLo : b ^ (r - 1) ≤ q :=
      (Nat.lt_digits_length_iff (by omega : 1 < b) q).mp (show r - 1 < r by omega)
    have hpowLe : 2 * b ^ (r + 1) ≤ q ^ 2 := by
      calc
        2 * b ^ (r + 1) ≤ b ^ (r + 2) := by
          change 2 * b ^ (r + 1) ≤ b ^ ((r + 1) + 1)
          rw [pow_succ' b (r + 1)]
          exact Nat.mul_le_mul_right _ hb
        _ ≤ b ^ ((r - 1) * 2) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = (b ^ (r - 1)) ^ 2 := pow_mul _ _ _
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hqLo 2
    have hqMul : b * q + q ≤ q * q := by
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    have hmulLt : b * q + 2 < q ^ 2 := by
      have hq2 : 2 < q := by omega
      nlinarith only [hqMul, hq2]
    nlinarith only [hForm, hpowLe, hmulLt, hbMul]
  have hrEq : r = 2 := by
    have he : Even r := hrEven
    obtain ⟨k, hk⟩ := he
    omega
  rw [hrEq] at hForm
  change q ^ 2 = b ^ 3 + w * q + 1 at hForm
  have hCubeLt : b ^ 3 < q ^ 2 := by omega
  have hqBig : b + 1 < q := by
    have hCubeGe : (b + 1) ^ 2 ≤ b ^ 3 := by
      calc
        (b + 1) ^ 2 ≤ (2 * b) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        _ = 4 * b ^ 2 := by ring
        _ ≤ b ^ 3 := by
          change 4 * b ^ 2 ≤ b ^ (2 + 1)
          rw [pow_succ' b 2]
          exact Nat.mul_le_mul_right _ (by omega)
    by_contra! hle
    exact hCubeLt.not_ge ((Nat.pow_le_pow_left hle 2).trans hCubeGe)
  let S := b * (b - 1) + 1
  have hSum : S + b = b ^ 2 + 1 := by
    dsimp [S]
    have h := congrArg (fun x : ℕ => b * x) (Nat.sub_add_cancel (show 1 ≤ b by omega))
    nlinarith only [h]
  have hFactor : (b + 1) * S = b ^ 3 + 1 := by
    have h := congrArg (fun x : ℕ => (b + 1) * x) hSum
    nlinarith only [h]
  have hQFactor : q * (q - w) = b ^ 3 + 1 := by
    rw [Nat.mul_sub_left_distrib, ← pow_two, Nat.mul_comm q w]
    omega
  have hqDvd : q ∣ (b + 1) * S := by
    rw [hFactor, ← hQFactor]
    exact Nat.dvd_mul_right _ _
  have hqDvdS : q ∣ S := (hq.dvd_mul.mp hqDvd).resolve_left fun h =>
    hqBig.not_ge (Nat.le_of_dvd (Nat.succ_pos _) h)
  obtain ⟨k, hk⟩ := hqDvdS
  have hCancel : q - w = (b + 1) * k := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      q * (q - w) = (b + 1) * S := hQFactor.trans hFactor.symm
      _ = q * ((b + 1) * k) := by rw [hk]; ring
  have hqRep : q = w + (b + 1) * k := by omega
  have hkSq : k ^ 2 < b := by
    have hbound : (b + 1) * k ^ 2 ≤ S := by
      rw [hk, hqRep]
      nlinarith only [Nat.zero_le (w * k)]
    have hSLt : S < b ^ 2 := by omega
    by_contra! hge
    have hlow := Nat.mul_le_mul_left (b + 1) hge
    nlinarith only [hbound, hlow, hSLt, hb8]
  have hDiv : b + 1 ∣ 2 * S + k := by
    refine ⟨k * (2 * k + 1), ?_⟩
    rw [hk, hqRep]
    have hbK := congrArg (fun x : ℕ => x * k) hbEq
    nlinarith only [hbK]
  have hTranslate : 2 * S + k = (b + 1) * (2 * (b - 2)) + (k + 6) := by
    have h := congrArg (fun x : ℕ => 2 * (b + 1) * x) (Nat.sub_add_cancel (show 2 ≤ b from hb))
    nlinarith only [hSum, h]
  rw [hTranslate] at hDiv
  have hRem : b + 1 ∣ k + 6 := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.dvd_sub hDiv (Nat.dvd_mul_right (b + 1) (2 * (b - 2)))
  have hBelow : k + 6 < b + 1 := by
    by_contra! hge
    have hk3 : 3 * k ≤ k ^ 2 := by
      simpa only [pow_two] using Nat.mul_le_mul_right k (show 3 ≤ k by omega)
    omega
  exact hBelow.not_ge (Nat.le_of_dvd (by omega) hRem)

end OMA.DavisTwicePrimeSquare

namespace OMA.DavisTwicePrimeSquare

open OMA.S_oeis_a384537

/-- Convert the exact Davis predicate for `2*q²` into its three-token arithmetic. -/
theorem normalised_equation {q b : ℕ} (hq : q.Prime) (hqTwo : 2 < q)
    (hd : IsDavisIn (2 * q ^ 2) b) :
    Even b ∧ 2 < b ∧ b < q ∧ Even (Nat.digits b q).length ∧
      (2 * b ^ (Nat.digits b q).length + q) * b + 2 = 2 * q ^ 2 := by
  have hTokens : factorTokens (2 * q ^ 2) = [2, q, 2] := by
    simpa using OMA.DavisWidth.factorTokens_two_prime_powers
      (a := 1) (e := 2) Nat.prime_two hq hqTwo (by decide) (by decide)
  have hEq : (2 * b ^ (Nat.digits b q).length + q) * b ^ (Nat.digits b 2).length + 2 =
      2 * q ^ 2 := by
    simpa [concatenate, hTokens] using hd.2.2.2
  have hOdd : Odd q := hq.odd_of_ne_two hqTwo.ne'
  obtain ⟨hEven, hBase, hLT, hWidth⟩ := base_even_lt_and_width_even hOdd hd.1 hEq
  have hLast : Nat.digits b 2 = [2] := Nat.digits_of_lt b 2 (by omega) hBase
  exact ⟨hEven, hBase, hLT, hWidth, by simpa [hLast] using hEq⟩

end OMA.DavisTwicePrimeSquare

namespace OMA.DavisTwicePrimeSquare

open OMA.S_oeis_a384537

/-- No even number `2*q²` with q an odd prime is a Davis number. -/
theorem not_davis_of_two_mul_prime_square {q b : ℕ} (hq : q.Prime) (hqTwo : 2 < q) :
    ¬ IsDavisIn (2 * q ^ 2) b := by
  intro hd
  obtain ⟨hEven, _, hLT, hWidth, hEq⟩ := normalised_equation hq hqTwo hd
  exact impossible_even_width_equation hq (hq.odd_of_ne_two hqTwo.ne')
    hd.1 hEven hLT hWidth hEq

/-- No number p*q² for primes p<q is a Davis number. -/
theorem not_davis_of_prime_mul_prime_square {p q b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) : ¬ IsDavisIn (p * q ^ 2) b := by
  have hqTwo : 2 < q := lt_of_le_of_lt hp.two_le hpq
  by_cases hpTwo : p = 2
  · subst p
    exact not_davis_of_two_mul_prime_square hq hqTwo
  · simpa using OMA.DavisWidth.not_davis_two_odd_prime_powers
      (a := 1) (e := 2) (b := b) hp hq hpq (hp.odd_of_ne_two hpTwo)
      (hq.odd_of_ne_two hqTwo.ne') (by decide) (Or.inl rfl) (by decide) (by decide)

end OMA.DavisTwicePrimeSquare

namespace OMA.DavisPrimeTimesPrimePower

private theorem exponent_growth (k : ℕ) :
    2 * (6 + k) ^ 3 + (6 + k) ^ 2 + (6 + k) < 2 * 3 ^ (5 + k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hstep :
        2 * (6 + (k + 1)) ^ 3 + (6 + (k + 1)) ^ 2 + (6 + (k + 1)) ≤
          3 * (2 * (6 + k) ^ 3 + (6 + k) ^ 2 + (6 + k)) := by
      have hdiff : 3 * (2 * (6 + k) ^ 3 + (6 + k) ^ 2 + (6 + k)) =
          2 * (6 + (k + 1)) ^ 3 + (6 + (k + 1)) ^ 2 + (6 + (k + 1)) +
            (4 * k ^ 3 + 68 * k ^ 2 + 378 * k + 680) := by ring
      omega
    calc
      _ ≤ 3 * (2 * (6 + k) ^ 3 + (6 + k) ^ 2 + (6 + k)) := hstep
      _ < 3 * (2 * 3 ^ (5 + k)) := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2 * 3 ^ (5 + (k + 1)) := by
        rw [show 5 + (k + 1) = (5 + k) + 1 by omega, pow_succ]
        ring

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem small_exclusion : ∀ p q e b : Fin 6,
    (p : ℕ).Prime → (q : ℕ).Prime → (p : ℕ) < q → 3 ≤ (e : ℕ) →
    2 ≤ (b : ℕ) → (b : ℕ) ≤ e →
    ((p : ℕ) * (b : ℕ) ^ (Nat.digits b q).length + q) *
        (b : ℕ) ^ (Nat.digits b e).length + e ≠ (p : ℕ) * (q : ℕ) ^ (e : ℕ) := by
  decide

private theorem exponent_lt_base {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (hb : 2 ≤ b)
    (h : (p * b ^ (Nat.digits b q).length + q) * b ^ (Nat.digits b e).length + e =
      p * q ^ e) : e < b := by
  by_contra! hbe
  have hq3 : 3 ≤ q := by have := hp.two_le; omega
  let U := b ^ (Nat.digits b q).length
  let V := b ^ (Nat.digits b e).length
  change (p * U + q) * V + e = p * q ^ e at h
  have hU : U ≤ e * q := (Nat.base_pow_length_digits_le b q (by omega) hq.ne_zero).trans
    (Nat.mul_le_mul_right q hbe)
  have hV : V ≤ e * e := (Nat.base_pow_length_digits_le b e (by omega) (by omega)).trans
    (Nat.mul_le_mul_right e hbe)
  have hqe : q ^ (e - 1) * q = q ^ e := by
    rw [← pow_succ, show e - 1 + 1 = e by omega]
  have hbound : p * q ^ (e - 1) ≤ p * e ^ 3 + e ^ 2 + e := by
    refine Nat.le_of_mul_le_mul_right ?_ hq.pos
    calc
      p * q ^ (e - 1) * q = p * q ^ e := by rw [mul_assoc, hqe]
      _ = (p * U + q) * V + e := h.symm
      _ ≤ (p * (e * q) + q) * (e * e) + e := by gcongr
      _ = (p * e ^ 3 + e ^ 2) * q + e := by ring
      _ ≤ (p * e ^ 3 + e ^ 2) * q + e * q :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_right e hq.pos) _
      _ = (p * e ^ 3 + e ^ 2 + e) * q := by ring
  have htwo : 2 * q ^ (e - 1) ≤ 2 * e ^ 3 + e ^ 2 + e := by
    by_cases hle : q ^ (e - 1) ≤ e ^ 3
    · omega
    · have hpBound : p * (q ^ (e - 1) - e ^ 3) ≤ e ^ 2 + e := by
        rw [Nat.mul_sub_left_distrib]
        omega
      have := (Nat.mul_le_mul_right (q ^ (e - 1) - e ^ 3) hp.two_le).trans hpBound
      omega
  have he5 : e ≤ 5 := by
    by_contra! he6
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 6 ≤ e by omega)
    have hqpow : 3 ^ (5 + k) ≤ q ^ (6 + k - 1) := by
      rw [show 6 + k - 1 = 5 + k by omega]
      exact Nat.pow_le_pow_left hq3 _
    have := exponent_growth k
    omega
  have hq5 : q ≤ 5 := by
    by_contra! hq6
    have hqpow := Nat.pow_le_pow_left (show 6 ≤ q by omega) (e - 1)
    interval_cases e <;> norm_num at hqpow htwo <;> omega
  exact small_exclusion ⟨p, by omega⟩ ⟨q, by omega⟩ ⟨e, by omega⟩ ⟨b, by omega⟩
    hp hq hpq he hb hbe h

/-- A matching base for the tokens `[p, q, e]` lies above both tail tokens. -/
theorem base_gt_tokens {p q e b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (hb : 2 ≤ b)
    (h : (p * b ^ (Nat.digits b q).length + q) * b ^ (Nat.digits b e).length + e =
      p * q ^ e) : max e q < b := by
  have heb := exponent_lt_base hp hq hpq he hb h
  rw [Nat.digits_of_lt b e (by omega) heb] at h
  simp only [List.length_singleton, pow_one] at h
  refine max_lt_iff.mpr ⟨heb, ?_⟩
  by_contra! hbq
  rcases lt_or_eq_of_le hbq with hbq | hbqEq
  · have hU := Nat.base_pow_length_digits_le b q (by omega) hq.ne_zero
    have hqle : q ≤ p * q := Nat.le_mul_of_pos_left q hp.pos
    have hE : e < p * (b * q) + p * q :=
      (heb.trans hbq).trans_le (hqle.trans (by omega))
    have hlt : p * q ^ e < p * q ^ 3 := by
      calc
        p * q ^ e = (p * b ^ (Nat.digits b q).length + q) * b + e := h.symm
        _ ≤ (p * (b * q) + q) * b + e := by gcongr
        _ ≤ (p * (b * q) + p * q) * b + e := by gcongr
        _ < (p * (b * q) + p * q) * b + (p * (b * q) + p * q) :=
          Nat.add_lt_add_left hE _
        _ = p * q * (b + 1) ^ 2 := by ring
        _ ≤ p * q * q ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
        _ = p * q ^ 3 := by ring
    exact hlt.not_ge (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hq.pos he))
  · subst b
    have hq2 := hq.two_le
    have hdigits : Nat.digits q q = [0, 1] := by
      simpa only [Nat.mul_one, Nat.digits_of_lt q 1 (by decide) (by omega)] using
        Nat.digits_base_mul (b := q) (m := 1) (by omega) (by decide)
    rw [hdigits] at h
    have heq : p * q ^ e = p * q ^ 3 + q ^ 2 + e := by
      simp only [List.length_cons, List.length_nil] at h
      rw [← h]
      ring
    have hq2le : q ≤ q ^ 2 := by
      simpa only [pow_two, one_mul] using Nat.mul_le_mul_right q (show 1 ≤ q by omega)
    have hq3le : 2 * q ^ 2 ≤ q ^ 3 := by
      calc
        _ ≤ q * q ^ 2 := Nat.mul_le_mul_right _ hq2
        _ = _ := by ring
    have hq3lt : q ^ 2 + e < q ^ 3 := by omega
    have hpq3le : q ^ 3 ≤ p * q ^ 3 := Nat.le_mul_of_pos_left _ hp.pos
    have hpq4le : p * q ^ 3 + p * q ^ 3 ≤ p * q ^ 4 := by
      have hh := Nat.mul_le_mul_right (p * q ^ 3) hq2
      calc
        _ = 2 * (p * q ^ 3) := by ring
        _ ≤ q * (p * q ^ 3) := hh
        _ = _ := by ring
    rcases eq_or_lt_of_le he with rfl | hh
    · omega
    · have hq4pe : p * q ^ 4 ≤ p * q ^ e :=
        Nat.mul_le_mul_left p (Nat.pow_le_pow_right hq.pos (by omega))
      omega

theorem unique_base {p q e b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hB : (p * b ^ (Nat.digits b q).length + q) * b ^ (Nat.digits b e).length + e =
      p * q ^ e)
    (hC : (p * c ^ (Nat.digits c q).length + q) * c ^ (Nat.digits c e).length + e =
      p * q ^ e) : b = c := by
  have form {x : ℕ} (hx : 2 ≤ x)
      (h : (p * x ^ (Nat.digits x q).length + q) * x ^ (Nat.digits x e).length + e =
        p * q ^ e) : p * x ^ 2 + q * x + e = p * q ^ e := by
    have bounds := max_lt_iff.mp (base_gt_tokens hp hq hpq he hx h)
    rw [Nat.digits_of_lt x q hq.ne_zero bounds.2,
      Nat.digits_of_lt x e (by omega) bounds.1] at h
    simp only [List.length_singleton, pow_one] at h
    rw [← h]
    ring
  have mono : StrictMono (fun x : ℕ => p * x ^ 2 + q * x + e) := by
    intro x y hxy
    exact Nat.add_lt_add_right (Nat.add_lt_add_of_le_of_lt
      (Nat.mul_le_mul_left p (Nat.pow_le_pow_left hxy.le 2))
      (Nat.mul_lt_mul_of_pos_left hxy hq.pos)) e
  exact mono.injective ((form hb hB).trans (form hc hC).symm)

end OMA.DavisPrimeTimesPrimePower

namespace OMA.DavisPrimeTimesPrimePower

open OMA.S_oeis_a384537

/-- For distinct primes p < q, p*q^e has at most one Davis base. -/
theorem unique_base_of_davis {p q e b c : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (he : 0 < e) (hb : IsDavisIn (p * q ^ e) b) (hc : IsDavisIn (p * q ^ e) c) :
    b = c := by
  by_cases heOne : e = 1
  · subst e
    have hTokens : factorTokens (p * q ^ 1) = [p, q] := by
      simpa using OMA.DavisWidth.factorTokens_two_prime_powers
        (a := 1) (e := 1) hp hq hpq (by decide) (by decide)
    have hlt := OMA.DavisSquarefree.prod_lt_concatenate
      (Nat.lt_of_lt_of_le (by decide : 1 < 2) hb.1) (tokens := [p, q])
      (by simp) (by simp [hp.pos, hq.pos])
    have heq := hb.2.2.2
    rw [hTokens] at heq
    rw [heq] at hlt
    simp at hlt
  by_cases heTwo : e = 2
  · subst e
    exact (OMA.DavisTwicePrimeSquare.not_davis_of_prime_mul_prime_square hp hq hpq hb).elim
  have hTokens : factorTokens (p * q ^ e) = [p, q, e] := by
    simpa [show 1 < e by omega] using OMA.DavisWidth.factorTokens_two_prime_powers
      (a := 1) (e := e) hp hq hpq (by decide) he
  have equation {x : ℕ} (hx : IsDavisIn (p * q ^ e) x) :
      (p * x ^ (Nat.digits x q).length + q) * x ^ (Nat.digits x e).length + e =
        p * q ^ e := by
    simpa [concatenate, hTokens] using hx.2.2.2
  exact unique_base hp hq hpq (by omega) hb.1 hc.1 (equation hb) (equation hc)

end OMA.DavisPrimeTimesPrimePower

namespace OMA.DavisWidth

open OMA.S_oeis_a384537

private theorem foldl_append_add_one_le (b : ℕ) (hb : 1 < b) (tokens : List ℕ)
    (hpos : ∀ t ∈ tokens, 0 < t) (acc : ℕ) :
    tokens.foldl (fun a t => a * b ^ (Nat.digits b t).length + t) acc + 1 ≤
      (acc + 1) * b ^ tokens.length * tokens.prod := by
  induction tokens generalizing acc with
  | nil => simp
  | cons t ts ih =>
    have ht : 0 < t := hpos t List.mem_cons_self
    have hts : ∀ x ∈ ts, 0 < x := fun x hx => hpos x (List.mem_cons_of_mem _ hx)
    let place := b ^ (Nat.digits b t).length
    have hlt : t < place := (Nat.digits_length_le_iff hb t).mp le_rfl
    have hle : place ≤ b * t := Nat.base_pow_length_digits_le b t hb ht.ne'
    have hstep : acc * place + t + 1 ≤ (acc + 1) * (b * t) := by
      calc
        _ ≤ acc * place + place := by omega
        _ = (acc + 1) * place := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hle
    calc
      _ ≤ (acc * place + t + 1) * b ^ ts.length * ts.prod := ih hts _
      _ ≤ ((acc + 1) * (b * t)) * b ^ ts.length * ts.prod := by gcongr
      _ = _ := by simp only [List.length_cons, List.prod_cons, pow_succ]; ring

/-- If the number exceeds the token product bound for bases at most `M`,
any base realizing the concatenation lies strictly above `M`. -/
theorem base_gt_of_token_size_bound {n b p M : ℕ} {ts : List ℕ}
    (hTokens : factorTokens n = p :: ts) (hpos : ∀ t ∈ ts, 0 < t)
    (hsize : (p + 1) * M ^ ts.length * ts.prod ≤ n) (hd : IsDavisIn n b) : M < b := by
  by_contra! hbM
  have hb : 1 < b := Nat.lt_of_lt_of_le (by decide : 1 < 2) hd.1
  have hBound := foldl_append_add_one_le b hb ts hpos p
  have heq := hd.2.2.2
  rw [hTokens] at heq
  simp only [concatenate, List.foldl_cons, Nat.zero_mul, Nat.zero_add] at heq
  rw [heq] at hBound
  have hIncrease : (p + 1) * b ^ ts.length * ts.prod ≤ (p + 1) * M ^ ts.length * ts.prod :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbM _))
  exact (Nat.not_succ_le_self n) (hBound.trans (hIncrease.trans hsize))

end OMA.DavisWidth

namespace OMA.DavisPrimePowerTimesPrimeSmallBase

private theorem cube_step {n : ℕ} (hn : 4 ≤ n) : (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hdiff : 2 * (4 + k) ^ 3 = (4 + k + 1) ^ 3 + (k ^ 3 + 9 * k ^ 2 + 21 * k + 3) := by
    ring
  omega

private theorem two_pow_ge_cube (k : ℕ) : 3 * (13 + k) ^ 3 ≤ 2 ^ (13 + k) := by
  induction k with
  | zero => decide
  | succ k ih =>
    change 3 * (13 + k + 1) ^ 3 ≤ 2 ^ (13 + k + 1)
    rw [pow_succ (2 : ℕ) (13 + k)]
    calc
      _ ≤ 3 * (2 * (13 + k) ^ 3) := Nat.mul_le_mul_left _ (cube_step (by omega))
      _ = 2 * (3 * (13 + k) ^ 3) := by ring
      _ ≤ 2 * 2 ^ (13 + k) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

private theorem exponent_bound {p e : ℕ} (hp : 2 ≤ p)
    (hbound : p ^ e < (p + 1) * e ^ 3) : e ≤ 12 := by
  by_contra! hlarge
  have he13 : 13 ≤ e := by omega
  have hpow : 3 * e ^ 3 ≤ 2 ^ e := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he13
    exact two_pow_ge_cube k
  have hpow2 : 2 ^ (e - 1) * 2 = 2 ^ e := by
    rw [← pow_succ, show e - 1 + 1 = e by omega]
  have hscale : 2 * ((p + 1) * e ^ 3) ≤ 2 * (p * 2 ^ (e - 1)) := by
    calc
      _ = (2 * (p + 1)) * e ^ 3 := by ring
      _ ≤ (3 * p) * e ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ = p * (3 * e ^ 3) := by ring
      _ ≤ p * (2 ^ e) := Nat.mul_le_mul_left _ hpow
      _ = _ := by rw [← hpow2]; ring
  have hcontra : (p + 1) * e ^ 3 ≤ p ^ e := by
    calc
      _ ≤ p * 2 ^ (e - 1) := by omega
      _ ≤ p * p ^ (e - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
      _ = _ := by rw [Nat.mul_comm, ← pow_succ, show e - 1 + 1 = e by omega]
  exact hbound.not_ge hcontra

private theorem prime_bound {p e : ℕ} (he : 3 ≤ e)
    (hbound : p ^ e < (p + 1) * e ^ 3) : p ≤ 5 := by
  by_contra! hp6
  have hp6' : 6 ≤ p := by omega
  have hcubes (n : ℕ) (hn : 3 ≤ n) : (n + 1) ^ 3 ≤ 3 * n ^ 3 := by
    by_cases hn3 : n = 3
    · subst n
      decide
    · have := cube_step (show 4 ≤ n by omega)
      omega
  have hlower (k : ℕ) : (p + 1) * (3 + k) ^ 3 ≤ p ^ (3 + k) := by
    induction k with
    | zero =>
      calc
        (p + 1) * 3 ^ 3 ≤ p * 6 ^ 2 := by omega
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp6' _)
        _ = p ^ 3 := by ring
    | succ k ih =>
      change (p + 1) * (3 + k + 1) ^ 3 ≤ p ^ (3 + k + 1)
      rw [pow_succ p (3 + k)]
      calc
        _ ≤ (p + 1) * (3 * (3 + k) ^ 3) := Nat.mul_le_mul_left _ (hcubes _ (by omega))
        _ = 3 * ((p + 1) * (3 + k) ^ 3) := by ring
        _ ≤ 3 * p ^ (3 + k) := Nat.mul_le_mul_left _ ih
        _ ≤ p * p ^ (3 + k) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  exact hbound.not_ge (hlower k)

/- The width of the last token is at most ten. The equation determines
that token from the exponent, base, and width, so the certificate does not
need to enumerate primes up to the last-token bound. -/
set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
private theorem small_exclusion :
    ∀ (p : Fin 6) (e b : Fin 13),
      p.val.Prime → 3 ≤ e.val → 2 ≤ b.val → b.val ≤ e.val →
      p.val ^ e.val < (p.val + 1) * e.val ^ 3 →
      ∀ r : Fin 11,
        let headValue := p.val * b.val ^ (Nat.digits b.val e.val).length + e.val
        let q := headValue * b.val ^ r.val / (p.val ^ e.val - 1)
        p.val < q → q ≤ 732 → r.val = (Nat.digits b.val q).length → q.Prime →
        headValue * b.val ^ r.val + q ≠ p.val ^ e.val * q := by
  decide +kernel

/-- In the token equation for a prime power followed by a larger prime,
the exponent always fits in one digit. -/
theorem exponent_lt_base {p e q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (hb : 2 ≤ b)
    (h : (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q) : e < b := by
  by_contra! hbe
  let P := p * b ^ (Nat.digits b e).length + e
  let r := (Nat.digits b q).length
  change P * b ^ r + q = p ^ e * q at h
  have hP : P ≤ p * e ^ 2 + e := by
    have hdigits : b ^ (Nat.digits b e).length ≤ e ^ 2 :=
      (Nat.base_pow_length_digits_le b e (by omega) (by omega)).trans
        (by simpa only [pow_two] using Nat.mul_le_mul_right e hbe)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left p hdigits) e
  have hshift : b ^ r ≤ e * q :=
    (Nat.base_pow_length_digits_le b q (by omega) hq.ne_zero).trans
      (Nat.mul_le_mul_right q hbe)
  have hpbound : p ^ e ≤ p * e ^ 3 + e ^ 2 + 1 := by
    refine Nat.le_of_mul_le_mul_right ?_ hq.pos
    calc
      p ^ e * q = P * b ^ r + q := h.symm
      _ ≤ (p * e ^ 2 + e) * (e * q) + q := Nat.add_le_add_right (Nat.mul_le_mul hP hshift) q
      _ = _ := by ring
  have hcube : e ^ 2 + 1 < e ^ 3 := by
    have he2 : 2 ≤ e ^ 2 := (by decide : 2 ≤ (3 : ℕ) ^ 2).trans (Nat.pow_le_pow_left he _)
    calc
      _ < 2 * e ^ 2 := by omega
      _ ≤ e * e ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hbound : p ^ e < (p + 1) * e ^ 3 := by
    calc
      _ ≤ p * e ^ 3 + e ^ 2 + 1 := hpbound
      _ < p * e ^ 3 + e ^ 3 := by omega
      _ = _ := by ring
  have he12 := exponent_bound hp.two_le hbound
  have hp5 := prime_bound he hbound
  have hpe : 1 ≤ p ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hEq : P * b ^ r = (p ^ e - 1) * q := by
    have hsplit : (p ^ e - 1) * q + q = p ^ e * q := by
      calc
        _ = (p ^ e - 1) * q + 1 * q := by rw [one_mul]
        _ = (p ^ e - 1 + 1) * q := (Nat.add_mul ..).symm
        _ = _ := by rw [Nat.sub_add_cancel hpe]
    omega
  have hdiv : q ∣ P * b ^ r := by rw [hEq]; exact dvd_mul_left _ _
  have hq732 : q ≤ 732 := by
    rcases hq.dvd_mul.mp hdiv with hqP | hqb
    · have hPpos : 0 < P := by dsimp [P]; omega
      calc
        _ ≤ P := Nat.le_of_dvd hPpos hqP
        _ ≤ p * e ^ 2 + e := hP
        _ ≤ 5 * 12 ^ 2 + 12 := Nat.add_le_add
          (Nat.mul_le_mul hp5 (Nat.pow_le_pow_left he12 _)) he12
        _ = 732 := by decide
    · exact (Nat.le_of_dvd (by omega) (hq.dvd_of_dvd_pow hqb)).trans (by omega)
  have hr10 : r ≤ 10 := by
    apply (Nat.digits_length_le_iff (b := b) (k := 10) (by omega) q).mpr
    exact (show q < (2 : ℕ) ^ 10 by omega).trans_le (Nat.pow_le_pow_left hb _)
  have hqValue : P * b ^ r / (p ^ e - 1) = q := by
    have hpow : 1 < p ^ e := Nat.one_lt_pow (by omega) hp.one_lt
    rw [hEq, Nat.mul_div_cancel_left _ (by omega)]
  have hsmall := small_exclusion ⟨p, by omega⟩ ⟨e, by omega⟩ ⟨b, by omega⟩
    hp he hb hbe hbound ⟨r, by omega⟩
  change p < P * b ^ r / (p ^ e - 1) → P * b ^ r / (p ^ e - 1) ≤ 732 →
    r = (Nat.digits b (P * b ^ r / (p ^ e - 1))).length →
    (P * b ^ r / (p ^ e - 1)).Prime →
    P * b ^ r + P * b ^ r / (p ^ e - 1) ≠ p ^ e * (P * b ^ r / (p ^ e - 1)) at hsmall
  rw [hqValue] at hsmall
  exact hsmall hpq hq732 rfl hq h

end OMA.DavisPrimePowerTimesPrimeSmallBase

namespace OMA.DavisPrimePowerTimesPrimeMiddle

private theorem short_exponent_residual {p e q b : ℕ} (hp : p.Prime) (he : 0 < e)
    (heb : e < b)
    (h : (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q) : (p * b + e) * b ^ (Nat.digits b q).length = (p ^ e - 1) * q := by
  have hp1 : 1 ≤ p ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hshift : p ^ e * q = (p ^ e - 1) * q + q := by
    calc
      _ = (p ^ e - 1 + 1) * q := by rw [Nat.sub_add_cancel hp1]
      _ = _ := by ring
  simpa only [Nat.digits_of_lt b e he.ne' heb, List.length_singleton, pow_one,
    hshift, Nat.add_right_cancel_iff] using h

private theorem last_prime_dvd_coefficient {p e q b : ℕ} (hq : q.Prime)
    (hb : 0 < b) (hbq : b < q)
    (h : (p * b + e) * b ^ (Nat.digits b q).length = (p ^ e - 1) * q) :
    q ∣ p * b + e := by
  have hdiv : q ∣ (p * b + e) * b ^ (Nat.digits b q).length := by
    rw [h]
    exact dvd_mul_left _ _
  exact (hq.dvd_mul.mp hdiv).resolve_right fun hd =>
    hbq.not_ge (Nat.le_of_dvd hb (hq.dvd_of_dvd_pow hd))

/-- When both bases exceed the exponent and are below the last prime, the
divisibility condition fixes the base modulo that prime. -/
theorem below_prime_unique {p e q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 0 < e) (heb : e < b) (hec : e < c) (hbq : b < q) (hcq : c < q)
    (hB : (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q)
    (hC : (p * c ^ (Nat.digits c e).length + e) * c ^ (Nat.digits c q).length + q =
      p ^ e * q) : b = c := by
  have hdB := last_prime_dvd_coefficient hq (he.trans heb) hbq (short_exponent_residual hp he heb hB)
  have hdC := last_prime_dvd_coefficient hq (he.trans hec) hcq (short_exponent_residual hp he hec hC)
  have hpnd : ¬ q ∣ p := fun hd => hpq.not_ge (Nat.le_of_dvd hp.pos hd)
  have clash {x y : ℕ} (hxy : x < y) (hyq : y < q)
      (hx : q ∣ p * x + e) (hy : q ∣ p * y + e) : False := by
    have hd := Nat.dvd_sub hy hx
    rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] at hd
    have hdiff := (hq.dvd_mul.mp hd).resolve_left hpnd
    have hqle := Nat.le_of_dvd (show 0 < y - x by omega) hdiff
    omega
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (clash hbc hcq hdB hdC).elim
  · exact hbc
  · exact (clash hcb hbq hdC hdB).elim

private theorem prime_base_residual {p e q : ℕ} (hp : p.Prime) (hq : q.Prime) (he : 0 < e)
    (heq : e < q)
    (h : (p * q ^ (Nat.digits q e).length + e) * q ^ (Nat.digits q q).length + q =
      p ^ e * q) : p ^ e - 1 = (p * q + e) * q := by
  have hdigits : Nat.digits q q = [0, 1] := by
    simpa only [Nat.mul_one, Nat.digits_of_lt q 1 (by decide) hq.one_lt] using
      Nat.digits_base_mul (b := q) (m := 1) hq.one_lt (by decide)
  have hres := short_exponent_residual hp he heq h
  rw [hdigits] at hres
  simp only [List.length_cons, List.length_nil] at hres
  apply Nat.eq_of_mul_eq_mul_right hq.pos
  calc
    _ = (p * q + e) * q ^ 2 := hres.symm
    _ = _ := by ring

private theorem below_prime_base_clash {p e q b : ℕ} (hq : q.Prime)
    (hpq : p < q) (he : 0 < e) (heb : e < b) (hbq : b < q)
    (hQ : p ^ e - 1 = (p * q + e) * q)
    (h : (p * b + e) * b ^ (Nat.digits b q).length = (p ^ e - 1) * q) : False := by
  obtain ⟨m, hm⟩ := last_prime_dvd_coefficient hq (he.trans heb) hbq h
  have hmpos : 0 < m := by
    by_contra! hm0
    simp [show m = 0 by omega] at hm
    omega
  have hmq : m * q < (p + 1) * q := by
    calc
      _ = p * b + e := by rw [hm, Nat.mul_comm q m]
      _ < p * q + q := by
        exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ hbq.le) (heb.trans hbq)
      _ = _ := by ring
  have hmp : m ≤ p := by have := Nat.lt_of_mul_lt_mul_right hmq; omega
  have hcancel : m * b ^ (Nat.digits b q).length = (p * q + e) * q := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = (p * b + e) * b ^ (Nat.digits b q).length := by rw [hm, mul_assoc]
      _ = (p ^ e - 1) * q := h
      _ = _ := by rw [hQ, Nat.mul_comm]
  have hdiv : q ∣ m * b ^ (Nat.digits b q).length := by
    rw [hcancel]
    exact dvd_mul_left _ _
  rcases hq.dvd_mul.mp hdiv with hd | hd
  · exact (hmp.trans_lt hpq).not_ge (Nat.le_of_dvd hmpos hd)
  · exact hbq.not_ge (Nat.le_of_dvd (he.trans heb) (hq.dvd_of_dvd_pow hd))

private theorem above_prime_base_clash {p e q c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (heq : e < q) (hqc : q < c)
    (hQ : p ^ e - 1 = (p * q + e) * q)
    (hC : (p * c + e) * c = (p * q + e) * q ^ 2) : False := by
  have hq2 : 2 ≤ q := hq.two_le
  have hepos : 0 < e := by omega
  have hend : ¬ q ∣ e := fun hd => heq.not_ge (Nat.le_of_dvd hepos hd)
  have hp1 : 1 ≤ p ^ e := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hp.ne_zero)
  have hpower : p ^ e = (p * q + e) * q + 1 := by
    rw [← hQ, Nat.sub_add_cancel hp1]
  have hdiv : q ^ 2 ∣ (p * c + e) * c := by
    rw [hC]
    exact dvd_mul_left _ _
  have hclt : c < q ^ 2 := by
    by_contra! hq2c
    have hqle : q ≤ p * q := Nat.le_mul_of_pos_left _ hp.pos
    have hcoeff : p * q + e < p * q ^ 2 := by
      calc
        _ < p * q + p * q := Nat.add_lt_add_left (heq.trans_le hqle) _
        _ = 2 * (p * q) := by ring
        _ ≤ q * (p * q) := Nat.mul_le_mul_right _ hq2
        _ = _ := by ring
    have hCsmall := Nat.mul_lt_mul_of_pos_right hcoeff (show 0 < q ^ 2 by positivity)
    have hCle : p * q ^ 2 ≤ p * c + e := (Nat.mul_le_mul_left _ hq2c).trans (by omega)
    have hClarge := Nat.mul_le_mul hCle hq2c
    omega
  have hcnd : ¬ q ∣ c := by
    intro hd
    have hsumnd : ¬ q ∣ p * c + e := fun hsum =>
      hend ((Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd hd p)).mpr hsum)
    have hcop : (q ^ 2).Coprime (p * c + e) := (hq.coprime_iff_not_dvd.mpr hsumnd).pow_left 2
    exact hclt.not_ge (Nat.le_of_dvd (hq.pos.trans hqc) (hcop.dvd_mul_left.mp hdiv))
  have hcop : (q ^ 2).Coprime c := (hq.coprime_iff_not_dvd.mpr hcnd).pow_left 2
  obtain ⟨m, hm⟩ := hcop.dvd_mul_right.mp hdiv
  have hmc : m * c = p * q + e := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < q ^ 2 by positivity)
    calc
      _ = (p * c + e) * c := by rw [hm, mul_assoc]
      _ = (p * q + e) * q ^ 2 := hC
      _ = _ := Nat.mul_comm ..
  have hmpos : 0 < m := by
    by_contra! hm0
    simp [show m = 0 by omega] at hmc
    omega
  have hmp : m ≤ p := by
    have hmq : m * q < (p + 1) * q := by
      calc
        _ < m * c := Nat.mul_lt_mul_of_pos_left hqc hmpos
        _ = p * q + e := hmc
        _ < _ := by rw [Nat.add_mul, one_mul]; omega
    have := Nat.lt_of_mul_lt_mul_right hmq
    omega
  have hsum : p * p * q + e * (p + m) = q ^ 2 * (m * m) := by
    calc
      _ = p * (p * q + e) + e * m := by ring
      _ = (p * c + e) * m := by rw [← hmc]; ring
      _ = _ := by rw [hm]; ring
  have hqsum : q ∣ p + m := by
    have hdivsum : q ∣ p * p * q + e * (p + m) := by
      rw [hsum]
      exact dvd_mul_of_dvd_left (dvd_pow_self q (by decide)) _
    exact (hq.dvd_mul.mp ((Nat.dvd_add_iff_right (dvd_mul_left q (p * p))).mpr hdivsum)).resolve_left hend
  have hqeq : p + m = q := by
    obtain ⟨k, hk⟩ := hqsum
    have hlt : q * k < q * 2 := by rw [← hk, mul_two]; omega
    have hk2 := Nat.lt_of_mul_lt_mul_left hlt
    have hk0 : 0 < k := by
      by_contra! hk0
      simp [show k = 0 by omega] at hk
      omega
    simpa [show k = 1 by omega] using hk
  have hqp : q ≤ 2 * p := by omega
  have hqodd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hp3 : 3 ≤ p := by omega
  have hpodd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hmeven : m % 2 = 0 := by omega
  have hmcEven : (m * c) % 2 = 0 := by rw [Nat.mul_mod, hmeven, zero_mul, Nat.zero_mod]
  have hpqOdd : (p * q) % 2 = 1 := by rw [Nat.mul_mod, hpodd, hqodd]
  have heodd : e % 2 = 1 := by
    have hh := congrArg (· % 2) hmc
    rw [hmcEven, Nat.add_mod, hpqOdd] at hh
    omega
  have hbound : p ^ e ≤ (p + 1) * q ^ 2 := by
    have heq1 : e * q + 1 ≤ q * q := by
      calc
        _ ≤ e * q + q := by omega
        _ = (e + 1) * q := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [hpower]
    calc
      _ = p * q * q + (e * q + 1) := by ring
      _ ≤ p * q * q + q * q := Nat.add_le_add_left heq1 _
      _ = _ := by ring
  have hstrict : (p + 1) * q ^ 2 < p ^ 5 := by
    have hpcube : 4 * (p + 1) < p ^ 3 := by
      calc
        _ < p * 3 ^ 2 := by omega
        _ ≤ p * p ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp3 _)
        _ = _ := by ring
    calc
      _ ≤ (p + 1) * (2 * p) ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqp _)
      _ = (4 * (p + 1)) * p ^ 2 := by ring
      _ < p ^ 3 * p ^ 2 := Nat.mul_lt_mul_of_pos_right hpcube (by positivity)
      _ = _ := by ring
  have helt : e < 5 := by
    by_contra! he5
    have hp5 := Nat.pow_le_pow_right hp.pos he5
    omega
  have he3 : e = 3 := by omega
  have hlarge : p ^ 3 < (p * q + e) * q + 1 := by
    calc
      _ = p * p ^ 2 := by ring
      _ < p * q ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq (by decide)) hp.pos
      _ = p * q * q := by ring
      _ ≤ (p * q + e) * q := Nat.mul_le_mul_right _ (by omega)
      _ < _ := by omega
  rw [he3] at hpower hlarge
  exact hlarge.ne hpower

/-- If the last prime is itself a base, every matching base above the
exponent must coincide with it. -/
theorem prime_base_unique {p e q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (heq : e < q) (heb : e < b)
    (hQ : (p * q ^ (Nat.digits q e).length + e) * q ^ (Nat.digits q q).length + q =
      p ^ e * q)
    (hB : (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q) : b = q := by
  have hepos : 0 < e := by omega
  have hqres := prime_base_residual hp hq hepos heq hQ
  have hbres := short_exponent_residual hp hepos heb hB
  rcases lt_trichotomy b q with hbq | eq | hqb
  · exact (below_prime_base_clash hq hpq hepos heb hbq hqres hbres).elim
  · exact eq
  · rw [Nat.digits_of_lt b q hq.ne_zero hqb, List.length_singleton, pow_one, hqres] at hbres
    have hEq : (p * b + e) * b = (p * q + e) * q ^ 2 := by
      rw [hbres]
      ring
    exact (above_prime_base_clash hp hq hpq he heq hqb hqres hEq).elim

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisPrimePowerTimesPrimeMiddle

/-- A base below the final prime has two digits for that prime. Its residual
divides as `p^e - 1 = m*b²` with a coefficient strictly smaller than `p`. -/
theorem below_prime_square_form {p e q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : 3 ≤ e) (heb : e < b) (hbq : b < q)
    (h : (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q) : p < b ∧ (Nat.digits b q).length = 2 ∧
        ∃ m : ℕ, 0 < m ∧ m < p ∧ p * b + e = q * m ∧ p ^ e - 1 = m * b ^ 2 := by
  have hepos : 0 < e := by omega
  have hbpos := hepos.trans heb
  have hP := pow_pos hp.pos e
  let r := (Nat.digits b q).length
  have hres := short_exponent_residual hp hepos heb h
  have hdiv := last_prime_dvd_coefficient hq hbpos hbq hres
  obtain ⟨m, hm⟩ := hdiv
  have hform : p ^ e - 1 = m * b ^ r := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = (p ^ e - 1) * q := Nat.mul_comm _ _
      _ = (p * b + e) * b ^ r := hres.symm
      _ = _ := by rw [hm, Nat.mul_assoc]
  have hpN : ¬ p ∣ p ^ e - 1 := by
    intro hd
    have hsum : p ∣ (p ^ e - 1) + 1 := by
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hP)]
      exact dvd_pow_self p hepos.ne'
    have hOne := (Nat.dvd_add_iff_right hd).mpr hsum
    have hp2 := hp.two_le
    have := Nat.le_of_dvd (by decide : 0 < 1) hOne
    omega
  have hrpos : 0 < r := List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hq.ne_zero)
  have hnpb : ¬ p ∣ b := by
    intro hd
    apply hpN
    rw [hform]
    exact Nat.dvd_mul_left_of_dvd (hd.pow hrpos.ne') m
  have hCoeff : p * b + e < (p + 1) * b := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_lt_add_left heb _
  have hrLe : b ^ r ≤ b * q := Nat.base_pow_length_digits_le b q (by omega) hq.ne_zero
  have hUpper : p ^ e - 1 ≤ (p * b + e) * b := by
    apply Nat.le_of_mul_le_mul_right ?_ hq.pos
    calc
      _ = (p * b + e) * b ^ r := hres.symm
      _ ≤ (p * b + e) * (b * q) := Nat.mul_le_mul_left _ hrLe
      _ = _ := by ring
  have hstrict : p ^ e - 1 < (p + 1) * b ^ 2 := by
    refine hUpper.trans_lt ?_
    simpa only [pow_two, mul_assoc] using Nat.mul_lt_mul_of_pos_right hCoeff hbpos
  have hp_lt_b : p < b := by
    by_contra! hbp
    have hne : b ≠ p := by
      intro hEq
      subst p
      exact hnpb (dvd_refl b)
    have hbSucc : b + 1 ≤ p := by omega
    have hpb : (p + 1) * b ≤ p * p := by
      rw [Nat.add_mul, Nat.one_mul]
      calc
        p * b + b ≤ p * b + p := Nat.add_le_add_left hbp _
        _ = p * (b + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hbSucc
    have hone : 1 ≤ p * p := Nat.succ_le_of_lt (Nat.mul_pos hp.pos hp.pos)
    have hsmall : (p + 1) * b ^ 2 + 1 ≤ p ^ 3 := by
      calc
        _ ≤ p * p * b + 1 := by
          simpa only [pow_two, mul_assoc] using Nat.add_le_add_right (Nat.mul_le_mul_right b hpb) 1
        _ ≤ p * p * b + p * p := Nat.add_le_add_left hone _
        _ = p * p * (b + 1) := by ring
        _ ≤ p * p * p := Nat.mul_le_mul_left _ hbSucc
        _ = _ := by ring
    have hpow : p ^ 3 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    omega
  have hq_le := Nat.le_of_dvd (show 0 < p * b + e by omega) (show q ∣ p * b + e from ⟨m, hm⟩)
  have hq_lt : q < b ^ 2 := by
    rw [pow_two]
    exact hq_le.trans_lt (hCoeff.trans_le (Nat.mul_le_mul_right _ (by omega)))
  have hr : r = 2 := by
    have hle : r ≤ 2 := (Nat.digits_length_le_iff (by omega : 1 < b) q).mpr hq_lt
    have hgt : 1 < r := (Nat.lt_digits_length_iff (by omega : 1 < b) q).mpr (by simpa using hbq.le)
    omega
  have hmpos : 0 < m := by
    by_contra! hm0
    simp [show m = 0 by omega] at hm
    omega
  have hmLe : m ≤ p := by
    by_contra! hpm
    have hmul : q * (p + 1) ≤ q * m := Nat.mul_le_mul_left _ (by omega)
    have hlt : q * m < (p + 1) * q := by rw [← hm]; exact hCoeff.trans_le (Nat.mul_le_mul_left _ hbq.le)
    exact hlt.not_ge (by simpa only [Nat.mul_comm] using hmul)
  have hmNe : m ≠ p := by
    intro hmEq
    apply hpN
    rw [hform, hmEq]
    exact dvd_mul_right _ _
  exact ⟨hp_lt_b, hr, m, hmpos, lt_of_le_of_ne hmLe hmNe, hm, by simpa [hr] using hform⟩

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisPrimePowerTimesPrimeMiddle

/-- In a matching `p^e*q`, the first prime cannot divide its exponent. -/
theorem first_prime_not_dvd_exponent {p e q b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 0 < e)
    (h : (p * b ^ (Nat.digits b e).length + e) * b ^ (Nat.digits b q).length + q =
      p ^ e * q) : ¬ p ∣ e := by
  intro hpe
  have hPrefix : p ∣ p * b ^ (Nat.digits b e).length + e :=
    Nat.dvd_add (dvd_mul_right _ _) hpe
  have hLeft := Nat.dvd_mul_right_of_dvd hPrefix (b ^ (Nat.digits b q).length)
  have hRight : p ∣ p ^ e * q := Nat.dvd_mul_right_of_dvd (dvd_pow_self p he.ne') q
  rw [← h] at hRight
  exact hpq.ne ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((Nat.dvd_add_iff_right hLeft).mpr hRight))

private theorem two_power_sub_one_not_square {e b : ℕ} (he : 3 ≤ e)
    (hpow : b ^ 2 = 2 ^ e - 1) : False := by
  have h8 : 8 ∣ (2 : ℕ) ^ e := by
    simpa using (pow_dvd_pow (2 : ℕ) he)
  have hAdd : b ^ 2 + 1 = 2 ^ e := by
    rw [hpow, Nat.sub_add_cancel (Nat.succ_le_of_lt (by positivity : 0 < 2 ^ e))]
  have hmod : (b ^ 2 + 1) % 8 = 0 := Nat.dvd_iff_mod_eq_zero.mp (hAdd.symm ▸ h8)
  rw [Nat.add_mod] at hmod
  have hSeven : b ^ 2 % 8 = 7 := by omega
  rw [Nat.pow_mod] at hSeven
  have hNone : ∀ x : Fin 8, (x.val ^ 2) % 8 ≠ 7 := by decide
  exact hNone ⟨b % 8, Nat.mod_lt _ (by decide)⟩ hSeven

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisPrimePowerTimesPrimeMiddle

open OMA.S_oeis_a384537

/-- Two distinct bases above the first exponent must straddle the final prime. -/
theorem bases_straddle_prime_of_davis {p e q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (heb : e < b) (hbc : b < c)
    (hb : IsDavisIn (p ^ e * q) b) (hc : IsDavisIn (p ^ e * q) c) : b < q ∧ q < c := by
  have hec := heb.trans hbc
  have hepos : 0 < e := by omega
  have heTwo : 2 ≤ e := by omega
  have eqB := OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp heTwo hq hpq hb
  have eqC := OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp heTwo hq hpq hc
  rcases lt_trichotomy b q with hbq | rfl | hqb
  · refine ⟨hbq, ?_⟩
    by_contra! hcq
    rcases lt_or_eq_of_le hcq with hcq | rfl
    · exact hbc.ne (below_prime_unique hp hq hpq hepos heb hec hbq hcq eqB eqC)
    · exact hbc.ne (prime_base_unique hp hq hpq he hec heb eqC eqB)
  · exact False.elim (hbc.ne' (prime_base_unique hp hq hpq he heb hec eqB eqC))
  · have hqc := hqb.trans hbc
    have hTokens := OMA.DavisPrimePowerTimesPrime.factorTokens_pow_mul_prime hp heTwo hq hpq
    have hValue : concatenate b (p :: [e, q]) = concatenate c (p :: [e, q]) :=
      (hTokens ▸ hb.2.2.2).trans (hTokens ▸ hc.2.2.2).symm
    have hWidths : ∀ t ∈ [e, q], (Nat.digits b t).length = (Nat.digits c t).length := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ht | ht
      · subst t
        rw [Nat.digits_of_lt b e hepos.ne' heb, Nat.digits_of_lt c e hepos.ne' hec]
      · subst t
        rw [Nat.digits_of_lt b q hq.ne_zero hqb, Nat.digits_of_lt c q hq.ne_zero hqc]
    exact False.elim (hbc.ne (OMA.DavisWidth.base_eq_of_same_tail_widths hp.pos [e, q]
      ⟨q, by simp, hq.pos⟩ hWidths hValue))

/-- Arithmetic constraints on any collision for a power of the smaller prime. -/
theorem counterexample_constraints_of_davis {p e q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (hbc : b < c)
    (hb : IsDavisIn (p ^ e * q) b) (hc : IsDavisIn (p ^ e * q) c) :
    p ≠ 2 ∧ ¬ p ∣ e ∧ max p e < b ∧ b < q ∧ q < c ∧
      (Nat.digits b q).length = 2 ∧
      ∃ m : ℕ, 0 < m ∧ m < p ∧ p * b + e = q * m ∧ p ^ e - 1 = m * b ^ 2 := by
  have heTwo : 2 ≤ e := by omega
  have eqB := OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp heTwo hq hpq hb
  have hdiv := first_prime_not_dvd_exponent hp hq hpq (by omega) eqB
  have heb := OMA.DavisPrimePowerTimesPrimeSmallBase.exponent_lt_base hp hq hpq he hb.1 eqB
  have hCross := bases_straddle_prime_of_davis hp hq hpq he heb hbc hb hc
  obtain ⟨hpb, hWidth, m, hmpos, hm_lt, hm, hSquare⟩ :=
    below_prime_square_form hp hq he heb hCross.1 eqB
  have hpTwo : p ≠ 2 := by
    intro hpTwo
    subst p
    have hmOne : m = 1 := by omega
    exact two_power_sub_one_not_square he (by simpa [hmOne] using hSquare.symm)
  exact ⟨hpTwo, hdiv, max_lt_iff.mpr ⟨hpb, heb⟩, hCross.1, hCross.2, hWidth,
    m, hmpos, hm_lt, hm, hSquare⟩

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisPrimePowerTimesPrimeMiddle

private theorem crossing_base_lt_square {p e b c : ℕ} (hp : 0 < p) (hb : 0 < b)
    (hbc : b < c) (h : (p * c + e) * c = (p * b + e) * b ^ 2) : c < b ^ 2 := by
  by_contra! hge
  have hcoef := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hbc hp) e
  have hs := Nat.mul_lt_mul_of_pos_right hcoef (pow_pos hb 2)
  exact hs.not_ge ((Nat.mul_le_mul_left (p * c + e) hge).trans_eq h)

/-- If both `c` and `e` are coprime to `b`, the crossing fixes `b` as
`p + s`, where `s*k = m` and the larger base is `q*k`. -/
private theorem crossing_coprime_geometry {p e q b c m : ℕ}
    (hp : 0 < p) (hq : q.Prime) (hpb : p < b) (hbq : b < q) (hqc : q < c)
    (hm : 0 < m) (hmp : m < p) (hcopC : b.Coprime c) (hcopE : b.Coprime e)
    (hB : p * b + e = q * m) (hC : (p * c + e) * c = (p * b + e) * b ^ 2) :
    ∃ s k : ℕ, 0 < s ∧ 2 ≤ k ∧ m = s * k ∧ b = p + s := by
  have hb : 0 < b := hp.trans hpb
  have hBsq : b ^ 2 ∣ (p * c + e) * c := hC.symm ▸ dvd_mul_left _ _
  obtain ⟨s, hs⟩ := (hcopC.pow_left 2).dvd_mul_right.mp hBsq
  have hsc : s * c = q * m := by
    apply Nat.eq_of_mul_eq_mul_left (pow_pos hb 2)
    calc
      _ = (p * c + e) * c := by rw [hs, mul_assoc]
      _ = _ := by rw [hC, hB, Nat.mul_comm]
  have hspos : 0 < s := by
    by_contra! h0
    have hz : s = 0 := by omega
    simp [hz, hq.ne_zero, hm.ne'] at hsc
  have hsm : s < m := by
    by_contra! hms
    have hlt := Nat.mul_lt_mul_of_pos_left hqc hm
    have hle := Nat.mul_le_mul_right c hms
    rw [hsc, Nat.mul_comm q m] at hle
    exact hlt.not_ge hle
  have hsnd : ¬ q ∣ s := fun hd =>
    (hsm.trans (hmp.trans (hpb.trans hbq))).not_ge (Nat.le_of_dvd hspos hd)
  have hqsc : q ∣ s * c := by rw [hsc]; exact dvd_mul_right _ _
  obtain ⟨k, hk⟩ := (hq.dvd_mul.mp hqsc).resolve_left hsnd
  have hkTwo : 2 ≤ k := by
    by_contra! hSmall
    have hle : q * k ≤ q := by simpa using Nat.mul_le_mul_left q (show k ≤ 1 by omega)
    exact hqc.not_ge (hk ▸ hle)
  have hmEq : m = s * k := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = s * c := hsc.symm
      _ = _ := by rw [hk]; ring
  have hsum : s * (p * c + e) = p ^ 2 * b + e * (p + s) := by
    have hProduct : s * c = q * m := hsc
    calc
      _ = p * (s * c) + e * s := by ring
      _ = p * (p * b + e) + e * s := by rw [hProduct, ← hB]
      _ = _ := by ring
  have hd1 : b ∣ s * (p * c + e) := by
    rw [hs]
    exact Nat.dvd_mul_left_of_dvd (Nat.dvd_mul_right_of_dvd (dvd_pow_self b (by decide : 2 ≠ 0)) s) s
  have hd2 : b ∣ p ^ 2 * b := dvd_mul_left _ _
  have hd : b ∣ p + s := by
    rw [hsum] at hd1
    exact hcopE.dvd_mul_left.mp ((Nat.dvd_add_iff_right hd2).mpr hd1)
  have hlt : p + s < 2 * b := by omega
  obtain ⟨w, hw⟩ := hd
  have hwOne : w = 1 := by
    by_contra hne
    by_cases hz : w = 0
    · simp [hz] at hw
      omega
    · have hw2 : 2 ≤ w := by omega
      have hlarge : b * 2 ≤ b * w := Nat.mul_le_mul_left b hw2
      rw [← hw, Nat.mul_comm b 2] at hlarge
      omega
  exact ⟨s, k, hspos, hkTwo, hmEq, by simpa [hwOne] using hw.symm⟩

/-- For exponent at least four, the smaller base shares a factor with either
the exponent or the larger base. -/
theorem no_coprime_crossing_ge_four {p e q b c m : ℕ}
    (hp : p.Prime) (hq : q.Prime) (he : 4 ≤ e) (heb : e < b)
    (hpb : p < b) (hbq : b < q) (hqc : q < c) (hm : 0 < m) (hmp : m < p)
    (hcopC : b.Coprime c) (hcopE : b.Coprime e)
    (hB : p * b + e = q * m) (hSquare : p ^ e - 1 = m * b ^ 2)
    (hC : (p * c + e) * c = (p * b + e) * b ^ 2) : False := by
  obtain ⟨s, k, hs, hk, hmEq, hbEq⟩ :=
    crossing_coprime_geometry hp.pos hq hpb hbq hqc hm hmp hcopC hcopE hB hC
  have hsBound : 2 * s ≤ m := by
    rw [hmEq, Nat.mul_comm 2 s]
    exact Nat.mul_le_mul_left s hk
  have hpFive : 5 ≤ p := by
    have hpNotFour : p ≠ 4 := fun h => by subst p; exact (by decide : ¬ Nat.Prime 4) hp
    omega
  have hbBound : b < 2 * p := by omega
  have hUpper : m * b ^ 2 < 4 * p ^ 3 := by
    calc
      _ < m * (2 * p) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hbBound (by decide)) hm
      _ ≤ p * (2 * p) ^ 2 := Nat.mul_le_mul_right _ hmp.le
      _ = _ := by ring
  have hLower : 5 * p ^ 3 ≤ p ^ e := by
    calc
      _ ≤ p * p ^ 3 := Nat.mul_le_mul_right _ hpFive
      _ = p ^ 4 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hp.pos he
  have hpos : 0 < p ^ 3 := pow_pos hp.pos _
  omega

/-- A prime-power smaller base that is coprime to the exponent must also be
coprime to the larger base. -/
theorem crossing_prime_power_base_coprime {p e b c r a : ℕ}
    (hp : 0 < p) (hr : r.Prime) (ha : 0 < a) (hb : b = r ^ a) (hbc : b < c)
    (hcopE : b.Coprime e) (hC : (p * c + e) * c = (p * b + e) * b ^ 2) :
    b.Coprime c := by
  have hbPos : 0 < b := hb ▸ pow_pos hr.pos a
  have hclt := crossing_base_lt_square hp hbPos hbc hC
  have hrDiv : r ∣ b := hb ▸ dvd_pow_self r ha.ne'
  have hre : ¬ r ∣ e := (hr.coprime_iff_not_dvd.mp (hcopE.coprime_dvd_left hrDiv))
  have hrc : ¬ r ∣ c := by
    intro hd
    have hrSum : ¬ r ∣ p * c + e := fun hdSum =>
      hre ((Nat.dvd_add_iff_right (Nat.dvd_mul_left_of_dvd hd p)).mpr hdSum)
    have hCoprime : (b ^ 2).Coprime (p * c + e) := by
      rw [hb]
      exact ((hr.coprime_iff_not_dvd.mpr hrSum).pow_left a).pow_left 2
    have hdiv : b ^ 2 ∣ (p * c + e) * c := hC.symm ▸ dvd_mul_left _ _
    exact hclt.not_ge (Nat.le_of_dvd (hbPos.trans hbc) (hCoprime.dvd_mul_left.mp hdiv))
  rw [hb]
  exact (hr.coprime_iff_not_dvd.mpr hrc).pow_left a

/-- In the cube case, every prime divisor of the lower base is smaller than `p`. -/
theorem cube_lower_base_prime_dvd_lt {p b m r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hrb : r ∣ b) (hSquare : p ^ 3 - 1 = m * b ^ 2) : r < p := by
  by_contra! hpr
  have hpTwo := hp.two_le
  have hpm : 0 < p - 1 := by omega
  have hpmEq : p - 1 + 1 = p := by omega
  have hFactor : p ^ 3 - 1 = (p - 1) * (p ^ 2 + p + 1) := by
    have hmul := congrArg (fun x : ℕ => x * (p ^ 2 + p + 1)) hpmEq
    rw [Nat.add_mul, Nat.one_mul] at hmul
    have hpoly : p * (p ^ 2 + p + 1) = p ^ 3 + (p ^ 2 + p) := by ring
    omega
  have hrDiv : r ^ 2 ∣ (p - 1) * (p ^ 2 + p + 1) := by
    rw [← hFactor, hSquare]
    exact Nat.dvd_mul_left_of_dvd (pow_dvd_pow_of_dvd hrb 2) m
  have hCop : (r ^ 2).Coprime (p - 1) :=
    (hr.coprime_iff_not_dvd.mpr fun hd => by have := Nat.le_of_dvd hpm hd; omega).pow_left 2
  have hDivPoly := hCop.dvd_mul_left.mp hrDiv
  by_cases hEq : r = p
  · subst r
    have hDivPrime : p ∣ p ^ 2 + p + 1 := (dvd_pow_self p (by decide : 2 ≠ 0)).trans hDivPoly
    have hPrefix : p ∣ p ^ 2 + p := Nat.dvd_add (dvd_pow_self p (by decide : 2 ≠ 0)) (dvd_refl p)
    have hOne := (Nat.dvd_add_iff_right hPrefix).mpr hDivPrime
    have := Nat.le_of_dvd (by decide : 0 < 1) hOne
    omega
  have hle := Nat.le_of_dvd (show 0 < p ^ 2 + p + 1 by omega) hDivPoly
  have hlarge : (p + 1) ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hf : (p + 1) ^ 2 = p ^ 2 + p + 1 + p := by ring
  omega

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisPrimePowerTimesPrimeCrossingMultiple

/-- When the large base is a multiple of the final prime, its multiplier
has a congruence modulo the first prime and a fourth-power bound. -/
theorem multiplier_constraints {p e q b c m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (he : 0 < e) (hqc : q < c) (hm : 0 < m) (hmp : m < p)
    (hhead : p * b + e = q * m) (hres : p ^ e - 1 = m * b ^ 2)
    (hcross : (p * c + e) * c = (p * b + e) * b ^ 2) (hdvd : q ∣ c) :
    ∃ k : ℕ, c = q * k ∧ 2 ≤ k ∧ p ∣ e * k + 1 ∧ k ^ 4 < p ^ (e - 1) := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 2 ≤ k := by
    have h := Nat.lt_of_mul_lt_mul_left (show q * 1 < q * k by simpa using hqc)
    omega
  have hEq : (p * (q * k) + e) * k = m * b ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    calc
      _ = (p * (q * k) + e) * (q * k) := by ring
      _ = (p * b + e) * b ^ 2 := hcross
      _ = _ := by rw [hhead]; ring
  have hmod : p ∣ e * k + 1 := by
    have hpow : 0 < p ^ e := pow_pos hp.pos _
    have heq : p * (q * k ^ 2) + (e * k + 1) = p ^ e := by
      calc
        _ = (p * (q * k) + e) * k + 1 := by ring
        _ = (p ^ e - 1) + 1 := by rw [hEq, ← hres]
        _ = _ := Nat.sub_add_cancel (by omega)
    have hdiv : p ∣ p * (q * k ^ 2) + (e * k + 1) := by
      rw [heq]
      exact dvd_pow_self p he.ne'
    exact (Nat.dvd_add_iff_right (dvd_mul_right p (q * k ^ 2))).mpr hdiv
  have hstrict : p * q * k ^ 2 < m * b ^ 2 := by
    have heK : 0 < e * k := Nat.mul_pos he (by omega)
    rw [← hEq]
    calc
      _ < p * q * k ^ 2 + e * k := Nat.lt_add_of_pos_right heK
      _ = _ := by ring
  have hsmaller : p ^ 2 * k ^ 2 < m ^ 2 * b := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      p ^ 2 * k ^ 2 * b = p * (p * b) * k ^ 2 := by ring
      _ ≤ p * (p * b + e) * k ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right (p * b) e))
      _ = m * (p * q * k ^ 2) := by rw [hhead]; ring
      _ < m * (m * b ^ 2) := Nat.mul_lt_mul_of_pos_left hstrict hm
      _ = m ^ 2 * b * b := by ring
  have hPlt : p ^ e - 1 < p ^ e := by have := pow_pos hp.pos e; omega
  have hpow : p ^ 4 * k ^ 4 < p ^ 4 * p ^ (e - 1) := by
    calc
      _ = (p ^ 2 * k ^ 2) ^ 2 := by ring
      _ < (m ^ 2 * b) ^ 2 := Nat.pow_lt_pow_left hsmaller (by decide)
      _ = m ^ 3 * (m * b ^ 2) := by ring
      _ = m ^ 3 * (p ^ e - 1) := by rw [← hres]
      _ ≤ p ^ 3 * (p ^ e - 1) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmp.le _)
      _ < p ^ 3 * p ^ e := Nat.mul_lt_mul_of_pos_left hPlt (pow_pos hp.pos 3)
      _ = _ := by rw [← pow_add, ← pow_add, show 3 + e = 4 + (e - 1) by omega]
  exact ⟨k, rfl, hk, hmod, Nat.lt_of_mul_lt_mul_left hpow⟩

private theorem cubic_small_prime {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k)
    (hdiv : p ∣ 3 * k + 1) (hpow : k ^ 4 < p ^ 2) : p = 7 := by
  have hk2 : k ^ 2 < p := by
    by_contra! hlarge
    have h := Nat.pow_le_pow_left hlarge 2
    rw [← pow_mul] at h
    exact hpow.not_ge h
  have hle := Nat.le_of_dvd (show 0 < 3 * k + 1 by omega) hdiv
  have hquad : (p - 1) ^ 2 < 9 * p := by
    calc
      _ ≤ (3 * k) ^ 2 := Nat.pow_le_pow_left (by omega) _
      _ = 9 * k ^ 2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hk2 (by decide)
  have hp10 : p ≤ 10 := by
    by_contra! hp11
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 11 ≤ p by omega)
    rw [show 11 + j - 1 = 10 + j by omega] at hquad
    have hEq : (10 + j) ^ 2 = 9 * (11 + j) + (j ^ 2 + 11 * j + 1) := by ring
    omega
  have hk3 : k ≤ 3 := by
    by_contra! hk4
    have h := Nat.pow_le_pow_left (show 4 ≤ k by omega) 2
    omega
  have hfinite : ∀ (p : Fin 11) (k : Fin 4), p.val.Prime → 2 ≤ k.val →
      k.val ^ 2 < p.val → p.val ∣ 3 * k.val + 1 → p.val = 7 := by decide +kernel
  exact hfinite ⟨p, by omega⟩ ⟨k, by omega⟩ hp hk hk2 hdiv

/-- A collision at exponent three cannot have the final prime dividing
the large base. -/
theorem cubic_not_multiple {p q b c m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpb : p < b) (hqc : q < c) (hm : 0 < m) (hmp : m < p)
    (hhead : p * b + 3 = q * m) (hres : p ^ 3 - 1 = m * b ^ 2)
    (hcross : (p * c + 3) * c = (p * b + 3) * b ^ 2) : ¬ q ∣ c := by
  intro hdvd
  obtain ⟨k, -, hk, hdiv, hpow⟩ := multiplier_constraints hp hq (by decide : 0 < 3)
    hqc hm hmp hhead hres hcross hdvd
  have hp7 := cubic_small_prime hp hk hdiv hpow
  subst p
  have hb2 : b ^ 2 ≤ 7 ^ 3 - 1 := by rw [hres]; exact Nat.le_mul_of_pos_left _ hm
  have hb18 : b ≤ 18 := by
    by_contra! h
    have hlower := Nat.pow_le_pow_left (show 19 ≤ b by omega) 2
    omega
  have hfinite : ∀ b : Fin 19, 7 < b.val → ¬ b.val ^ 2 ∣ (7 : ℕ) ^ 3 - 1 := by
    decide +kernel
  apply hfinite ⟨b, by omega⟩ hpb
  rw [hres]
  exact dvd_mul_left _ _

end OMA.DavisPrimePowerTimesPrimeCrossingMultiple

namespace OMA.DavisPrimePowerTimesPrimeCrossingMultiple

private theorem quartic_prime_bound {p k : ℕ} (hdiv : p ∣ 4 * k + 1)
    (hpow : k ^ 4 < p ^ 3) : p ≤ 259 := by
  have hle := Nat.le_of_dvd (show 0 < 4 * k + 1 by omega) hdiv
  have hquartic : (p - 1) ^ 4 < 256 * p ^ 3 := by
    calc
      _ ≤ (4 * k) ^ 4 := Nat.pow_le_pow_left (by omega) _
      _ = 256 * k ^ 4 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hpow (by decide)
  by_contra! hp260
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (show 260 ≤ p by omega)
  have hdec : (259 + j) ^ 4 = (256 + j) * (260 + j) ^ 3 +
      (6 * (259 + j) ^ 2 + 8 * (259 + j) + 3) := by ring
  have hlower : 256 * (260 + j) ^ 3 ≤ (259 + j) ^ 4 := by
    calc
      _ ≤ (256 + j) * (260 + j) ^ 3 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by omega
  rw [show 260 + j - 1 = 259 + j by omega] at hquartic
  exact hquartic.not_ge hlower

/- The congruence determines k once the positive quotient `t` is fixed,
and the square equation determines b once m is fixed. -/
set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem quartic_exclusion : ∀ (p : Fin 260) (t : Fin 4),
    p.val.Prime →
    let k := (p.val * t.val - 1) / 4
    2 ≤ k → 4 * k + 1 = p.val * t.val → k ^ 4 < p.val ^ 3 →
    ∀ m : Fin 260, 0 < m.val → m.val < p.val →
      let b := Nat.sqrt ((p.val ^ 4 - 1) / m.val)
      p.val < b → p.val ^ 4 - 1 ≠ m.val * b ^ 2 := by
  decide +kernel

/-- A collision at exponent four cannot have the final prime dividing
the large base. -/
theorem quartic_not_multiple {p q b c m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpb : p < b) (hqc : q < c) (hm : 0 < m) (hmp : m < p)
    (hhead : p * b + 4 = q * m) (hres : p ^ 4 - 1 = m * b ^ 2)
    (hcross : (p * c + 4) * c = (p * b + 4) * b ^ 2) : ¬ q ∣ c := by
  intro hdvd
  obtain ⟨k, -, hk, hdiv, hpow⟩ := multiplier_constraints hp hq (by decide : 0 < 4)
    hqc hm hmp hhead hres hcross hdvd
  have hp259 := quartic_prime_bound hdiv hpow
  have hkp : k < p := by
    by_contra! hpk
    have hle : p ^ 3 ≤ p ^ 4 := Nat.pow_le_pow_right hp.pos (by decide)
    exact hpow.not_ge (hle.trans (Nat.pow_le_pow_left hpk _))
  obtain ⟨t, ht⟩ := hdiv
  have ht4 : t < 4 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← ht, Nat.mul_comm p 4]
    omega
  have hkval : (p * t - 1) / 4 = k := by
    rw [← ht, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
  have hbval : Nat.sqrt ((p ^ 4 - 1) / m) = b := by
    rw [hres, Nat.mul_div_cancel_left _ hm, Nat.sqrt_eq']
  have hfinite := quartic_exclusion ⟨p, by omega⟩ ⟨t, ht4⟩ hp
  change 2 ≤ (p * t - 1) / 4 → 4 * ((p * t - 1) / 4) + 1 = p * t →
    ((p * t - 1) / 4) ^ 4 < p ^ 3 →
    ∀ m : Fin 260, 0 < m.val → m.val < p →
      let b := Nat.sqrt ((p ^ 4 - 1) / m.val)
      p < b → p ^ 4 - 1 ≠ m.val * b ^ 2 at hfinite
  rw [hkval] at hfinite
  have hfinite' := hfinite hk ht hpow ⟨m, by omega⟩ hm hmp
  change p < Nat.sqrt ((p ^ 4 - 1) / m) →
    p ^ 4 - 1 ≠ m * (Nat.sqrt ((p ^ 4 - 1) / m)) ^ 2 at hfinite'
  rw [hbval] at hfinite'
  exact hfinite' hpb hres

end OMA.DavisPrimePowerTimesPrimeCrossingMultiple

namespace OMA.DavisPrimePowerTimesPrimeCrossingNonmultiple

/-- When the large base is coprime to the final prime, the two bases are
congruent modulo that prime and the small prefix quotient exceeds √p. -/
theorem nonmultiple_constraints {p e q b c m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 0 < e) (hb : 0 < b) (hbq : b < q) (hqc : q < c) (hm : 0 < m)
    (hhead : p * b + e = q * m) (hres : p ^ e - 1 = m * b ^ 2)
    (hcross : (p * c + e) * c = (p * b + e) * b ^ 2) (hcnd : ¬ q ∣ c) :
    p < m ^ 2 ∧ ∃ k : ℕ, c = b + q * k ∧ 0 < k ∧ k < b ∧
      (m + p * k) * c = p ^ e - 1 ∧ b ∣ (m + p * k) * k ∧
      p ∣ b * (e * k + 1) - 1 := by
  have hqhead : q ∣ p * b + e := ⟨m, hhead⟩
  have hqprod : q ∣ (p * c + e) * c := by
    rw [hcross]
    exact dvd_mul_of_dvd_left hqhead _
  have hqC := (hq.dvd_mul.mp hqprod).resolve_right hcnd
  have hqdiff := Nat.dvd_sub hqC hqhead
  rw [Nat.add_sub_add_right, ← Nat.mul_sub_left_distrib] at hqdiff
  have hqnp : ¬ q ∣ p := fun hd => hpq.not_ge (Nat.le_of_dvd hp.pos hd)
  obtain ⟨k, hk⟩ := (hq.dvd_mul.mp hqdiff).resolve_left hqnp
  have hck : c = b + q * k := by
    calc
      _ = c - b + b := (Nat.sub_add_cancel (hbq.trans hqc).le).symm
      _ = _ := by rw [hk, Nat.add_comm]
  have hkpos : 0 < k := by
    by_contra! hk0
    simp [show k = 0 by omega] at hck
    omega
  let d := m + p * k
  have hdpos : 0 < d := by dsimp [d]; omega
  have hcoef : p * c + e = q * d := by
    rw [hck]
    calc
      _ = (p * b + e) + q * (p * k) := by ring
      _ = _ := by rw [hhead]; dsimp [d]; ring
  have hEq : d * c = m * b ^ 2 := by
    apply Nat.eq_of_mul_eq_mul_left hq.pos
    calc
      _ = (p * c + e) * c := by rw [hcoef, mul_assoc]
      _ = (p * b + e) * b ^ 2 := hcross
      _ = _ := by rw [hhead, mul_assoc]
  have hklt : k < b := by
    have hqk : q * k < c := by rw [hck]; omega
    have hupper : m * (q * k) < m * b ^ 2 := by
      calc
        _ < m * c := Nat.mul_lt_mul_of_pos_left hqk hm
        _ ≤ d * c := Nat.mul_le_mul_right _ (by dsimp [d]; omega)
        _ = _ := hEq
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    rw [← pow_two]
    exact (Nat.mul_lt_mul_of_pos_right hbq hkpos).trans (Nat.lt_of_mul_lt_mul_left hupper)
  have hdiv : b ∣ d * k := by
    have hbdiv : b ∣ d * c := by
      rw [hEq]
      exact dvd_mul_of_dvd_right (dvd_pow_self b (by decide : 2 ≠ 0)) m
    have hprod : d * c = d * b + q * (d * k) := by rw [hck]; ring
    have hqnb : ¬ q ∣ b := fun h => hbq.not_ge (Nat.le_of_dvd hb h)
    have hcop : b.Coprime q := (hq.coprime_iff_not_dvd.mpr hqnb).symm
    rw [hprod] at hbdiv
    exact hcop.dvd_mul_left.mp ((Nat.dvd_add_iff_right (dvd_mul_left b d)).mpr hbdiv)
  have hmc : m * c = d * b + e * k := by
    rw [hck]
    calc
      _ = m * b + (q * m) * k := by ring
      _ = _ := by rw [← hhead]; dsimp [d]; ring
  have hd2 : d ^ 2 < m ^ 2 * b := by
    have hstrict : d * b < m * c := by
      rw [hmc]
      exact Nat.lt_add_of_pos_right (Nat.mul_pos he hkpos)
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      _ = d * (d * b) := by ring
      _ < d * (m * c) := Nat.mul_lt_mul_of_pos_left hstrict hdpos
      _ = m * (d * c) := by ring
      _ = _ := by rw [hEq]; ring
  have hpm : p < m ^ 2 := by
    have hle := Nat.le_of_dvd (Nat.mul_pos hdpos hkpos) hdiv
    have hs : p * k < d := by dsimp [d]; omega
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      _ ≤ p * (d * k) := Nat.mul_le_mul_left _ hle
      _ = (p * k) * d := by ring
      _ < d * d := Nat.mul_lt_mul_of_pos_right hs hdpos
      _ = d ^ 2 := by ring
      _ < _ := hd2
  have hpow : m * b ^ 2 + 1 = p ^ e := by
    have hpos := pow_pos hp.pos e
    rw [← hres, Nat.sub_add_cancel (by omega)]
  have hpowDvd : p ∣ m * b ^ 2 + 1 := by
    rw [hpow]
    exact dvd_pow_self p he.ne'
  have hmcDvd : p ∣ m * c + 1 := by
    have hsum : p * (k * c) + (m * c + 1) = m * b ^ 2 + 1 := by
      rw [← hEq]
      dsimp [d]
      ring
    exact (Nat.dvd_add_iff_right (dvd_mul_right p (k * c))).mpr (hsum ▸ hpowDvd)
  have hlinearDvd : p ∣ m * b + (e * k + 1) := by
    have hsum : p * (k * b) + (m * b + (e * k + 1)) = m * c + 1 := by
      rw [hmc]
      dsimp [d]
      ring
    exact (Nat.dvd_add_iff_right (dvd_mul_right p (k * b))).mpr (hsum ▸ hmcDvd)
  have hbigDvd : p ∣ m * b ^ 2 + b * (e * k + 1) := by
    have hsum : m * b ^ 2 + b * (e * k + 1) = b * (m * b + (e * k + 1)) := by ring
    rw [hsum]
    exact Nat.dvd_mul_left_of_dvd hlinearDvd b
  have hpmod := Nat.dvd_sub hbigDvd hpowDvd
  rw [Nat.add_sub_add_left] at hpmod
  exact ⟨hpm, k, hck, hkpos, hklt, hEq.trans hres.symm, hdiv, hpmod⟩

/-- When the large base is not a multiple of the final prime, the small
base is below the square of the prefix quotient and the exponent is at most four. -/
theorem nonmultiple_bounds {p e q b c m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 0 < e) (hb : 0 < b) (hbq : b < q) (hqc : q < c)
    (hm : 0 < m) (hmp : m < p)
    (hhead : p * b + e = q * m) (hres : p ^ e - 1 = m * b ^ 2)
    (hcross : (p * c + e) * c = (p * b + e) * b ^ 2) (hcnd : ¬ q ∣ c) :
    b < m ^ 2 ∧ e ≤ 4 ∧ p ^ 2 * b < m ^ 4 ∧ ¬ b.Coprime c := by
  obtain ⟨-, k, hck, hkpos, -, hdc, hdk, -⟩ :=
    nonmultiple_constraints hp hq hpq he hb hbq hqc hm hhead hres hcross hcnd
  let d := m + p * k
  change d * c = p ^ e - 1 at hdc
  change b ∣ d * k at hdk
  have hEq := hdc.trans hres
  obtain ⟨t, ht⟩ := hdk
  have hdpos : 0 < d := by dsimp [d]; omega
  have htpos : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ Nat.mul_pos hdpos hkpos)
  have hct : c * t = m * b * k := by
    apply Nat.eq_of_mul_eq_mul_left hb
    calc
      _ = c * (b * t) := by ring
      _ = c * (d * k) := by rw [ht]
      _ = (d * c) * k := by ring
      _ = _ := by rw [hEq]; ring
  have hsum : b * t + q * k * t = b * (m * k) := by
    calc
      _ = (b + q * k) * t := by ring
      _ = c * t := by rw [← hck]
      _ = _ := by rw [hct]; ring
  have hktpos : 0 < q * k * t := Nat.mul_pos (Nat.mul_pos hq.pos hkpos) htpos
  have htlt : t < m * k := by
    apply Nat.lt_of_mul_lt_mul_left (a := b)
    omega
  have hdivEq : b * (m * k - t) = q * k * t := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hqDvd : q ∣ b * (m * k - t) := by
    rw [hdivEq]
    exact dvd_mul_of_dvd_left (dvd_mul_right q k) t
  have hqnb : ¬ q ∣ b := fun hd => hbq.not_ge (Nat.le_of_dvd hb hd)
  have hqmk : q < m * k := by
    have h := Nat.le_of_dvd (show 0 < m * k - t by omega)
      ((hq.dvd_mul.mp hqDvd).resolve_left hqnb)
    omega
  have hqk : q * k < c := by rw [hck]; omega
  have hpk : p * k < d := by dsimp [d]; omega
  have hstrict : p * q * k ^ 2 < m * b ^ 2 := by
    calc
      _ = (p * k) * (q * k) := by ring
      _ < d * (q * k) := Nat.mul_lt_mul_of_pos_right hpk (Nat.mul_pos hq.pos hkpos)
      _ ≤ d * c := Nat.mul_le_mul_left _ hqk.le
      _ = _ := hEq
  have hk2 : k ^ 2 < b := by
    apply Nat.lt_of_mul_lt_mul_left (a := p * b)
    calc
      _ ≤ (p * q) * k ^ 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hbq.le)
      _ < m * b ^ 2 := hstrict
      _ ≤ p * b ^ 2 := Nat.mul_le_mul_right _ hmp.le
      _ = _ := by ring
  have hbm : b < m ^ 2 := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      _ = b ^ 2 := by ring
      _ < (m * k) ^ 2 := Nat.pow_lt_pow_left (hbq.trans hqmk) (by decide)
      _ = m ^ 2 * k ^ 2 := by ring
      _ < _ := Nat.mul_lt_mul_of_pos_left hk2 (pow_pos hm 2)
  have hresBound : m * b ^ 2 < m ^ 5 := by
    calc
      _ < m * (m ^ 2) ^ 2 := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hbm (by decide)) hm
      _ = _ := by ring
  have hpPow : p ^ e < p ^ 5 := by
    have hle : p ^ e ≤ m ^ 5 := by omega
    exact hle.trans_lt (Nat.pow_lt_pow_left hmp (by decide))
  have heFour : e ≤ 4 := by
    by_contra! he5
    exact hpPow.not_ge (Nat.pow_le_pow_right hp.pos (by omega))
  have hkTight : p ^ 2 * k ^ 2 < m ^ 2 * b := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      _ = p * (p * b) * k ^ 2 := by ring
      _ ≤ p * (p * b + e) * k ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_add_right (p * b) e))
      _ = m * (p * q * k ^ 2) := by rw [hhead]; ring
      _ < m * (m * b ^ 2) := Nat.mul_lt_mul_of_pos_left hstrict hm
      _ = _ := by ring
  have hbTight : p ^ 2 * b < m ^ 4 := by
    apply Nat.lt_of_mul_lt_mul_right (a := b)
    calc
      _ = p ^ 2 * b ^ 2 := by ring
      _ < p ^ 2 * (m * k) ^ 2 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left (hbq.trans hqmk) (by decide)) (pow_pos hp.pos _)
      _ = m ^ 2 * (p ^ 2 * k ^ 2) := by ring
      _ < m ^ 2 * (m ^ 2 * b) := Nat.mul_lt_mul_of_pos_left hkTight (pow_pos hm _)
      _ = _ := by ring
  have hnc : ¬ b.Coprime c := by
    intro hcop
    have hDiv : c ∣ m * b ^ 2 := by rw [← hEq]; exact dvd_mul_left _ _
    have hd := (hcop.symm.pow_right 2).dvd_mul_right.mp hDiv
    have hle := Nat.le_of_dvd hm hd
    omega
  exact ⟨hbm, heFour, hbTight, hnc⟩

end OMA.DavisPrimePowerTimesPrimeCrossingNonmultiple

namespace OMA.DavisPrimePowerTimesPrimeCrossingMultiple

private theorem multiple_quotient_gt_one_of_odd {p e q k t : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpTwo : p ≠ 2)
    (he : 0 < e) (hOdd : Odd e) (hk : 0 < k) (ht : 0 < t)
    (hpt : e * k + 1 = p * t) (hqt : q * k ^ 2 + t = p ^ (e - 1)) : 2 ≤ t := by
  by_contra! hlt
  have htOne : t = 1 := by omega
  have hpEq : e * k + 1 = p := by simpa [htOne] using hpt
  have hqEq : q * k ^ 2 + 1 = p ^ (e - 1) := by simpa [htOne] using hqt
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two hpTwo)
  have hqOdd := Nat.odd_iff.mp (hq.odd_of_ne_two (by have := hp.two_le; omega))
  have hGap : p + 1 < q := by omega
  obtain ⟨j, hOdd⟩ := hOdd
  have heEven : e - 1 = 2 * j := by omega
  have hpPow : 1 ≤ p ^ 2 := Nat.succ_le_of_lt (pow_pos hp.pos _)
  have hMod : 1 ≡ p ^ 2 [MOD p ^ 2 - 1] := Nat.modEq_of_dvd' hpPow (dvd_refl _)
  have hDvd : p ^ 2 - 1 ∣ p ^ (e - 1) - 1 := by
    have hpow := hMod.pow j
    rw [one_pow, ← pow_mul, ← heEven] at hpow
    exact hpow.dvd'
  have hFactor : p ^ 2 - 1 = (p + 1) * (e * k) := by
    have hEq : p ^ 2 = (p + 1) * (e * k) + 1 := by rw [← hpEq]; ring
    omega
  have hK : (p + 1) * k ∣ p ^ 2 - 1 := by
    rw [hFactor]
    exact ⟨e, by ring⟩
  have hCancel : (p + 1) * k ∣ (q * k) * k := by
    rw [show (q * k) * k = p ^ (e - 1) - 1 by rw [← hqEq, Nat.add_sub_cancel]; ring]
    exact hK.trans hDvd
  have hCoprime : (p + 1).Coprime q :=
    (hq.coprime_iff_not_dvd.mpr fun hd => hGap.not_ge (Nat.le_of_dvd (by omega) hd)).symm
  have hkDvd : p + 1 ∣ k := hCoprime.dvd_mul_left.mp (Nat.dvd_of_mul_dvd_mul_right hk hCancel)
  have hkLow := Nat.le_of_dvd hk hkDvd
  have hkHigh : k ≤ e * k := Nat.le_mul_of_pos_left _ he
  omega

/-- In a collision where the larger base is divisible by the last prime, two
integer multipliers obey exact power and divisibility relations. -/
theorem multiplier_quotient_constraints {p e q b c m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpTwo : p ≠ 2) (he : 0 < e) (hqc : q < c) (hm : 0 < m) (hmp : m < p)
    (hhead : p * b + e = q * m) (hres : p ^ e - 1 = m * b ^ 2)
    (hcross : (p * c + e) * c = (p * b + e) * b ^ 2) (hdvd : q ∣ c) :
    ∃ k t : ℕ, c = q * k ∧ 2 ≤ k ∧ 0 < t ∧ e * k + 1 = p * t ∧
      q * k ^ 2 + t = p ^ (e - 1) ∧ k ∣ t ^ e - 1 ∧
      (Odd e → 2 ≤ t) ∧ k ^ 4 < p ^ (e - 1) := by
  obtain ⟨k, hk, hkTwo, hdiv, hbound⟩ :=
    multiplier_constraints hp hq he hqc hm hmp hhead hres hcross hdvd
  have hkPos : 0 < k := by omega
  obtain ⟨t, hpt⟩ := hdiv
  have ht : 0 < t := by
    by_contra! hzero
    simp [show t = 0 by omega] at hpt
  have hEq : (p * (q * k) + e) * k = p ^ e - 1 := by
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    calc
      _ = (p * c + e) * c := by rw [hk]; ring
      _ = _ := by rw [hcross, hhead, hres]; ring
  have hPower : p ^ e = p * p ^ (e - 1) := by
    rw [← pow_succ', show e - 1 + 1 = e by omega]
  have hqt : q * k ^ 2 + t = p ^ (e - 1) := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      _ = (p * (q * k) + e) * k + 1 := by rw [Nat.mul_add, ← hpt]; ring
      _ = p ^ e := by rw [hEq, Nat.sub_add_cancel (Nat.succ_le_of_lt (pow_pos hp.pos e))]
      _ = _ := hPower
  have hpMod : 1 ≡ p ^ e [MOD k] := by
    apply Nat.modEq_of_dvd' (Nat.succ_le_of_lt (pow_pos hp.pos e))
    rw [← hEq]
    exact dvd_mul_left _ _
  have hptMod : 1 ≡ p * t [MOD k] := by
    apply Nat.modEq_of_dvd' (by omega)
    rw [← hpt, Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have htPower : k ∣ t ^ e - 1 := by
    have hOne : 1 ≡ (p * t) ^ e [MOD k] := by simpa only [one_pow] using hptMod.pow e
    have hProd : t ^ e ≡ (p * t) ^ e [MOD k] := by
      simpa only [one_mul, mul_pow] using hpMod.mul (Nat.ModEq.refl (t ^ e))
    exact (hOne.trans hProd.symm).dvd'
  exact ⟨k, t, hk, hkTwo, ht, hpt, hqt, htPower,
    fun heOdd => multiple_quotient_gt_one_of_odd hp hq hpq hpTwo he heOdd hkPos ht hpt hqt, hbound⟩

end OMA.DavisPrimePowerTimesPrimeCrossingMultiple

namespace OMA.DavisPrimePowerTimesPrimeCrossingMultiple

private theorem add_one_le_geom_sum (base len : ℕ) (hlen : 2 ≤ len) :
    base + 1 ≤ ∑ i ∈ Finset.range len, base ^ i := by
  have h := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hlen)
    (fun i _ _ => Nat.zero_le (base ^ i))
  simpa [Finset.sum_range_succ, Nat.add_comm] using h

/-- If the smaller multiplier is one, the preceding exponent is prime and
the first prime is one of two explicit polynomials in the exponent. -/
theorem quotient_one_constraints {p e q k : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (he : 3 ≤ e) (hk : 2 ≤ k)
    (hpEq : e * k + 1 = p) (hqEq : q * k ^ 2 + 1 = p ^ (e - 1)) :
    (e - 1).Prime ∧ (p = e ^ 2 + 1 ∨ p = e ^ 2 * (e - 1) + 1) := by
  have hePos : 0 < e := by omega
  have hkPos : 0 < k := by omega
  have heLe : e ≤ e * k := Nat.le_mul_of_pos_right _ hkPos
  have hPred : p - 1 = e * k := by omega
  let S := ∑ i ∈ Finset.range (e - 1), p ^ i
  have hGeom : S * (p - 1) = p ^ (e - 1) - 1 := geom_sum_mul_of_one_le hp.one_lt.le _
  have hqK : q * k = e * S := by
    apply Nat.eq_of_mul_eq_mul_right hkPos
    calc
      _ = q * k ^ 2 := by ring
      _ = p ^ (e - 1) - 1 := by rw [← hqEq, Nat.add_sub_cancel]
      _ = _ := by rw [← hGeom, hPred]; ring
  have hqNot : ¬ q ∣ e := fun hd => by
    have := Nat.le_of_dvd hePos hd
    omega
  have hCop : e.Coprime q := (hq.coprime_iff_not_dvd.mpr hqNot).symm
  have hke : e ∣ k := by
    apply hCop.dvd_mul_left.mp
    rw [hqK]
    exact dvd_mul_right _ _
  obtain ⟨r, hr⟩ := hke
  have hrPos : 0 < r := by
    by_contra! hrZero
    simp [show r = 0 by omega] at hr
    omega
  have hqr : q * r = S := by
    apply Nat.eq_of_mul_eq_mul_left hePos
    calc
      _ = q * k := by rw [hr]; ring
      _ = _ := hqK
  have hrDvdP : r ∣ p - 1 := by
    rw [hPred, hr, ← mul_assoc]
    exact dvd_mul_left _ _
  have hpMod : 1 ≡ p [MOD r] := Nat.modEq_of_dvd' hp.one_lt.le hrDvdP
  have hSMod : e - 1 ≡ S [MOD r] := by
    have hPowers : ∀ i ∈ Finset.range (e - 1), 1 ≡ p ^ i [MOD r] := fun i _ => by
      simpa only [one_pow] using hpMod.pow i
    simpa [S] using Nat.ModEq.sum hPowers
  have hSZero : S ≡ 0 [MOD r] := by
    apply Nat.modEq_zero_iff_dvd.mpr
    rw [← hqr]
    exact dvd_mul_left _ _
  have hrDvd : r ∣ e - 1 := Nat.modEq_zero_iff_dvd.mp (hSMod.trans hSZero)
  have hrLt : r < p := by
    have := Nat.le_of_dvd (show 0 < e - 1 by omega) hrDvd
    omega
  have hePrime : (e - 1).Prime := by
    refine Nat.prime_iff_not_exists_mul_eq.mpr ⟨by omega, ?_⟩
    rintro ⟨a, z, ha, hz, heEq⟩
    have haPos : 0 < a := by
      by_contra! haZero
      simp [show a = 0 by omega] at heEq
      omega
    have hzPos : 0 < z := by
      by_contra! hzZero
      simp [show z = 0 by omega] at heEq
      omega
    have haTwo : 2 ≤ a := by
      by_contra! haOne
      simp [show a = 1 by omega] at heEq
      omega
    have hzTwo : 2 ≤ z := by
      by_contra! hzOne
      simp [show z = 1 by omega] at heEq
      omega
    let U := ∑ i ∈ Finset.range a, p ^ i
    let V := ∑ i ∈ Finset.range z, (p ^ a) ^ i
    have hpa : p ≤ p ^ a := by simpa using (Nat.pow_le_pow_right hp.pos (show 1 ≤ a by omega))
    have hU : U * (p - 1) = p ^ a - 1 := geom_sum_mul_of_one_le hp.one_lt.le _
    have hV : V * (p ^ a - 1) = (p ^ a) ^ z - 1 :=
      geom_sum_mul_of_one_le (hp.one_lt.le.trans hpa) _
    have hUV : S = U * V := by
      apply Nat.eq_of_mul_eq_mul_right (show 0 < p - 1 by have := hp.two_le; omega)
      calc
        _ = p ^ (e - 1) - 1 := hGeom
        _ = (p ^ a) ^ z - 1 := by rw [← pow_mul, heEq]
        _ = V * (p ^ a - 1) := hV.symm
        _ = _ := by rw [← hU]; ring
    have hRu : r < U := hrLt.trans_le ((Nat.le_succ p).trans (add_one_le_geom_sum p a haTwo))
    have hRv : r < V := hrLt.trans_le (hpa.trans
      ((Nat.le_succ (p ^ a)).trans (add_one_le_geom_sum (p ^ a) z hzTwo)))
    have hprod : q * r = U * V := hqr.trans hUV
    have hqD : q ∣ U * V := by rw [← hprod]; exact dvd_mul_right _ _
    have clash {u v : ℕ} (hR : r < u) (hQ : q ∣ v) (hP : q * r = v * u) : False := by
      have hD : q * u ∣ q * r := by rw [hP]; exact Nat.mul_dvd_mul_right hQ u
      exact hR.not_ge (Nat.le_of_dvd hrPos (Nat.dvd_of_mul_dvd_mul_left hq.pos hD))
    rcases hq.dvd_mul.mp hqD with hqu | hqv
    · exact clash hRv hqu hprod
    · exact clash hRu hqv (hprod.trans (Nat.mul_comm _ _))
  have hpFormula : p = e ^ 2 * r + 1 := by rw [← hpEq, hr]; ring
  rcases (Nat.dvd_prime hePrime).mp hrDvd with hrOne | hrPred
  · exact ⟨hePrime, Or.inl (by simpa [hrOne] using hpFormula)⟩
  · exact ⟨hePrime, Or.inr (by simpa [hrPred] using hpFormula)⟩

end OMA.DavisPrimePowerTimesPrimeCrossingMultiple

namespace OMA.DavisPrimePowerTimesPrimeSeptic

private theorem mem_divisor_pairs {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    d ∈ (List.range (n.sqrt + 1)).flatMap
      (fun x => if x ≠ 0 ∧ x ∣ n then [x, n / x] else []) := by
  obtain ⟨a, ha⟩ := hd
  have hpos : 0 < d * a := ha ▸ hn
  have hdpos := Nat.pos_of_mul_pos_right hpos
  have hapos := Nat.pos_of_mul_pos_left hpos
  rcases Nat.le_sqrt_of_eq_mul ha with hle | hle
  · have hd' : d ∣ n := ⟨a, ha⟩
    exact List.mem_flatMap.mpr ⟨d, List.mem_range.mpr (by omega), by simp [hdpos.ne', hd']⟩
  · have haD : a ∣ n := ⟨d, ha.trans (mul_comm ..)⟩
    have hquot : n / a = d := by rw [ha, Nat.mul_comm d a, Nat.mul_div_cancel_left _ hapos]
    exact List.mem_flatMap.mpr ⟨a, List.mem_range.mpr (by omega), by simp [hapos.ne', haD, hquot]⟩

private theorem factor_septic {t : ℕ} (ht : 1 ≤ t) :
    t ^ 7 - 1 = (t - 1) * (t ^ 6 + t ^ 5 + t ^ 4 + t ^ 3 + t ^ 2 + t + 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hExpand : (1 + j) ^ 7 = j * ((1 + j) ^ 6 + (1 + j) ^ 5 + (1 + j) ^ 4 +
      (1 + j) ^ 3 + (1 + j) ^ 2 + (1 + j) + 1) + 1 := by ring
  rw [hExpand, Nat.add_sub_cancel, show 1 + j - 1 = j by omega]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- The bounded multiplier equations at exponent seven leave only two small
values of the first factor. -/
theorem septic_small_quotient_candidates {p q t k : ℕ} (ht : 2 ≤ t) (htMax : t ≤ 20)
    (hk : 2 ≤ k) (hkDvd : k ∣ t ^ 7 - 1) (hP : 7 * k + 1 = p * t)
    (hPow : k ^ 4 < p ^ 6) (hQ : q * k ^ 2 + t = p ^ 6) (hpq : p < q) :
    p = 3 ∨ p = 6 := by
  let divisors (n : ℕ) := (List.range (n.sqrt + 1)).flatMap
    (fun x => if x ≠ 0 ∧ x ∣ n then [x, n / x] else [])
  let checkMultiplier (t k : ℕ) : Bool :=
    if 2 ≤ k then
      let p := (7 * k + 1) / t
      if 7 * k + 1 = p * t ∧ k ^ 4 < p ^ 6 then
        let q := (p ^ 6 - t) / k ^ 2
        if q * k ^ 2 + t = p ^ 6 ∧ p < q then decide (p = 3 ∨ p = 6) else true
      else true
    else true
  let checkT (t : ℕ) : Bool :=
    (divisors (t - 1)).all (fun a =>
      (divisors (t ^ 6 + t ^ 5 + t ^ 4 + t ^ 3 + t ^ 2 + t + 1)).all (fun b =>
        checkMultiplier t (a * b)))
  have hcertificate : ∀ v : Fin 21, 2 ≤ v.val → checkT v.val = true := by
    dsimp only [checkT, checkMultiplier, divisors]
    decide +kernel
  have hkd := hkDvd
  rw [factor_septic (t := t) (by omega)] at hkd
  obtain ⟨a, b, ha, hb, hkEq⟩ := exists_dvd_and_dvd_of_dvd_mul hkd
  have htCheck := hcertificate ⟨t, by omega⟩ ht
  change checkT t = true at htCheck
  dsimp only [checkT] at htCheck
  have haCheck := List.all_eq_true.mp htCheck a (mem_divisor_pairs (by omega) ha)
  have hbCheck := List.all_eq_true.mp haCheck b (mem_divisor_pairs (by omega) hb)
  change checkMultiplier t (a * b) = true at hbCheck
  have hPval : (7 * k + 1) / t = p := by
    rw [hP, Nat.mul_comm p t, Nat.mul_div_cancel_left _ (by omega)]
  have hQval : (p ^ 6 - t) / k ^ 2 = q := by
    rw [← hQ, Nat.add_sub_cancel, Nat.mul_comm q (k ^ 2),
      Nat.mul_div_cancel_left _ (pow_pos (show 0 < k by omega) 2)]
  rw [← hkEq] at hbCheck
  dsimp only [checkMultiplier] at hbCheck
  rw [if_pos hk, hPval, if_pos ⟨hP, hPow⟩, hQval, if_pos ⟨hQ, hpq⟩] at hbCheck
  exact of_decide_eq_true hbCheck

end OMA.DavisPrimePowerTimesPrimeSeptic

namespace OMA.DavisPrimePowerTimesPrimeMiddle

open OMA.S_oeis_a384537

/-- Divisibility constraints on both bases in a collision for `p^e*q`. -/
theorem crossing_base_arithmetic_constraints {p e q b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (he : 3 ≤ e) (hbc : b < c)
    (hb : IsDavisIn (p ^ e * q) b) (hc : IsDavisIn (p ^ e * q) c) :
    p ≠ 2 ∧ ¬ p ∣ e ∧ max p e < b ∧ b < q ∧ q < c ∧
    (Nat.digits b q).length = 2 ∧
    (∃ m : ℕ, 0 < m ∧ m < p ∧ p * b + e = q * m ∧ p ^ e - 1 = m * b ^ 2 ∧
      (¬ q ∣ c → b < m ^ 2 ∧ p ^ 2 * b < m ^ 4 ∧ ¬ b.Coprime c ∧
        ∃ k : ℕ, c = b + q * k ∧ 0 < k ∧ k < b ∧
        (m + p * k) * c = p ^ e - 1 ∧ b ∣ (m + p * k) * k ∧ p ∣ b * (e * k + 1) - 1)) ∧
    ¬ b.Prime ∧ (e = 3 → ∀ r : ℕ, r.Prime → r ∣ b → r < p) ∧
    (4 ≤ e → b.Coprime e → ¬ b.Coprime c ∧ ¬ IsPrimePow b) ∧
    (q ∣ c ↔ 5 ≤ e) ∧
    (q ∣ c → ∃ k t : ℕ, c = q * k ∧ 2 ≤ k ∧ 0 < t ∧ e * k + 1 = p * t ∧
      q * k ^ 2 + t = p ^ (e - 1) ∧ k ∣ t ^ e - 1 ∧ (Odd e → 2 ≤ t) ∧
      k ^ 4 < p ^ (e - 1) ∧
      (t = 1 → (e - 1).Prime ∧ (p = e ^ 2 + 1 ∨ p = e ^ 2 * (e - 1) + 1)) ∧
      (e = 7 ∧ p ≠ 3 → 20 < t)) := by
  obtain ⟨hpTwo, hpExp, hAbove, hbq, hqc, hWidth, m, hm, hmp, hB, hSquare⟩ :=
    counterexample_constraints_of_davis hp hq hpq he hbc hb hc
  obtain ⟨hpb, heb⟩ := max_lt_iff.mp hAbove
  have hepos : 0 < e := by omega
  have heTwo : 2 ≤ e := by omega
  have hSmall := short_exponent_residual hp hepos heb
    (OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp heTwo hq hpq hb)
  have hLarge := short_exponent_residual hp hepos (heb.trans hbc)
    (OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp heTwo hq hpq hc)
  rw [hWidth] at hSmall
  rw [Nat.digits_of_lt c q hq.ne_zero hqc, List.length_singleton, pow_one] at hLarge
  have hC := hLarge.trans hSmall.symm
  have hFactors (heFour : 4 ≤ e) (hcopE : b.Coprime e) :
      ¬ b.Coprime c ∧ ¬ IsPrimePow b := by
    have hnc : ¬ b.Coprime c := fun hcopC =>
      no_coprime_crossing_ge_four hp hq heFour heb hpb hbq hqc hm hmp hcopC hcopE hB hSquare hC
    refine ⟨hnc, ?_⟩
    intro hpow
    obtain ⟨r, a, hr, ha, hpowEq⟩ := (isPrimePow_nat_iff b).mp hpow
    exact hnc (crossing_prime_power_base_coprime hp.pos hr ha hpowEq.symm hbc hcopE hC)
  have hCube (heThree : e = 3) (r : ℕ) (hr : r.Prime) (hrb : r ∣ b) : r < p := by
    subst e
    exact cube_lower_base_prime_dvd_lt hp hr hrb hSquare
  have hNoMultiple (heFour : e ≤ 4) : ¬ q ∣ c := by
    rcases (show e = 3 ∨ e = 4 by omega) with hThree | hFour
    · subst e
      exact OMA.DavisPrimePowerTimesPrimeCrossingMultiple.cubic_not_multiple
        hp hq hpb hqc hm hmp hB hSquare hC
    · subst e
      exact OMA.DavisPrimePowerTimesPrimeCrossingMultiple.quartic_not_multiple
        hp hq hpb hqc hm hmp hB hSquare hC
  have hMultiple (hd : q ∣ c) : ∃ k t : ℕ,
      c = q * k ∧ 2 ≤ k ∧ 0 < t ∧ e * k + 1 = p * t ∧
      q * k ^ 2 + t = p ^ (e - 1) ∧ k ∣ t ^ e - 1 ∧ (Odd e → 2 ≤ t) ∧
      k ^ 4 < p ^ (e - 1) ∧
      (t = 1 → (e - 1).Prime ∧ (p = e ^ 2 + 1 ∨ p = e ^ 2 * (e - 1) + 1)) ∧
      (e = 7 ∧ p ≠ 3 → 20 < t) := by
    obtain ⟨k, t, hck, hk, ht, hpt, hqt, htPower, hOdd, hBound⟩ :=
      OMA.DavisPrimePowerTimesPrimeCrossingMultiple.multiplier_quotient_constraints
        hp hq hpq hpTwo hepos hqc hm hmp hB hSquare hC hd
    refine ⟨k, t, hck, hk, ht, hpt, hqt, htPower, hOdd, hBound, ?_, ?_⟩
    · intro hOne
      subst t
      exact OMA.DavisPrimePowerTimesPrimeCrossingMultiple.quotient_one_constraints
        hp hq hpq he hk (by simpa using hpt) hqt
    · rintro ⟨heSeven, hpNotThree⟩
      subst e
      by_contra! htMax
      rcases OMA.DavisPrimePowerTimesPrimeSeptic.septic_small_quotient_candidates
          (hOdd (by decide)) htMax hk htPower hpt hBound hqt hpq with hpEq | hpEq
      · exact hpNotThree hpEq
      · rw [hpEq] at hp
        exact (by decide : ¬ Nat.Prime 6) hp
  have hNonmultiple := OMA.DavisPrimePowerTimesPrimeCrossingNonmultiple.nonmultiple_constraints
    hp hq hpq hepos (hp.pos.trans hpb) hbq hqc hm hB hSquare hC
  have hNonmultipleBound :=
    OMA.DavisPrimePowerTimesPrimeCrossingNonmultiple.nonmultiple_bounds
      hp hq hpq hepos (hp.pos.trans hpb) hbq hqc hm hmp hB hSquare hC
  have hIff : q ∣ c ↔ 5 ≤ e := by
    constructor
    · intro hd
      by_contra! heSmall
      exact hNoMultiple (by omega) hd
    · intro heLarge
      by_contra! hnd
      have heSmall := (hNonmultipleBound hnd).2.1
      omega
  have hLower (hnd : ¬ q ∣ c) : b < m ^ 2 ∧ p ^ 2 * b < m ^ 4 ∧ ¬ b.Coprime c ∧
      ∃ k : ℕ, c = b + q * k ∧ 0 < k ∧ k < b ∧ (m + p * k) * c = p ^ e - 1 ∧
        b ∣ (m + p * k) * k ∧ p ∣ b * (e * k + 1) - 1 := by
    obtain ⟨hbm, _, hTight, hnc⟩ := hNonmultipleBound hnd
    exact ⟨hbm, hTight, hnc, (hNonmultiple hnd).2⟩
  refine ⟨hpTwo, hpExp, hAbove, hbq, hqc, hWidth, ⟨m, hm, hmp, hB, hSquare, hLower⟩,
    ?_, hCube, hFactors, hIff, hMultiple⟩
  rcases eq_or_lt_of_le he with heEq | heFour
  · exact fun hbPrime => hpb.not_gt (hCube heEq.symm b hbPrime (dvd_refl b))
  · intro hbPrime
    have hcopE : b.Coprime e := hbPrime.coprime_iff_not_dvd.mpr fun hd =>
      heb.not_ge (Nat.le_of_dvd hepos hd)
    exact (hFactors heFour hcopE).2 hbPrime.isPrimePow

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisPrimePowerTimesPrimeCrossingMultiple

private theorem quintic_quotient_ne_one {p q k : ℕ} (hq : q.Prime) (hgap : p + 1 < q)
    (hkpos : 0 < k) (hpEq : p = 5 * k + 1)
    (hLarge : (p * (q * k) + 5) * k = p ^ 5 - 1) : False := by
  have hpPos : 0 < p := by omega
  have hpow : 0 < p ^ 5 := pow_pos hpPos 5
  have hcancel : q * k ^ 2 + 1 = p ^ 4 := by
    apply Nat.eq_of_mul_eq_mul_left hpPos
    calc
      _ = p * q * k ^ 2 + p := by ring
      _ = p * q * k ^ 2 + (5 * k + 1) := congrArg (p * q * k ^ 2 + ·) hpEq
      _ = (p * (q * k) + 5) * k + 1 := by ring
      _ = p ^ 5 := by rw [hLarge, Nat.sub_add_cancel (by omega)]
      _ = _ := by ring
  have hfactor : p ^ 4 = (p + 1) * (5 * k) * (p ^ 2 + 1) + 1 := by
    rw [hpEq]
    ring
  have hdiv : (p + 1) * k ∣ (q * k) * k := by
    refine ⟨5 * (p ^ 2 + 1), ?_⟩
    calc
      _ = q * k ^ 2 := by ring
      _ = (p + 1) * (5 * k) * (p ^ 2 + 1) := by omega
      _ = _ := by ring
  have hpcop : (p + 1).Coprime q := (hq.coprime_iff_not_dvd.mpr
    (fun hd => hgap.not_ge (Nat.le_of_dvd (by omega) hd))).symm
  have hkDvd := hpcop.dvd_mul_left.mp (Nat.dvd_of_mul_dvd_mul_right hkpos hdiv)
  have hle := Nat.le_of_dvd hkpos hkDvd
  omega

private theorem quintic_dvd_quotient_power {p k t : ℕ} (hp : p.Prime)
    (ht : 5 * k + 1 = p * t) (hkpow : k ∣ p ^ 5 - 1) : k ∣ t ^ 5 - 1 := by
  have hpPow : 1 ≡ p ^ 5 [MOD k] := Nat.modEq_of_dvd'
    (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 5 hp.ne_zero)) hkpow
  have hpT : 1 ≡ p * t [MOD k] := by
    apply Nat.modEq_of_dvd' (by omega)
    rw [← ht, Nat.add_sub_cancel]
    exact dvd_mul_left k 5
  have hpowT : 1 ≡ (p * t) ^ 5 [MOD k] := by
    simpa only [one_pow] using hpT.pow 5
  have hpPowT : t ^ 5 ≡ (p * t) ^ 5 [MOD k] := by
    simpa only [one_mul, mul_pow] using hpPow.mul (Nat.ModEq.refl (t ^ 5))
  exact (hpowT.trans hpPowT.symm).dvd'

/- The congruence fixes p from k and t, with t between two and four and k
dividing t⁵−1. It leaves only the two prime values listed here. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem quintic_possible_primes : ∀ t : Fin 5, 2 ≤ t.val →
    ∀ k : Fin 1024, 2 ≤ k.val → k.val ∣ t.val ^ 5 - 1 →
      let p := (5 * k.val + 1) / t.val
      5 * k.val + 1 = p * t.val → k.val < p → p.Prime → p = 37 ∨ p = 1279 := by
  decide +kernel

private theorem no_residual_37 : ∀ m : Fin 37, 0 < m.val →
    let b := Nat.sqrt (((37 : ℕ) ^ 5 - 1) / m.val)
    37 < b → (37 : ℕ) ^ 5 - 1 ≠ m.val * b ^ 2 := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem no_residual_1279 : ∀ m : Fin 1279, 0 < m.val →
    let b := Nat.sqrt (((1279 : ℕ) ^ 5 - 1) / m.val)
    1279 < b → (1279 : ℕ) ^ 5 - 1 ≠ m.val * b ^ 2 := by
  decide +kernel

/-- A collision at exponent five cannot have the final prime dividing
the large base. -/
theorem quintic_not_multiple {p q b c m : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hpb : p < b) (hqc : q < c) (hm : 0 < m) (hmp : m < p)
    (hhead : p * b + 5 = q * m) (hres : p ^ 5 - 1 = m * b ^ 2)
    (hcross : (p * c + 5) * c = (p * b + 5) * b ^ 2) : ¬ q ∣ c := by
  intro hdvd
  obtain ⟨k, hck, hk, hdiv, hpow⟩ := multiplier_constraints hp hq (by decide : 0 < 5)
    hqc hm hmp hhead hres hcross hdvd
  have hkp : k < p := by
    by_contra! hpk
    exact hpow.not_ge (Nat.pow_le_pow_left hpk _)
  have hpOdd := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hqOdd := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
  have hgap : p + 1 < q := by omega
  have hkpos : 0 < k := by omega
  have hLarge : (p * (q * k) + 5) * k = p ^ 5 - 1 := by
    apply Nat.eq_of_mul_eq_mul_right hq.pos
    calc
      _ = (p * c + 5) * c := by rw [hck]; ring
      _ = (p * b + 5) * b ^ 2 := hcross
      _ = _ := by rw [hhead, hres]; ring
  have hkpow : k ∣ p ^ 5 - 1 := by rw [← hLarge]; exact dvd_mul_left _ _
  obtain ⟨t, ht⟩ := hdiv
  have htpos : 0 < t := by
    by_contra! ht0
    simp [show t = 0 by omega] at ht
  have ht5 : t < 5 := by
    apply Nat.lt_of_mul_lt_mul_left (a := p)
    rw [← ht, Nat.mul_comm p 5]
    omega
  have ht2 : 2 ≤ t := by
    by_contra! ht2
    have hpEq : p = 5 * k + 1 := by simpa [show t = 1 by omega] using ht.symm
    exact quintic_quotient_ne_one hq hgap hkpos hpEq hLarge
  have hkt := quintic_dvd_quotient_power hp ht hkpow
  have hk1024 : k < 1024 := by
    have htPow : 1 < t ^ 5 := Nat.one_lt_pow (by decide) (by omega)
    have hle := Nat.le_of_dvd (show 0 < t ^ 5 - 1 by omega) hkt
    have hmax := Nat.pow_le_pow_left (show t ≤ 4 by omega) 5
    omega
  have hpval : (5 * k + 1) / t = p := by
    rw [ht, Nat.mul_comm p t, Nat.mul_div_cancel_left _ htpos]
  have hfinite := quintic_possible_primes ⟨t, ht5⟩ ht2 ⟨k, hk1024⟩ hk hkt
  change 5 * k + 1 = (5 * k + 1) / t * t → k < (5 * k + 1) / t →
    ((5 * k + 1) / t).Prime → (5 * k + 1) / t = 37 ∨ (5 * k + 1) / t = 1279 at hfinite
  rw [hpval] at hfinite
  have hNo : ∀ m : Fin p, 0 < m.val →
      let b := Nat.sqrt ((p ^ 5 - 1) / m.val)
      p < b → p ^ 5 - 1 ≠ m.val * b ^ 2 := by
    rcases hfinite ht hkp hp with rfl | rfl
    · exact no_residual_37
    · exact no_residual_1279
  have hbval : Nat.sqrt ((p ^ 5 - 1) / m) = b := by
    rw [hres, Nat.mul_div_cancel_left _ hm, Nat.sqrt_eq']
  have hfinite' := hNo ⟨m, hmp⟩ hm
  change p < Nat.sqrt ((p ^ 5 - 1) / m) →
    p ^ 5 - 1 ≠ m * (Nat.sqrt ((p ^ 5 - 1) / m)) ^ 2 at hfinite'
  rw [hbval] at hfinite'
  exact hfinite' hpb hres

end OMA.DavisPrimePowerTimesPrimeCrossingMultiple

namespace OMA.DavisPrimePowerTimesPrimeMiddle

open OMA.S_oeis_a384537

/-- A fifth power of the smaller prime times the larger prime has at most one Davis base. -/
theorem unique_base_of_fifth_power {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hb : IsDavisIn (p ^ 5 * q) b) (hc : IsDavisIn (p ^ 5 * q) c) : b = c := by
  have impossible {x y : ℕ} (hxy : x < y)
      (hx : IsDavisIn (p ^ 5 * q) x) (hy : IsDavisIn (p ^ 5 * q) y) : False := by
    obtain ⟨_, _, hAbove, _, hqy, hWidth, hResidual, _, _, _, hIff, _⟩ :=
      crossing_base_arithmetic_constraints hp hq hpq (by decide : 3 ≤ 5) hxy hx hy
    obtain ⟨hpx, hFive⟩ := max_lt_iff.mp hAbove
    obtain ⟨m, hm, hmp, hhead, hSquare, _⟩ := hResidual
    have hSmall := short_exponent_residual hp (by decide : 0 < 5) hFive
      (OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp
        (by decide : 2 ≤ 5) hq hpq hx)
    have hLarge := short_exponent_residual hp (by decide : 0 < 5) (hFive.trans hxy)
      (OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp
        (by decide : 2 ≤ 5) hq hpq hy)
    rw [hWidth] at hSmall
    rw [Nat.digits_of_lt y q hq.ne_zero hqy, List.length_singleton, pow_one] at hLarge
    exact OMA.DavisPrimePowerTimesPrimeCrossingMultiple.quintic_not_multiple
      hp hq hpq hpx hqy hm hmp hhead hSquare (hLarge.trans hSmall.symm) (hIff.mpr (by decide))
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (impossible hbc hb hc).elim
  · exact hbc
  · exact (impossible hcb hc hb).elim

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisPrimePowerTimesPrimeMiddle

/- Given p, e and m, there is at most one b from the square equation;
q is then fixed by the prefix equation. Test those values directly. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem small_prime_square_residual :
    ((List.range 257).all fun p =>
      if p.Prime then ([3, 4] : List ℕ).all fun e =>
        let n := p ^ e - 1
        (List.range p).all fun m =>
          if m = 0 ∨ ¬ m ∣ n then true else
            let b := Nat.sqrt (n / m)
            let q := (p * b + e) / m
            if p < b ∧ n = m * b ^ 2 ∧ p * b + e = q * m ∧ b < q then
              decide (q = 24)
            else true
      else true) = true := by
  decide +kernel

/-- The two-digit lower-base case at exponents three and four is impossible
for p ≤ 256, with no upper bound on the larger prime. -/
theorem not_small_prime_square_residual {p e q b m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hp256 : p ≤ 256) (he : 3 ≤ e) (heFour : e ≤ 4) (hm : 0 < m) (hmp : m < p)
    (hpb : p < b) (hbq : b < q) (hhead : p * b + e = q * m)
    (hres : p ^ e - 1 = m * b ^ 2) : False := by
  have hbEq : Nat.sqrt ((p ^ e - 1) / m) = b := by
    rw [hres, Nat.mul_div_cancel_left _ hm, Nat.sqrt_eq']
  have hqEq : (p * b + e) / m = q := by
    rw [hhead, Nat.mul_div_cancel _ hm]
  have hdiv : m ∣ p ^ e - 1 := by rw [hres]; exact dvd_mul_right _ _
  have hPrime := (List.all_eq_true.mp small_prime_square_residual) p
    (List.mem_range.mpr (show p < 257 by omega))
  rw [if_pos hp] at hPrime
  have heMem : e ∈ ([3, 4] : List ℕ) := by interval_cases e <;> simp
  have hExp := (List.all_eq_true.mp hPrime) e heMem
  have hTest := (List.all_eq_true.mp hExp) m (List.mem_range.mpr hmp)
  dsimp only at hTest
  rw [if_neg (not_or.mpr ⟨hm.ne', not_not_intro hdiv⟩), hbEq, hqEq,
    if_pos ⟨hpb, hres, hhead, hbq⟩] at hTest
  have hq24 : q = 24 := of_decide_eq_true hTest
  rw [hq24] at hq
  exact (by decide : ¬ Nat.Prime 24) hq

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisWidth

open OMA.S_oeis_a384537

/-- If two repeated prime factors have a large enough product relative to their
four tokens, any Davis base exceeds all three tail tokens. Their widths are
then one, so the concatenation determines the base uniquely. -/
theorem unique_base_two_prime_powers_of_size {p q a e M b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a) (he : 2 ≤ e)
    (haM : a ≤ M) (hqM : q ≤ M) (heM : e ≤ M)
    (hsize : (p + 1) * M ^ 3 * (a * (q * e)) ≤ p ^ a * q ^ e)
    (hb : IsDavisIn (p ^ a * q ^ e) b) (hc : IsDavisIn (p ^ a * q ^ e) c) : b = c := by
  have hTokens : factorTokens (p ^ a * q ^ e) = [p, a, q, e] := by
    simpa only [if_pos (show 1 < a by omega), if_pos (show 1 < e by omega),
      List.cons_append, List.nil_append] using
      factorTokens_two_prime_powers hp hq hpq (by omega : 0 < a) (by omega : 0 < e)
  have hMember (t : ℕ) (ht : t ∈ [a, q, e]) : 0 < t ∧ t ≤ M := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by omega, haM⟩
    · exact ⟨hq.pos, hqM⟩
    · exact ⟨by omega, heM⟩
  have hBase {d : ℕ} (hd : IsDavisIn (p ^ a * q ^ e) d) : M < d := by
    apply base_gt_of_token_size_bound hTokens (fun t ht => (hMember t ht).1) _ hd
    simpa using hsize
  apply base_eq_of_same_tail_widths hp.pos [a, q, e] ⟨a, by simp, by omega⟩
  · intro t ht
    obtain ⟨htPos, htM⟩ := hMember t ht
    rw [Nat.digits_of_lt _ _ htPos.ne' (htM.trans_lt (hBase hb)),
      Nat.digits_of_lt _ _ htPos.ne' (htM.trans_lt (hBase hc))]
  · simpa only [hTokens] using hb.2.2.2.trans hc.2.2.2.symm

/-- A sufficient exponential bound when the last prime is the largest token. -/
theorem unique_base_two_prime_powers_of_exponent_bound {p q a e b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a) (he : 4 ≤ e)
    (haq : a ≤ q) (heq : e ≤ q) (hExp : 2 * e ≤ q ^ (e - 4))
    (hb : IsDavisIn (p ^ a * q ^ e) b) (hc : IsDavisIn (p ^ a * q ^ e) c) : b = c := by
  have haPow : a ≤ p ^ (a - 1) := calc
    a ≤ 2 ^ (a - 1) := by
      have hpow : a - 1 < 2 ^ (a - 1) := Nat.lt_two_pow_self
      omega
    _ ≤ _ := Nat.pow_le_pow_left hp.two_le _
  have hpa : p * a ≤ p ^ a := calc
    _ ≤ p * p ^ (a - 1) := Nat.mul_le_mul_left _ haPow
    _ = p ^ (a - 1 + 1) := (pow_succ' _ _).symm
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hpTwo : 2 ≤ p := hp.two_le
  have hmul : (p + 1) * a * e ≤ p ^ a * q ^ (e - 4) := calc
    _ ≤ (p * 2) * a * e := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = (p * a) * (2 * e) := by ring
    _ ≤ _ := Nat.mul_le_mul hpa hExp
  apply unique_base_two_prime_powers_of_size hp hq hpq ha (by omega) haq le_rfl heq _ hb hc
  calc
    _ = ((p + 1) * a * e) * q ^ 4 := by ring
    _ ≤ (p ^ a * q ^ (e - 4)) * q ^ 4 := Nat.mul_le_mul_right _ hmul
    _ = _ := by rw [mul_assoc, ← pow_add, Nat.sub_add_cancel he]

/-- In particular, the base is unique for two repeated prime factors with
`a ≤ q` and `6 ≤ e ≤ q`. -/
theorem unique_base_two_prime_powers_large_last_exponent {p q a e b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a) (he : 6 ≤ e)
    (haq : a ≤ q) (heq : e ≤ q)
    (hb : IsDavisIn (p ^ a * q ^ e) b) (hc : IsDavisIn (p ^ a * q ^ e) c) : b = c := by
  apply unique_base_two_prime_powers_of_exponent_bound hp hq hpq ha (by omega) haq heq _ hb hc
  calc
    2 * e ≤ q * q := Nat.mul_le_mul hq.two_le heq
    _ = q ^ 2 := (pow_two _).symm
    _ ≤ _ := Nat.pow_le_pow_right hq.pos (by omega)

end OMA.DavisWidth

namespace OMA.DavisWidth

open OMA.S_oeis_a384537

private theorem four_factor_tokens {p q a e : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (ha : 2 ≤ a) (he : 2 ≤ e) :
    factorTokens (p ^ a * q ^ e) = [p, a, q, e] := by
  simpa only [if_pos (show 1 < a by omega), if_pos (show 1 < e by omega),
    List.cons_append, List.nil_append] using
    factorTokens_two_prime_powers hp hq hpq (by omega : 0 < a) (by omega : 0 < e)

/-- The carry after appending a token lies below the token's place value.
Keeping the actual places gives a sharper bound when some tokens have one digit. -/
private theorem foldl_succ_le_place_product (b : ℕ) (hb : 1 < b)
    (ts : List ℕ) (acc : ℕ) :
    ts.foldl (fun a t => a * b ^ (Nat.digits b t).length + t) acc + 1 ≤
      (acc + 1) * (ts.map fun t => b ^ (Nat.digits b t).length).prod := by
  induction ts generalizing acc with
  | nil => simp
  | cons t ts ih =>
    let place := b ^ (Nat.digits b t).length
    have ht : t < place := (Nat.digits_length_le_iff hb t).mp le_rfl
    have hstep : acc * place + t + 1 ≤ (acc + 1) * place := by
      rw [add_mul, one_mul]
      omega
    calc
      _ ≤ (acc * place + t + 1) * (ts.map fun t => b ^ (Nat.digits b t).length).prod :=
        ih _
      _ ≤ ((acc + 1) * place) * (ts.map fun t => b ^ (Nat.digits b t).length).prod :=
        Nat.mul_le_mul_right _ hstep
      _ = _ := by simp only [List.map_cons, List.prod_cons, mul_assoc, place]

private theorem fourth_exponent_size_bound {p q a : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (haq : a ≤ q) (hqLarge : 11 ≤ q) :
    (p + 1) * (max a 4) ^ 3 * (a * (q * 4)) ≤ p ^ a * q ^ 4 := by
  have hpTwo := hp.two_le
  have hshift : 1 ≤ a := by omega
  have hfour : (p + 1) * 4 ≤ p * 6 := by omega
  have hpBase {x : ℕ} (hx : x ≤ 2 ^ (a - 1)) : p * x ≤ p ^ a := calc
    _ ≤ p * p ^ (a - 1) :=
      Nat.mul_le_mul_left _ (hx.trans (Nat.pow_le_pow_left hpTwo _))
    _ = p ^ (a - 1 + 1) := (pow_succ' _ _).symm
    _ = _ := by rw [Nat.sub_add_cancel hshift]
  by_cases haLarge : 7 ≤ a
  · have hK : a - 7 + 1 ≤ 2 ^ (a - 7) := Nat.succ_le_of_lt Nat.lt_two_pow_self
    have hExp : 6 * a ≤ 2 ^ (a - 1) := calc
      _ ≤ 2 ^ 6 * (a - 7 + 1) := by norm_num; omega
      _ ≤ 2 ^ 6 * 2 ^ (a - 7) := Nat.mul_le_mul_left _ hK
      _ = _ := by rw [← pow_add, show 6 + (a - 7) = a - 1 by omega]
    have hcoef : ((p + 1) * 4) * a ≤ p ^ a := calc
      _ ≤ (p * 6) * a := Nat.mul_le_mul_right _ hfour
      _ = p * (6 * a) := by ring
      _ ≤ _ := hpBase hExp
    have hmax : max a 4 ≤ q := max_le haq (by omega)
    calc
      _ = (((p + 1) * 4) * a) * ((max a 4) ^ 3 * q) := by ring
      _ ≤ p ^ a * (q ^ 3 * q) :=
        Nat.mul_le_mul hcoef (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hmax _))
      _ = _ := by ring
  · have hmax : max a 4 ≤ 6 := max_le (by omega) (by decide)
    have hqCube : 1296 ≤ q ^ 3 :=
      (by decide : 1296 ≤ (11 : ℕ) ^ 3).trans (Nat.pow_le_pow_left hqLarge _)
    have hcoef : ((p + 1) * 4) * (max a 4) ^ 3 ≤ p * q ^ 3 := calc
      _ ≤ (p * 6) * 6 ^ 3 := Nat.mul_le_mul hfour (Nat.pow_le_pow_left hmax _)
      _ = p * 1296 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hqCube
    have haExp : a ≤ 2 ^ (a - 1) := by
      have : a - 1 < 2 ^ (a - 1) := Nat.lt_two_pow_self
      omega
    calc
      _ = (((p + 1) * 4) * (max a 4) ^ 3) * (a * q) := by ring
      _ ≤ (p * q ^ 3) * (a * q) := Nat.mul_le_mul_right _ hcoef
      _ = (p * a) * q ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (hpBase haExp)

private theorem base_gt_last_prime_of_fourth_exponent {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a)
    (haq : a ≤ q) (hqLarge : 11 ≤ q) (hd : IsDavisIn (p ^ a * q ^ 4) b) : q < b := by
  have hTokens := four_factor_tokens hp hq hpq ha (by decide : 2 ≤ (4 : ℕ))
  by_contra! hbq
  by_cases hsmall : b ≤ max a 4
  · have hpos (t : ℕ) (ht : t ∈ [a, q, 4]) : 0 < t := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · omega
      · exact hq.pos
      · decide
    have hSize := fourth_exponent_size_bound hp ha haq hqLarge
    exact (not_lt_of_ge hsmall)
      (base_gt_of_token_size_bound hTokens hpos (by simpa using hSize) hd)
  · have hb : 1 < b := by have := hd.1; omega
    have hab : a < b := (le_max_left a 4).trans_lt (lt_of_not_ge hsmall)
    have h4b : 4 < b := (le_max_right a 4).trans_lt (lt_of_not_ge hsmall)
    have hEq : concatenate b [p, a, q, 4] = p ^ a * q ^ 4 := by
      simpa only [hTokens] using hd.2.2.2
    have hBound := foldl_succ_le_place_product b hb [a, q, 4] p
    have h : concatenate b [p, a, q, 4] + 1 ≤
        (p + 1) * (b * (b ^ (Nat.digits b q).length * b)) := by
      simpa only [concatenate, List.foldl_cons, List.foldl_nil, zero_mul, zero_add,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Nat.digits_of_lt b a (by omega) hab, Nat.digits_of_lt b 4 (by decide) h4b,
        List.length_singleton, pow_one] using hBound
    rw [hEq] at h
    have hpTwo := hp.two_le
    have hpOne : p + 1 ≤ p ^ a := calc
      _ ≤ p * 2 := by omega
      _ ≤ p * p := Nat.mul_le_mul_left _ hpTwo
      _ = p ^ 2 := (pow_two _).symm
      _ ≤ _ := Nat.pow_le_pow_right hp.pos ha
    apply Nat.not_succ_le_self (p ^ a * q ^ 4) (h.trans ?_)
    have hqPlace := Nat.base_pow_length_digits_le b q hb hq.ne_zero
    calc
      _ ≤ (p + 1) * (b * ((b * q) * b)) := by gcongr
      _ = (p + 1) * (b ^ 3 * q) := by ring
      _ ≤ (p + 1) * (q ^ 3 * q) := by gcongr
      _ = (p + 1) * q ^ 4 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hpOne

set_option maxHeartbeats 2000000 in
private theorem fourth_fifth_small_primes_certificate :
    ∀ q : Fin 8, 4 ≤ q.val → ∀ e : Fin 6, 4 ≤ e.val → e.val ≤ q.val →
    ∀ p a b : Fin 8, 2 ≤ p.val → p.val < q.val →
    2 ≤ a.val → a.val ≤ q.val → 2 ≤ b.val → b.val ≤ q.val →
    concatenate b.val [p.val, a.val, q.val, e.val] ≠ p.val ^ a.val * q.val ^ e.val := by
  decide +kernel

/-- When the last prime bounds both exponents and the last exponent is at least
four, the canonical two-prime factor tokens determine at most one Davis base. -/
theorem unique_base_two_prime_powers_fourth_exponent_and_above {p q a e b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a) (haq : a ≤ q)
    (he : 4 ≤ e) (heq : e ≤ q)
    (hb : IsDavisIn (p ^ a * q ^ e) b) (hc : IsDavisIn (p ^ a * q ^ e) c) : b = c := by
  by_cases heSix : 6 ≤ e
  · exact unique_base_two_prime_powers_large_last_exponent hp hq hpq ha heSix haq heq hb hc
  by_cases heFiveLarge : e = 5 ∧ 11 ≤ q
  · obtain ⟨rfl, hqLarge⟩ := heFiveLarge
    have hExp : 2 * 5 ≤ q ^ (5 - 4) := by simpa using (by omega : 10 ≤ q)
    exact unique_base_two_prime_powers_of_exponent_bound hp hq hpq ha he haq heq hExp hb hc
  have hTokens := four_factor_tokens hp hq hpq ha (by omega : 2 ≤ e)
  have hBase {d : ℕ} (hd : IsDavisIn (p ^ a * q ^ e) d) : q < d := by
    by_cases hqLarge : 11 ≤ q
    · have heFive : e ≠ 5 := fun h => heFiveLarge ⟨h, hqLarge⟩
      have : e = 4 := by omega
      subst e
      exact base_gt_last_prime_of_fourth_exponent hp hq hpq ha haq hqLarge hd
    · have hqSmall : q < 8 := by
        by_contra! hqBig
        interval_cases q <;> norm_num at hq
      by_contra! hdq
      have hcheck := fourth_fifth_small_primes_certificate ⟨q, hqSmall⟩ (he.trans heq)
        ⟨e, by omega⟩ he heq ⟨p, by omega⟩ ⟨a, by omega⟩ ⟨d, by omega⟩
        hp.two_le hpq ha haq hd.1 hdq
      exact hcheck (by simpa only [hTokens] using hd.2.2.2)
  apply base_eq_of_same_tail_widths hp.pos [a, q, e] ⟨a, by simp, by omega⟩
  · intro t ht
    have htBounds : 0 < t ∧ t ≤ q := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact ⟨by omega, haq⟩
      · exact ⟨hq.pos, le_rfl⟩
      · exact ⟨by omega, heq⟩
    obtain ⟨htPos, htq⟩ := htBounds
    rw [Nat.digits_of_lt _ _ htPos.ne' (htq.trans_lt (hBase hb)),
      Nat.digits_of_lt _ _ htPos.ne' (htq.trans_lt (hBase hc))]
  · simpa only [hTokens] using hb.2.2.2.trans hc.2.2.2.symm

end OMA.DavisWidth

namespace OMA.DavisPrimePowerTimesPrimeMiddle

open OMA.S_oeis_a384537

/-- A smaller prime up to 256 gives at most one base at exponent three or four. -/
theorem unique_base_of_small_first_prime {p e q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpSmall : p ≤ 256) (he : 3 ≤ e) (heFour : e ≤ 4)
    (hb : IsDavisIn (p ^ e * q) b) (hc : IsDavisIn (p ^ e * q) c) : b = c := by
  have impossible {x y : ℕ} (hxy : x < y)
      (hx : IsDavisIn (p ^ e * q) x) (hy : IsDavisIn (p ^ e * q) y) : False := by
    obtain ⟨_, _, hAbove, hxq, _, _, m, hm, hmp, hhead, hres⟩ :=
      counterexample_constraints_of_davis hp hq hpq he hxy hx hy
    exact not_small_prime_square_residual hp hq hpSmall he heFour hm hmp
      (max_lt_iff.mp hAbove).1 hxq hhead hres
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (impossible hbc hb hc).elim
  · exact hbc
  · exact (impossible hcb hc hb).elim

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisPrimePowerTimesPrimeSmallFirst

private theorem pell_five_fundamental :
    Pell.IsFundamental (Pell.Solution₁.mk 9 4 (by norm_num) : Pell.Solution₁ 5) := by
  refine ⟨by decide, by decide, ?_⟩
  intro a ha
  change 9 ≤ a.x
  by_contra! hlt
  have hprop := a.prop
  have hxSq : a.x ^ 2 < (9 : ℤ) ^ 2 := sq_lt_sq' (by omega) hlt
  have hySq : a.y ^ 2 < (4 : ℤ) ^ 2 := by nlinarith
  obtain ⟨hyL, hyU⟩ : -4 < a.y ∧ a.y < 4 := abs_lt.mp (by simpa using (sq_lt_sq.mp hySq))
  interval_cases a.x <;> interval_cases a.y <;> norm_num at hprop

private theorem negative_pell_five_power {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h : y ^ 2 - 5 * x ^ 2 = -1) :
    ∃ s : ℕ, 0 < s ∧ (⟨y, x⟩ : ℤ√5) = (⟨2, 1⟩ : ℤ√5) ^ s := by
  let f : Pell.Solution₁ 5 := Pell.Solution₁.mk 9 4 (by norm_num)
  let a : Pell.Solution₁ 5 := Pell.Solution₁.mk (2 * y + 5 * x) (y + 2 * x) (by nlinarith)
  obtain ⟨n, hn⟩ := pell_five_fundamental.eq_pow_of_nonneg (a := a)
    (by change 0 < 2 * y + 5 * x; omega) (by change 0 ≤ y + 2 * x; omega)
  let alpha : ℤ√5 := ⟨2, 1⟩
  let beta : ℤ√5 := ⟨-2, 1⟩
  have hprod : (⟨y, x⟩ : ℤ√5) * alpha = (a : ℤ√5) := by
    ext <;> simp [alpha, a] <;> ring
  have hunit : alpha * beta = 1 := by decide
  have hf : (f : ℤ√5) = alpha ^ 2 := by decide
  have hcoerce : (a : ℤ√5) = alpha ^ (2 * n) := by
    have h' := congrArg (fun u : Pell.Solution₁ 5 => (u : ℤ√5)) hn
    change (a : ℤ√5) = (f : ℤ√5) ^ n at h'
    rw [hf, ← pow_mul] at h'
    exact h'
  have hnpos : 0 < n := by
    by_contra! hn0
    have him := congrArg Zsqrtd.im hcoerce
    simp [show n = 0 by omega, a] at him
    omega
  refine ⟨2 * n - 1, by omega, ?_⟩
  have hEq : alpha ^ (2 * n) = alpha ^ (2 * n - 1) * alpha :=
    (pow_sub_one_mul (by omega : 2 * n ≠ 0) alpha).symm
  calc
    (⟨y, x⟩ : ℤ√5) = ((⟨y, x⟩ : ℤ√5) * alpha) * beta := by rw [mul_assoc, hunit, mul_one]
    _ = alpha ^ (2 * n) * beta := by rw [hprod, hcoerce]
    _ = alpha ^ (2 * n - 1) := by rw [hEq, mul_assoc, hunit, mul_one]

private theorem sqrt_five_components_mod (n : ℕ) :
    (((⟨2, 1⟩ : ℤ√5) ^ n).re : ZMod 5) = 2 ^ n ∧
    2 * (((⟨2, 1⟩ : ℤ√5) ^ n).im : ZMod 5) = (n : ZMod 5) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfive : (5 : ZMod 5) = 0 := by decide
    constructor
    · simp only [pow_succ, Zsqrtd.re_mul, Int.cast_add, Int.cast_mul]
      change (((⟨2, 1⟩ : ℤ√5) ^ n).re : ZMod 5) * 2 +
        5 * (((⟨2, 1⟩ : ℤ√5) ^ n).im : ZMod 5) * 1 = 2 ^ n * 2
      rw [ih.1, hfive, zero_mul, zero_mul, add_zero]
    · simp only [pow_succ, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Nat.cast_succ]
      change 2 * ((((⟨2, 1⟩ : ℤ√5) ^ n).re : ZMod 5) * 1 +
        (((⟨2, 1⟩ : ℤ√5) ^ n).im : ZMod 5) * 2) = ((n : ZMod 5) + 1) * (2 ^ n * 2)
      rw [mul_one, ih.1]
      calc
        _ = 2 * 2 ^ n + 2 * (2 * (((⟨2, 1⟩ : ℤ√5) ^ n).im : ZMod 5)) := by ring
        _ = _ := by rw [ih.2]; ring

private theorem sqrt_five_quintic_im (z : ℤ√5) :
    (z ^ 5).im = 5 * z.im * (z.re ^ 4 + 10 * z.re ^ 2 * z.im ^ 2 + 5 * z.im ^ 4) := by
  rw [pow_succ z 4, pow_succ z 3, pow_succ z 2, pow_two z]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

private theorem negative_pell_five_ne_power {r : ℕ} (hr : 0 < r) {y : ℤ} (hy : 0 < y)
    (h : y ^ 2 - 5 * ((5 : ℤ) ^ r) ^ 2 = -1) : False := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let alpha : ℤ√5 := ⟨2, 1⟩
  obtain ⟨s, hs, hEq⟩ := negative_pell_five_power (by positivity : 0 < (5 : ℤ) ^ r) hy h
  change (⟨y, (5 : ℤ) ^ r⟩ : ℤ√5) = alpha ^ s at hEq
  have hIm : (alpha ^ s).im = (5 : ℤ) ^ r := (congrArg Zsqrtd.im hEq).symm
  have hfive : (5 : ZMod 5) = 0 := by decide
  have hImMod : ((alpha ^ s).im : ZMod 5) = 0 := by
    rw [hIm, Int.cast_pow]
    change (5 : ZMod 5) ^ r = 0
    rw [hfive, zero_pow hr.ne']
  have hsMod := (sqrt_five_components_mod s).2
  change 2 * ((alpha ^ s).im : ZMod 5) = (s : ZMod 5) * 2 ^ s at hsMod
  rw [hImMod, mul_zero] at hsMod
  have hsZero := (mul_eq_zero.mp hsMod.symm).resolve_right (pow_ne_zero s (by decide : (2 : ZMod 5) ≠ 0))
  obtain ⟨t, ht⟩ := (ZMod.natCast_eq_zero_iff s 5).mp hsZero
  let z := alpha ^ t
  let D := z.re ^ 4 + 10 * z.re ^ 2 * z.im ^ 2 + 5 * z.im ^ 4
  have hFactor : (5 : ℤ) ^ r = 5 * z.im * D := by
    rw [← hIm, ht, Nat.mul_comm 5 t, pow_mul]
    exact sqrt_five_quintic_im z
  have hv : z.im ≠ 0 := by
    intro hv
    simp [hv] at hFactor
  have hD : 1 < D := by
    have hv2 : 1 ≤ z.im ^ 2 := by have := sq_pos_of_ne_zero hv; omega
    have hv4 : 1 ≤ z.im ^ 4 := by
      calc
        _ ≤ (z.im ^ 2) ^ 2 := one_le_pow₀ hv2
        _ = _ := by ring
    have hnon := mul_nonneg (sq_nonneg z.re) (sq_nonneg z.im)
    dsimp [D]
    nlinarith [sq_nonneg (z.re ^ 2)]
  have hdvd : D ∣ (5 : ℤ) ^ r := ⟨5 * z.im, hFactor.trans (mul_comm ..)⟩
  have hdvdNat : D.natAbs ∣ (5 : ℕ) ^ r := by
    simpa only [Int.natAbs_pow, show (5 : ℤ).natAbs = 5 by decide] using
      Int.natAbs_dvd_natAbs.mpr hdvd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).mp hdvdNat
  have hjpos : 0 < j := by
    by_contra! hj0
    have hcast : (D.natAbs : ℤ) = D := Int.natAbs_of_nonneg (by omega)
    simp [show j = 0 by omega] at hj
    omega
  have hDdvd : (5 : ℤ) ∣ D := by
    apply Int.natAbs_dvd_natAbs.mp
    change 5 ∣ D.natAbs
    rw [hj]
    exact dvd_pow_self 5 hjpos.ne'
  have hDMod := (CharP.intCast_eq_zero_iff (ZMod 5) 5 D).mpr hDdvd
  have hRe := (sqrt_five_components_mod t).1
  change (z.re : ZMod 5) = 2 ^ t at hRe
  have hDRe : (D : ZMod 5) = (z.re : ZMod 5) ^ 4 := by
    dsimp [D]
    push_cast
    rw [show (10 : ZMod 5) = 0 by decide, hfive]
    simp
  rw [hDRe, hRe] at hDMod
  exact pow_ne_zero 4 (pow_ne_zero t (by decide : (2 : ZMod 5) ≠ 0)) hDMod

/-- No power of five with exponent at least two is one more than a square. -/
theorem five_power_ne_square_succ {e y : ℕ} (he : 2 ≤ e) : (5 : ℕ) ^ e ≠ y ^ 2 + 1 := by
  intro h
  have hy : 0 < y := by
    have := Nat.pow_le_pow_right (by decide : 0 < (5 : ℕ)) he
    by_contra! hy0
    simp [show y = 0 by omega] at h
    omega
  rcases Nat.even_or_odd e with ⟨r, hr⟩ | ⟨r, hr⟩
  · have hEq : ((5 : ℕ) ^ r) ^ 2 = y ^ 2 + 1 := by rwa [hr, pow_add, ← pow_two] at h
    have hlt : y < (5 : ℕ) ^ r := by
      by_contra! hle
      have := Nat.pow_le_pow_left hle 2
      omega
    have hgap : y ^ 2 + 1 < (y + 1) ^ 2 := by
      have : (y + 1) ^ 2 = y ^ 2 + 2 * y + 1 := by ring
      omega
    have hle := Nat.pow_le_pow_left (show y + 1 ≤ (5 : ℕ) ^ r by omega) 2
    omega
  · have hrpos : 0 < r := by omega
    have hEq : y ^ 2 + 1 = 5 * ((5 : ℕ) ^ r) ^ 2 := by
      rw [← h, hr, pow_succ, Nat.mul_comm 2 r, pow_mul]
      ring
    have hInt : (y : ℤ) ^ 2 + 1 = 5 * ((5 : ℤ) ^ r) ^ 2 := by exact_mod_cast hEq
    exact negative_pell_five_ne_power (y := (y : ℤ)) hrpos (by exact_mod_cast hy) (by linarith)

/-- For the first prime five, the smaller-base residual equation is impossible
throughout the range of exponents relevant to crossing. -/
theorem five_first_no_residual {e b m : ℕ} (he : 2 ≤ e) (hm5 : m < 5)
    (hres : (5 : ℕ) ^ e - 1 = m * b ^ 2) : False := by
  have hpow : 0 < (5 : ℕ) ^ e := by positivity
  have hEq : m * b ^ 2 + 1 = (5 : ℕ) ^ e := by rw [← hres, Nat.sub_add_cancel (by omega)]
  have hD : 5 ∣ m * b ^ 2 + 1 := by rw [hEq]; exact dvd_pow_self 5 (by omega)
  have hMod : m * (b % 5) ^ 2 + 1 ≡ 0 [MOD 5] :=
    (((Nat.mod_modEq b 5).pow 2).mul_left m).add_right 1 |>.trans (Nat.modEq_zero_iff_dvd.mpr hD)
  have hfinite : ∀ m r : Fin 5, (m.val * r.val ^ 2 + 1) % 5 = 0 → m.val = 1 ∨ m.val = 4 := by decide
  have hrem : b % 5 < 5 := Nat.mod_lt _ (by decide)
  rcases hfinite ⟨m, hm5⟩ ⟨b % 5, hrem⟩ (by simpa [Nat.ModEq] using hMod) with h1 | h4
  · change m = 1 at h1
    exact five_power_ne_square_succ he (by simpa [h1] using hEq.symm)
  · change m = 4 at h4
    apply five_power_ne_square_succ (y := 2 * b) he
    rw [← hEq, h4]
    ring

end OMA.DavisPrimePowerTimesPrimeSmallFirst

namespace OMA.DavisPrimePowerTimesPrimeSmallFirst

open OMA.S_oeis_a384537

/-- For every positive exponent, `5^e*q` has at most one Davis base when `q` is a larger prime. -/
theorem unique_base_of_five_first {e q b c : ℕ} (hq : q.Prime) (h5q : 5 < q) (he : 0 < e)
    (hb : IsDavisIn (5 ^ e * q) b) (hc : IsDavisIn (5 ^ e * q) c) : b = c := by
  have hp : (5 : ℕ).Prime := by decide
  by_cases heOne : e = 1
  · subst e
    exact OMA.DavisPrimeTimesPrimePower.unique_base_of_davis (e := 1) hp hq h5q
      (by decide) (by simpa using hb) (by simpa using hc)
  by_cases heTwo : e = 2
  · subst e
    exact OMA.DavisSquareTimesPrime.unique_base_of_davis hp hq h5q hb hc
  have hThree : 3 ≤ e := by omega
  have impossible {x y : ℕ} (hxy : x < y)
      (hx : IsDavisIn (5 ^ e * q) x) (hy : IsDavisIn (5 ^ e * q) y) : False := by
    obtain ⟨_, _, _, _, _, _, _, _, hLt, _, hres⟩ :=
      OMA.DavisPrimePowerTimesPrimeMiddle.counterexample_constraints_of_davis hp hq h5q hThree hxy hx hy
    exact five_first_no_residual (by omega) hLt hres
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (impossible hbc hb hc).elim
  · exact hbc
  · exact (impossible hcb hc hb).elim

end OMA.DavisPrimePowerTimesPrimeSmallFirst

namespace OMA.DavisPrimePowerTimesPrimeThreeFirst

/-- Reduction modulo three fixes the coefficient in the smaller-base residual. -/
theorem three_residual_coefficient {e b m : ℕ} (he : 0 < e) (hm : m < 3)
    (hres : (3 : ℕ) ^ e - 1 = m * b ^ 2) : m = 2 := by
  have hpow : 0 < (3 : ℕ) ^ e := by positivity
  have hEq : m * b ^ 2 + 1 = (3 : ℕ) ^ e := by rw [← hres, Nat.sub_add_cancel (by omega)]
  have hD : 3 ∣ m * b ^ 2 + 1 := by rw [hEq]; exact dvd_pow_self 3 he.ne'
  have hMod : m * (b % 3) ^ 2 + 1 ≡ 0 [MOD 3] :=
    (((Nat.mod_modEq b 3).pow 2).mul_left m).add_right 1 |>.trans (Nat.modEq_zero_iff_dvd.mpr hD)
  have hfinite : ∀ m r : Fin 3, (m.val * r.val ^ 2 + 1) % 3 = 0 → m.val = 2 := by decide
  exact hfinite ⟨m, hm⟩ ⟨b % 3, Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.ModEq] using hMod)

private theorem nat_eq_pow_of_mul_eq_pow {a b c n : ℕ} (hc : a.Coprime b)
    (h : a * b = c ^ n) : ∃ v : ℕ, a = v ^ n := by
  apply exists_eq_pow_of_mul_eq_pow ?_ h
  change IsUnit (a.gcd b)
  rw [show a.gcd b = 1 from hc]
  exact isUnit_one

/-- For an even exponent ≥ 4 the residual cannot be twice a square. -/
theorem three_even_no_residual {e b : ℕ} (he : 3 ≤ e) (heven : Even e)
    (hEq : (3 : ℕ) ^ e = 2 * b ^ 2 + 1) : False := by
  obtain ⟨r, hr⟩ := heven
  have hr2 : 2 ≤ r := by omega
  have hA9 : 9 ≤ (3 : ℕ) ^ r := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) hr2
  obtain ⟨u, hu⟩ := (show Odd ((3 : ℕ) ^ r) from (by decide : Odd (3 : ℕ)).pow)
  have hSq : ((3 : ℕ) ^ r) ^ 2 = 2 * b ^ 2 + 1 := by rwa [hr, pow_add, ← pow_two] at hEq
  have hExpand : ((3 : ℕ) ^ r) ^ 2 = 2 * (2 * u * (u + 1)) + 1 := by rw [hu]; ring
  have hprod : 2 * u * (u + 1) = b ^ 2 := by omega
  have hconsecutive : u.Coprime (u + 1) := by simp
  rcases Nat.mod_two_eq_zero_or_one u with huEven | huOdd
  · have h2 : (u + 1).Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr (by omega))
    have hc : (u + 1).Coprime (2 * u) := h2.mul_right hconsecutive.symm
    have hSq' : (u + 1) * (2 * u) = b ^ 2 := by rw [← hprod]; ring
    obtain ⟨v, hv⟩ := nat_eq_pow_of_mul_eq_pow hc hSq'
    have hsum : (3 : ℕ) ^ r + 1 = 2 * v ^ 2 := by omega
    have hmod : 2 * v ^ 2 ≡ 1 [MOD 3] := by
      rw [← hsum]
      exact (Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 3 (by omega : r ≠ 0))).add_right 1
    have hmod' := (((Nat.mod_modEq v 3).pow 2).mul_left 2).trans hmod
    have hfinite : ∀ v : Fin 3, (2 * v.val ^ 2) % 3 ≠ 1 := by decide
    exact hfinite ⟨v % 3, Nat.mod_lt _ (by decide)⟩ (by simpa [Nat.ModEq] using hmod')
  · have h2 : u.Coprime 2 := Nat.coprime_two_right.mpr (Nat.odd_iff.mpr huOdd)
    have hc : (2 * (u + 1)).Coprime u := (h2.mul_right hconsecutive).symm
    have hSq' : (2 * (u + 1)) * u = b ^ 2 := by rw [← hprod]; ring
    obtain ⟨v, hv⟩ := nat_eq_pow_of_mul_eq_pow hc hSq'
    have hVeq : v ^ 2 = (3 : ℕ) ^ r + 1 := by omega
    have hv2 : 2 ≤ v := by
      by_contra! hv1
      have := Nat.pow_le_pow_left (show v ≤ 1 by omega) 2
      omega
    have hPow2 : 2 ∣ v ^ 2 := by
      rw [← hv]
      exact dvd_mul_right 2 _
    have hvEven : Even v := even_iff_two_dvd.mpr (Nat.prime_two.dvd_of_dvd_pow hPow2)
    have hPrev : Odd (v - 1) := Nat.odd_iff.mpr (by have := Nat.even_iff.mp hvEven; omega)
    have hcd : (v - 1).Coprime (v + 1) := by
      rw [show v + 1 = 2 + (v - 1) by omega, Nat.coprime_add_self_right]
      exact Nat.coprime_two_right.mpr hPrev
    have hfactor : (v - 1) * (v + 1) = (3 : ℕ) ^ r := by
      obtain ⟨w, hw⟩ := Nat.exists_eq_add_of_le (show 1 ≤ v by omega)
      rw [hw] at hVeq ⊢
      rw [show 1 + w - 1 = w by omega]
      have hpoly : (1 + w) ^ 2 = w * (1 + w + 1) + 1 := by ring
      omega
    have hVplusD : v + 1 ∣ (3 : ℕ) ^ r := ⟨v - 1, hfactor.symm.trans (mul_comm ..)⟩
    have hVprevD : v - 1 ∣ (3 : ℕ) ^ r := ⟨v + 1, hfactor.symm⟩
    obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hVplusD
    obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hVprevD
    have hjpos : 0 < j := by
      by_contra! hj0
      simp [show j = 0 by omega] at hj
      omega
    have h3D : 3 ∣ v + 1 := hj ▸ dvd_pow_self 3 hjpos.ne'
    have h3N := Nat.prime_three.coprime_iff_not_dvd.mp (hcd.coprime_dvd_right h3D).symm
    have hi0 : i = 0 := by
      by_contra hiN
      exact h3N (hi ▸ dvd_pow_self 3 hiN)
    rw [hi0, pow_zero] at hi
    rw [show v = 2 by omega] at hVeq
    omega

private theorem pell_six_fundamental :
    Pell.IsFundamental (Pell.Solution₁.mk 5 2 (by norm_num) : Pell.Solution₁ 6) := by
  refine ⟨by decide, by decide, ?_⟩
  intro a ha
  change 5 ≤ a.x
  by_contra! hlt
  have hprop := a.prop
  have hxSq : a.x ^ 2 < (5 : ℤ) ^ 2 := sq_lt_sq' (by omega) hlt
  have hySq : a.y ^ 2 < (2 : ℤ) ^ 2 := by nlinarith
  obtain ⟨hyL, hyU⟩ : -2 < a.y ∧ a.y < 2 := abs_lt.mp (by simpa using (sq_lt_sq.mp hySq))
  interval_cases a.x <;> interval_cases a.y <;> norm_num at hprop

private theorem pell_six_representation {x y : ℤ} (hx : 0 < x) (hy : 0 < y)
    (h : 3 * x ^ 2 - 2 * y ^ 2 = 1) :
    ∃ n : ℕ, (⟨3 * x, y⟩ : ℤ√6) = (⟨3, 1⟩ : ℤ√6) * (⟨5, 2⟩ : ℤ√6) ^ n := by
  have hxSq : 1 ≤ x ^ 2 := one_le_pow₀ (by omega)
  have hxy : x ≤ y := (sq_le_sq₀ hx.le hy.le).mp (by nlinarith)
  have hPos : 2 * y < 3 * x := (sq_lt_sq₀ (by omega) (by omega)).mp (by nlinarith [sq_nonneg x])
  let f : Pell.Solution₁ 6 := Pell.Solution₁.mk 5 2 (by norm_num)
  let a : Pell.Solution₁ 6 := Pell.Solution₁.mk (3 * x - 2 * y) (y - x) (by nlinarith)
  obtain ⟨n, hn⟩ := pell_six_fundamental.eq_pow_of_nonneg (a := a)
    (by change 0 < 3 * x - 2 * y; omega) (by change 0 ≤ y - x; omega)
  have hcoe := congrArg (fun u : Pell.Solution₁ 6 => (u : ℤ√6)) hn
  change (a : ℤ√6) = (⟨5, 2⟩ : ℤ√6) ^ n at hcoe
  refine ⟨n, ?_⟩
  calc
    _ = (⟨3, 1⟩ : ℤ√6) * (a : ℤ√6) := by ext <;> simp [a] <;> ring
    _ = _ := by rw [hcoe]

private theorem sqrt_six_unit_mod (n : ℕ) :
    (((⟨5, 2⟩ : ℤ√6) ^ n).re : ZMod 3) = 2 ^ n ∧
    (((⟨5, 2⟩ : ℤ√6) ^ n).im : ZMod 3) = (n : ZMod 3) * 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hfive : (5 : ZMod 3) = 2 := by decide
    have hsix : (6 : ZMod 3) = 0 := by decide
    constructor
    · simp only [pow_succ, Zsqrtd.re_mul, Int.cast_add, Int.cast_mul]
      change (((⟨5, 2⟩ : ℤ√6) ^ n).re : ZMod 3) * 5 +
        6 * (((⟨5, 2⟩ : ℤ√6) ^ n).im : ZMod 3) * 2 = 2 ^ n * 2
      rw [ih.1, hfive, hsix, zero_mul, zero_mul, add_zero]
    · simp only [pow_succ, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul, Nat.cast_succ]
      change (((⟨5, 2⟩ : ℤ√6) ^ n).re : ZMod 3) * 2 +
        (((⟨5, 2⟩ : ℤ√6) ^ n).im : ZMod 3) * 5 = ((n : ZMod 3) + 1) * (2 ^ n * 2)
      rw [ih.1, ih.2, hfive]
      ring

private theorem sqrt_six_unit_nonnegative (n : ℕ) :
    1 ≤ ((⟨5, 2⟩ : ℤ√6) ^ n).re ∧ 0 ≤ ((⟨5, 2⟩ : ℤ√6) ^ n).im := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hr, hi⟩ := ih
    simp only [pow_succ, Zsqrtd.re_mul, Zsqrtd.im_mul]
    omega

private theorem three_dvd_of_dvd_power {a : ℤ} (ha : 1 < a) {r : ℕ}
    (hdvd : a ∣ (3 : ℤ) ^ r) : (3 : ℤ) ∣ a := by
  have hNat : a.natAbs ∣ (3 : ℕ) ^ r := by
    simpa only [Int.natAbs_pow, show (3 : ℤ).natAbs = 3 by decide] using
      Int.natAbs_dvd_natAbs.mpr hdvd
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp hNat
  have hjpos : 0 < j := by
    by_contra! hj0
    have hcast : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg (by omega)
    simp [show j = 0 by omega] at hj
    omega
  apply Int.natAbs_dvd_natAbs.mp
  change 3 ∣ a.natAbs
  rw [hj]
  exact dvd_pow_self 3 hjpos.ne'

/-- The only positive power of three occurring in the first coordinate of
`3 x² - 2 y² = 1` is nine. -/
theorem three_pell_power_exponent {r : ℕ} (hr : 0 < r) {y : ℤ} (hy : 0 < y)
    (h : 3 * ((3 : ℤ) ^ r) ^ 2 - 2 * y ^ 2 = 1) : r = 2 := by
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  let alpha : ℤ√6 := ⟨3, 1⟩
  let epsilon : ℤ√6 := ⟨5, 2⟩
  obtain ⟨n, hn⟩ := pell_six_representation (by positivity : 0 < (3 : ℤ) ^ r) hy h
  change (⟨3 * (3 : ℤ) ^ r, y⟩ : ℤ√6) = alpha * epsilon ^ n at hn
  have hRe : (epsilon ^ n).re + 2 * (epsilon ^ n).im = (3 : ℤ) ^ r := by
    have h' := congrArg Zsqrtd.re hn
    simp only [Zsqrtd.re_mul] at h'
    change 3 * (3 : ℤ) ^ r = 3 * (epsilon ^ n).re + 6 * 1 * (epsilon ^ n).im at h'
    omega
  have hReMod := congrArg (fun a : ℤ => (a : ZMod 3)) hRe
  push_cast at hReMod
  have hthree : (3 : ZMod 3) = 0 := by decide
  change ((epsilon ^ n).re : ZMod 3) + 2 * ((epsilon ^ n).im : ZMod 3) = (3 : ZMod 3) ^ r at hReMod
  have hUnit := sqrt_six_unit_mod n
  change ((epsilon ^ n).re : ZMod 3) = 2 ^ n ∧
    ((epsilon ^ n).im : ZMod 3) = (n : ZMod 3) * 2 ^ n at hUnit
  rw [hUnit.1, hUnit.2, hthree, zero_pow hr.ne'] at hReMod
  have hMod : (2 * (n : ZMod 3) + 1) * 2 ^ n = 0 := by
    calc
      _ = 2 ^ n + 2 * ((n : ZMod 3) * 2 ^ n) := by ring
      _ = _ := hReMod
  have hIndex := (mul_eq_zero.mp hMod).resolve_right (pow_ne_zero _ (by decide : (2 : ZMod 3) ≠ 0))
  have hIndexD : 3 ∣ 2 * n + 1 :=
    (ZMod.natCast_eq_zero_iff (2 * n + 1) 3).mp (by simpa using hIndex)
  let t := n / 3
  have ht : n = 3 * t + 1 := by
    have hmod := Nat.dvd_iff_mod_eq_zero.mp hIndexD
    dsimp [t]
    omega
  let z := alpha * epsilon ^ t
  let a := (epsilon ^ t).re + 2 * (epsilon ^ t).im
  have ha : 0 < a := by have := sqrt_six_unit_nonnegative t; dsimp [a, epsilon]; omega
  have hzRe : z.re = 3 * a := by
    dsimp [z, a, alpha]
    change 3 * (epsilon ^ t).re + 6 * 1 * (epsilon ^ t).im =
      3 * ((epsilon ^ t).re + 2 * (epsilon ^ t).im)
    ring
  have hEpsNorm : epsilon.norm = 1 := by decide
  have hUnitNorm (j : ℕ) : (epsilon ^ j).norm = 1 := by
    induction j with
    | zero => simp [Zsqrtd.norm_def]
    | succ j ih => rw [pow_succ, Zsqrtd.norm_mul, ih, hEpsNorm, mul_one]
  have hzNorm : z.norm = 3 := by
    dsimp [z]
    rw [Zsqrtd.norm_mul, hUnitNorm, mul_one]
    decide
  have hPell : 3 * a ^ 2 - 2 * z.im ^ 2 = 1 := by
    rw [Zsqrtd.norm_def, hzRe] at hzNorm
    nlinarith
  have hAlphaCube : alpha ^ 3 = (3 : ℤ√6) * (alpha * epsilon) := by decide
  have hCube : z ^ 3 = (3 : ℤ√6) * (alpha * epsilon ^ n) := by
    calc
      _ = alpha ^ 3 * (epsilon ^ t) ^ 3 := by dsimp [z]; rw [mul_pow]
      _ = (3 : ℤ√6) * (alpha * epsilon) * epsilon ^ (3 * t) := by
        rw [hAlphaCube, ← pow_mul, Nat.mul_comm t 3]
      _ = _ := by rw [ht, pow_succ]; ring
  have hCubeRe : (z ^ 3).re = 9 * (3 : ℤ) ^ r := by
    rw [hCube, ← hn, Zsqrtd.re_mul]
    change 3 * (3 * (3 : ℤ) ^ r) + 6 * 0 * y = 9 * (3 : ℤ) ^ r
    ring
  have hCubeFormula : (z ^ 3).re = 27 * a * (a ^ 2 + 2 * z.im ^ 2) := by
    rw [pow_succ z 2, pow_two z]
    simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
    rw [hzRe]
    ring
  have haSq : a ^ 2 + 2 * z.im ^ 2 = 4 * a ^ 2 - 1 := by nlinarith
  have hFactor : (3 : ℤ) ^ r = 3 * a * (4 * a ^ 2 - 1) := by
    rw [haSq] at hCubeFormula
    have hscaled : 9 * (3 : ℤ) ^ r = 9 * (3 * a * (4 * a ^ 2 - 1)) := by
      rw [← hCubeRe, hCubeFormula]
      ring
    omega
  let D := 4 * a ^ 2 - 1
  have hDgt : 1 < D := by
    have hx : 1 ≤ a ^ 2 := one_le_pow₀ (by omega)
    dsimp [D]
    omega
  have hDdvd : D ∣ (3 : ℤ) ^ r := ⟨3 * a, hFactor.trans (mul_comm ..)⟩
  have h3D := three_dvd_of_dvd_power hDgt hDdvd
  have haOne : a = 1 := by
    by_contra hne
    have haDvd : a ∣ (3 : ℤ) ^ r := ⟨3 * D, by rw [hFactor]; dsimp [D]; ring⟩
    have h3a := three_dvd_of_dvd_power (by omega : 1 < a) haDvd
    have h3top : (3 : ℤ) ∣ 4 * a ^ 2 :=
      dvd_mul_of_dvd_right (h3a.trans (dvd_pow_self a (by decide : 2 ≠ 0))) 4
    have h3one := dvd_sub h3top h3D
    have hsub : 4 * a ^ 2 - D = 1 := by dsimp [D]; ring
    rw [hsub] at h3one
    exact (by decide : ¬ (3 : ℤ) ∣ 1) h3one
  norm_num [haOne] at hFactor
  have hInt : (3 : ℤ) ^ r = 3 ^ 2 := by simpa using hFactor
  have hNat : (3 : ℕ) ^ r = 3 ^ 2 := by exact_mod_cast hInt
  exact (Nat.pow_right_inj (by decide : 1 < (3 : ℕ))).mp hNat

/-- The residual for first prime three and exponent at least three forces
exactly exponent five and smaller base eleven. -/
theorem three_first_residual_classification {e b m : ℕ} (he : 3 ≤ e) (hm : m < 3)
    (hres : (3 : ℕ) ^ e - 1 = m * b ^ 2) : m = 2 ∧ e = 5 ∧ b = 11 := by
  have hm2 := three_residual_coefficient (by omega) hm hres
  subst m
  have hpow : 0 < (3 : ℕ) ^ e := by positivity
  have hEq : (3 : ℕ) ^ e = 2 * b ^ 2 + 1 := by rw [← hres, Nat.sub_add_cancel (by omega)]
  obtain hEven | ⟨r, hr⟩ := Nat.even_or_odd e
  · exact (three_even_no_residual he hEven hEq).elim
  have hrpos : 0 < r := by omega
  have hB : 0 < b := by
    have hge := Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) he
    by_contra! h0
    simp [show b = 0 by omega] at hEq
    omega
  have hOdd : 3 * ((3 : ℕ) ^ r) ^ 2 = 2 * b ^ 2 + 1 := by
    calc
      _ = 3 ^ (r * 2 + 1) := by rw [pow_succ (3 : ℕ) (r * 2), pow_mul (3 : ℕ) r 2]; ring
      _ = 3 ^ e := by rw [hr, Nat.mul_comm r 2]
      _ = _ := hEq
  have hInt : 3 * ((3 : ℤ) ^ r) ^ 2 = 2 * (b : ℤ) ^ 2 + 1 := by exact_mod_cast hOdd
  have hr2 := three_pell_power_exponent (y := (b : ℤ)) hrpos (by exact_mod_cast hB) (by linarith)
  have he5 : e = 5 := by omega
  rw [he5] at hEq
  have hbSq : b ^ 2 = 11 ^ 2 := by omega
  exact ⟨rfl, he5, (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp hbSq⟩

end OMA.DavisPrimePowerTimesPrimeThreeFirst

namespace OMA.DavisPrimePowerTimesPrimeThreeFirst

open OMA.S_oeis_a384537

/-- For every positive exponent, `3^e*q` has at most one Davis base when `q` is a larger prime. -/
theorem unique_base_of_three_first {e q b c : ℕ} (hq : q.Prime) (h3q : 3 < q) (he : 0 < e)
    (hb : IsDavisIn (3 ^ e * q) b) (hc : IsDavisIn (3 ^ e * q) c) : b = c := by
  have hp : (3 : ℕ).Prime := by decide
  by_cases heOne : e = 1
  · subst e
    exact OMA.DavisPrimeTimesPrimePower.unique_base_of_davis (e := 1) hp hq h3q
      (by decide) (by simpa using hb) (by simpa using hc)
  by_cases heTwo : e = 2
  · subst e
    exact OMA.DavisSquareTimesPrime.unique_base_of_davis hp hq h3q hb hc
  by_cases heFive : e = 5
  · subst e
    exact OMA.DavisPrimePowerTimesPrimeMiddle.unique_base_of_fifth_power hp hq h3q hb hc
  have heThree : 3 ≤ e := by omega
  have impossible {x y : ℕ} (hxy : x < y)
      (hx : IsDavisIn (3 ^ e * q) x) (hy : IsDavisIn (3 ^ e * q) y) : False := by
    obtain ⟨_, _, _, _, _, _, _, _, hLt, _, hres⟩ :=
      OMA.DavisPrimePowerTimesPrimeMiddle.counterexample_constraints_of_davis hp hq h3q heThree hxy hx hy
    exact heFive (three_first_residual_classification heThree hLt hres).2.1
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (impossible hbc hb hc).elim
  · exact hbc
  · exact (impossible hcb hc hb).elim

end OMA.DavisPrimePowerTimesPrimeThreeFirst

namespace OMA.DavisWidth

open OMA.S_oeis_a384537

private theorem five_mul_sq_le_two_pow_pred {a : ℕ} (ha : 10 ≤ a) :
    5 * a ^ 2 ≤ 2 ^ (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    have haSq : (a + 1) ^ 2 ≤ 2 * a ^ 2 := by
      have h := Nat.mul_le_mul_left a (show 3 ≤ a by omega)
      nlinarith
    calc
      _ ≤ 5 * (2 * a ^ 2) := Nat.mul_le_mul_left _ haSq
      _ = 2 * (5 * a ^ 2) := by ring
      _ ≤ 2 * 2 ^ (a - 1) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [← pow_succ', show a - 1 + 1 = a + 1 - 1 by omega]

private theorem third_exponent_size_bound {p q a : ℕ} (hp : p.Prime)
    (ha : 4 ≤ a) (haq : a ≤ q) (haMod : a % 3 = 1) (hLarge : 10 ≤ a ∨ 17 ≤ q) :
    (p + 1) * a ^ 3 * (a * (q * 3)) ≤ p ^ a * q ^ 3 := by
  have hpTwo := hp.two_le
  have hPow : p * 2 ^ (a - 1) ≤ p ^ a := calc
    _ ≤ p * p ^ (a - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpTwo _)
    _ = p ^ (a - 1 + 1) := (pow_succ' _ _).symm
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  by_cases haLarge : 10 ≤ a
  · have hcoef : (p + 1) * 3 * a ^ 2 ≤ p ^ a := calc
      _ ≤ (p * 5) * a ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ = p * (5 * a ^ 2) := by ring
      _ ≤ p * 2 ^ (a - 1) := Nat.mul_le_mul_left _ (five_mul_sq_le_two_pow_pred haLarge)
      _ ≤ _ := hPow
    calc
      _ = ((p + 1) * 3 * a ^ 2) * (a ^ 2 * q) := by ring
      _ ≤ p ^ a * (q ^ 2 * q) :=
        Nat.mul_le_mul hcoef (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left haq _))
      _ = _ := by ring
  · have haValues : a = 4 ∨ a = 7 := by omega
    have hqLarge := hLarge.resolve_left haLarge
    have hcoarse : 6 * a ^ 4 ≤ 2 ^ (a - 1) * q ^ 2 := calc
      _ ≤ 2 ^ (a - 1) * 17 ^ 2 := by rcases haValues with rfl | rfl <;> decide
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hqLarge _)
    calc
      _ = (((p + 1) * 3) * a ^ 4) * q := by ring
      _ ≤ ((p * 6) * a ^ 4) * q := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      _ = (p * (6 * a ^ 4)) * q := by ring
      _ ≤ (p * (2 ^ (a - 1) * q ^ 2)) * q :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcoarse)
      _ = (p * 2 ^ (a - 1)) * q ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hPow

set_option maxHeartbeats 2000000 in
private theorem third_exponent_small_certificate :
    ∀ a : Fin 8, a.val = 4 ∨ a.val = 7 →
    ∀ q p : Fin 17, a.val ≤ q.val → 2 ≤ p.val → p.val < q.val →
    ∀ b : Fin 8, 2 ≤ b.val → b.val ≤ a.val →
    concatenate b.val [p.val, a.val, q.val, 3] ≠ p.val ^ a.val * q.val ^ 3 := by
  decide +kernel

private theorem third_exponent_base_gt_first_exponent {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 4 ≤ a) (haq : a ≤ q) (haMod : a % 3 = 1)
    (hd : IsDavisIn (p ^ a * q ^ 3) b) : a < b := by
  have hTokens := four_factor_tokens hp hq hpq (by omega : 2 ≤ a) (by decide : 2 ≤ (3 : ℕ))
  by_contra! hba
  by_cases hLarge : 10 ≤ a ∨ 17 ≤ q
  · have hpos (t : ℕ) (ht : t ∈ [a, q, 3]) : 0 < t := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · omega
      · exact hq.pos
      · decide
    have hsize := third_exponent_size_bound hp ha haq haMod hLarge
    exact (not_lt_of_ge hba)
      (base_gt_of_token_size_bound hTokens hpos (by simpa using hsize) hd)
  · have haValues : a = 4 ∨ a = 7 := by omega
    have hc := third_exponent_small_certificate ⟨a, by omega⟩ haValues
      ⟨q, by omega⟩ ⟨p, by omega⟩ haq hp.two_le hpq ⟨b, by omega⟩ hd.1 hba
    exact hc (by simpa only [hTokens] using hd.2.2.2)

private theorem third_exponent_no_base_gt_last_prime {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 4 ≤ a) (haq : a ≤ q) (haMod : a % 3 = 1)
    (hqb : q < b) (hd : IsDavisIn (p ^ a * q ^ 3) b) : False := by
  let k := a / 3
  have hshape : a = k * 3 + 1 := by dsimp [k]; omega
  let x := p ^ k * q
  have hCube : p ^ a * q ^ 3 = p * x ^ 3 := calc
    _ = (p ^ k) ^ 3 * p * q ^ 3 := by rw [hshape, pow_add, pow_mul, pow_one]
    _ = _ := by dsimp [x]; ring
  have hTokens := four_factor_tokens hp hq hpq (by omega : 2 ≤ a) (by decide : 2 ≤ (3 : ℕ))
  have hConcat := hd.2.2.2
  rw [hTokens] at hConcat
  simp only [concatenate, List.foldl_cons, List.foldl_nil, zero_mul, zero_add,
    Nat.digits_of_lt b a (by omega) (haq.trans_lt hqb), Nat.digits_of_lt b q hq.ne_zero hqb,
    Nat.digits_of_lt b 3 (by decide) (by omega), List.length_singleton, pow_one] at hConcat
  have hEq : p * b ^ 3 + a * b ^ 2 + q * b + 3 = p * x ^ 3 := calc
    _ = (((p * b + a) * b + q) * b + 3) := by ring
    _ = _ := hConcat.trans hCube
  have hbx : b < x := by
    by_contra! hx
    have h := Nat.mul_le_mul_left p (Nat.pow_le_pow_left hx 3)
    omega
  obtain ⟨d, hxd⟩ := Nat.exists_eq_add_of_le hbx.le
  have hExpand : (3 * p * d) * b ^ 2 + (3 * p * d ^ 2) * b + p * d ^ 3 =
      a * b ^ 2 + q * b + 3 := by
    apply Nat.add_left_cancel (n := p * b ^ 3)
    calc
      _ = p * (b + d) ^ 3 := by ring
      _ = _ := by simpa only [hxd, add_assoc] using hEq.symm
  have hRest : q * b + 3 < b ^ 2 := calc
    _ < q * b + b := Nat.add_lt_add_left (by omega) _
    _ = (q + 1) * b := by ring
    _ ≤ b * b := Nat.mul_le_mul_right _ (by omega)
    _ = _ := (pow_two _).symm
  have hLead : (3 * p * d) * b ^ 2 < (a + 1) * b ^ 2 := calc
    _ ≤ a * b ^ 2 + q * b + 3 := by omega
    _ < a * b ^ 2 + b ^ 2 := by omega
    _ = _ := by ring
  have hpd : 3 * p * d ≤ a := by
    by_contra! h
    exact (not_lt_of_ge (Nat.mul_le_mul_right (b ^ 2) (show a + 1 ≤ 3 * p * d by omega))) hLead
  have hpdMod : (3 * p * d) % 3 = 0 := by
    rw [show 3 * p * d = p * d * 3 by ring]
    simp
  have hpdSucc : 3 * p * d + 1 ≤ a := by omega
  have hpTwo := hp.two_le
  have hFourD : 4 * d ≤ a :=
    (Nat.mul_le_mul_right d (show 4 ≤ 3 * p by omega)).trans hpd
  have hdb : d ≤ b := by omega
  have hThird : p * d ^ 3 ≤ (p * d ^ 2) * b := calc
    _ = (p * d ^ 2) * d := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hdb
  have hLeft : (3 * p * d) * b ^ 2 + b ^ 2 ≤ a * b ^ 2 := calc
    _ = (3 * p * d + 1) * b ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hpdSucc
  have hRight : (3 * p * d ^ 2) * b + p * d ^ 3 ≤ (4 * p * d ^ 2) * b := calc
    _ ≤ (3 * p * d ^ 2) * b + (p * d ^ 2) * b := by omega
    _ = _ := by ring
  have hSq : b ^ 2 ≤ (4 * p * d ^ 2) * b := by omega
  rw [pow_two] at hSq
  have hbLe : b ≤ 4 * p * d ^ 2 := Nat.le_of_mul_le_mul_right hSq (by omega)
  have hbSq : 3 * b ≤ a ^ 2 := calc
    _ ≤ 3 * (4 * p * d ^ 2) := Nat.mul_le_mul_left _ hbLe
    _ = (3 * p * d) * (4 * d) := by ring
    _ ≤ a * a := Nat.mul_le_mul hpd hFourD
    _ = _ := (pow_two _).symm
  have hPow : k + 1 ≤ p ^ k :=
    (Nat.succ_le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hpTwo _)
  have hLow : (k + 1) * q ≤ b + d := by
    have h := Nat.mul_le_mul_right q hPow
    change (k + 1) * q ≤ x at h
    simpa only [hxd] using h
  have hContradiction : a ^ 2 + 2 * a ≤ 3 * b + 3 * d := calc
    _ = (a + 2) * a := by ring
    _ ≤ (a + 2) * q := Nat.mul_le_mul_left _ haq
    _ = 3 * ((k + 1) * q) := by rw [hshape]; ring
    _ ≤ 3 * (b + d) := Nat.mul_le_mul_left _ hLow
    _ = _ := by ring
  omega

private theorem third_exponent_last_prime_has_two_digits {p q a b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 4 ≤ a) (hab : a < b) (hbq : b ≤ q)
    (hd : IsDavisIn (p ^ a * q ^ 3) b) : (Nat.digits b q).length = 2 := by
  have hb : 1 < b := by omega
  have hTokens := four_factor_tokens hp hq hpq (by omega : 2 ≤ a) (by decide : 2 ≤ (3 : ℕ))
  have hqSq : q < b ^ 2 := by
    by_contra! hsq
    have hEq : concatenate b [p, a, q, 3] = p ^ a * q ^ 3 := by
      simpa only [hTokens] using hd.2.2.2
    have hFold := foldl_succ_le_place_product b hb [a, q, 3] p
    have hBound : concatenate b [p, a, q, 3] + 1 ≤
        (p + 1) * (b * (b ^ (Nat.digits b q).length * b)) := by
      simpa only [concatenate, List.foldl_cons, List.foldl_nil, zero_mul, zero_add,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Nat.digits_of_lt b a (by omega) hab, Nat.digits_of_lt b 3 (by decide) (by omega),
        List.length_singleton, pow_one] using hFold
    rw [hEq] at hBound
    have hpTwo := hp.two_le
    have hpOne : p + 1 ≤ p ^ a := calc
      _ ≤ p * 2 := by omega
      _ ≤ p * p := Nat.mul_le_mul_left _ hpTwo
      _ = p ^ 2 := (pow_two _).symm
      _ ≤ _ := Nat.pow_le_pow_right hp.pos (by omega)
    apply Nat.not_succ_le_self (p ^ a * q ^ 3) (hBound.trans ?_)
    have hqPlace := Nat.base_pow_length_digits_le b q hb hq.ne_zero
    calc
      _ ≤ (p + 1) * (b * ((b * q) * b)) := by gcongr
      _ = (p + 1) * (b ^ 2 * b * q) := by ring
      _ ≤ (p + 1) * (q * q * q) := by gcongr
      _ = (p + 1) * q ^ 3 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hpOne
  have hn : (Nat.digits b q).length ≤ 2 := (Nat.digits_length_le_iff hb q).2 hqSq
  have hm : 1 < (Nat.digits b q).length := by
    by_contra! h
    have hlt : q < b := by
      simpa only [pow_one] using (Nat.digits_length_le_iff hb q).1 h
    exact (not_lt_of_ge hbq) hlt
  omega

/-- With last exponent three and first exponent congruent to one modulo three,
every Davis base is above the first exponent and gives the last prime two digits. -/
theorem unique_base_two_prime_powers_third_exponent_cubical {p q a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 2 ≤ a) (haq : a ≤ q) (haMod : a % 3 = 1)
    (hb : IsDavisIn (p ^ a * q ^ 3) b) (hc : IsDavisIn (p ^ a * q ^ 3) c) : b = c := by
  have haFour : 4 ≤ a := by omega
  have hTokens := four_factor_tokens hp hq hpq ha (by decide : 2 ≤ (3 : ℕ))
  have hWidths {d : ℕ} (hd : IsDavisIn (p ^ a * q ^ 3) d) :
      a < d ∧ (Nat.digits d q).length = 2 := by
    have haD := third_exponent_base_gt_first_exponent hp hq hpq haFour haq haMod hd
    have hqD : d ≤ q := by
      by_contra! h
      exact third_exponent_no_base_gt_last_prime hp hq hpq haFour haq haMod h hd
    exact ⟨haD, third_exponent_last_prime_has_two_digits hp hq hpq haFour haD hqD hd⟩
  obtain ⟨hab, hqb⟩ := hWidths hb
  obtain ⟨hac, hqc⟩ := hWidths hc
  apply base_eq_of_same_tail_widths hp.pos [a, q, 3] ⟨a, by simp, by omega⟩
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht | ht
    · subst t
      rw [Nat.digits_of_lt b a (by omega) hab, Nat.digits_of_lt c a (by omega) hac]
    · subst t
      rw [hqb, hqc]
    · subst t
      rw [Nat.digits_of_lt b 3 (by decide) (by omega),
        Nat.digits_of_lt c 3 (by decide) (by omega)]
  · simpa only [hTokens] using hb.2.2.2.trans hc.2.2.2.symm

end OMA.DavisWidth

namespace OMA.DavisPrimePowerTimesPrimeSextic

/-- Every divisor occurs either below the square root or as the quotient
paired with a divisor below the square root. -/
private theorem mem_divisors_from_sqrt {n d : ℕ} (hn : 0 < n) (hd : d ∣ n) :
    d ∈ (List.range (n.sqrt + 1)).flatMap
      (fun x => if x ≠ 0 ∧ x ∣ n then [x, n / x] else []) := by
  obtain ⟨a, ha⟩ := hd
  have hpos : 0 < d * a := ha ▸ hn
  have hdpos := Nat.pos_of_mul_pos_right hpos
  have hapos := Nat.pos_of_mul_pos_left hpos
  rcases Nat.le_sqrt_of_eq_mul ha with hle | hle
  · have hd' : d ∣ n := ⟨a, ha⟩
    exact List.mem_flatMap.mpr ⟨d, List.mem_range.mpr (by omega), by simp [hdpos.ne', hd']⟩
  · have haD : a ∣ n := ⟨d, ha.trans (mul_comm ..)⟩
    have hquot : n / a = d := by rw [ha, Nat.mul_comm d a, Nat.mul_div_cancel_left _ hapos]
    exact List.mem_flatMap.mpr
      ⟨a, List.mem_range.mpr (by omega), by simp [hapos.ne', haD, hquot]⟩

private theorem sextic_factorization {t : ℕ} (ht : 1 ≤ t) :
    t ^ 6 - 1 = (t - 1) * ((t + 1) * ((t ^ 2 + t + 1) * (t ^ 2 - t + 1))) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le ht
  have hquad : (1 + j) ^ 2 = j * (1 + j) + (1 + j) := by ring
  have hsub : (1 + j) ^ 2 - (1 + j) = j * (1 + j) := by rw [hquad, Nat.add_sub_cancel]
  rw [show 1 + j - 1 = j by omega, hsub]
  have hpow : (1 + j) ^ 6 =
      j * ((1 + j + 1) * (((1 + j) ^ 2 + (1 + j) + 1) * (j * (1 + j) + 1))) + 1 := by ring
  rw [hpow, Nat.add_sub_cancel]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 8000000 in
/-- The bounded multiplier equations at exponent six force a composite
candidate for the final factor. -/
theorem sextic_eq_195 {p q t k : ℕ} (ht : 3 ≤ t) (htOdd : Odd t) (htMax : t ≤ 129)
    (hk : 2 ≤ k) (hkDvd : k ∣ t ^ 6 - 1) (hP : 6 * k + 1 = p * t)
    (hPow : k ^ 4 < p ^ 5) (hQ : q * k ^ 2 + t = p ^ 5) (hpq : p < q) : q = 195 := by
  let divisors (n : ℕ) := (List.range (n.sqrt + 1)).flatMap
    (fun x => if x ≠ 0 ∧ x ∣ n then [x, n / x] else [])
  let checkMultiplier (t k : ℕ) : Bool :=
    if 2 ≤ k then
      let p := (6 * k + 1) / t
      if 6 * k + 1 = p * t ∧ k ^ 4 < p ^ 5 then
        let q := (p ^ 5 - t) / k ^ 2
        if q * k ^ 2 + t = p ^ 5 ∧ p < q then decide (q = 195) else true
      else true
    else true
  let checkT (t : ℕ) : Bool :=
    (divisors (t - 1)).all (fun a =>
      (divisors (t + 1)).all (fun b =>
        (divisors (t ^ 2 + t + 1)).all (fun c =>
          (divisors (t ^ 2 - t + 1)).all (fun d => checkMultiplier t (a * b * c * d)))))
  have hcertificate : ∀ v : Fin 130, 3 ≤ v.val → Odd v.val → checkT v.val = true := by
    dsimp only [checkT, checkMultiplier, divisors]
    decide +kernel
  have hkd := hkDvd
  rw [sextic_factorization (t := t) (by omega)] at hkd
  obtain ⟨a, s, ha, hs, hka⟩ := exists_dvd_and_dvd_of_dvd_mul hkd
  obtain ⟨b, u, hb, hu, hsb⟩ := exists_dvd_and_dvd_of_dvd_mul hs
  obtain ⟨c, d, hc, hd, hud⟩ := exists_dvd_and_dvd_of_dvd_mul hu
  have hkEq : a * b * c * d = k := by rw [hka, hsb, hud]; ring
  have htCheck := hcertificate ⟨t, by omega⟩ ht htOdd
  change checkT t = true at htCheck
  dsimp only [checkT] at htCheck
  have haCheck := List.all_eq_true.mp htCheck a (mem_divisors_from_sqrt (by omega) ha)
  have hbCheck := List.all_eq_true.mp haCheck b (mem_divisors_from_sqrt (by omega) hb)
  have hcCheck := List.all_eq_true.mp hbCheck c (mem_divisors_from_sqrt (by omega) hc)
  have hdCheck := List.all_eq_true.mp hcCheck d (mem_divisors_from_sqrt (by omega) hd)
  change checkMultiplier t (a * b * c * d) = true at hdCheck
  have hPval : (6 * k + 1) / t = p := by
    rw [hP, Nat.mul_comm p t, Nat.mul_div_cancel_left _ (by omega)]
  have hQval : (p ^ 5 - t) / k ^ 2 = q := by
    rw [← hQ, Nat.add_sub_cancel, Nat.mul_comm q (k ^ 2),
      Nat.mul_div_cancel_left _ (pow_pos (show 0 < k by omega) 2)]
  rw [hkEq] at hdCheck
  dsimp only [checkMultiplier] at hdCheck
  rw [if_pos hk, hPval, if_pos ⟨hP, hPow⟩, hQval, if_pos ⟨hQ, hpq⟩] at hdCheck
  exact of_decide_eq_true hdCheck

end OMA.DavisPrimePowerTimesPrimeSextic

namespace OMA.DavisPrimePowerTimesPrimeCrossingMultiple

private theorem sextic_multiple_congruence {p q t k : ℕ}
    (hpt : 6 * k + 1 = p * t) (hqt : q * k ^ 2 + t = p ^ 5) :
    t ^ 6 ≡ 30 * k + 1 [MOD k ^ 2] := by
  have hMod : t ≡ p ^ 5 [MOD k ^ 2] := by
    apply Nat.modEq_of_dvd' (by omega)
    rw [← hqt, Nat.add_sub_cancel]
    exact dvd_mul_left _ _
  have hExpansion : (6 * k + 1) ^ 5 =
      30 * k + 1 + k ^ 2 * (360 + 2160 * k + 6480 * k ^ 2 + 7776 * k ^ 3) := by ring
  calc
    t ^ 6 ≡ p ^ 5 * t ^ 5 [MOD k ^ 2] := by
      simpa only [show t ^ 6 = t * t ^ 5 by ring] using hMod.mul_right (t ^ 5)
    _ ≡ (6 * k + 1) ^ 5 [MOD k ^ 2] := by rw [← mul_pow, ← hpt]
    _ ≡ 30 * k + 1 [MOD k ^ 2] := by
      symm
      apply Nat.modEq_of_dvd' (by rw [hExpansion]; omega)
      rw [hExpansion, Nat.add_sub_cancel_left]
      exact dvd_mul_right _ _

private theorem sextic_multiple_quotient_ne_one {p q t k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hk : 2 ≤ k)
    (hpt : 6 * k + 1 = p * t) (hqt : q * k ^ 2 + t = p ^ 5) : t ≠ 1 := by
  intro hOne
  subst t
  simp only [Nat.mul_one] at hpt
  have hpCases := (quotient_one_constraints hp hq hpq (by decide : 3 ≤ 6) hk hpt hqt).2
  norm_num at hpCases
  rcases hpCases with hpEq | hpEq
  · subst p
    have hkEq : k = 6 := by omega
    subst k
    norm_num at hqt
    have hqEq : q = 1926221 := by omega
    subst q
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 1926221) (by decide) (by decide)) hq
  · subst p
    have hkEq : k = 30 := by omega
    subst k
    norm_num at hqt
    have hqEq : q = 215849161 := by omega
    subst q
    exact (Nat.not_prime_of_dvd_of_lt (by decide : 11 ∣ 215849161) (by decide) (by decide)) hq

private theorem sextic_multiple_not_exact_linear {p t k : ℕ} (ht : 3 ≤ t) (htOdd : Odd t)
    (hpt : 6 * k + 1 = p * t) : t ^ 6 ≠ 30 * k + 1 := by
  intro htEq
  have hSum : t ^ 6 + 4 = (5 * p) * t := by
    calc
      _ = 5 * (6 * k + 1) := by rw [htEq]; ring
      _ = _ := by rw [hpt]; ring
  have hDiv : t ∣ t ^ 6 + 4 := by rw [hSum]; exact dvd_mul_left _ _
  have htDivFour := (Nat.dvd_add_iff_right (dvd_pow_self t (by decide : 6 ≠ 0))).mpr hDiv
  have htLe := Nat.le_of_dvd (by decide : 0 < 4) htDivFour
  have htMod := Nat.odd_iff.mp htOdd
  have htThree : t = 3 := by omega
  subst t
  exact (by decide : ¬ (3 : ℕ) ∣ 4) htDivFour

/-- An exponent-six candidate has an odd quotient between three and 129. -/
theorem sextic_multiplier_quotient_bounds {p q t k : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hpTwo : p ≠ 2)
    (hk : 2 ≤ k) (ht : 0 < t) (hpt : 6 * k + 1 = p * t)
    (hqt : q * k ^ 2 + t = p ^ 5) (hb : k ^ 4 < p ^ 5) :
    3 ≤ t ∧ Odd t ∧ t ≤ 129 := by
  have htOdd : Odd t := by
    apply Nat.odd_iff.mpr
    have hpMod := Nat.odd_iff.mp (hp.odd_of_ne_two hpTwo)
    have hMod : (p * t) % 2 = 1 := by rw [← hpt]; omega
    simpa only [Nat.mul_mod, hpMod, Nat.one_mul, Nat.mod_mod] using hMod
  have htThree : 3 ≤ t := by
    have hNe := sextic_multiple_quotient_ne_one hp hq hpq hk hpt hqt
    have hMod := Nat.odd_iff.mp htOdd
    omega
  refine ⟨htThree, htOdd, ?_⟩
  by_cases htFour : 4 ≤ t
  · have hK : k < t ^ 3 := by
      by_contra! hBig
      have htPow : 4 ^ 3 ≤ t ^ 3 := Nat.pow_le_pow_left htFour _
      have hk31 : 31 ≤ k := by norm_num at htPow; omega
      have hProduct : 31 * k ≤ k ^ 2 := by
        simpa only [pow_two] using Nat.mul_le_mul_right k hk31
      have hSmall : 30 * k + 1 < k ^ 2 := by omega
      have hLe : t ^ 6 ≤ k ^ 2 := by
        simpa only [← pow_mul] using (Nat.pow_le_pow_left hBig 2)
      have hMod := sextic_multiple_congruence hpt hqt
      have hn : t ^ 6 ≠ k ^ 2 := by
        intro hEq
        rw [Nat.ModEq, hEq, Nat.mod_self, Nat.mod_eq_of_lt hSmall] at hMod
        omega
      have hEq := hMod.eq_of_lt_of_lt (lt_of_le_of_ne hLe hn) hSmall
      exact sextic_multiple_not_exact_linear htThree htOdd hpt hEq
    have hSev : p * t ≤ 7 * k := by omega
    have htPow : t ^ 5 < 7 ^ 5 * k := by
      apply Nat.lt_of_mul_lt_mul_left (a := k ^ 4)
      calc
        _ < p ^ 5 * t ^ 5 := Nat.mul_lt_mul_of_pos_right hb (pow_pos ht _)
        _ = (p * t) ^ 5 := by rw [mul_pow]
        _ ≤ (7 * k) ^ 5 := Nat.pow_le_pow_left hSev _
        _ = _ := by ring
    have htSq : t ^ 2 < 7 ^ 5 := by
      apply Nat.lt_of_mul_lt_mul_right (a := t ^ 3)
      calc
        _ = t ^ 5 := by ring
        _ < 7 ^ 5 * k := htPow
        _ ≤ _ := Nat.mul_le_mul_left _ hK.le
    by_contra! hT
    have hLB : 130 ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left (by omega) _
    norm_num at hLB htSq
    omega
  · omega

/-- The larger base in an exponent-six candidate cannot be divisible by q. -/
theorem sextic_not_multiple {p q b c m : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hpTwo : p ≠ 2) (hqc : q < c) (hm : 0 < m) (hmp : m < p)
    (hhead : p * b + 6 = q * m) (hres : p ^ 6 - 1 = m * b ^ 2)
    (hcross : (p * c + 6) * c = (p * b + 6) * b ^ 2) : ¬ q ∣ c := by
  intro hd
  obtain ⟨k, t, _, hk, ht, hpt, hqt, hkDvd, _, hb⟩ :=
    multiplier_quotient_constraints hp hq hpq hpTwo (by decide : 0 < 6)
      hqc hm hmp hhead hres hcross hd
  change q * k ^ 2 + t = p ^ 5 at hqt
  change k ^ 4 < p ^ 5 at hb
  obtain ⟨htThree, htOdd, htMax⟩ := sextic_multiplier_quotient_bounds hp hq hpq hpTwo hk ht hpt hqt hb
  have hqEq := OMA.DavisPrimePowerTimesPrimeSextic.sextic_eq_195
    htThree htOdd htMax hk hkDvd hpt hb hqt hpq
  subst q
  exact (Nat.not_prime_of_dvd_of_lt (by decide : 3 ∣ 195) (by decide) (by decide)) hq

end OMA.DavisPrimePowerTimesPrimeCrossingMultiple

namespace OMA.DavisPrimePowerTimesPrimeMiddle

open OMA.S_oeis_a384537

/-- A sixth power of the smaller prime times the larger prime has at most one Davis base. -/
theorem unique_base_of_sixth_power {p q b c : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p < q) (hb : IsDavisIn (p ^ 6 * q) b) (hc : IsDavisIn (p ^ 6 * q) c) : b = c := by
  have impossible {x y : ℕ} (hxy : x < y)
      (hx : IsDavisIn (p ^ 6 * q) x) (hy : IsDavisIn (p ^ 6 * q) y) : False := by
    obtain ⟨hpTwo, _, hAbove, _, hqy, hWidth, hResidual, _, _, _, hIff, _⟩ :=
      crossing_base_arithmetic_constraints hp hq hpq (by decide : 3 ≤ 6) hxy hx hy
    have hSix := (max_lt_iff.mp hAbove).2
    obtain ⟨m, hm, hmp, hhead, hSquare, _⟩ := hResidual
    have hSmall := short_exponent_residual hp (by decide : 0 < 6) hSix
      (OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp
        (by decide : 2 ≤ 6) hq hpq hx)
    have hLarge := short_exponent_residual hp (by decide : 0 < 6) (hSix.trans hxy)
      (OMA.DavisPrimePowerTimesPrime.equation_of_davis_pow_mul_prime hp
        (by decide : 2 ≤ 6) hq hpq hy)
    rw [hWidth] at hSmall
    rw [Nat.digits_of_lt y q hq.ne_zero hqy, List.length_singleton, pow_one] at hLarge
    exact OMA.DavisPrimePowerTimesPrimeCrossingMultiple.sextic_not_multiple
      hp hq hpq hpTwo hqy hm hmp hhead hSquare (hLarge.trans hSmall.symm) (hIff.mpr (by decide))
  rcases lt_trichotomy b c with hbc | hbc | hcb
  · exact (impossible hbc hb hc).elim
  · exact hbc
  · exact (impossible hcb hc hb).elim

end OMA.DavisPrimePowerTimesPrimeMiddle

namespace OMA.DavisWidth

open OMA.S_oeis_a384537

private theorem unique_base_two_prime_powers_of_split_geometry {p q a e b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 2 ≤ a) (he : 2 ≤ e) (haq : a ≤ q) (heq : e ≤ q)
    (hAbove : ∀ d : ℕ, IsDavisIn (p ^ a * q ^ e) d → max a e < d)
    (hLarge : (p + 1) * q ^ 4 ≤ p ^ a * q ^ e)
    (hb : IsDavisIn (p ^ a * q ^ e) b) (hc : IsDavisIn (p ^ a * q ^ e) c) : b = c := by
  have hTokens := four_factor_tokens hp hq hpq ha he
  have hMember (t : ℕ) (ht : t ∈ [a, q, e]) : 0 < t ∧ t ≤ q := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨by omega, haq⟩
    · exact ⟨hq.pos, le_rfl⟩
    · exact ⟨by omega, heq⟩
  have hBase {d : ℕ} (hd : IsDavisIn (p ^ a * q ^ e) d) : q < d := by
    by_contra! hdq
    have hde := hAbove d hd
    have hdTwo : 1 < d := by have := hd.1; omega
    have had := (le_max_left a e).trans_lt hde
    have hed := (le_max_right a e).trans_lt hde
    have hEq : concatenate d [p, a, q, e] = p ^ a * q ^ e := by
      simpa only [hTokens] using hd.2.2.2
    have hFold := foldl_succ_le_place_product d hdTwo [a, q, e] p
    have hValue : concatenate d [p, a, q, e] + 1 ≤
        (p + 1) * (d * (d ^ (Nat.digits d q).length * d)) := by
      simpa only [concatenate, List.foldl_cons, List.foldl_nil, zero_mul, zero_add,
        List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Nat.digits_of_lt d a (by omega) had, Nat.digits_of_lt d e (by omega) hed,
        List.length_singleton, pow_one] using hFold
    rw [hEq] at hValue
    apply Nat.not_succ_le_self (p ^ a * q ^ e) (hValue.trans ?_)
    have hPlace := Nat.base_pow_length_digits_le d q hdTwo hq.ne_zero
    calc
      _ ≤ (p + 1) * (d * ((d * q) * d)) := by gcongr
      _ = (p + 1) * (d ^ 3 * q) := by ring
      _ ≤ (p + 1) * (q ^ 3 * q) := by gcongr
      _ = (p + 1) * q ^ 4 := by ring
      _ ≤ _ := hLarge
  apply base_eq_of_same_tail_widths hp.pos [a, q, e] ⟨a, by simp, by omega⟩
  · intro t ht
    obtain ⟨htPos, htq⟩ := hMember t ht
    rw [Nat.digits_of_lt _ _ htPos.ne' (htq.trans_lt (hBase hb)),
      Nat.digits_of_lt _ _ htPos.ne' (htq.trans_lt (hBase hc))]
  · simpa only [hTokens] using hb.2.2.2.trans hc.2.2.2.symm

/-- Use the coarse bound for bases at most the larger exponent, then use the
single-digit exponent tokens to bound the remaining bases at most the last prime. -/
theorem unique_base_two_prime_powers_of_split_bounds {p q a e b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha : 2 ≤ a) (he : 2 ≤ e) (haq : a ≤ q) (heq : e ≤ q)
    (hSmall : (p + 1) * (max a e) ^ 3 * (a * (q * e)) ≤ p ^ a * q ^ e)
    (hLarge : (p + 1) * q ^ 4 ≤ p ^ a * q ^ e)
    (hb : IsDavisIn (p ^ a * q ^ e) b) (hc : IsDavisIn (p ^ a * q ^ e) c) : b = c := by
  apply unique_base_two_prime_powers_of_split_geometry hp hq hpq ha he haq heq _ hLarge hb hc
  intro d hd
  have hTokens := four_factor_tokens hp hq hpq ha he
  apply base_gt_of_token_size_bound hTokens _ _ hd
  · intro t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · omega
    · exact hq.pos
    · omega
  · simpa using hSmall

private theorem three_mul_cube_le_two_pow_pred {a : ℕ} (ha : 15 ≤ a) :
    3 * a ^ 3 ≤ 2 ^ (a - 1) := by
  induction a, ha using Nat.le_induction with
  | base => decide
  | succ a ha ih =>
    have haCube : (a + 1) ^ 3 ≤ 2 * a ^ 3 := by
      have hsq := Nat.mul_le_mul_left a (show 4 ≤ a by omega)
      have hcb := Nat.mul_le_mul_left a hsq
      nlinarith
    calc
      _ ≤ 3 * (2 * a ^ 3) := Nat.mul_le_mul_left _ haCube
      _ = 2 * (3 * a ^ 3) := by ring
      _ ≤ 2 * 2 ^ (a - 1) := Nat.mul_le_mul_left _ ih
      _ = _ := by rw [← pow_succ', show a - 1 + 1 = a + 1 - 1 by omega]

/-- For two repeated primes with last exponent two and a first exponent of at
least fifteen, the single-digit geometry removes the factor `2 * a` from the
coarse size threshold. -/
theorem unique_base_two_prime_powers_second_exponent_large_first {p q a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 15 ≤ a) (haq : a ≤ q)
    (hLarge : (p + 1) * q ^ 2 ≤ p ^ a)
    (hb : IsDavisIn (p ^ a * q ^ 2) b) (hc : IsDavisIn (p ^ a * q ^ 2) c) : b = c := by
  have hpTwo := hp.two_le
  have hpPow : p * 2 ^ (a - 1) ≤ p ^ a := calc
    _ ≤ p * p ^ (a - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpTwo _)
    _ = p ^ (a - 1 + 1) := (pow_succ' _ _).symm
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hcoef : ((p + 1) * 2) * a ^ 3 ≤ p ^ a := calc
    _ ≤ (p * 3) * a ^ 3 := Nat.mul_le_mul_right _ (by omega)
    _ = p * (3 * a ^ 3) := by ring
    _ ≤ p * 2 ^ (a - 1) := Nat.mul_le_mul_left _ (three_mul_cube_le_two_pow_pred ha)
    _ ≤ _ := hpPow
  apply unique_base_two_prime_powers_of_split_bounds hp hq hpq (by omega) (by decide)
    haq (by omega) _ _ hb hc
  · rw [max_eq_left (show 2 ≤ a by omega)]
    calc
      _ = (((p + 1) * 2) * a ^ 3) * (a * q) := by ring
      _ ≤ p ^ a * (q * q) := Nat.mul_le_mul hcoef (Nat.mul_le_mul_right _ haq)
      _ = _ := by rw [pow_two]
  · calc
      _ = ((p + 1) * q ^ 2) * q ^ 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hLarge

set_option maxHeartbeats 3000000 in
private theorem second_exponent_small_certificate :
    ∀ a : Fin 15, 2 ≤ a.val → ∀ q : Fin 43, a.val ≤ q.val →
    q.val ^ 3 < 2 * a.val ^ 4 →
    ∀ p : Fin 43, 2 ≤ p.val → p.val < q.val →
    (p.val + 1) * q.val ^ 2 ≤ p.val ^ a.val →
    p.val ^ a.val * q.val < 2 * (p.val + 1) * a.val ^ 4 →
    ∀ b : Fin 15, 2 ≤ b.val → b.val ≤ a.val →
    concatenate b.val [p.val, a.val, q.val, 2] ≠ p.val ^ a.val * q.val ^ 2 := by
  decide +kernel

/-- The sharper size threshold for last exponent two holds for every repeated
first exponent at most the last prime. -/
theorem unique_base_two_prime_powers_second_exponent_of_size {p q a b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a) (haq : a ≤ q)
    (hLarge : (p + 1) * q ^ 2 ≤ p ^ a)
    (hb : IsDavisIn (p ^ a * q ^ 2) b) (hc : IsDavisIn (p ^ a * q ^ 2) c) : b = c := by
  by_cases haLarge : 15 ≤ a
  · exact unique_base_two_prime_powers_second_exponent_large_first hp hq hpq haLarge haq hLarge hb hc
  have hTwo : 2 ≤ (2 : ℕ) := le_rfl
  have hqTwo : 2 ≤ q := ha.trans haq
  have hLargeFull : (p + 1) * q ^ 4 ≤ p ^ a * q ^ 2 := calc
    _ = ((p + 1) * q ^ 2) * q ^ 2 := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hLarge
  by_cases hSmall : (p + 1) * a ^ 3 * (a * (q * 2)) ≤ p ^ a * q ^ 2
  · exact unique_base_two_prime_powers_of_split_bounds hp hq hpq ha hTwo haq hqTwo
      (by simpa only [max_eq_left ha] using hSmall) hLargeFull hb hc
  have hqCube : q ^ 3 < 2 * a ^ 4 := by
    by_contra! h
    apply hSmall
    calc
      _ = (p + 1) * ((2 * a ^ 4) * q) := by ring
      _ ≤ (p + 1) * (q ^ 3 * q) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h)
      _ = (p + 1) * q ^ 4 := by ring
      _ ≤ _ := hLargeFull
  have hCoeff : p ^ a * q < 2 * (p + 1) * a ^ 4 := by
    by_contra! h
    apply hSmall
    calc
      _ = (2 * (p + 1) * a ^ 4) * q := by ring
      _ ≤ (p ^ a * q) * q := Nat.mul_le_mul_right _ h
      _ = _ := by ring
  have hqBound : q < 43 := by
    by_contra! hqGe
    apply (not_lt_of_ge ?_) hqCube
    calc
      2 * a ^ 4 ≤ 2 * (14 : ℕ) ^ 4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
      _ ≤ (43 : ℕ) ^ 3 := by decide
      _ ≤ _ := Nat.pow_le_pow_left hqGe _
  have hTokens := four_factor_tokens hp hq hpq ha hTwo
  apply unique_base_two_prime_powers_of_split_geometry hp hq hpq ha hTwo haq hqTwo
    _ hLargeFull hb hc
  intro d hd
  rw [max_eq_left ha]
  by_contra! hda
  have hcheck := second_exponent_small_certificate ⟨a, by omega⟩ ha
    ⟨q, hqBound⟩ haq hqCube ⟨p, by omega⟩ hp.two_le hpq hLarge hCoeff
    ⟨d, by omega⟩ hd.1 hda
  exact hcheck (by simpa only [hTokens] using hd.2.2.2)

end OMA.DavisWidth

namespace OMA.DavisWidth

open OMA.S_oeis_a384537

private theorem low_exponent_coefficient_bound {p q a e : ℕ} (hp : p.Prime)
    (ha : 2 ≤ a) (he : 2 ≤ e)
    (h : p ^ a * q ^ e < (p + 1) * (max a e) ^ 3 * (a * (q * e))) :
    2 * 2 ^ (a - 1) * q ^ (e - 1) < 3 * e * (max a e) ^ 3 * a := by
  have hpTwo := hp.two_le
  have hpPow : p * 2 ^ (a - 1) ≤ p ^ a := calc
    _ ≤ p * p ^ (a - 1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hpTwo _)
    _ = p ^ (a - 1 + 1) := (pow_succ' _ _).symm
    _ = _ := by rw [Nat.sub_add_cancel (by omega : 1 ≤ a)]
  have hqPow : q ^ (e - 1) * q = q ^ e := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ e)]
  apply Nat.lt_of_mul_lt_mul_right (a := q)
  apply Nat.lt_of_mul_lt_mul_left (a := p)
  calc
    _ = 2 * (p * 2 ^ (a - 1)) * q ^ e := by rw [← hqPow]; ring
    _ ≤ 2 * p ^ a * q ^ e := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpPow)
    _ = 2 * (p ^ a * q ^ e) := by ring
    _ < 2 * ((p + 1) * (max a e) ^ 3 * (a * (q * e))) := Nat.mul_lt_mul_of_pos_left h (by decide)
    _ = (2 * (p + 1)) * (max a e) ^ 3 * (a * (q * e)) := by ring
    _ ≤ (3 * p) * (max a e) ^ 3 * (a * (q * e)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
    _ = _ := by ring

private theorem low_exponent_small_bounds {q a e : ℕ} (ha : 2 ≤ a) (haq : a ≤ q)
    (he : e = 2 ∨ e = 3)
    (h : 2 * 2 ^ (a - 1) * q ^ (e - 1) < 3 * e * (max a e) ^ 3 * a) :
    a < (if e = 2 then 15 else 10) ∧ q < (if e = 2 then 122 else 16) := by
  rcases he with rfl | rfl
  · change a < 15 ∧ q < 122
    simp only [max_eq_left ha, show (2 : ℕ) - 1 = 1 by decide, pow_one] at h
    have hSimple : 2 ^ (a - 1) * q < 3 * a ^ 4 := by
      apply Nat.lt_of_mul_lt_mul_left (a := 2)
      calc _ = 2 * 2 ^ (a - 1) * q := by ring
           _ < 3 * 2 * a ^ 3 * a := h
           _ = _ := by ring
    have ha15 : a < 15 := by
      by_contra! hlarge
      apply hSimple.not_ge
      calc
        _ = 3 * a ^ 3 * a := by ring
        _ ≤ _ := Nat.mul_le_mul (three_mul_cube_le_two_pow_pred hlarge) haq
    refine ⟨ha15, ?_⟩
    by_contra! hq122
    apply hSimple.not_ge
    calc
      _ ≤ 2 ^ (a - 1) * 122 := by interval_cases a <;> decide
      _ ≤ _ := Nat.mul_le_mul_left _ hq122
  · simp only [if_neg (by decide : (3 : ℕ) ≠ 2), show (3 : ℕ) - 1 = 2 by decide] at h ⊢
    have ha10 : a < 10 := by
      by_contra! hlarge
      apply h.not_ge
      rw [max_eq_left (by omega : 3 ≤ a)]
      calc
        _ = 9 * a ^ 4 := by ring
        _ ≤ 10 * a ^ 4 := Nat.mul_le_mul_right _ (by decide)
        _ = 2 * (5 * a ^ 2) * a ^ 2 := by ring
        _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ (five_mul_sq_le_two_pow_pred hlarge))
          (Nat.pow_le_pow_left haq _)
    refine ⟨ha10, ?_⟩
    by_contra! hq16
    apply h.not_ge
    calc
      _ ≤ 2 * 2 ^ (a - 1) * 16 ^ 2 := by interval_cases a <;> decide
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hq16 _)

/- Check small exponents and primes after the coarse size estimate.
The estimate discards a tuple before evaluating any concatenations. -/
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem low_exponent_small_certificate :
    (([2, 3] : List ℕ).all fun e =>
      (List.range (if e = 2 then 15 else 10)).all fun a =>
        (List.range (if e = 2 then 122 else 16)).all fun q =>
          if 2 ≤ a ∧ a ≤ q then
            (List.range q).all fun p =>
              if 2 ≤ p ∧ p ^ a * q ^ e < (p + 1) * (max a e) ^ 3 * (a * (q * e)) then
                (List.range (max a e + 1)).all fun b =>
                  if 2 ≤ b then
                    decide (concatenate b [p, a, q, e] ≠ p ^ a * q ^ e)
                  else true
              else true
          else true) = true := by
  decide +kernel

/-- If the final exponent is two or three, both exponents are single-digit
tokens in any realizing base, provided the first exponent is at most q. -/
theorem base_gt_low_exponents {p q a e b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a) (haq : a ≤ q)
    (he : e = 2 ∨ e = 3) (hd : IsDavisIn (p ^ a * q ^ e) b) : max a e < b := by
  have heTwo : 2 ≤ e := by omega
  have hTokens := four_factor_tokens hp hq hpq ha heTwo
  have hqPos := hq.pos
  have hpos (t : ℕ) (ht : t ∈ [a, q, e]) : 0 < t := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ht | ht | ht <;> subst t <;> omega
  by_contra! hM
  have hSmall : p ^ a * q ^ e < (p + 1) * (max a e) ^ 3 * (a * (q * e)) := by
    by_contra! hsize
    exact hM.not_gt (base_gt_of_token_size_bound hTokens hpos (by simpa using hsize) hd)
  obtain ⟨haBound, hqBound⟩ :=
    low_exponent_small_bounds ha haq he (low_exponent_coefficient_bound hp ha heTwo hSmall)
  have heMem : e ∈ ([2, 3] : List ℕ) := by rcases he with rfl | rfl <;> simp
  have hCertE := (List.all_eq_true.mp low_exponent_small_certificate) e heMem
  have hCertA := (List.all_eq_true.mp hCertE) a (List.mem_range.mpr haBound)
  have hCertQ := (List.all_eq_true.mp hCertA) q (List.mem_range.mpr hqBound)
  rw [if_pos ⟨ha, haq⟩] at hCertQ
  have hCertP := (List.all_eq_true.mp hCertQ) p (List.mem_range.mpr hpq)
  rw [if_pos ⟨hp.two_le, hSmall⟩] at hCertP
  have hCertB := (List.all_eq_true.mp hCertP) b (List.mem_range.mpr (by omega))
  rw [if_pos hd.1] at hCertB
  exact (of_decide_eq_true hCertB) (by simpa only [hTokens] using hd.2.2.2)

/-- Only the final prime can change width, with at most three digits at
exponent two and at most two digits at exponent three. -/
theorem low_exponent_last_prime_width_bound {p q a e b : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a) (haq : a ≤ q)
    (he : e = 2 ∨ e = 3) (hd : IsDavisIn (p ^ a * q ^ e) b) :
    (Nat.digits b q).length ≤ 5 - e := by
  have heTwo : 2 ≤ e := by omega
  obtain ⟨haB, heB⟩ := max_lt_iff.mp (base_gt_low_exponents hp hq hpq ha haq he hd)
  have hb : 1 < b := by have := hd.1; omega
  have hTokens := four_factor_tokens hp hq hpq ha heTwo
  have hEq : [a, q, e].foldl (fun acc t => acc * b ^ (Nat.digits b t).length + t) p =
      p ^ a * q ^ e := by
    have hValue := hd.2.2.2
    rw [hTokens] at hValue
    simpa only [concatenate, List.foldl_cons, List.foldl_nil, Nat.zero_mul, Nat.zero_add] using hValue
  have hPlace := foldl_succ_le_place_product b hb [a, q, e] p
  rw [hEq] at hPlace
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    Nat.digits_of_lt b a (by omega) haB, Nat.digits_of_lt b e (by omega) heB,
    List.length_singleton, pow_one] at hPlace
  have hUpper : p ^ a * q ^ e + 1 ≤ (p + 1) * (b ^ 3 * q) := calc
    _ ≤ (p + 1) * (b * (b ^ (Nat.digits b q).length * b)) := hPlace
    _ ≤ (p + 1) * (b * ((b * q) * b)) := by
      gcongr
      exact Nat.base_pow_length_digits_le b q hb hq.ne_zero
    _ = _ := by ring
  have hpTwo := hp.two_le
  have hpCoef : p + 1 ≤ p ^ a := by
    have h : 2 * p ≤ p ^ 2 := by simpa only [pow_two] using Nat.mul_le_mul_right p hpTwo
    exact (show p + 1 ≤ 2 * p by omega).trans (h.trans (Nat.pow_le_pow_right hp.pos ha))
  by_contra! hTooLong
  have hqBound := (Nat.lt_digits_length_iff hb q).mp hTooLong
  have hBq : b ^ 3 * q ≤ q ^ e := by
    rcases he with rfl | rfl
    · simpa [pow_two] using Nat.mul_le_mul_right q (show b ^ 3 ≤ q from hqBound)
    · calc
        _ ≤ b ^ 4 * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by decide))
        _ = (b ^ 2) ^ 2 * q := by ring
        _ ≤ q ^ 2 * q := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (show b ^ 2 ≤ q from hqBound) _)
        _ = _ := by ring
  have hEnd := Nat.mul_le_mul hpCoef hBq
  omega

/-- For two realizing bases with a low last exponent, all tail widths except
the last prime agree. At exponent three the two bases straddle that prime. -/
theorem low_exponent_crossing_widths {p q a e b c : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (ha : 2 ≤ a) (haq : a ≤ q)
    (he : e = 2 ∨ e = 3) (hbc : b < c)
    (hB : IsDavisIn (p ^ a * q ^ e) b) (hC : IsDavisIn (p ^ a * q ^ e) c) :
    max a e < b ∧ (Nat.digits c q).length < (Nat.digits b q).length ∧
      (Nat.digits b q).length ≤ 5 - e ∧ (e = 3 → b ≤ q ∧ q < c) := by
  have heTwo : 2 ≤ e := by omega
  have hTokens := four_factor_tokens hp hq hpq ha heTwo
  have hAbove := base_gt_low_exponents hp hq hpq ha haq he hB
  obtain ⟨haB, heB⟩ := max_lt_iff.mp hAbove
  have haC := haB.trans hbc
  have heC := heB.trans hbc
  have hb : 1 < b := by have := hB.1; omega
  have hc : 1 < c := by have := hC.1; omega
  have hWidthLe : (Nat.digits c q).length ≤ (Nat.digits b q).length := by
    apply (Nat.digits_length_le_iff hc q).mpr
    exact ((Nat.digits_length_le_iff hb q).mp le_rfl).trans_le (Nat.pow_le_pow_left hbc.le _)
  have hWidthNe : (Nat.digits c q).length ≠ (Nat.digits b q).length := by
    intro hqWidth
    have hValue : concatenate b (p :: [a, q, e]) = concatenate c (p :: [a, q, e]) :=
      (hTokens ▸ hB.2.2.2).trans (hTokens ▸ hC.2.2.2).symm
    have hWidths : ∀ t ∈ [a, q, e], (Nat.digits b t).length = (Nat.digits c t).length := by
      intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with ht | ht | ht
      · subst t
        rw [Nat.digits_of_lt b a (by omega) haB, Nat.digits_of_lt c a (by omega) haC]
      · subst t
        exact hqWidth.symm
      · subst t
        rw [Nat.digits_of_lt b e (by omega) heB, Nat.digits_of_lt c e (by omega) heC]
    exact hbc.ne (base_eq_of_same_tail_widths hp.pos [a, q, e] ⟨q, by simp, hq.pos⟩ hWidths hValue)
  have hWidth := lt_of_le_of_ne hWidthLe hWidthNe
  have hBound := low_exponent_last_prime_width_bound hp hq hpq ha haq he hB
  refine ⟨hAbove, hWidth, hBound, ?_⟩
  intro heThree
  subst e
  have hpos : 0 < (Nat.digits c q).length :=
    List.length_pos_iff.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hq.ne_zero)
  have hSmall : (Nat.digits c q).length ≤ 1 := by omega
  have hLarge : 1 < (Nat.digits b q).length := by omega
  exact ⟨by simpa only [pow_one] using (Nat.lt_digits_length_iff hb q).mp hLarge,
    by simpa only [pow_one] using (Nat.digits_length_le_iff hc q).mp hSmall⟩

end OMA.DavisWidth

namespace OMA.R_oeis_a384537_R1

open OMA.S_oeis_a384537

private theorem prime_power_base_unique {n b c : ℕ} (hn : IsPrimePow n)
    (hb : IsDavisIn n b) (hc : IsDavisIn n c) : b = c := by
  obtain ⟨p, e, hp, he, rfl⟩ := (isPrimePow_nat_iff n).1 hn
  have he2 : 2 ≤ e := by
    by_contra! h
    have he1 : e = 1 := by omega
    exact hb.2.2.1 (by simpa [he1] using hp)
  exact DavisPower.unique_base hp he2 hb.1 hc.1
    (DavisPower.equation_of_davis_prime_pow hp he2 hb)
    (DavisPower.equation_of_davis_prime_pow hp he2 hc)

/-- A counterexample must have a tail token with different widths in the two bases. -/
private theorem must_change_width {n b c : ℕ} (hb : IsDavisIn n b) (hc : IsDavisIn n c)
    (hp : ¬ IsPrimePow n) (hne : b ≠ c) :
    ∃ t ∈ (factorTokens n).tail, (Nat.digits b t).length ≠ (Nat.digits c t).length :=
  OMA.DavisWidth.exists_changed_tail_width hb hc
    (OMA.DavisWidth.factorTokens_two_le_length_of_not_isPrimePow hb.2.1 hp) hne

private theorem le_tail_maximum {t : ℕ} {ts : List ℕ} (ht : t ∈ ts) :
    t ≤ ts.foldr max 0 := by
  induction ts with
  | nil => simp at ht
  | cons v vs ih =>
    rw [List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

private theorem must_be_below_token_bound {n b c p : ℕ} {ts : List ℕ}
    (hb : IsDavisIn n b) (hc : IsDavisIn n c)
    (hTokens : factorTokens n = p :: ts)
    (hwidth : ∃ t ∈ (factorTokens n).tail,
      (Nat.digits b t).length ≠ (Nat.digits c t).length) :
    n < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod := by
  by_contra! hsize
  have hpos : ∀ t ∈ ts, 0 < t := by
    intro t ht
    apply OMA.DavisWidth.factorToken_pos (n := n)
    rw [hTokens]
    exact List.mem_cons_of_mem _ ht
  have hbMax := OMA.DavisWidth.base_gt_of_token_size_bound hTokens hpos hsize hb
  have hcMax := OMA.DavisWidth.base_gt_of_token_size_bound hTokens hpos hsize hc
  obtain ⟨t, ht, hne⟩ := hwidth
  have htTail : t ∈ ts := by simpa [hTokens] using ht
  have htMax := le_tail_maximum htTail
  apply hne
  rw [Nat.digits_of_lt b t (hpos t htTail).ne' (htMax.trans_lt hbMax),
    Nat.digits_of_lt c t (hpos t htTail).ne' (htMax.trans_lt hcMax)]

def H1 : Prop :=
  ∀ n b c : ℕ, b < c → ¬ Squarefree n → ¬ IsPrimePow n →
    (¬ ∀ p ∈ n.primeFactors, n.factorization p = 1 ∨ p = 2 ∧ n.factorization p = 2) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 2 * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 5 * q) →
    (¬ ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 6 * q) →
    (¬ ∃ e q : ℕ, q.Prime ∧ 3 < q ∧ 0 < e ∧ n = 3 ^ e * q) →
    (¬ ∃ e q : ℕ, q.Prime ∧ 5 < q ∧ 0 < e ∧ n = 5 ^ e * q) →
    (¬ ∃ p e q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ p ≤ 256 ∧ 3 ≤ e ∧ e ≤ 4 ∧ n = p ^ e * q) →
    (¬ ∃ p e q : ℕ, p.Prime ∧ 3 ≤ e ∧ q.Prime ∧ p < q ∧ p ^ (e - 1) ≤ q ∧ n = p ^ e * q) →
    n.factorization (n.primeFactors.sup id) = 1 →
    (∀ p e q : ℕ, p.Prime → q.Prime → p < q → 3 ≤ e → n = p ^ e * q →
      p ≠ 2 ∧ ¬ p ∣ e ∧ max p e < b ∧ b < q ∧ q < c ∧
      (Nat.digits b q).length = 2 ∧
      (∃ m : ℕ, 0 < m ∧ m < p ∧ p * b + e = q * m ∧ p ^ e - 1 = m * b ^ 2 ∧
        (¬ q ∣ c → b < m ^ 2 ∧ p ^ 2 * b < m ^ 4 ∧ ¬ b.Coprime c ∧
        ∃ k : ℕ, c = b + q * k ∧ 0 < k ∧ k < b ∧
          (m + p * k) * c = p ^ e - 1 ∧ b ∣ (m + p * k) * k ∧ p ∣ b * (e * k + 1) - 1)) ∧
      ¬ b.Prime ∧ (e = 3 → ∀ r : ℕ, r.Prime → r ∣ b → r < p) ∧
      (4 ≤ e → b.Coprime e → ¬ b.Coprime c ∧ ¬ IsPrimePow b) ∧
      (q ∣ c ↔ 5 ≤ e) ∧
      (q ∣ c → ∃ k t : ℕ, c = q * k ∧ 2 ≤ k ∧ 0 < t ∧ e * k + 1 = p * t ∧
        q * k ^ 2 + t = p ^ (e - 1) ∧ k ∣ t ^ e - 1 ∧ (Odd e → 2 ≤ t) ∧
        k ^ 4 < p ^ (e - 1) ∧
        (t = 1 → (e - 1).Prime ∧ (p = e ^ 2 + 1 ∨ p = e ^ 2 * (e - 1) + 1)) ∧
        (e = 7 ∧ p ≠ 3 → 20 < t))) →
    (∀ p ts, factorTokens n = p :: ts →
      n < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    IsDavisIn n b → IsDavisIn n c →
    (∃ t ∈ (factorTokens n).tail, (Nat.digits b t).length ≠ (Nat.digits c t).length) → False

def H2 : Prop :=
  ∀ n b c : ℕ, b < c → ¬ Squarefree n → ¬ IsPrimePow n →
    (¬ ∀ p ∈ n.primeFactors, n.factorization p = 1 ∨ p = 2 ∧ n.factorization p = 2) →
    (¬ ∃ p q e : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 0 < e ∧ n = p * q ^ e) →
    (¬ ∃ p q a e : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 ≤ a ∧ a ≤ q ∧ 4 ≤ e ∧ e ≤ q ∧
      n = p ^ a * q ^ e) →
    (¬ ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 ≤ a ∧ a ≤ q ∧ a % 3 = 1 ∧
      n = p ^ a * q ^ 3) →
    (¬ ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 2 ≤ a ∧ a ≤ q ∧ (p + 1) * q ^ 2 ≤ p ^ a ∧
      n = p ^ a * q ^ 2) →
    (¬ ∃ p q a : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 3 ≤ a ∧ a % 2 = 1 ∧
      n = p ^ a * q ^ 2) →
    ¬ (Odd n ∧ IsSquare n ∧ Even n.primeFactors.card) →
    n.factorization (n.primeFactors.sup id) ≠ 1 →
    (∀ p q a e : ℕ, p.Prime → q.Prime → p < q → 2 ≤ a → a ≤ q →
      (e = 2 ∨ e = 3) → n = p ^ a * q ^ e →
      max a e < b ∧ (Nat.digits c q).length < (Nat.digits b q).length ∧
      (Nat.digits b q).length ≤ 5 - e ∧ (e = 3 → b ≤ q ∧ q < c)) →
    (∀ p ts, factorTokens n = p :: ts →
      n < (p + 1) * (ts.foldr max 0) ^ ts.length * ts.prod) →
    IsDavisIn n b → IsDavisIn n c →
    (∃ t ∈ (factorTokens n).tail, (Nat.digits b t).length ≠ (Nat.digits c t).length) → False

def H3 : Prop :=
  ∀ p q a b c : ℕ, p.Prime → q.Prime → p < q → 3 ≤ a → a % 2 = 1 →
    IsDavisIn (p ^ a * q ^ 2) b → IsDavisIn (p ^ a * q ^ 2) c → b = c

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a384537.main := by
  intro lastPrime lastExponent oddFirstSquare n b c hb hc
  by_cases hs : Squarefree n
  · exact (OMA.DavisSquarefree.not_squarefree_davis hs hb).elim
  by_cases hp : IsPrimePow n
  · exact prime_power_base_unique hp hb hc
  by_cases hsqp : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 2 * q
  · obtain ⟨p, q, hPrimeP, hPrimeQ, hPQ, rfl⟩ := hsqp
    exact OMA.DavisSquareTimesPrime.unique_base_of_davis hPrimeP hPrimeQ hPQ hb hc
  by_cases hfifth : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 5 * q
  · obtain ⟨p, q, hPrimeP, hPrimeQ, hPQ, rfl⟩ := hfifth
    exact OMA.DavisPrimePowerTimesPrimeMiddle.unique_base_of_fifth_power hPrimeP hPrimeQ hPQ hb hc
  by_cases hsixth : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ n = p ^ 6 * q
  · obtain ⟨p, q, hPrimeP, hPrimeQ, hPQ, rfl⟩ := hsixth
    exact OMA.DavisPrimePowerTimesPrimeMiddle.unique_base_of_sixth_power hPrimeP hPrimeQ hPQ hb hc
  by_cases hthreeFirst : ∃ e q : ℕ, q.Prime ∧ 3 < q ∧ 0 < e ∧ n = 3 ^ e * q
  · obtain ⟨e, q, hPrimeQ, h3q, he, rfl⟩ := hthreeFirst
    exact OMA.DavisPrimePowerTimesPrimeThreeFirst.unique_base_of_three_first hPrimeQ h3q he hb hc
  by_cases hfiveFirst : ∃ e q : ℕ, q.Prime ∧ 5 < q ∧ 0 < e ∧ n = 5 ^ e * q
  · obtain ⟨e, q, hPrimeQ, h5q, he, rfl⟩ := hfiveFirst
    exact OMA.DavisPrimePowerTimesPrimeSmallFirst.unique_base_of_five_first hPrimeQ h5q he hb hc
  by_cases hsmallPrime : ∃ p e q : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧
      p ≤ 256 ∧ 3 ≤ e ∧ e ≤ 4 ∧ n = p ^ e * q
  · obtain ⟨p, e, q, hPrimeP, hPrimeQ, hPQ, hpSmall, heThree, heFour, rfl⟩ := hsmallPrime
    exact OMA.DavisPrimePowerTimesPrimeMiddle.unique_base_of_small_first_prime
      hPrimeP hPrimeQ hPQ hpSmall heThree heFour hb hc
  by_cases hgeneral : ∃ p e q : ℕ,
      p.Prime ∧ 3 ≤ e ∧ q.Prime ∧ p < q ∧ p ^ (e - 1) ≤ q ∧ n = p ^ e * q
  · obtain ⟨p, e, q, hPrimeP, he, hPrimeQ, hPQ, hPower, rfl⟩ := hgeneral
    exact OMA.DavisReducedBound.unique_base_of_davis hPrimeP he hPrimeQ hPQ hPower hb hc
  by_cases hlastPower : ∃ p q e : ℕ, p.Prime ∧ q.Prime ∧ p < q ∧ 0 < e ∧ n = p * q ^ e
  · obtain ⟨p, q, e, hPrimeP, hPrimeQ, hPQ, he, rfl⟩ := hlastPower
    exact OMA.DavisPrimeTimesPrimePower.unique_base_of_davis hPrimeP hPrimeQ hPQ he hb hc
  by_cases htwoPowers : ∃ p q a e : ℕ,
      p.Prime ∧ q.Prime ∧ p < q ∧ 2 ≤ a ∧ a ≤ q ∧ 4 ≤ e ∧ e ≤ q ∧ n = p ^ a * q ^ e
  · obtain ⟨p, q, a, e, hPrimeP, hPrimeQ, hPQ, ha, haq, he, heq, rfl⟩ := htwoPowers
    exact OMA.DavisWidth.unique_base_two_prime_powers_fourth_exponent_and_above
      hPrimeP hPrimeQ hPQ ha haq he heq hb hc
  by_cases htwoCubical : ∃ p q a : ℕ,
      p.Prime ∧ q.Prime ∧ p < q ∧ 2 ≤ a ∧ a ≤ q ∧ a % 3 = 1 ∧ n = p ^ a * q ^ 3
  · obtain ⟨p, q, a, hPrimeP, hPrimeQ, hPQ, ha, haq, haMod, rfl⟩ := htwoCubical
    exact OMA.DavisWidth.unique_base_two_prime_powers_third_exponent_cubical
      hPrimeP hPrimeQ hPQ ha haq haMod hb hc
  by_cases htwoSquare : ∃ p q a : ℕ,
      p.Prime ∧ q.Prime ∧ p < q ∧ 2 ≤ a ∧ a ≤ q ∧ (p + 1) * q ^ 2 ≤ p ^ a ∧ n = p ^ a * q ^ 2
  · obtain ⟨p, q, a, hPrimeP, hPrimeQ, hPQ, ha, haq, hLarge, rfl⟩ := htwoSquare
    exact OMA.DavisWidth.unique_base_two_prime_powers_second_exponent_of_size
      hPrimeP hPrimeQ hPQ ha haq hLarge hb hc
  by_cases htwoOddSquare : ∃ p q a : ℕ,
      p.Prime ∧ q.Prime ∧ p < q ∧ 3 ≤ a ∧ a % 2 = 1 ∧ n = p ^ a * q ^ 2
  · obtain ⟨p, q, a, hPrimeP, hPrimeQ, hPQ, ha, haOdd, rfl⟩ := htwoOddSquare
    exact oddFirstSquare p q a b c hPrimeP hPrimeQ hPQ ha haOdd hb hc
  by_cases hoddSquare : Odd n ∧ IsSquare n ∧ Even n.primeFactors.card
  · exact (OMA.DavisWidth.not_davis_of_odd_square_even_prime_count
      hoddSquare.1 hoddSquare.2.1 hoddSquare.2.2 hb).elim
  by_cases hrest : ∀ p ∈ n.primeFactors,
      n.factorization p = 1 ∨ p = 2 ∧ n.factorization p = 2
  · have hlen := OMA.DavisWidth.factorTokens_two_le_length_of_not_isPrimePow hb.2.1 hp
    exact (OMA.DavisSquarefree.not_davis_of_restricted_exponents hlen hrest hb).elim
  by_contra hne
  have exclude (x y : ℕ) (hxy : x < y) (hx : IsDavisIn n x) (hy : IsDavisIn n y) : False := by
    have hwidth := must_change_width hx hy hp hxy.ne
    have hsize := fun p ts ht => must_be_below_token_bound (p := p) (ts := ts) hx hy ht hwidth
    by_cases he : n.factorization (n.primeFactors.sup id) = 1
    · have hPowerCases (p e q : ℕ) (hPrimeP : p.Prime) (hPrimeQ : q.Prime)
          (hPQ : p < q) (heThree : 3 ≤ e) (hForm : n = p ^ e * q) :
          p ≠ 2 ∧ ¬ p ∣ e ∧ max p e < x ∧ x < q ∧ q < y ∧
          (Nat.digits x q).length = 2 ∧
          (∃ m : ℕ, 0 < m ∧ m < p ∧ p * x + e = q * m ∧ p ^ e - 1 = m * x ^ 2 ∧
            (¬ q ∣ y → x < m ^ 2 ∧ p ^ 2 * x < m ^ 4 ∧ ¬ x.Coprime y ∧
              ∃ k : ℕ, y = x + q * k ∧ 0 < k ∧ k < x ∧
              (m + p * k) * y = p ^ e - 1 ∧ x ∣ (m + p * k) * k ∧ p ∣ x * (e * k + 1) - 1)) ∧
          ¬ x.Prime ∧ (e = 3 → ∀ r : ℕ, r.Prime → r ∣ x → r < p) ∧
          (4 ≤ e → x.Coprime e → ¬ x.Coprime y ∧ ¬ IsPrimePow x) ∧
          (q ∣ y ↔ 5 ≤ e) ∧
          (q ∣ y → ∃ k t : ℕ, y = q * k ∧ 2 ≤ k ∧ 0 < t ∧ e * k + 1 = p * t ∧
            q * k ^ 2 + t = p ^ (e - 1) ∧ k ∣ t ^ e - 1 ∧ (Odd e → 2 ≤ t) ∧
            k ^ 4 < p ^ (e - 1) ∧
            (t = 1 → (e - 1).Prime ∧ (p = e ^ 2 + 1 ∨ p = e ^ 2 * (e - 1) + 1)) ∧
            (e = 7 ∧ p ≠ 3 → 20 < t)) := by
        subst n
        exact OMA.DavisPrimePowerTimesPrimeMiddle.crossing_base_arithmetic_constraints
          hPrimeP hPrimeQ hPQ heThree hxy hx hy
      exact lastPrime n x y hxy hs hp hrest hsqp hfifth hsixth hthreeFirst hfiveFirst hsmallPrime hgeneral he hPowerCases hsize hx hy hwidth
    · have hLowCases (p q a e : ℕ) (hPrimeP : p.Prime) (hPrimeQ : q.Prime) (hPQ : p < q)
          (ha : 2 ≤ a) (haq : a ≤ q) (heLow : e = 2 ∨ e = 3) (hForm : n = p ^ a * q ^ e) :
          max a e < x ∧ (Nat.digits y q).length < (Nat.digits x q).length ∧
          (Nat.digits x q).length ≤ 5 - e ∧ (e = 3 → x ≤ q ∧ q < y) := by
        subst n
        exact OMA.DavisWidth.low_exponent_crossing_widths
          hPrimeP hPrimeQ hPQ ha haq heLow hxy hx hy
      exact lastExponent n x y hxy hs hp hrest hlastPower htwoPowers htwoCubical htwoSquare
        htwoOddSquare hoddSquare he hLowCases hsize hx hy hwidth
  rcases lt_or_gt_of_ne hne with hbc | hcb
  · exact exclude b c hbc hb hc
  · exact exclude c b hcb hc hb

end OMA.R_oeis_a384537_R1
