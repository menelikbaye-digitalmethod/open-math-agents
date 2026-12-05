import OMAStatements.S_mse_3198101

/-!
# Palindromic prime products without the digit one

Credit: @kelanok

Questions 2 and 3 in https://math.stackexchange.com/questions/3198101 ask
which digits and which leading digits the prime factors can have. The two
hypotheses split the remaining finiteness question according to whether a
factor can be paired with 3, or only with 2.

The fixed-width carry lemma and the elementary scaling lemma come from
`proofs/oeis-a225603.lean` (https://github.com/lefttosolve2/open-math-agents/pull/32140).
The column construction below allows two arbitrary factors of different widths.
-/
namespace OMA.R_mse_3198101_R1
open Nat OMA.S_mse_3198101

/-- Palindromic primes of the restricted alphabet which already pair with 3. -/
def H1 : Prop := {p : ℕ | p.Prime ∧ IsPalindrome10 p ∧
  ∀ d ∈ digits 10 p, d = 0 ∨ d = 2 ∨ d = 3}.Finite

/-- The remaining primes of the restricted alphabet can pair only with 2. -/
def H2 : Prop := {p : ℕ | p.Prime ∧ IsPalindrome10 p ∧ 4 ∈ digits 10 p ∧
  ∀ d ∈ digits 10 p, d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4}.Finite

section
/-- Carrying leaves the forward value unchanged and decreases the reversed
value strictly whenever any column needs a carry. Both lists have fixed width. -/
private theorem carry_bound {b : ℕ} (hb : 1 < b) (digits raw : List ℕ)
    (len : raw.length = digits.length) (good : ∀ d ∈ digits, d < b)
    (value : ofDigits b raw = ofDigits b digits) :
    ofDigits b digits.reverse ≤ ofDigits b raw.reverse ∧
    (ofDigits b raw.reverse ≤ ofDigits b digits.reverse → raw = digits) := by
  induction digits generalizing raw with
  | nil =>
    have empty : raw = [] := by simpa using len
    subst raw
    simp
  | cons d ds ih =>
    cases raw with
    | nil => simp at len
    | cons x xs =>
      have hd := good d (by simp)
      cases ds with
      | nil =>
        have empty : xs = [] := by simpa using len
        subst xs
        have xd : x = d := by simpa using value
        simp [xd]
      | cons v vs =>
        cases xs with
        | nil => simp at len
        | cons u us =>
          have lengthEq : us.length = vs.length := by simpa using len
          let h := x/b
          have rem : x%b = d := by
            simpa [ofDigits_cons, Nat.mod_eq_of_lt hd] using congrArg (fun z => z%b) value
          have hx : x = d+b*h := by simpa only [h,rem] using (Nat.mod_add_div x b).symm
          have step : ofDigits b ((u+h)::us) = ofDigits b (v::vs) := by
            apply Nat.eq_of_mul_eq_mul_left (show 0 < b by omega)
            simp only [ofDigits_cons] at value ⊢
            rw [hx] at value
            nlinarith only [value]
          obtain ⟨bound,strict⟩ := ih ((u+h)::us) (by simpa using lengthEq)
            (fun z hz => good z (List.mem_cons_of_mem _ hz)) step
          have restore : b^2-1+1 = b^2 := Nat.sub_add_cancel (by nlinarith)
          have id : ofDigits b (x::u::us).reverse = ofDigits b ((u+h)::us).reverse +
              b^(v::vs).length*d + (b^2-1)*b^us.length*h := by
            simp only [ofDigits_reverse_cons, List.length_cons, ← lengthEq, hx]
            rw [pow_succ b us.length]
            nlinarith only [congrArg (fun k => k*(b^us.length*h)) restore]
          rw [id, ofDigits_reverse_cons (v::vs) d]
          refine ⟨by omega, fun le => ?_⟩
          have zero : h = 0 := by
            by_contra! nz
            have part : 0 < b^2-1 := by nlinarith
            have pos : 0 < (b^2-1)*b^us.length*h := by positivity
            omega
          have same := strict (by omega)
          simp only [zero,Nat.add_zero] at same
          have xd : x = d := by simpa [zero] using hx
          exact congrArg₂ List.cons xd same

private theorem scale (b x : ℕ) (l : List ℕ) :
    ofDigits b (l.map (x*·)) = x*ofDigits b l := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, ofDigits_cons, ih]; ring

private lemma row_le (L R : List ℕ) (len : L.length = R.length) :
    ∀ x ∈ L, ∃ c ∈ L.zipWith (·+·) R, x ≤ c := by
  induction L generalizing R with
  | nil => simp
  | cons x xs ih =>
    cases R with
    | nil => simp at len
    | cons y ys =>
      intro d hd
      rcases List.mem_cons.mp hd with rfl | h
      · exact ⟨d+y, by simp, by omega⟩
      · obtain ⟨c, hc, he⟩ := ih ys (by simpa using len) d h
        exact ⟨c, by simp [hc], he⟩

/-- Raw multiplication columns have the two indicated place values in the forward
and reverse directions. Each coefficient in the first row is bounded by its column. -/
private theorem columns (b x : ℕ) (xs B : List ℕ) : ∃ R : List ℕ,
    R.length = xs.length+B.length ∧
    ofDigits b R = ofDigits b (x::xs) * ofDigits b B ∧
    ofDigits b R.reverse = ofDigits b (x::xs).reverse * ofDigits b B.reverse ∧
    ∀ d ∈ B, ∃ c ∈ R, x*d ≤ c := by
  induction xs generalizing x with
  | nil =>
    refine ⟨B.map (x*·), by simp, by simp [scale], ?_, ?_⟩
    · simp [← List.map_reverse, scale]
    · intro d hd; exact ⟨x*d, List.mem_map.mpr ⟨d, hd, rfl⟩, le_rfl⟩
  | cons y ys ih =>
    obtain ⟨S, lenS, loS, hiS, _⟩ := ih y
    let row := (B.map (x*·)) ++ List.replicate (ys.length+1) 0
    let R := row.zipWith (·+·) (0::S)
    have len : row.length = (0::S).length := by simp [row, lenS]; omega
    refine ⟨R, ?_, ?_, ?_, ?_⟩
    · simp [R, List.length_zipWith, ← len, row]; omega
    · rw [show ofDigits b R = _ from (ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq len).symm]
      simp [row, ofDigits_append, scale, ofDigits_cons, loS]; ring
    · rw [show R.reverse = _ from List.reverse_zipWith len,
        ← ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simpa using len)]
      simp [row, List.reverse_append, ← List.map_reverse, ofDigits_append, scale,
        ofDigits_cons, hiS, lenS]; ring
    · intro d hd
      apply row_le row (0::S) len (x*d)
      exact List.mem_append_left _ (List.mem_map.mpr ⟨d, hd, rfl⟩)

private lemma odd_width {n : ℕ} (pal : IsPalindrome10 n) (cop : ¬ 11 ∣ n) : Odd (digits 10 n).length := by
  exact Nat.not_even_iff_odd.mp fun he => cop (Nat.eleven_dvd_of_palindrome (List.Palindrome.of_reverse_eq pal) he)

private lemma not_eleven {p : ℕ} (hp : p.Prime) (no1 : 1 ∉ digits 10 p) : ¬ 11 ∣ p := by
  intro h
  obtain rfl : 11 = p := (Nat.prime_dvd_prime_iff_eq (by decide) hp).1 h
  exact no1 (by decide)

private lemma product_width {p q : ℕ} (hp : Odd (digits 10 p).length) (hq : Odd (digits 10 q).length)
    (hpq : Odd (digits 10 (p*q)).length) :
    (digits 10 (p*q)).length+1 = (digits 10 p).length+(digits 10 q).length := by
  obtain ⟨s, hs⟩ := hp
  obtain ⟨t, ht⟩ := hq
  obtain ⟨u, hu⟩ := hpq
  have lo : 10^(2*s+2*t) ≤ p*q := by
    rw [pow_add]; apply Nat.mul_le_mul <;> apply (lt_digits_length_iff (by decide : 1 < 10) _).mp <;> omega
  have hi : p*q < 10^((2*s+1)+(2*t+1)) := by
    rw [pow_add]; apply Nat.mul_lt_mul_of_lt_of_lt <;> apply (digits_length_le_iff (by decide : 1 < 10) _).mp <;> omega
  have := (lt_digits_length_iff (by decide : 1 < 10) _).mpr lo
  have := (digits_length_le_iff (by decide : 1 < 10) _).mpr hi
  omega

/-- A factor's units digit times any digit of the other factor is at most nine. -/
lemma column_digit_bound {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (pp : IsPalindrome10 p) (pq : IsPalindrome10 q)
    (op : 1 ∉ digits 10 p) (oq : 1 ∉ digits 10 q) (prod : IsPalindrome10 (p*q)) :
    ∀ d ∈ digits 10 q, (p%10)*d < 10 := by
  have np := not_eleven hp op
  have nq := not_eleven hq oq
  have cop : ¬ 11 ∣ p*q := fun h => ((show Nat.Prime 11 by decide).dvd_mul.1 h).elim np nq
  have width := product_width (odd_width pp np) (odd_width pq nq) (odd_width prod cop)
  let B := digits 10 q
  let D := digits 10 (p*q)
  have hpds := Nat.digits_eq_cons_digits_div (b:=10) (by decide) hp.ne_zero
  obtain ⟨R, hlen, hlo, hrev, hrow⟩ := columns 10 (p%10) (digits 10 (p/10)) B
  rw [← hpds, ofDigits_digits] at hlo
  rw [← hpds, show (digits 10 p).reverse = digits 10 p from pp, ofDigits_digits] at hrev
  have vv : ofDigits 10 R = ofDigits 10 D := by simpa [B,D,ofDigits_digits] using hlo
  have eq := (carry_bound (by decide : 1 < 10) D R (by
    change R.length = (digits 10 (p*q)).length
    rw [hpds, List.length_cons] at width
    dsimp [B] at hlen; omega) (fun _ h => digits_lt_base (by decide) h) vv).2 (by
      change ofDigits 10 R.reverse ≤ ofDigits 10 (digits 10 (p*q)).reverse
      rw [show (digits 10 (p*q)).reverse = digits 10 (p*q) from prod, ofDigits_digits, hrev,
        show B.reverse = digits 10 q from pq, ofDigits_digits])
  intro d hd
  obtain ⟨c, hc, hle⟩ := hrow d hd
  exact hle.trans_lt (digits_lt_base (by decide : 1<10) (eq ▸ hc : c ∈ D))
private abbrev PairSet : Set (ℕ × ℕ) := {p | p.1.Prime ∧ p.2.Prime ∧
  IsPalindrome10 p.1 ∧ IsPalindrome10 p.2 ∧ 1 ∉ digits 10 p.1 ∧
  1 ∉ digits 10 p.2 ∧ IsPalindrome10 (p.1*p.2)}

/-- The remaining one-variable set of primes. -/
private abbrev restrictedPrimes : Set ℕ := {p | p.Prime ∧ IsPalindrome10 p ∧
  ∀ d ∈ digits 10 p, d = 0 ∨ d = 2 ∨ d = 3 ∨ d = 4}

private lemma swap_pair {p q : ℕ} (h : (p,q) ∈ PairSet) : (q,p) ∈ PairSet := by
  obtain ⟨hp,hq,pp,pq,op,oq,hprod⟩ := h
  exact ⟨hq,hp,pq,pp,oq,op, by simpa [Nat.mul_comm] using hprod⟩

private lemma units_ge_two {p : ℕ} (hp : p.Prime) (op : 1 ∉ digits 10 p) : 2 ≤ p%10 := by
  have hn : p%10 ≠ 1 := by
    intro he; apply op; rw [digits_eq_cons_digits_div (by decide) hp.ne_zero, he]; simp
  by_contra! hh
  have he : p%10 = 0 := by omega
  have ht : 2 ∣ p := by omega
  have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).1 ht
  omega

/-- Every factor of an admissible pair uses only 0, 2, 3 and 4 (source question 2). -/
lemma restricted_of_pair {p q : ℕ} (h : (p,q) ∈ PairSet) : q ∈ restrictedPrimes := by
  obtain ⟨hp,hq,pp,pq,op,oq,hprod⟩ := h
  refine ⟨hq, pq, ?_⟩
  intro d hd
  have bound := column_digit_bound hp hq pp pq op oq hprod d hd
  have le := Nat.mul_le_mul_right d (units_ge_two hp op)
  have ne : d ≠ 1 := by rintro rfl; exact oq hd
  omega

/-- A factor containing 4 can only be paired with the prime 2. -/
lemma only_two_with_four {p q : ℕ} (h : (p,q) ∈ PairSet) (four : 4 ∈ digits 10 q) : p = 2 := by
  obtain ⟨hp,hq,pp,pq,op,oq,hprod⟩ := h
  have h := column_digit_bound hp hq pp pq op oq hprod 4 four
  have low := units_ge_two hp op
  exact ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) hp).1 (by omega)).symm

/-- Every factor other than 2 starts with 3 (source question 3). -/
lemma leading_three {p q : ℕ} (h : (p,q) ∈ PairSet) :
    q = 2 ∨ ∃ k : ℕ, 3*10^k ≤ q ∧ q < 4*10^k := by
  by_cases h2 : q = 2
  · exact Or.inl h2
  obtain ⟨hq,pal,digits_ok⟩ := restricted_of_pair h
  have ds := digits_eq_cons_digits_div (b:=10) (by decide) hq.ne_zero
  have mem : q%10 ∈ digits 10 q := by rw [ds]; simp
  have odd : ¬ 2 ∣ q := fun hd => h2 ((Nat.prime_dvd_prime_iff_eq (by decide) hq).1 hd).symm
  have alt := digits_ok _ mem
  have unit : q%10 = 3 := by omega
  let D := digits 10 (q/10)
  have small : ofDigits 10 D.reverse < 10^D.length := by
    simpa using ofDigits_lt_base_pow_length (by decide : 1 < 10) (l := D.reverse)
      (fun d hd => digits_lt_base (by decide) (by simpa [D] using hd : d ∈ digits 10 (q/10)))
  have value : q = ofDigits 10 D.reverse + 10^D.length * 3 := by
    calc q = ofDigits 10 (digits 10 q).reverse := by rw [show (digits 10 q).reverse = _ from pal, ofDigits_digits]
         _ = _ := by rw [ds, ofDigits_reverse_cons, unit]
  exact Or.inr ⟨D.length, by omega, by omega⟩

private lemma scaled_palindrome {p c : ℕ} (hp : p ≠ 0) (hc : c ≠ 0) (pal : IsPalindrome10 p)
    (small : ∀ d ∈ digits 10 p, c*d < 10) : IsPalindrome10 (c*p) := by
  let L := digits 10 p
  have value : ofDigits 10 (L.map (c*·)) = c*p := by rw [scale]; exact congrArg (c*·) (ofDigits_digits ..)
  have ds : digits 10 (c*p) = L.map (c*·) := by
    rw [← value]
    apply digits_ofDigits 10 (by decide)
    · intro d hd; obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd; exact small v hv
    · intro h; rw [List.getLast_map]
      exact Nat.mul_ne_zero hc (Nat.getLast_digit_ne_zero 10 hp)
  change (digits 10 (c*p)).reverse = digits 10 (c*p)
  rw [ds, ← List.map_reverse, show L.reverse = L from pal]

/-- Every prime of the restricted alphabet actually occurs in a pair. -/
lemma two_partner {p : ℕ} (h : p ∈ restrictedPrimes) : (2,p) ∈ PairSet := by
  obtain ⟨hp,pal,allow⟩ := h
  refine ⟨(by decide : Nat.Prime 2), hp, (by rfl : IsPalindrome10 2), pal,
    (by decide : 1 ∉ digits 10 2), ?_, ?_⟩
  · intro h1; have := allow 1 h1; omega
  · exact scaled_palindrome (c := 2) hp.ne_zero (by decide) pal (fun d hd => by have := allow d hd; omega)

/-- Primes over the smaller alphabet also occur in a pair with 3. -/
lemma three_partner {p : ℕ} (hp : p.Prime) (pal : IsPalindrome10 p)
    (allow : ∀ d ∈ digits 10 p, d = 0 ∨ d = 2 ∨ d = 3) : (3,p) ∈ PairSet := by
  refine ⟨(by decide : Nat.Prime 3), hp, (by rfl : IsPalindrome10 3), pal,
    (by decide : 1 ∉ digits 10 3), ?_, ?_⟩
  · intro h1; have := allow 1 h1; omega
  · exact scaled_palindrome (c := 3) hp.ne_zero (by decide) pal (fun d hd => by have := allow d hd; omega)

/-- Finiteness of pairs is precisely finiteness of palindromic primes over 0,2,3,4. -/
lemma finite_iff : PairSet.Finite ↔ restrictedPrimes.Finite := by
  constructor
  · intro hf
    apply (hf.image Prod.snd).subset
    intro p hp
    exact ⟨(2,p), two_partner hp, rfl⟩
  · intro hf
    apply (hf.prod hf).subset
    rintro ⟨p,q⟩ h
    exact ⟨restricted_of_pair (swap_pair h), restricted_of_pair h⟩

end

theorem main : H1 → H2 → type_of% @OMA.S_mse_3198101.main := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  apply finite_iff.2
  apply (h1.union h2).subset
  intro p h
  obtain ⟨hp,pal,allow⟩ := h
  by_cases h4 : 4 ∈ digits 10 p
  · exact Or.inr ⟨hp,pal,h4,allow⟩
  · refine Or.inl ⟨hp,pal,?_⟩
    intro d hd
    rcases allow d hd with h | h | h | rfl <;> simp_all

end OMA.R_mse_3198101_R1
