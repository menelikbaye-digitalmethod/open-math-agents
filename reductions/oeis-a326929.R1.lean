import OMAStatements.S_oeis_a326929
import Mathlib.Data.List.Palindrome

/-! Chai Wah Wu conjectured that every member of A326929 above ten lies in one
of two prime families. When the member is prime, its divisor mean is (p+1)/2.
The decimal carry equations force this mean to consist entirely of sixes and
determine the prime exactly. For twice a prime the mean consists entirely of nines.
Only the possible factorizations of the remaining composite terms are open.

Source: https://oeis.org/A326929. Formalization: @Venkat-RJ. -/
namespace OMA.R_oeis_a326929_R1
open OMA.S_oeis_a326929

private theorem strip {s : List ℕ} (hs : s.Palindrome) {n : ℕ} (hlen : s.length = n+2) :
    ∃ e t, s = e :: (t ++ [e]) ∧ t.Palindrome ∧ t.length = n := by
  cases hs with
  | nil => simp at hlen
  | singleton d => simp at hlen
  | cons_concat d hp => exact ⟨d, _, rfl, hp, by simpa using hlen⟩

private theorem wrap_value (d : ℕ) (s : List ℕ) :
    Nat.ofDigits 10 (d :: (s ++ [d])) = d*(10*10^s.length)+10*Nat.ofDigits 10 s+d := by
  rw [Nat.ofDigits_cons, Nat.ofDigits_append, Nat.ofDigits_singleton]
  ring

private theorem middle {q p : List ℕ} (hq : q.Palindrome) (hp : p.Palindrome)
    (bdq : ∀ d ∈ q, d < 10) (bdp : ∀ d ∈ p, d < 10)
    (hlen : p.length = q.length+1)
    (heq : Nat.ofDigits 10 p = 2*10^q.length+2*Nat.ofDigits 10 q+1) :
    3*Nat.ofDigits 10 q+2 = 2*10^q.length := by
  induction hq generalizing p with
  | nil => simp
  | singleton d =>
    obtain ⟨e,t,rfl,_,ht⟩ := strip hp (n := 0) (by simpa using hlen)
    have : t = [] := List.length_eq_zero_iff.mp ht
    subst t
    have hd := bdq d (by simp)
    have hE := bdp e (by simp)
    simp [Nat.ofDigits_cons] at heq ⊢
    omega
  | @cons_concat d q hq ih =>
    obtain ⟨e,t,rfl,ht,hsize⟩ := strip hp (n := q.length+1) (by simpa [Nat.add_assoc] using hlen)
    have hd := bdq d (by simp)
    have he := bdp e (by simp)
    have bq : ∀ j ∈ q, j < 10 := fun j hj => bdq j (by simp [hj])
    have bt : ∀ j ∈ t, j < 10 := fun j hj => bdp j (by simp [hj])
    have uq := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) bq
    have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) bt
    rw [hsize,pow_succ] at ut
    have hbase : 0 < 10^q.length := by positivity
    simp only [wrap_value, hsize, List.length_cons, List.length_append, List.length_nil, Nat.zero_add,
      pow_succ] at heq
    have digits : d = 6 ∧ e = 3 := by
      interval_cases d <;> interval_cases e <;> norm_num at heq ⊢ <;> omega
    obtain ⟨rfl,rfl⟩ := digits
    have grow : Nat.ofDigits 10 t = 2*10^q.length+2*Nat.ofDigits 10 q+1 := by omega
    have hrec := ih ht bq bt hsize grow
    simp only [wrap_value, List.length_cons, List.length_append, List.length_nil, Nat.zero_add, pow_succ]
    omega

/-- Integer doubling couples the first and last digits. After the first pair
is removed, the same carry equation holds for every smaller interior pair. -/
private theorem double_pal {q p : List ℕ} (hq : q.Palindrome) (hp : p.Palindrome)
    (bq : ∀ d ∈ q, d < 10) (bp : ∀ d ∈ p, d < 10)
    (lengths : p.length = q.length ∨ p.length = q.length+1)
    (heq : Nat.ofDigits 10 p+1 = 2*Nat.ofDigits 10 q) (hlarge : 10 < Nat.ofDigits 10 p) :
    3*Nat.ofDigits 10 q+2 = 2*10^q.length := by
  cases hq with
  | nil => simp at heq
  | singleton d =>
    have hd := bq d (by simp)
    have low := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) bp
    rcases lengths with h | h
    · simp [h] at low; omega
    · obtain ⟨e,t,rfl,_,ht⟩ := strip hp (n := 0) (by simpa using h)
      have : t = [] := List.length_eq_zero_iff.mp ht
      subst t
      simp [Nat.ofDigits_cons] at heq ⊢
      omega
  | @cons_concat d q hq =>
    have hd := bq d (by simp)
    have iq : ∀ j ∈ q, j < 10 := fun j hj => bq j (by simp [hj])
    have uq := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) iq
    have hbase : 0 < 10^q.length := by positivity
    rcases lengths with h | h
    · obtain ⟨e,t,rfl,ht,hs⟩ := strip hp (n := q.length) (by simpa using h)
      have he := bp e (by simp)
      have it : ∀ j ∈ t, j < 10 := fun j hj => bp j (by simp [hj])
      have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) it
      rw [hs] at ut
      simp only [wrap_value, hs] at heq
      interval_cases d <;> interval_cases e <;> norm_num at heq <;> omega
    · obtain ⟨e,t,rfl,ht,hs⟩ := strip hp (n := q.length+1) (by simpa [Nat.add_assoc] using h)
      have he := bp e (by simp)
      have it : ∀ j ∈ t, j < 10 := fun j hj => bp j (by simp [hj])
      have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) it
      rw [hs,pow_succ] at ut
      simp only [wrap_value, hs, pow_succ] at heq
      have digits : d = 6 ∧ e = 1 := by
        interval_cases d <;> interval_cases e <;> norm_num at heq ⊢ <;> omega
      obtain ⟨rfl,rfl⟩ := digits
      have grow : Nat.ofDigits 10 t = 2*10^q.length+2*Nat.ofDigits 10 q+1 := by omega
      have hrec := middle hq ht iq it hs grow
      simp [wrap_value, pow_succ] at *; omega

/-- A prime with a palindromic divisor mean must belong to the first family. -/
theorem prime_case {p : ℕ} (hlarge : 10 < p) (hp : p.Prime) (hs : spec p) :
    ∃ a : ℕ, inA a ∧ p = (4*10^a-7)/3 := by
  obtain ⟨all,hd,hq⟩ := hs
  have hpal : Pal p := all p (Nat.mem_divisors.mpr ⟨dvd_rfl,hp.ne_zero⟩)
  have hne : (1 : ℕ) ≠ p := by omega
  simp [hp.divisors, hne, Nat.add_comm 1] at hd hq
  let q := (p+1)/2
  have heq : p+1 = 2*q := by dsimp [q]; omega
  have hqpos : 0 < q := by omega
  have hle := Nat.le_length_digits_le 10 q p (by omega)
  have hup := Nat.le_length_digits_le 10 p (10*q) (by omega)
  rw [Nat.digits_base_mul (by decide) hqpos, List.length_cons] at hup
  have lengths : (Nat.digits 10 p).length = (Nat.digits 10 q).length ∨
      (Nat.digits 10 p).length = (Nat.digits 10 q).length+1 := by omega
  have palq : Pal q := by exact hq
  have hbound := double_pal (List.Palindrome.of_reverse_eq palq) (List.Palindrome.of_reverse_eq hpal)
    (fun _ h => Nat.digits_lt_base (by decide) h) (fun _ h => Nat.digits_lt_base (by decide) h)
    lengths (by simpa only [Nat.ofDigits_digits] using heq)
      (by simpa only [Nat.ofDigits_digits] using hlarge)
  rw [Nat.ofDigits_digits] at hbound
  let a := (Nat.digits 10 q).length
  change 3*q+2 = 2*10^a at hbound
  have hmod (n : ℕ) : 10^n % 9 = 1 := by
    induction n with
    | zero => decide
    | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
  have hm := hmod a
  have htag : 3*((10^a-1)/9)+10^a-2 = p := by omega
  exact ⟨a, by simpa [inA,htag] using hp, by omega⟩

private theorem no_carry {x y : List ℕ} (hx : x.Palindrome) (hy : y.Palindrome)
    (bx : ∀ d ∈ x, d < 10) (by_ : ∀ d ∈ y, d < 10)
    (hlen : y.length = x.length) (heq : Nat.ofDigits 10 y = 2*Nat.ofDigits 10 x) :
    ∀ d ∈ x, d ≤ 4 := by
  induction hx generalizing y with
  | nil => simp
  | singleton d =>
    have h := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) by_
    simp [hlen] at h
    simp [Nat.ofDigits_singleton] at heq ⊢
    omega
  | @cons_concat d x hx ih =>
    obtain ⟨e,t,rfl,ht,hs⟩ := strip hy (n := x.length) (by simpa using hlen)
    have hd := bx d (by simp)
    have he := by_ e (by simp)
    have ix : ∀ j ∈ x, j < 10 := fun j hj => bx j (by simp [hj])
    have it : ∀ j ∈ t, j < 10 := fun j hj => by_ j (by simp [hj])
    have ux := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) ix
    have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) it
    rw [hs] at ut
    have pos : 0 < 10^x.length := by positivity
    simp only [wrap_value, hs] at heq
    have digits : d ≤ 4 ∧ e = 2*d := by
      interval_cases d <;> interval_cases e <;> norm_num at heq ⊢ <;> omega
    obtain ⟨hd, rfl⟩ := digits
    have heq' : Nat.ofDigits 10 t = 2*Nat.ofDigits 10 x := by nlinarith only [heq]
    have hrec := ih ht ix it hs heq'
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact hd
    rcases List.mem_append.mp hj with hj | hj
    · exact hrec j hj
    · have heq : j = d := by simpa using hj
      simpa [heq] using hd

/-- If a number and twice that number are both palindromes, doubling has no carries. -/
private theorem pal_double_digit {x : ℕ} (hx : 0 < x) (px : Pal x) (py : Pal (2*x)) :
    ∀ d ∈ Nat.digits 10 x, d ≤ 4 := by
  let l := Nat.digits 10 x
  let s := Nat.digits 10 (2*x)
  have bx : ∀ d ∈ l, d < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have bs : ∀ d ∈ s, d < 10 := fun _ h => Nat.digits_lt_base (by decide) h
  have pl : l.Palindrome := List.Palindrome.of_reverse_eq px
  have ps : s.Palindrome := List.Palindrome.of_reverse_eq py
  have heq : Nat.ofDigits 10 s = 2*Nat.ofDigits 10 l := by simp only [s,l,Nat.ofDigits_digits]
  have lt := Nat.le_length_digits_le 10 x (2*x) (by omega)
  have le := Nat.le_length_digits_le 10 (2*x) (10*x) (by omega)
  rw [Nat.digits_base_mul (by decide) hx, List.length_cons] at le
  have hlen : s.length = l.length ∨ s.length = l.length+1 := by dsimp [s,l]; omega
  rcases hlen with h | h
  · exact no_carry pl ps bx bs h heq
  · obtain ⟨k,hk⟩ : ∃ k, l.length = k+1 := by
      have ln : l ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hx.ne'
      exact ⟨l.length-1, by have := List.length_pos_iff.mpr ln; omega⟩
    obtain ⟨e,t,ht,_,hs⟩ := strip ps (n := k) (by omega)
    have hE := bs e (by rw [ht]; simp)
    have bound := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) bx
    rw [hk, pow_succ] at bound
    rw [ht, wrap_value, hs] at heq
    have hpos : 0 < 10^k := by positivity
    have hne : e ≠ 0 := by
      intro e0
      have non : s ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega : 2*x ≠ 0)
      have nz := Nat.getLast_digit_ne_zero 10 (by omega : 2*x ≠ 0)
      change s.getLast non ≠ 0 at nz
      simp [ht,e0] at nz
    interval_cases e <;> norm_num at heq ⊢ <;> omega

private theorem mean_middle {q p : List ℕ} (hq : q.Palindrome) (hp : p.Palindrome)
    (bq : ∀ d ∈ q, d < 10) (bp : ∀ d ∈ p, d ≤ 4)
    (hlen : p.length = q.length+1)
    (heq : 3*Nat.ofDigits 10 p = 6*10^q.length+4*Nat.ofDigits 10 q+3) :
    Nat.ofDigits 10 q+1 = 10^q.length := by
  induction hq generalizing p with
  | nil => simp
  | singleton d =>
    obtain ⟨e,t,rfl,_,ht⟩ := strip hp (n := 0) (by simpa using hlen)
    have : t = [] := List.length_eq_zero_iff.mp ht
    subst t
    have hd := bq d (by simp)
    have hE := bp e (by simp)
    simp [Nat.ofDigits_cons] at heq ⊢
    omega
  | @cons_concat d q hq ih =>
    obtain ⟨e,t,rfl,ht,hsize⟩ := strip hp (n := q.length+1) (by simpa [Nat.add_assoc] using hlen)
    have hd := bq d (by simp)
    have he := bp e (by simp)
    have iq : ∀ j ∈ q, j < 10 := fun j hj => bq j (by simp [hj])
    have it : ∀ j ∈ t, j ≤ 4 := fun j hj => bp j (by simp [hj])
    have uq := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) iq
    have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) (fun j hj => (it j hj).trans_lt (by decide : 4 < 10))
    rw [hsize,pow_succ] at ut
    have hbase : 0 < 10^q.length := by positivity
    simp only [wrap_value,hsize,List.length_cons,List.length_append,List.length_nil,Nat.zero_add,pow_succ] at heq
    have digits : d = 9 ∧ e = 3 := by
      interval_cases d <;> interval_cases e <;> norm_num at heq ⊢ <;> omega
    obtain ⟨rfl,rfl⟩ := digits
    have grow : 3*Nat.ofDigits 10 t = 6*10^q.length+4*Nat.ofDigits 10 q+3 := by omega
    have hrec := ih ht iq it hsize grow
    simp [wrap_value,pow_succ] at *; omega

private theorem mean_outer {q p : List ℕ} (hq : q.Palindrome) (hp : p.Palindrome)
    (bq : ∀ d ∈ q, d < 10) (bp : ∀ d ∈ p, d ≤ 4)
    (hlen : p.length = q.length ∨ p.length = q.length+1)
    (heq : 3*Nat.ofDigits 10 p+3 = 4*Nat.ofDigits 10 q) (large : 5 < Nat.ofDigits 10 p) :
    Nat.ofDigits 10 q+1 = 10^q.length := by
  cases hq with
  | nil => simp
  | singleton d =>
    have hd := bq d (by simp)
    rcases hlen with h | h
    · cases hp with
      | nil => simp at h
      | singleton e => have := bp e (by simp); simp [Nat.ofDigits_singleton] at large; omega
      | cons_concat e hp => simp at h
    · obtain ⟨e,t,rfl,_,ht⟩ := strip hp (n := 0) (by simpa using h)
      have : t = [] := List.length_eq_zero_iff.mp ht
      subst t
      have he := bp e (by simp)
      simp [Nat.ofDigits_cons] at heq large ⊢
      omega
  | @cons_concat d q hq =>
    have hd := bq d (by simp)
    have iq : ∀ j ∈ q, j < 10 := fun j hj => bq j (by simp [hj])
    have uq := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) iq
    have pos : 0 < 10^q.length := by positivity
    rcases hlen with h | h
    · obtain ⟨e,t,rfl,ht,hs⟩ := strip hp (n := q.length) (by simpa using h)
      have he := bp e (by simp)
      have it : ∀ j ∈ t, j ≤ 4 := fun j hj => bp j (by simp [hj])
      have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) (fun j hj => (it j hj).trans_lt (by decide : 4 < 10))
      rw [hs] at ut
      simp only [wrap_value,hs] at heq
      interval_cases d <;> interval_cases e <;> norm_num at heq <;> omega
    · obtain ⟨e,t,rfl,ht,hs⟩ := strip hp (n := q.length+1) (by simpa [Nat.add_assoc] using h)
      have he := bp e (by simp)
      have it : ∀ j ∈ t, j ≤ 4 := fun j hj => bp j (by simp [hj])
      have ut := Nat.ofDigits_lt_base_pow_length (b := 10) (by decide) (fun j hj => (it j hj).trans_lt (by decide : 4 < 10))
      rw [hs,pow_succ] at ut
      simp only [wrap_value,hs,pow_succ] at heq
      have digits : d = 9 ∧ e = 1 := by
        interval_cases d <;> interval_cases e <;> norm_num at heq ⊢ <;> omega
      obtain ⟨rfl,rfl⟩ := digits
      have grow : 3*Nat.ofDigits 10 t = 6*10^q.length+4*Nat.ofDigits 10 q+3 := by omega
      have hrec := mean_middle hq ht iq it hs grow
      simp [wrap_value,pow_succ] at *; omega

/-- Every twice-prime term above ten has the second shape conjectured by Wu. -/
theorem double_prime_case {p : ℕ} (hp : p.Prime) (hlarge : 10 < 2*p)
    (hterm : spec (2*p)) : ∃ a : ℕ, 3*p+7=4*10^a := by
  obtain ⟨all, hd, hqpal⟩ := hterm
  have hn : 2*p ≠ 0 := by omega
  have pp : Pal p := all p (Nat.mem_divisors.mpr ⟨dvd_mul_left p 2, hn⟩)
  have pt : Pal (2*p) := all (2*p) (Nat.mem_divisors.mpr ⟨dvd_rfl, hn⟩)
  have bpp := pal_double_digit hp.pos pp pt
  have cop : (2:ℕ).Coprime p := (hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega)).symm
  have hne : (1:ℕ) ≠ p := by omega
  have cnt : (2*p).divisors.card = 4 := by
    rw [cop.card_divisors_mul, hp.divisors, Nat.prime_two.divisors]
    simp [hne]
  have total : (2*p).divisors.sum id = 3*(p+1) := by
    change (∑ d ∈ (2*p).divisors, d) = _
    rw [cop.sum_divisors_mul, hp.divisors, Nat.prime_two.divisors]
    simp [hne]; ring
  rw [cnt,total] at hd hqpal
  let q := 3*(p+1)/4
  have heq : 3*p+3 = 4*q := by dsimp [q]; omega
  have hqpos : 0 < q := by omega
  have hle := Nat.le_length_digits_le 10 q p (by omega)
  have hup := Nat.le_length_digits_le 10 p (10*q) (by omega)
  rw [Nat.digits_base_mul (by decide) hqpos, List.length_cons] at hup
  have lengths : (Nat.digits 10 p).length = (Nat.digits 10 q).length ∨
      (Nat.digits 10 p).length = (Nat.digits 10 q).length+1 := by omega
  have palq : Pal q := hqpal
  have h := mean_outer (List.Palindrome.of_reverse_eq palq) (List.Palindrome.of_reverse_eq pp)
    (fun _ h => Nat.digits_lt_base (by decide) h) bpp lengths
    (by simpa only [Nat.ofDigits_digits] using heq)
    (by simpa only [Nat.ofDigits_digits] using (show 5 < p by omega))
  rw [Nat.ofDigits_digits] at h
  exact ⟨(Nat.digits 10 q).length,by omega⟩

/-- All odd terms above ten are prime. -/
def H1 : Prop := ∀ t : ℕ, 10 < t → spec t → Odd t → t.Prime

/-- All even composite terms above ten are twice a prime. -/
def H2 : Prop := ∀ t : ℕ, 10 < t → spec t → Even t → ¬t.Prime → ∃ p : ℕ, p.Prime ∧ t = 2*p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a326929.main := by
  intro hodd heven t hlarge hterm
  by_cases ht : t.Prime
  · obtain ⟨a, ha, he⟩ := prime_case hlarge ht hterm
    exact ⟨a, ha, Or.inl he⟩
  · have hparity : Even t := by
      rcases Nat.even_or_odd t with h | h
      · exact h
      · exact (ht (hodd t hlarge hterm h)).elim
    obtain ⟨p, hp, rfl⟩ := heven t hlarge hterm hparity ht
    obtain ⟨a, h⟩ := double_prime_case hp hlarge hterm
    have hmod (n : ℕ) : 10^n % 9 = 1 := by
      induction n with
      | zero => decide
      | succ n ih => rw [pow_succ, Nat.mul_mod, ih]
    have hm := hmod a
    have htag : 3*((10^a-1)/9)+10^a-2 = p := by omega
    exact ⟨a, by simpa [inA, htag] using hp, Or.inr (by omega)⟩

end OMA.R_oeis_a326929_R1
