import OMAStatements.S_oeis_a166088

-- Problem: A166088: Odd integers (that is, of the form 2n+1) for which Sum_{i=1..u} J(i,2n+1) obtains value zero exactly 8 times, when u ranges from 1
-- Disproof via explicit counterexample k = 2041105 = 5 * 11 * 17 * 37 * 59,
-- whose Jacobi-symbol partial sums vanish at exactly 8 points:
--   874859, 874860, 874868, 1020552, 1166236, 1166244, 1166245, 2041104.

namespace A166088Disproof

def K : ℕ := 2041105
def H : ℕ := 1020552

def rep2 (p : ℕ) : ℕ → ℕ → ℕ
  | 0, m => m
  | t + 1, m =>
    let r := rep2 p t m
    r ||| (r <<< (p <<< t))

def q18 (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1 &&& b.1) ||| (a.2 &&& b.2), (a.1 &&& b.2) ||| (a.2 &&& b.1))

def p5  : ℕ := 18
def n5  : ℕ := 12
def p11 : ℕ := 570
def n11 : ℕ := 1476
def p17 : ℕ := 107286
def n17 : ℕ := 23784
def p37 : ℕ := 96068509338
def n37 : ℕ := 41370444132
def p59 : ℕ := 156326468341437114
def n59 : ℕ := 420134283961986372

def j5  : ℕ × ℕ := (rep2 5  18 p5,  rep2 5  18 n5)
def j11 : ℕ × ℕ := (rep2 11 17 p11, rep2 11 17 n11)
def j17 : ℕ × ℕ := (rep2 17 16 p17, rep2 17 16 n17)
def j37 : ℕ × ℕ := (rep2 37 15 p37, rep2 37 15 n37)
def j59 : ℕ × ℕ := (rep2 59 15 p59, rep2 59 15 n59)

def jRaw : ℕ × ℕ :=
  q18 (q18 (q18 (q18 j5 j11) j17) j37) j59

def maskH : ℕ := (1 <<< (H + 1)) - 1

def jAll : ℕ × ℕ := (jRaw.1 &&& maskH, jRaw.2 &&& maskH)

def m0 : ℕ := rep2 2    9 1
def m1 : ℕ := rep2 4    8 3
def m2 : ℕ := rep2 8    7 15
def m3 : ℕ := rep2 16   6 255
def m4 : ℕ := rep2 32   5 65535
def m5 : ℕ := rep2 64   4 ((1 <<< 32) - 1)
def m6 : ℕ := rep2 128  3 ((1 <<< 64) - 1)
def m7 : ℕ := rep2 256  2 ((1 <<< 128) - 1)
def m8 : ℕ := rep2 512  1 ((1 <<< 256) - 1)
def m9 : ℕ := (1 <<< 512) - 1

def q1 (w mask x : ℕ) : ℕ :=
  (x &&& mask) + ((x >>> w) &&& mask)

def q30 : ℕ → ℕ → ℕ
  | 0, x => x
  | 1, x => q1 1 m0 x
  | 2, x => q1 2 m1 (q1 1 m0 x)
  | 3, x => q1 4 m2 (q1 2 m1 (q1 1 m0 x))
  | 4, x => q1 8 m3 (q1 4 m2 (q1 2 m1 (q1 1 m0 x)))
  | 5, x => q1 16 m4 (q1 8 m3 (q1 4 m2 (q1 2 m1 (q1 1 m0 x))))
  | 6, x => q1 32 m5 (q1 16 m4 (q1 8 m3 (q1 4 m2 (q1 2 m1 (q1 1 m0 x)))))
  | 7, x => q1 64 m6 (q1 32 m5 (q1 16 m4 (q1 8 m3 (q1 4 m2 (q1 2 m1 (q1 1 m0 x))))))
  | 8, x => q1 128 m7 (q1 64 m6 (q1 32 m5 (q1 16 m4 (q1 8 m3 (q1 4 m2 (q1 2 m1 (q1 1 m0 x)))))))
  | 9, x => q1 256 m8 (q1 128 m7 (q1 64 m6 (q1 32 m5 (q1 16 m4 (q1 8 m3 (q1 4 m2 (q1 2 m1 (q1 1 m0 x))))))))
  | 10, x => q1 512 m9 (q1 256 m8 (q1 128 m7 (q1 64 m6 (q1 32 m5 (q1 16 m4 (q1 8 m3 (q1 4 m2 (q1 2 m1 (q1 1 m0 x)))))))))
  | _ + 11, _ => 0

def scan (d lo pos neg : ℕ) (s0 : ℤ) : ℤ × ℕ :=
  if lo > H then (s0, 0)
  else match d with
  | 0 =>
    let s1 : ℤ := s0 + (if pos &&& 1 == 1 then 1 else 0) - (if neg &&& 1 == 1 then 1 else 0)
    let z : ℕ := if lo ≥ 1 && s1 == 0 then 1 else 0
    (s1, z)
  | d' + 1 =>
    if d' < 10 then
      let pc := q30 (d' + 1) pos
      let nc := q30 (d' + 1) neg
      if s0 > (nc : ℤ) || s0 + (pc : ℤ) < 0 then
        (s0 + (pc : ℤ) - (nc : ℤ), 0)
      else
        let half := 1 <<< d'
        let mask := (1 <<< half) - 1
        let r1 := scan d' lo (pos &&& mask) (neg &&& mask) s0
        let r2 := scan d' (lo + half) (pos >>> half) (neg >>> half) r1.1
        (r2.1, r1.2 + r2.2)
    else
      let half := 1 <<< d'
      let mask := (1 <<< half) - 1
      let r1 := scan d' lo (pos &&& mask) (neg &&& mask) s0
      let r2 := scan d' (lo + half) (pos >>> half) (neg >>> half) r1.1
      (r2.1, r1.2 + r2.2)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 50000 in
lemma scan_result : scan 20 0 jAll.1 jAll.2 0 = (0, 4) := by
  rfl

-- Part 1: Properties of `rep2`, `q18`, and `jAll`

lemma q2 (a b : ℕ) : a <<< b = a * 2 ^ b := by
  rw [Nat.shiftLeft_eq]

lemma q38 (p m : ℕ) (hm : m < 2 ^ p) : ∀ t, rep2 p t m < 2 ^ (p * 2 ^ t)
  | 0 => by simpa [rep2] using hm
  | t + 1 => by
    have ih := q38 p m hm t
    dsimp only [rep2]
    rw [q2, show p * 2 ^ (t + 1) = p * 2 ^ t + p * 2 ^ t by ring]
    apply Nat.or_lt_two_pow
    · exact lt_of_lt_of_le ih (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _))
    · rw [q2, Nat.pow_add]
      exact Nat.mul_lt_mul_of_pos_right ih (Nat.two_pow_pos _)

lemma q21 (p : ℕ) (hp : 0 < p) (m : ℕ) (hm : m < 2 ^ p) :
    ∀ t i, i < p * 2 ^ t → (rep2 p t m).testBit i = m.testBit (i % p)
  | 0, i, hi => by
    simp only [rep2, pow_zero, mul_one] at hi ⊢
    rw [Nat.mod_eq_of_lt hi]
  | t + 1, i, hi => by
    have hr := q38 p m hm t
    have ih := q21 p hp m hm t
    dsimp only [rep2]
    set L := p * 2 ^ t
    have hpt : p <<< t = L := q2 p t
    rw [Nat.testBit_or, hpt]
    have hL2 : p * 2 ^ (t + 1) = L + L := by dsimp only [L]; ring
    rw [hL2] at hi
    by_cases hlt : i < L
    · have h1 : (rep2 p t m <<< L).testBit i = false := by
        rw [Nat.testBit_shiftLeft]
        simp [Nat.not_le.mpr hlt]
      rw [h1, Bool.or_false, ih i hlt]
    · have hle : L ≤ i := Nat.le_of_not_lt hlt
      have h0 : (rep2 p t m).testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hr (Nat.pow_le_pow_right (by norm_num) hle))
      have h1 : (rep2 p t m <<< L).testBit i = (rep2 p t m).testBit (i - L) := by
        rw [Nat.testBit_shiftLeft]
        simp [hle]
      rw [h0, Bool.false_or, h1, ih (i - L) (by omega)]
      have hmod : (i - L) % p = i % p := by
        have hadd : i = (i - L) + p * 2 ^ t := by omega
        conv_rhs => rw [hadd, Nat.add_mul_mod_self_left]
      rw [hmod]

def q5 (pos neg : ℕ) (f : ℕ → ℤ) (N : ℕ) : Prop :=
  ∀ i < N,
    pos.testBit i = decide (f i = 1) ∧
    neg.testBit i = decide (f i = -1) ∧
    (f i = 1 ∨ f i = -1 ∨ f i = 0)

lemma q9 (p t mp mn N : ℕ) (hp : 0 < p) (hmp : mp < 2 ^ p) (hmn : mn < 2 ^ p)
    (hN : N ≤ p * 2 ^ t)
    (hcheck : ∀ r : Fin p,
      mp.testBit r.1 = decide (jacobiSym (r.1 : ℤ) p = 1) ∧
      mn.testBit r.1 = decide (jacobiSym (r.1 : ℤ) p = -1)) :
    q5 (rep2 p t mp) (rep2 p t mn) (fun i => jacobiSym (i : ℤ) p) N := by
  intro i hi
  dsimp only
  have hilt : i < p * 2 ^ t := lt_of_lt_of_le hi hN
  rw [q21 p hp mp hmp t i hilt, q21 p hp mn hmn t i hilt]
  have hrm : i % p < p := Nat.mod_lt i hp
  have hmod : jacobiSym (i : ℤ) p = jacobiSym ((i % p : ℕ) : ℤ) p := by
    rw [jacobiSym.mod_left]
    rw [Int.natCast_emod]
  simp only [hmod]
  have hc := hcheck ⟨i % p, hrm⟩
  refine ⟨hc.1, hc.2, ?_⟩
  rcases jacobiSym.trichotomy ((i % p : ℕ) : ℤ) p with h | h | h
  · right; right; exact h
  · left; exact h
  · right; left; exact h

lemma q8 (a b : ℕ × ℕ) (f g : ℕ → ℤ) (N : ℕ)
    (ha : q5 a.1 a.2 f N) (hb : q5 b.1 b.2 g N) :
    q5 (q18 a b).1 (q18 a b).2 (fun i => f i * g i) N := by
  intro i hi
  rcases ha i hi with ⟨ha1, ha2, hat⟩
  rcases hb i hi with ⟨hb1, hb2, hbt⟩
  dsimp only [q18]
  simp only [Nat.testBit_or, Nat.testBit_and, ha1, ha2, hb1, hb2]
  rcases hat with hf | hf | hf <;> rcases hbt with hg | hg | hg <;> simp [hf, hg]

lemma jacobi_sq_mod (p x r : ℕ) (hp : Nat.Prime p) (hx1 : 0 < x) (hx2 : x < p)
    (hr : (x * x) % p = r) : jacobiSym (r : ℤ) p = 1 := by
  have hmod : jacobiSym (r : ℤ) p = jacobiSym ((x * x : ℕ) : ℤ) p := by
    rw [← hr, Int.natCast_emod, ← jacobiSym.mod_left]
  rw [hmod, Nat.cast_mul, jacobiSym.mul_left]
  have hne : jacobiSym (x : ℤ) p ≠ 0 := by
    rw [ne_eq, jacobiSym.eq_zero_iff]
    rintro ⟨_, hgcd⟩
    apply hgcd
    have hcop : Nat.Coprime x p := ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hx1 hx2)).symm
    simpa [Int.gcd] using hcop
  rcases jacobiSym.trichotomy (x : ℤ) p with h | h | h
  · exact absurd h hne
  · rw [h]; norm_num
  · rw [h]; norm_num

lemma jacobi_nsq_mod (p g x r : ℕ) (hp : Nat.Prime p) (hg : jacobiSym (g : ℤ) p = -1)
    (hx1 : 0 < x) (hx2 : x < p) (hr : (g * x * x) % p = r) : jacobiSym (r : ℤ) p = -1 := by
  have hmod : jacobiSym (r : ℤ) p = jacobiSym ((g * x * x : ℕ) : ℤ) p := by
    rw [← hr, Int.natCast_emod, ← jacobiSym.mod_left]
  rw [hmod, Nat.cast_mul, Nat.cast_mul, jacobiSym.mul_left, jacobiSym.mul_left, hg]
  have hne : jacobiSym (x : ℤ) p ≠ 0 := by
    rw [ne_eq, jacobiSym.eq_zero_iff]
    rintro ⟨_, hgcd⟩
    apply hgcd
    have hcop : Nat.Coprime x p := ((hp.coprime_iff_not_dvd).mpr (Nat.not_dvd_of_pos_of_lt hx1 hx2)).symm
    simpa [Int.gcd] using hcop
  rcases jacobiSym.trichotomy (x : ℤ) p with h | h | h
  · exact absurd h hne
  · rw [h]; norm_num
  · rw [h]; norm_num

lemma q7 (p g mp mn : ℕ) (hp : Nat.Prime p) (hg : jacobiSym (g : ℤ) p = -1)
    (hdec : ∀ r : Fin p,
      if r.1 = 0 then mp.testBit 0 = false ∧ mn.testBit 0 = false
      else
        (mp.testBit r.1 = true ∧ mn.testBit r.1 = false ∧ ∃ x : Fin p, 0 < x.1 ∧ (x.1 * x.1) % p = r.1) ∨
        (mp.testBit r.1 = false ∧ mn.testBit r.1 = true ∧ ∃ x : Fin p, 0 < x.1 ∧ (g * x.1 * x.1) % p = r.1)) :
    ∀ r : Fin p,
      mp.testBit r.1 = decide (jacobiSym (r.1 : ℤ) p = 1) ∧
      mn.testBit r.1 = decide (jacobiSym (r.1 : ℤ) p = -1) := by
  intro r
  have hd := hdec r
  by_cases hr0 : r.1 = 0
  · rw [if_pos hr0] at hd
    rw [hr0, Nat.cast_zero, jacobiSym.zero_left hp.one_lt]
    simpa using hd
  · rw [if_neg hr0] at hd
    rcases hd with ⟨h1, h2, x, hx1, hsq⟩ | ⟨h1, h2, x, hx1, hnsq⟩
    · have hj := jacobi_sq_mod p x.1 r.1 hp hx1 x.2 hsq
      simp [h1, h2, hj]
    · have hj := jacobi_nsq_mod p g x.1 r.1 hp hg hx1 x.2 hnsq
      simp [h1, h2, hj]

lemma q15 (p : ℕ) (hodd : Odd p) (hmod : p % 8 = 3 ∨ p % 8 = 5) :
    jacobiSym (2 : ℤ) p = -1 := by
  rw [jacobiSym.at_two hodd, ZMod.χ₈_nat_eq_if_mod_eight]
  rcases hmod with h | h <;> simp [h, show p % 2 = 1 by omega]

lemma jacobi_3_17 : jacobiSym (3 : ℤ) 17 = -1 := by
  have hqr : jacobiSym ((3 : ℕ) : ℤ) 17 = jacobiSym ((17 : ℕ) : ℤ) 3 :=
    jacobiSym.quadratic_reciprocity_one_mod_four' (by decide) (by norm_num)
  have h3 : (3 : ℤ) = ((3 : ℕ) : ℤ) := rfl
  rw [h3, hqr, jacobiSym.mod_left]
  norm_num

lemma check5 : ∀ r : Fin 5,
    p5.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 5 = 1) ∧
    n5.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 5 = -1) :=
  q7 5 2 p5 n5 (by norm_num) (q15 5 (by decide) (by omega)) (by decide)

lemma check11 : ∀ r : Fin 11,
    p11.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 11 = 1) ∧
    n11.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 11 = -1) :=
  q7 11 2 p11 n11 (by norm_num) (q15 11 (by decide) (by omega)) (by decide)

lemma check17 : ∀ r : Fin 17,
    p17.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 17 = 1) ∧
    n17.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 17 = -1) :=
  q7 17 3 p17 n17 (by norm_num) jacobi_3_17 (by decide)

set_option maxHeartbeats 1000000 in
lemma check37 : ∀ r : Fin 37,
    p37.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 37 = 1) ∧
    n37.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 37 = -1) :=
  q7 37 2 p37 n37 (by norm_num) (q15 37 (by decide) (by omega)) (by decide)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
lemma check59 : ∀ r : Fin 59,
    p59.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 59 = 1) ∧
    n59.testBit r.1 = decide (jacobiSym (r.1 : ℤ) 59 = -1) :=
  q7 59 2 p59 n59 (by norm_num) (q15 59 (by decide) (by omega)) (by decide)

lemma signEncoded_jRaw :
    q5 jRaw.1 jRaw.2 (fun i => jacobiSym (i : ℤ) K) (2 ^ 20) := by
  have h5 : q5 j5.1 j5.2 (fun i => jacobiSym (i : ℤ) 5) (2 ^ 20) :=
    q9 5 18 p5 n5 (2 ^ 20) (by norm_num) (by decide) (by decide) (by norm_num) check5
  have h11 : q5 j11.1 j11.2 (fun i => jacobiSym (i : ℤ) 11) (2 ^ 20) :=
    q9 11 17 p11 n11 (2 ^ 20) (by norm_num) (by decide) (by decide) (by norm_num) check11
  have h17 : q5 j17.1 j17.2 (fun i => jacobiSym (i : ℤ) 17) (2 ^ 20) :=
    q9 17 16 p17 n17 (2 ^ 20) (by norm_num) (by decide) (by decide) (by norm_num) check17
  have h37 : q5 j37.1 j37.2 (fun i => jacobiSym (i : ℤ) 37) (2 ^ 20) :=
    q9 37 15 p37 n37 (2 ^ 20) (by norm_num) (by decide) (by decide) (by norm_num) check37
  have h59 : q5 j59.1 j59.2 (fun i => jacobiSym (i : ℤ) 59) (2 ^ 20) :=
    q9 59 15 p59 n59 (2 ^ 20) (by norm_num) (by decide) (by decide) (by norm_num) check59
  have hprod := q8 (q18 (q18 (q18 j5 j11) j17) j37) j59 _ _ (2 ^ 20)
    (q8 (q18 (q18 j5 j11) j17) j37 _ _ (2 ^ 20)
      (q8 (q18 j5 j11) j17 _ _ (2 ^ 20)
        (q8 j5 j11 _ _ (2 ^ 20) h5 h11) h17) h37) h59
  have hK : ∀ i : ℕ,
      jacobiSym (i : ℤ) 5 * jacobiSym (i : ℤ) 11 * jacobiSym (i : ℤ) 17 *
        jacobiSym (i : ℤ) 37 * jacobiSym (i : ℤ) 59 = jacobiSym (i : ℤ) K := by
    intro i
    have hfac : (K : ℕ) = (((5 * 11) * 17) * 37) * 59 := by norm_num [K]
    rw [hfac, jacobiSym.mul_right, jacobiSym.mul_right, jacobiSym.mul_right, jacobiSym.mul_right]
  intro i hi
  have := hprod i hi
  simpa only [jRaw, hK i] using this

def q10 (i : ℕ) : ℤ :=
  (if jAll.1.testBit i then 1 else 0) - (if jAll.2.testBit i then 1 else 0)

lemma q36 : maskH = 2 ^ (H + 1) - 1 := by
  simp [maskH, q2]

lemma testBit_maskH (i : ℕ) : maskH.testBit i = decide (i ≤ H) := by
  rw [q36, Nat.testBit_two_pow_sub_one]
  simp

lemma jAll_lt_left : jAll.1 < 2 ^ (2 ^ 20) := by
  have h1 : jAll.1 < 2 ^ (H + 1) := by
    dsimp only [jAll]
    rw [q36]
    exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by norm_num [H]))

lemma jAll_lt_right : jAll.2 < 2 ^ (2 ^ 20) := by
  have h1 : jAll.2 < 2 ^ (H + 1) := by
    dsimp only [jAll]
    rw [q36]
    exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))
  exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by norm_num) (by norm_num [H]))

lemma q33 (i : ℕ) (hi : i < 2 ^ 20) :
    q10 i = if i ≤ H then jacobiSym (i : ℤ) K else 0 := by
  rcases signEncoded_jRaw i hi with ⟨h1, h2, ht⟩
  simp only [q10, jAll, Nat.testBit_and, testBit_maskH, h1, h2]
  by_cases hle : i ≤ H
  · simp only [hle, decide_true, Bool.and_true, ite_true]
    rcases ht with h | h | h <;> simp [h]
  · simp [hle]

lemma valAll_zero : q10 0 = 0 := by
  rw [q33 0 (by norm_num)]
  have h0 : jacobiSym (0 : ℤ) K = 0 := jacobiSym.zero_left (by norm_num [K])
  simp [H, h0]

lemma q29 (i : ℕ) (hi1 : H < i) (hi2 : i < 2 ^ 20) : q10 i = 0 := by
  rw [q33 i hi2]
  simp [Nat.not_le.mpr hi1]

-- Part 2: Correctness of SWAR popcount

def q14 (x a len : ℕ) : ℕ :=
  ∑ i ∈ Finset.range len, if x.testBit (a + i) then 1 else 0

lemma q32 (x a len1 len2 : ℕ) :
    q14 x a (len1 + len2) = q14 x a len1 + q14 x (a + len1) len2 := by
  dsimp only [q14]
  rw [Finset.sum_range_add]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.add_assoc]

lemma bitSum_le (x a len : ℕ) : q14 x a len ≤ len := by
  dsimp only [q14]
  calc ∑ i ∈ Finset.range len, (if x.testBit (a + i) then 1 else 0)
      ≤ ∑ _i ∈ Finset.range len, 1 := by
        apply Finset.sum_le_sum
        intro i _
        split_ifs <;> omega
    _ = len := by simp

lemma q22 (B : ℕ) (hB : 0 < B) :
    ∀ j u v : ℕ, (∀ m < j, u / B ^ m % B + v / B ^ m % B < B) →
    (u + v) / B ^ j = u / B ^ j + v / B ^ j
  | 0, u, v, _ => by simp
  | j + 1, u, v, h => by
    have h0 : u % B + v % B < B := by simpa using h 0 (Nat.zero_lt_succ j)
    have hstep : (u + v) / B = u / B + v / B := by
      have := Nat.add_div hB (a := u) (b := v)
      rw [if_neg (Nat.not_le.mpr h0)] at this
      simpa using this
    have hpow : B ^ (j + 1) = B * B ^ j := by rw [pow_succ']
    rw [hpow, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hstep]
    apply q22 B hB j (u / B) (v / B)
    intro m hm
    have hms := h (m + 1) (Nat.succ_lt_succ hm)
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at hms
    exact hms

lemma add_div_mod_no_carry (B : ℕ) (hB : 0 < B) (j u v : ℕ)
    (h : ∀ m ≤ j, u / B ^ m % B + v / B ^ m % B < B) :
    (u + v) / B ^ j % B = u / B ^ j % B + v / B ^ j % B := by
  have hdiv := q22 B hB j u v (fun m hm => h m (le_of_lt hm))
  rw [hdiv, Nat.add_mod, Nat.mod_eq_of_lt (h j le_rfl)]

def q37 (x d k y : ℕ) : Prop :=
  y < 2 ^ (2 ^ d) ∧
  ∀ j < 2 ^ (d - k), (y / 2 ^ (j * 2 ^ k)) % 2 ^ (2 ^ k) = q14 x (j * 2 ^ k) (2 ^ k)

lemma q4 (x d : ℕ) (hx : x < 2 ^ (2 ^ d)) : q37 x d 0 x := by
  refine ⟨hx, fun j _ => ?_⟩
  simp only [pow_zero, mul_one, pow_one, q14, Finset.range_one, Finset.sum_singleton, add_zero]
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

lemma q6 (a s w i : ℕ) :
    ((a / 2 ^ s) % 2 ^ w).testBit i = (decide (i < w) && a.testBit (s + i)) := by
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.add_comm]

lemma q19 (a n : ℕ) (h : a < 2 ^ n) : a / 2 ^ n = 0 :=
  Nat.div_eq_of_lt h

lemma q0 (x d k y M : ℕ) (hd : d ≤ 10) (hk : k < d)
    (hinv : q37 x d k y)
    (hM : ∀ i < 2 ^ 10, M.testBit i = decide (i % (2 * 2 ^ k) < 2 ^ k)) :
    q37 x d (k + 1) (q1 (2 ^ k) M y) := by
  set w := 2 ^ k
  set B := 2 ^ (2 * w)
  have hw_pos : 0 < w := Nat.two_pow_pos k
  have hB_pos : 0 < B := Nat.two_pow_pos (2 * w)
  have h2d_le : 2 ^ d ≤ 2 ^ 10 := Nat.pow_le_pow_right (by norm_num) hd
  set u := y &&& M
  set v := (y >>> w) &&& M
  have hu_lt_y : u < 2 ^ (2 ^ d) := lt_of_le_of_lt Nat.and_le_left hinv.1
  have hv_lt_y : v < 2 ^ (2 ^ d) := by
    refine lt_of_le_of_lt Nat.and_le_left ?_
    rw [Nat.shiftRight_eq_div_pow]
    exact lt_of_le_of_lt (Nat.div_le_self _ _) hinv.1
  have hpow_B : ∀ m : ℕ, B ^ m = 2 ^ (2 * m * w) := by
    intro m
    dsimp only [B]
    rw [← Nat.pow_mul]
    congr 1; ring
  have hpow_split : 2 ^ (d - k) = 2 * 2 ^ (d - (k + 1)) := by
    have hsub : d - k = (d - (k + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have h2m_w : 2 * 2 ^ (d - (k + 1)) * w = 2 ^ d := by
    rw [← hpow_split]
    dsimp only [w]
    rw [← Nat.pow_add, Nat.sub_add_cancel (le_of_lt hk)]
  have hu_chunk : ∀ m, u / B ^ m % B =
      if m < 2 ^ (d - (k + 1)) then (y / 2 ^ ((2 * m) * w)) % 2 ^ w else 0 := by
    intro m
    by_cases hm : m < 2 ^ (d - (k + 1))
    · rw [if_pos hm, hpow_B]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [q6, q6]
      by_cases hiw : i < w
      · have hi2w : i < 2 * w := by omega
        have hidx : 2 * m * w + i < 2 ^ d := by
          have : 2 * m + 1 ≤ 2 * 2 ^ (d - (k + 1)) := by omega
          calc 2 * m * w + i < 2 * m * w + w := by omega
            _ = (2 * m + 1) * w := by ring
            _ ≤ 2 * 2 ^ (d - (k + 1)) * w := Nat.mul_le_mul_right w this
            _ = 2 ^ d := h2m_w
        simp only [hi2w, hiw, decide_true, Bool.true_and, u, Nat.testBit_and]
        rw [hM _ (lt_of_lt_of_le hidx h2d_le)]
        have hmod : (2 * m * w + i) % (2 * w) = i := by
          rw [show 2 * m * w = (2 * w) * m by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2w]
        rw [hmod]
        simp [hiw]
      · simp only [hiw, decide_false, Bool.false_and]
        by_cases hi2w : i < 2 * w
        · simp only [hi2w, decide_true, Bool.true_and, u, Nat.testBit_and]
          by_cases hidx : 2 * m * w + i < 2 ^ d
          · rw [hM _ (lt_of_lt_of_le hidx h2d_le)]
            have hmod : (2 * m * w + i) % (2 * w) = i := by
              rw [show 2 * m * w = (2 * w) * m by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2w]
            rw [hmod]
            simp [hiw]
          · have hy0 : y.testBit (2 * m * w + i) = false :=
              Nat.testBit_lt_two_pow (lt_of_lt_of_le hinv.1 (Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hidx)))
            simp [hy0]
        · simp [hi2w]
    · rw [if_neg hm, hpow_B]
      have hge : 2 ^ d ≤ 2 * m * w := by
        rw [← h2m_w]
        exact Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt hm))
      rw [q19 u _ (lt_of_lt_of_le hu_lt_y (Nat.pow_le_pow_right (by norm_num) hge)), Nat.zero_mod]
  have hv_chunk : ∀ m, v / B ^ m % B =
      if m < 2 ^ (d - (k + 1)) then (y / 2 ^ ((2 * m + 1) * w)) % 2 ^ w else 0 := by
    intro m
    by_cases hm : m < 2 ^ (d - (k + 1))
    · rw [if_pos hm, hpow_B]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [q6, q6]
      by_cases hiw : i < w
      · have hi2w : i < 2 * w := by omega
        have hidx : 2 * m * w + i < 2 ^ d := by
          have : 2 * m + 1 ≤ 2 * 2 ^ (d - (k + 1)) := by omega
          calc 2 * m * w + i < 2 * m * w + w := by omega
            _ = (2 * m + 1) * w := by ring
            _ ≤ 2 * 2 ^ (d - (k + 1)) * w := Nat.mul_le_mul_right w this
            _ = 2 ^ d := h2m_w
        simp only [hi2w, hiw, decide_true, Bool.true_and, v, Nat.testBit_and, Nat.testBit_shiftRight]
        rw [hM _ (lt_of_lt_of_le hidx h2d_le)]
        have hmod : (2 * m * w + i) % (2 * w) = i := by
          rw [show 2 * m * w = (2 * w) * m by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2w]
        rw [hmod]
        simp only [hiw, decide_true, Bool.and_true]
        congr 1; ring
      · simp only [hiw, decide_false, Bool.false_and]
        by_cases hi2w : i < 2 * w
        · simp only [hi2w, decide_true, Bool.true_and, v, Nat.testBit_and]
          by_cases hidx : 2 * m * w + i < 2 ^ d
          · rw [hM _ (lt_of_lt_of_le hidx h2d_le)]
            have hmod : (2 * m * w + i) % (2 * w) = i := by
              rw [show 2 * m * w = (2 * w) * m by ring, Nat.mul_add_mod, Nat.mod_eq_of_lt hi2w]
            rw [hmod]
            simp [hiw]
          · have hv0 : (y >>> w).testBit (2 * m * w + i) = false := by
              rw [Nat.testBit_shiftRight]
              exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hinv.1 (Nat.pow_le_pow_right (by norm_num) (by omega)))
            simp [hv0]
        · simp [hi2w]
    · rw [if_neg hm, hpow_B]
      have hge : 2 ^ d ≤ 2 * m * w := by
        rw [← h2m_w]
        exact Nat.mul_le_mul_right w (Nat.mul_le_mul_left 2 (Nat.le_of_not_lt hm))
      rw [q19 v _ (lt_of_lt_of_le hv_lt_y (Nat.pow_le_pow_right (by norm_num) hge)), Nat.zero_mod]
  have hnc : ∀ m, u / B ^ m % B + v / B ^ m % B < B := by
    intro m
    rw [hu_chunk m, hv_chunk m]
    split_ifs
    · have h1 : y / 2 ^ (2 * m * w) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
      have h2 : y / 2 ^ ((2 * m + 1) * w) % 2 ^ w < 2 ^ w := Nat.mod_lt _ (Nat.two_pow_pos w)
      have hpow : 2 ^ w + 2 ^ w ≤ B := by
        dsimp only [B]
        rw [← two_mul, ← pow_succ']
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · exact hB_pos
  have hsum_lt : u + v < 2 ^ (2 ^ d) := by
    set Mtop := 2 ^ (d - (k + 1))
    have hBM : B ^ Mtop = 2 ^ (2 ^ d) := by rw [hpow_B, h2m_w]
    have hdiv0 : (u + v) / B ^ Mtop = 0 := by
      rw [q22 B hB_pos Mtop u v (fun m _ => hnc m)]
      rw [hBM, Nat.div_eq_of_lt hu_lt_y, Nat.div_eq_of_lt hv_lt_y]
    by_contra hge
    push_neg at hge
    have : 1 ≤ (u + v) / B ^ Mtop := by
      rw [hBM]
      exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos _)).mpr (by simpa using hge)
    omega
  refine ⟨hsum_lt, fun j hj => ?_⟩
  dsimp only [q1]
  have h2pow : 2 ^ (k + 1) = 2 * w := by dsimp only [w]; rw [pow_succ']
  rw [h2pow]
  have hBpow : 2 ^ (j * (2 * w)) = B ^ j := by rw [hpow_B]; congr 1; ring
  rw [hBpow]
  change (u + v) / B ^ j % B = q14 x (j * (2 * w)) (2 * w)
  rw [add_div_mod_no_carry B hB_pos j u v (fun m _ => hnc m)]
  rw [hu_chunk j, hv_chunk j, if_pos hj, if_pos hj]
  have hj1 : 2 * j < 2 ^ (d - k) := by rw [hpow_split]; omega
  have hj2 : 2 * j + 1 < 2 ^ (d - k) := by rw [hpow_split]; omega
  rw [hinv.2 (2 * j) hj1, hinv.2 (2 * j + 1) hj2]
  rw [show 2 * w = w + w by ring, q32]
  congr 1
  · congr 1; ring
  · congr 1; ring

lemma q11 : ∀ i < 2 ^ 10, m0.testBit i = decide (i % (2 * 2 ^ 0) < 2 ^ 0) := by
  intro i hi
  rw [m0, q21 2 (by norm_num) 1 (by norm_num) 9 i (by norm_num; omega)]
  have hmod : i % 2 < 2 := Nat.mod_lt i (by norm_num)
  interval_cases (i % 2) <;> decide

lemma q17 (k t : ℕ) (hkt : 2 ^ (k + 1) * 2 ^ t = 2 ^ 10) (i : ℕ) (hi : i < 2 ^ 10) :
    (rep2 (2 ^ (k + 1)) t ((1 <<< (2 ^ k)) - 1)).testBit i = decide (i % (2 * 2 ^ k) < 2 ^ k) := by
  have hm : (1 <<< (2 ^ k)) - 1 < 2 ^ (2 ^ (k + 1)) := by
    rw [q2, one_mul]
    have hlt : 2 ^ (2 ^ k) - 1 < 2 ^ (2 ^ k) := Nat.sub_lt (Nat.two_pow_pos _) (by norm_num)
    exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)))
  rw [q21 (2 ^ (k + 1)) (Nat.two_pow_pos _) _ hm t i (by omega)]
  rw [q2, one_mul, Nat.testBit_two_pow_sub_one]
  rw [pow_succ']

lemma q13 : ∀ i < 2 ^ 10, m1.testBit i = decide (i % (2 * 2 ^ 1) < 2 ^ 1) := by
  intro i hi
  simpa [m1] using q17 1 8 (by norm_num) i hi

lemma q16 : ∀ i < 2 ^ 10, m2.testBit i = decide (i % (2 * 2 ^ 2) < 2 ^ 2) := by
  intro i hi
  simpa [m2] using q17 2 7 (by norm_num) i hi

lemma q20 : ∀ i < 2 ^ 10, m3.testBit i = decide (i % (2 * 2 ^ 3) < 2 ^ 3) := by
  intro i hi
  simpa [m3] using q17 3 6 (by norm_num) i hi

lemma q23 : ∀ i < 2 ^ 10, m4.testBit i = decide (i % (2 * 2 ^ 4) < 2 ^ 4) := by
  intro i hi
  simpa [m4] using q17 4 5 (by norm_num) i hi

lemma q26 : ∀ i < 2 ^ 10, m5.testBit i = decide (i % (2 * 2 ^ 5) < 2 ^ 5) := by
  intro i hi
  simpa [m5] using q17 5 4 (by norm_num) i hi

lemma q28 : ∀ i < 2 ^ 10, m6.testBit i = decide (i % (2 * 2 ^ 6) < 2 ^ 6) := by
  intro i hi
  simpa [m6] using q17 6 3 (by norm_num) i hi

lemma q31 : ∀ i < 2 ^ 10, m7.testBit i = decide (i % (2 * 2 ^ 7) < 2 ^ 7) := by
  intro i hi
  simpa [m7] using q17 7 2 (by norm_num) i hi

lemma q35 : ∀ i < 2 ^ 10, m8.testBit i = decide (i % (2 * 2 ^ 8) < 2 ^ 8) := by
  intro i hi
  simpa [m8] using q17 8 1 (by norm_num) i hi

lemma testBit_m9 : ∀ i < 2 ^ 10, m9.testBit i = decide (i % (2 * 2 ^ 9) < 2 ^ 9) := by
  intro i hi
  rw [m9, q2, one_mul, Nat.testBit_two_pow_sub_one]
  rw [show 2 * 2 ^ 9 = 2 ^ 10 by norm_num, Nat.mod_eq_of_lt hi]
  norm_num

lemma q3 (x d y : ℕ) (h : q37 x d d y) : y = q14 x 0 (2 ^ d) := by
  have h0 := h.2 0 (by simp)
  simpa [Nat.mod_eq_of_lt h.1] using h0

lemma q34 (d x : ℕ) (hd : d ≤ 10) (hx : x < 2 ^ (2 ^ d)) :
    q30 d x = q14 x 0 (2 ^ d) := by
  interval_cases d
  · exact q3 x 0 _ (q4 x 0 hx)
  · exact q3 x 1 _ (q0 x 1 0 _ m0 (by norm_num) (by norm_num) (q4 x 1 hx) q11)
  · exact q3 x 2 _
      (q0 x 2 1 _ m1 (by norm_num) (by norm_num)
        (q0 x 2 0 _ m0 (by norm_num) (by norm_num) (q4 x 2 hx) q11) q13)
  · exact q3 x 3 _
      (q0 x 3 2 _ m2 (by norm_num) (by norm_num)
        (q0 x 3 1 _ m1 (by norm_num) (by norm_num)
          (q0 x 3 0 _ m0 (by norm_num) (by norm_num) (q4 x 3 hx) q11) q13) q16)
  · exact q3 x 4 _
      (q0 x 4 3 _ m3 (by norm_num) (by norm_num)
        (q0 x 4 2 _ m2 (by norm_num) (by norm_num)
          (q0 x 4 1 _ m1 (by norm_num) (by norm_num)
            (q0 x 4 0 _ m0 (by norm_num) (by norm_num) (q4 x 4 hx) q11) q13) q16) q20)
  · exact q3 x 5 _
      (q0 x 5 4 _ m4 (by norm_num) (by norm_num)
        (q0 x 5 3 _ m3 (by norm_num) (by norm_num)
          (q0 x 5 2 _ m2 (by norm_num) (by norm_num)
            (q0 x 5 1 _ m1 (by norm_num) (by norm_num)
              (q0 x 5 0 _ m0 (by norm_num) (by norm_num) (q4 x 5 hx) q11) q13) q16) q20) q23)
  · exact q3 x 6 _
      (q0 x 6 5 _ m5 (by norm_num) (by norm_num)
        (q0 x 6 4 _ m4 (by norm_num) (by norm_num)
          (q0 x 6 3 _ m3 (by norm_num) (by norm_num)
            (q0 x 6 2 _ m2 (by norm_num) (by norm_num)
              (q0 x 6 1 _ m1 (by norm_num) (by norm_num)
                (q0 x 6 0 _ m0 (by norm_num) (by norm_num) (q4 x 6 hx) q11) q13) q16) q20) q23) q26)
  · exact q3 x 7 _
      (q0 x 7 6 _ m6 (by norm_num) (by norm_num)
        (q0 x 7 5 _ m5 (by norm_num) (by norm_num)
          (q0 x 7 4 _ m4 (by norm_num) (by norm_num)
            (q0 x 7 3 _ m3 (by norm_num) (by norm_num)
              (q0 x 7 2 _ m2 (by norm_num) (by norm_num)
                (q0 x 7 1 _ m1 (by norm_num) (by norm_num)
                  (q0 x 7 0 _ m0 (by norm_num) (by norm_num) (q4 x 7 hx) q11) q13) q16) q20) q23) q26) q28)
  · exact q3 x 8 _
      (q0 x 8 7 _ m7 (by norm_num) (by norm_num)
        (q0 x 8 6 _ m6 (by norm_num) (by norm_num)
          (q0 x 8 5 _ m5 (by norm_num) (by norm_num)
            (q0 x 8 4 _ m4 (by norm_num) (by norm_num)
              (q0 x 8 3 _ m3 (by norm_num) (by norm_num)
                (q0 x 8 2 _ m2 (by norm_num) (by norm_num)
                  (q0 x 8 1 _ m1 (by norm_num) (by norm_num)
                    (q0 x 8 0 _ m0 (by norm_num) (by norm_num) (q4 x 8 hx) q11) q13) q16) q20) q23) q26) q28) q31)
  · exact q3 x 9 _
      (q0 x 9 8 _ m8 (by norm_num) (by norm_num)
        (q0 x 9 7 _ m7 (by norm_num) (by norm_num)
          (q0 x 9 6 _ m6 (by norm_num) (by norm_num)
            (q0 x 9 5 _ m5 (by norm_num) (by norm_num)
              (q0 x 9 4 _ m4 (by norm_num) (by norm_num)
                (q0 x 9 3 _ m3 (by norm_num) (by norm_num)
                  (q0 x 9 2 _ m2 (by norm_num) (by norm_num)
                    (q0 x 9 1 _ m1 (by norm_num) (by norm_num)
                      (q0 x 9 0 _ m0 (by norm_num) (by norm_num) (q4 x 9 hx) q11) q13) q16) q20) q23) q26) q28) q31) q35)
  · exact q3 x 10 _
      (q0 x 10 9 _ m9 (by norm_num) (by norm_num)
        (q0 x 10 8 _ m8 (by norm_num) (by norm_num)
          (q0 x 10 7 _ m7 (by norm_num) (by norm_num)
            (q0 x 10 6 _ m6 (by norm_num) (by norm_num)
              (q0 x 10 5 _ m5 (by norm_num) (by norm_num)
                (q0 x 10 4 _ m4 (by norm_num) (by norm_num)
                  (q0 x 10 3 _ m3 (by norm_num) (by norm_num)
                    (q0 x 10 2 _ m2 (by norm_num) (by norm_num)
                      (q0 x 10 1 _ m1 (by norm_num) (by norm_num)
                        (q0 x 10 0 _ m0 (by norm_num) (by norm_num) (q4 x 10 hx) q11) q13) q16) q20) q23) q26) q28) q31) q35) testBit_m9)

-- Part 3: Correctness of `scan`

lemma q24 (lo len pos neg : ℕ)
    (hpos : ∀ i < len, pos.testBit i = jAll.1.testBit (lo + i))
    (hneg : ∀ i < len, neg.testBit i = jAll.2.testBit (lo + i)) :
    (∑ i ∈ Finset.range len, q10 (lo + i)) = (q14 pos 0 len : ℤ) - (q14 neg 0 len : ℤ) := by
  dsimp only [q14]
  push_cast
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  have hilt : i < len := Finset.mem_range.mp hi
  dsimp only [q10]
  rw [zero_add, hpos i hilt, hneg i hilt]

lemma q27 (d' lo pos neg : ℕ) (s0 : ℤ)
    (hhi : lo + 2 ^ (d' + 1) ≤ 2 ^ 20)
    (hpos_lt : pos < 2 ^ (2 ^ (d' + 1)))
    (hneg_lt : neg < 2 ^ (2 ^ (d' + 1)))
    (hpos : ∀ i < 2 ^ (d' + 1), pos.testBit i = jAll.1.testBit (lo + i))
    (hneg : ∀ i < 2 ^ (d' + 1), neg.testBit i = jAll.2.testBit (lo + i))
    (hs0 : s0 = ∑ i ∈ Finset.range lo, q10 i)
    (ih : ∀ lo' pos' neg' (s0' : ℤ),
      lo' + 2 ^ d' ≤ 2 ^ 20 →
      pos' < 2 ^ (2 ^ d') →
      neg' < 2 ^ (2 ^ d') →
      (∀ i < 2 ^ d', pos'.testBit i = jAll.1.testBit (lo' + i)) →
      (∀ i < 2 ^ d', neg'.testBit i = jAll.2.testBit (lo' + i)) →
      s0' = ∑ i ∈ Finset.range lo', q10 i →
      (scan d' lo' pos' neg' s0').1 = ∑ i ∈ Finset.range (lo' + 2 ^ d'), q10 i ∧
      (scan d' lo' pos' neg' s0').2 =
        ((Finset.Ico lo' (lo' + 2 ^ d')).filter fun u =>
          1 ≤ u ∧ u ≤ H ∧ (∑ i ∈ Finset.range (u + 1), q10 i) = 0).card) :
    let half := 1 <<< d'
    let mask := (1 <<< half) - 1
    let r1 := scan d' lo (pos &&& mask) (neg &&& mask) s0
    let r2 := scan d' (lo + half) (pos >>> half) (neg >>> half) r1.1
    r2.1 = ∑ i ∈ Finset.range (lo + 2 ^ (d' + 1)), q10 i ∧
    r1.2 + r2.2 =
      ((Finset.Ico lo (lo + 2 ^ (d' + 1))).filter fun u =>
        1 ≤ u ∧ u ≤ H ∧ (∑ i ∈ Finset.range (u + 1), q10 i) = 0).card := by
  intro half mask r1 r2
  have hhalf : half = 2 ^ d' := by simp [half, q2]
  have hmask : mask = 2 ^ half - 1 := by simp [mask, q2]
  have h2pow : 2 ^ (d' + 1) = half + half := by rw [hhalf, pow_succ]; ring
  have hhi' : lo + half + half ≤ 2 ^ 20 := by rw [Nat.add_assoc, ← h2pow]; exact hhi
  have hlo1 : lo + 2 ^ d' ≤ 2 ^ 20 := by rw [← hhalf]; exact le_trans (Nat.le_add_right _ _) hhi'
  have hlo2 : lo + half + 2 ^ d' ≤ 2 ^ 20 := by rw [← hhalf]; exact hhi'
  have hpl1 : pos &&& mask < 2 ^ (2 ^ d') := by
    rw [hmask, hhalf]
    exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))
  have hnl1 : neg &&& mask < 2 ^ (2 ^ d') := by
    rw [hmask, hhalf]
    exact lt_of_le_of_lt Nat.and_le_right (Nat.sub_lt (Nat.two_pow_pos _) (by norm_num))
  have hpl2 : pos >>> half < 2 ^ (2 ^ d') := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← hhalf, ← h2pow]
    exact hpos_lt
  have hnl2 : neg >>> half < 2 ^ (2 ^ d') := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, ← hhalf, ← h2pow]
    exact hneg_lt
  have hp1 : ∀ i < 2 ^ d', (pos &&& mask).testBit i = jAll.1.testBit (lo + i) := by
    intro i hi
    rw [Nat.testBit_and, hmask, Nat.testBit_two_pow_sub_one, hhalf]
    simp only [hi, decide_true, Bool.and_true]
    exact hpos i (by omega)
  have hn1 : ∀ i < 2 ^ d', (neg &&& mask).testBit i = jAll.2.testBit (lo + i) := by
    intro i hi
    rw [Nat.testBit_and, hmask, Nat.testBit_two_pow_sub_one, hhalf]
    simp only [hi, decide_true, Bool.and_true]
    exact hneg i (by omega)
  have hp2 : ∀ i < 2 ^ d', (pos >>> half).testBit i = jAll.1.testBit (lo + half + i) := by
    intro i hi
    rw [Nat.testBit_shiftRight, hpos (half + i) (by omega), Nat.add_assoc]
  have hn2 : ∀ i < 2 ^ d', (neg >>> half).testBit i = jAll.2.testBit (lo + half + i) := by
    intro i hi
    rw [Nat.testBit_shiftRight, hneg (half + i) (by omega), Nat.add_assoc]
  have hr1 := ih lo (pos &&& mask) (neg &&& mask) s0 hlo1 hpl1 hnl1 hp1 hn1 hs0
  have hr2 := ih (lo + half) (pos >>> half) (neg >>> half) r1.1 hlo2 hpl2 hnl2 hp2 hn2 (by rw [hhalf]; exact hr1.1)
  refine ⟨?_, ?_⟩
  · rw [hr2.1, h2pow, hhalf, Nat.add_assoc]
  · rw [hr1.2, hr2.2]
    have hunion : Finset.Ico lo (lo + 2 ^ (d' + 1)) =
        Finset.Ico lo (lo + 2 ^ d') ∪ Finset.Ico (lo + 2 ^ d') (lo + 2 ^ (d' + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Ico lo (lo + 2 ^ d')) (Finset.Ico (lo + 2 ^ d') (lo + 2 ^ (d' + 1))) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_Ico] at hx1 hx2
      omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
    congr 2
    rw [hhalf, h2pow, hhalf, Nat.add_assoc]

lemma scan_spec :
    ∀ d lo pos neg (s0 : ℤ),
      d ≤ 20 →
      lo + 2 ^ d ≤ 2 ^ 20 →
      pos < 2 ^ (2 ^ d) →
      neg < 2 ^ (2 ^ d) →
      (∀ i < 2 ^ d, pos.testBit i = jAll.1.testBit (lo + i)) →
      (∀ i < 2 ^ d, neg.testBit i = jAll.2.testBit (lo + i)) →
      s0 = ∑ i ∈ Finset.range lo, q10 i →
      (scan d lo pos neg s0).1 = ∑ i ∈ Finset.range (lo + 2 ^ d), q10 i ∧
      (scan d lo pos neg s0).2 =
        ((Finset.Ico lo (lo + 2 ^ d)).filter fun u =>
          1 ≤ u ∧ u ≤ H ∧ (∑ i ∈ Finset.range (u + 1), q10 i) = 0).card := by
  intro d
  induction d with
  | zero =>
    intro lo pos neg s0 _ hhi _ _ hpos hneg hs0
    unfold scan
    by_cases hgt : lo > H
    · rw [if_pos hgt]
      refine ⟨?_, ?_⟩
      · rw [hs0, pow_zero, Finset.sum_range_succ, q29 lo hgt (by omega), add_zero]
      · symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu
        simp only [Finset.mem_Ico] at hu
        omega
    · rw [if_neg hgt]
      have hp0 : (pos &&& 1 == 1) = pos.testBit 0 := by
        rw [Nat.testBit_zero]
        have hmod : pos &&& 1 = pos % 2 := by rw [Nat.and_one_is_mod]
        rw [hmod]
        rcases Nat.mod_two_eq_zero_or_one pos with h | h <;> simp [h]
      have hn0 : (neg &&& 1 == 1) = neg.testBit 0 := by
        rw [Nat.testBit_zero]
        have hmod : neg &&& 1 = neg % 2 := by rw [Nat.and_one_is_mod]
        rw [hmod]
        rcases Nat.mod_two_eq_zero_or_one neg with h | h <;> simp [h]
      have hstep : ((if pos &&& 1 == 1 then (1 : ℤ) else 0) - (if neg &&& 1 == 1 then 1 else 0)) = q10 lo := by
        rw [hp0, hn0, hpos 0 (by norm_num), hneg 0 (by norm_num), add_zero]
        rfl
      have hs1 : s0 + (if pos &&& 1 == 1 then 1 else 0) - (if neg &&& 1 == 1 then 1 else 0) =
          ∑ i ∈ Finset.range (lo + 1), q10 i := by
        rw [Finset.sum_range_succ, ← hs0, ← hstep]
        ring
      refine ⟨by simpa using hs1, ?_⟩
      have hico : Finset.Ico lo (lo + 2 ^ 0) = {lo} := by
        ext x; simp
      rw [hico]
      dsimp only
      rw [hs1, Finset.filter_singleton]
      have hleH : lo ≤ H := Nat.le_of_not_lt hgt
      by_cases h1 : 1 ≤ lo
      · by_cases hz : (∑ i ∈ Finset.range (lo + 1), q10 i) = 0
        · simp [h1, hleH, hz]
        · simp [h1, hleH, hz]
      · simp [h1]
  | succ d' ih =>
    intro lo pos neg s0 hd hhi hpos_lt hneg_lt hpos hneg hs0
    unfold scan
    by_cases hgt : lo > H
    · rw [if_pos hgt]
      refine ⟨?_, ?_⟩
      · rw [hs0, Finset.sum_range_add]
        have hzero : ∑ x ∈ Finset.range (2 ^ (d' + 1)), q10 (lo + x) = 0 := by
          apply Finset.sum_eq_zero
          intro x hx
          have hxlt := Finset.mem_range.mp hx
          exact q29 (lo + x) (by omega) (by omega)
        rw [hzero, add_zero]
      · symm
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro u hu
        simp only [Finset.mem_Ico] at hu
        omega
    · rw [if_neg hgt]
      dsimp only
      by_cases hd10 : d' < 10
      · rw [if_pos hd10]
        have hpc : q30 (d' + 1) pos = q14 pos 0 (2 ^ (d' + 1)) := q34 (d' + 1) pos (by omega) hpos_lt
        have hnc : q30 (d' + 1) neg = q14 neg 0 (2 ^ (d' + 1)) := q34 (d' + 1) neg (by omega) hneg_lt
        by_cases hprune : (decide (s0 > (q30 (d' + 1) neg : ℤ)) || decide (s0 + (q30 (d' + 1) pos : ℤ) < 0)) = true
        · rw [if_pos hprune]
          refine ⟨?_, ?_⟩
          · dsimp only
            rw [hpc, hnc, Finset.sum_range_add, ← hs0, q24 lo (2 ^ (d' + 1)) pos neg hpos hneg]
            ring
          · dsimp only
            symm
            rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro u hu
            simp only [Finset.mem_Ico] at hu
            intro ⟨_, _, hsum0⟩
            have hm_le : u + 1 - lo ≤ 2 ^ (d' + 1) := by omega
            have hsum_eq : ∑ i ∈ Finset.range (u + 1), q10 i =
                s0 + (q14 pos 0 (u + 1 - lo) : ℤ) - (q14 neg 0 (u + 1 - lo) : ℤ) := by
              conv_lhs => rw [show u + 1 = lo + (u + 1 - lo) by omega, Finset.sum_range_add]
              rw [← hs0, q24 lo (u + 1 - lo) pos neg
                (fun i hi => hpos i (by omega)) (fun i hi => hneg i (by omega))]
              ring
            have hpc_le : q14 pos 0 (u + 1 - lo) ≤ q14 pos 0 (2 ^ (d' + 1)) := by
              rw [show 2 ^ (d' + 1) = (u + 1 - lo) + (2 ^ (d' + 1) - (u + 1 - lo)) by omega, q32]
              exact Nat.le_add_right _ _
            have hnc_le : q14 neg 0 (u + 1 - lo) ≤ q14 neg 0 (2 ^ (d' + 1)) := by
              rw [show 2 ^ (d' + 1) = (u + 1 - lo) + (2 ^ (d' + 1) - (u + 1 - lo)) by omega, q32]
              exact Nat.le_add_right _ _
            rw [Bool.or_eq_true, decide_eq_true_iff, decide_eq_true_iff, hpc, hnc] at hprune
            rcases hprune with hpos_safe | hneg_safe <;> omega
        · rw [if_neg hprune]
          exact q27 d' lo pos neg s0 hhi hpos_lt hneg_lt hpos hneg hs0
            (fun lo' pos' neg' s0' => ih lo' pos' neg' s0' (by omega))
      · rw [if_neg hd10]
        exact q27 d' lo pos neg s0 hhi hpos_lt hneg_lt hpos hneg hs0
          (fun lo' pos' neg' s0' => ih lo' pos' neg' s0' (by omega))

-- Part 4: Symmetry and `zeroCount 2041105 = 8`

def S (u : ℕ) : ℤ := ∑ i ∈ Finset.Icc (1 : ℕ) u, jacobiSym (i : ℤ) K

lemma q12 (u : ℕ) (hu : u ≤ H) :
    ∑ i ∈ Finset.range (u + 1), q10 i = S u := by
  have hsplit : Finset.range (u + 1) = insert 0 (Finset.Icc 1 u) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert (by simp), valAll_zero, zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [Finset.mem_Icc] at hi
  have hHlt : H < 2 ^ 20 := by norm_num [H]
  rw [q33 i (by omega)]
  simp [show i ≤ H by omega]

lemma S_H_zero_and_half_count :
    S H = 0 ∧ ((Finset.Icc 1 H).filter fun u => S u = 0).card = 4 := by
  have hspec := scan_spec 20 0 jAll.1 jAll.2 0 (by norm_num) (by norm_num) jAll_lt_left jAll_lt_right
    (fun i _ => by simp) (fun i _ => by simp) (by simp)
  rw [scan_result] at hspec
  rcases hspec with ⟨hsum, hcard⟩
  have hS : S H = 0 := by
    rw [← q12 H le_rfl]
    have hsplit : 2 ^ 20 = (H + 1) + (2 ^ 20 - (H + 1)) := by norm_num [H]
    have hsum' : ∑ i ∈ Finset.range (2 ^ 20), q10 i = ∑ i ∈ Finset.range (H + 1), q10 i := by
      conv_lhs => rw [hsplit, Finset.sum_range_add]
      have hz : ∑ x ∈ Finset.range (2 ^ 20 - (H + 1)), q10 (H + 1 + x) = 0 := by
        apply Finset.sum_eq_zero
        intro x hx
        have hxlt := Finset.mem_range.mp hx
        exact q29 (H + 1 + x) (by omega) (by omega)
      rw [hz, add_zero]
    rw [← hsum']
    simpa using hsum.symm
  have hfilt :
      ((Finset.Ico 0 (0 + 2 ^ 20)).filter fun u => 1 ≤ u ∧ u ≤ H ∧ (∑ i ∈ Finset.range (u + 1), q10 i) = 0) =
      (Finset.Icc 1 H).filter fun u => S u = 0 := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_Icc]
    constructor
    · rintro ⟨_, h1, h2, h3⟩
      refine ⟨⟨h1, h2⟩, ?_⟩
      rwa [← q12 u h2]
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨by omega, by norm_num [H] at h2 ⊢; omega⟩, h1, h2, ?_⟩
      rwa [q12 u h2]
  rw [hfilt] at hcard
  exact ⟨hS, hcard.symm⟩

lemma jacobi_symm (i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ 2 * H) :
    jacobiSym ((K - i : ℕ) : ℤ) K = jacobiSym (i : ℤ) K := by
  have hK : K = 2 * H + 1 := by norm_num [K, H]
  have hcast : ((K - i : ℕ) : ℤ) = (K : ℤ) + (- (i : ℤ)) := by
    omega
  rw [hcast, jacobiSym.mod_left]
  have hmod : ((K : ℤ) + -(i : ℤ)) % (K : ℤ) = (-(i : ℤ)) % (K : ℤ) := by
    rw [Int.add_emod_left]
  rw [hmod, ← jacobiSym.mod_left]
  rw [show -(i : ℤ) = (-1 : ℤ) * (i : ℤ) by ring, jacobiSym.mul_left]
  have hneg1 : jacobiSym (-1 : ℤ) K = 1 := by
    rw [jacobiSym.at_neg_one ⟨H, hK⟩, ZMod.χ₄_nat_one_mod_four (by norm_num [K])]
  rw [hneg1, one_mul]

lemma q25 (u : ℕ) (hu : u ≤ H) :
    ∑ i ∈ Finset.Icc (2 * H + 1 - u) (2 * H), jacobiSym (i : ℤ) K = S u := by
  have hK : K = 2041105 := rfl
  have hH : H = 1020552 := rfl
  dsimp only [S]
  apply Finset.sum_nbij' (fun i => K - i) (fun j => K - j)
  · intro i hi
    simp only [Finset.mem_Icc] at hi ⊢
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj ⊢
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    omega
  · intro j hj
    simp only [Finset.mem_Icc] at hj
    omega
  · intro i hi
    simp only [Finset.mem_Icc] at hi
    exact (jacobi_symm i (by omega) hi.2).symm

lemma q39 : S (2 * H) = 0 := by
  have hSH := S_H_zero_and_half_count.1
  have hsplit : Finset.Icc 1 (2 * H) = Finset.Icc 1 H ∪ Finset.Icc (H + 1) (2 * H) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 H) (Finset.Icc (H + 1) (2 * H)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  dsimp only [S]
  rw [hsplit, Finset.sum_union hdisj]
  have hup := q25 H le_rfl
  rw [show 2 * H + 1 - H = H + 1 by omega] at hup
  rw [hup]
  change S H + S H = 0
  rw [hSH, add_zero]

lemma q40 (u : ℕ) (hu1 : 1 ≤ u) (hu2 : u < H) :
    S (2 * H - u) = - S u := by
  have hsplit : Finset.Icc 1 (2 * H) = Finset.Icc 1 (2 * H - u) ∪ Finset.Icc (2 * H + 1 - u) (2 * H) := by
    ext x
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  have hdisj : Disjoint (Finset.Icc 1 (2 * H - u)) (Finset.Icc (2 * H + 1 - u) (2 * H)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Icc] at hx1 hx2
    omega
  have htot := q39
  dsimp only [S] at htot ⊢
  rw [hsplit, Finset.sum_union hdisj, q25 u (le_of_lt hu2)] at htot
  dsimp only [S] at htot
  omega

lemma zeroCount_K : OMA.S_oeis_a166088.zeroCount K = 8 := by
  dsimp only [OMA.S_oeis_a166088.zeroCount]
  change ((Finset.Ico 1 K).filter fun u => S u = 0).card = 8
  have hSH := S_H_zero_and_half_count.1
  have hcard_le := S_H_zero_and_half_count.2
  have hcard_lt : ((Finset.Ico 1 H).filter fun u => S u = 0).card = 3 := by
    have hsplit : Finset.Icc 1 H = insert H (Finset.Ico 1 H) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      norm_num [H]; omega
    rw [hsplit, Finset.filter_insert, if_pos hSH, Finset.card_insert_of_notMem (by simp)] at hcard_le
    omega
  have hcard_mid : ((Finset.Ico (H + 1) (2 * H)).filter fun u => S u = 0).card = 3 := by
    have himg : ((Finset.Ico (H + 1) (2 * H)).filter fun u => S u = 0) =
        ((Finset.Ico 1 H).filter fun u => S u = 0).image (fun u => 2 * H - u) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_image]
      constructor
      · rintro ⟨⟨hv1, hv2⟩, hv0⟩
        refine ⟨2 * H - v, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        have hsym := q40 (2 * H - v) (by omega) (by omega)
        rw [show 2 * H - (2 * H - v) = v by omega] at hsym
        omega
      · rintro ⟨u, ⟨⟨hu1, hu2⟩, hu0⟩, rfl⟩
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        rw [q40 u hu1 hu2, hu0, neg_zero]
    rw [himg, Finset.card_image_of_injOn, hcard_lt]
    intro u1 hu1 u2 hu2 heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hu1 hu2
    dsimp only at heq
    omega
  have hpart : Finset.Ico 1 K =
      Finset.Ico 1 H ∪ ({H} ∪ (Finset.Ico (H + 1) (2 * H) ∪ {2 * H})) := by
    ext x
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]
    norm_num [K, H]; omega
  rw [hpart]
  have hd1 : Disjoint (Finset.Ico 1 H) ({H} ∪ (Finset.Ico (H + 1) (2 * H) ∪ {2 * H})) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at hx1 hx2
    omega
  have hd2 : Disjoint ({H} : Finset ℕ) (Finset.Ico (H + 1) (2 * H) ∪ {2 * H}) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at hx1 hx2
    norm_num [H] at hx1 hx2; omega
  have hd3 : Disjoint (Finset.Ico (H + 1) (2 * H)) ({2 * H} : Finset ℕ) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_Ico, Finset.mem_singleton] at hx1 hx2
    omega
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd1)]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd2)]
  rw [Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hd3)]
  rw [hcard_lt, hcard_mid]
  have hcH : (({H} : Finset ℕ).filter fun u => S u = 0).card = 1 := by
    rw [Finset.filter_singleton, if_pos hSH, Finset.card_singleton]
  have hc2H : (({2 * H} : Finset ℕ).filter fun u => S u = 0).card = 1 := by
    rw [Finset.filter_singleton, if_pos q39, Finset.card_singleton]
  rw [hcH, hc2H]

end A166088Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a166088.main) := by
  intro h
  have hmem : A166088Disproof.K ∈ {k : ℕ | Odd k ∧ OMA.S_oeis_a166088.zeroCount k = 8} :=
    ⟨⟨A166088Disproof.H, by norm_num [A166088Disproof.K, A166088Disproof.H]⟩, A166088Disproof.zeroCount_K⟩
  rw [h] at hmem
  norm_num [A166088Disproof.K] at hmem
