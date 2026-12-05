import OMAReductions.R_OeisA37274_home_prime_conjecture_R1

/-!
# OEIS A37274: finite home-prime verification (2 through 48)

Deterministic verified splicing transitions, modular exponentiation, and recursive
Pratt/Lucas prime certificates. The tail n ≥ 49 is not claimed solved.
-/


/- Fast certified modular exponentiation, by repeated squaring. -/


def fastPow (a e m : ℕ) : ℕ :=
  if h : e = 0 then 1 % m
  else
    let r := fastPow a (e / 2) m
    if e % 2 = 0 then r * r % m else a * r * r % m
termination_by e
decreasing_by
  omega



set_option maxRecDepth 8192 in
theorem fastPow_step (a e m : ℕ) (he : e ≠ 0) :
    fastPow a e m =
      (let r := fastPow a (e / 2) m
       if e % 2 = 0 then r * r % m else a * r * r % m) := by
  conv_lhs => rw [fastPow]
  simp only [dif_neg he]

set_option maxRecDepth 8192 in
theorem fastPow_correct (a e m : ℕ) :
    (a : ZMod m) ^ e = (fastPow a e m : ZMod m) := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    by_cases he : e = 0
    · subst e
      simp [fastPow]
    · have hlt : e / 2 < e := Nat.div_lt_self (Nat.pos_of_ne_zero he) (by norm_num)
      have hdiv : e = (e / 2) * 2 + e % 2 := by omega
      let r := fastPow a (e / 2) m
      have hpow : (a : ZMod m) ^ e = (r : ZMod m) ^ 2 * (a : ZMod m) ^ (e % 2) := by
        calc
          _ = (a : ZMod m) ^ ((e / 2) * 2 + e % 2) := by rw [← hdiv]
          _ = ((a : ZMod m) ^ (e / 2)) ^ 2 * (a : ZMod m) ^ (e % 2) := by
            rw [pow_add, pow_mul]
          _ = (r : ZMod m) ^ 2 * (a : ZMod m) ^ (e % 2) := by
            rw [ih (e / 2) hlt]
      by_cases h0 : e % 2 = 0
      · have hf : fastPow a e m = r ^ 2 % m := by
          rw [fastPow_step a e m he]
          simp only [h0, ite_true]
          dsimp [r]
          rw [pow_two]
        calc
          _ = (r : ZMod m) ^ 2 := by simpa [h0] using hpow
          _ = (fastPow a e m : ZMod m) := by
            rw [hf, ZMod.natCast_mod]
            norm_cast
      · have h1 : e % 2 = 1 := by omega
        have hf : fastPow a e m = a * r * r % m := by
          rw [fastPow_step a e m he]
          simp only [h0, ite_false]
          rfl
        calc
          _ = (r : ZMod m) ^ 2 * (a : ZMod m) := by simpa [h1] using hpow
          _ = (fastPow a e m : ZMod m) := by
            rw [hf, ZMod.natCast_mod]
            push_cast
            ring

/- Pratt/Lucas certificate using efficient binary modular exponentiation. -/
set_option maxRecDepth 8192 in
theorem primeOfFastLucas (p a : ℕ) (fs : List ℕ)
    (hprod : fs.prod = p - 1)
    (hpr : ∀ q ∈ fs, q.Prime)
    (ha : (fastPow a (p - 1) p : ZMod p) = 1)
    (hneq : ∀ q ∈ fs, (fastPow a ((p - 1) / q) p : ZMod p) ≠ 1) :
    p.Prime := by
  apply lucas_primality p (a : ZMod p)
  · calc
      _ = (fastPow a (p - 1) p : ZMod p) := fastPow_correct a (p - 1) p
      _ = 1 := ha
  · intro q hq hqd
    have hm : q ∈ fs := by
      have hd : q ∣ fs.prod := by simpa [hprod] using hqd
      obtain ⟨b, hb, hqb⟩ := (hq.prime.dvd_prod_iff).mp hd
      have hbp : b.Prime := hpr b hb
      have hqe : q = b := ((Nat.dvd_prime hbp).mp hqb).resolve_left hq.ne_one
      simpa [hqe] using hb
    intro h
    have hf : (fastPow a ((p - 1) / q) p : ZMod p) = 1 :=
      (fastPow_correct a ((p - 1) / q) p).symm.trans h
    exact hneq q hm hf


/- Independently generated Pratt/Lucas certificates. Each modular exponent is checked in Lean kernel via fastPow. -/


set_option maxRecDepth 8192 in
theorem prime_cert_2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 8192 in
theorem prime_cert_3 : Nat.Prime 3 := by
  apply primeOfFastLucas 3 2 [2]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl
    · exact prime_cert_2
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5 : Nat.Prime 5 := by
  apply primeOfFastLucas 5 2 [2, 2]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl
    · exact prime_cert_2
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_7 : Nat.Prime 7 := by
  apply primeOfFastLucas 7 3 [2, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_11 : Nat.Prime 11 := by
  apply primeOfFastLucas 11 2 [2, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_13 : Nat.Prime 13 := by
  apply primeOfFastLucas 13 2 [2, 2, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_17 : Nat.Prime 17 := by
  apply primeOfFastLucas 17 3 [2, 2, 2, 2]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl
    · exact prime_cert_2
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_19 : Nat.Prime 19 := by
  apply primeOfFastLucas 19 2 [2, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_23 : Nat.Prime 23 := by
  apply primeOfFastLucas 23 5 [2, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_29 : Nat.Prime 29 := by
  apply primeOfFastLucas 29 2 [2, 2, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_31 : Nat.Prime 31 := by
  apply primeOfFastLucas 31 3 [2, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_37 : Nat.Prime 37 := by
  apply primeOfFastLucas 37 2 [2, 2, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_41 : Nat.Prime 41 := by
  apply primeOfFastLucas 41 6 [2, 2, 2, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_43 : Nat.Prime 43 := by
  apply primeOfFastLucas 43 3 [2, 3, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_47 : Nat.Prime 47 := by
  apply primeOfFastLucas 47 5 [2, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_23
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_53 : Nat.Prime 53 := by
  apply primeOfFastLucas 53 2 [2, 2, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_59 : Nat.Prime 59 := by
  apply primeOfFastLucas 59 2 [2, 29]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_29
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_61 : Nat.Prime 61 := by
  apply primeOfFastLucas 61 2 [2, 2, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_67 : Nat.Prime 67 := by
  apply primeOfFastLucas 67 2 [2, 3, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_71 : Nat.Prime 71 := by
  apply primeOfFastLucas 71 7 [2, 5, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_73 : Nat.Prime 73 := by
  apply primeOfFastLucas 73 5 [2, 2, 2, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_79 : Nat.Prime 79 := by
  apply primeOfFastLucas 79 3 [2, 3, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_83 : Nat.Prime 83 := by
  apply primeOfFastLucas 83 2 [2, 41]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_41
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_89 : Nat.Prime 89 := by
  apply primeOfFastLucas 89 3 [2, 2, 2, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_97 : Nat.Prime 97 := by
  apply primeOfFastLucas 97 5 [2, 2, 2, 2, 2, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_101 : Nat.Prime 101 := by
  apply primeOfFastLucas 101 2 [2, 2, 5, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_103 : Nat.Prime 103 := by
  apply primeOfFastLucas 103 5 [2, 3, 17]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_17
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_107 : Nat.Prime 107 := by
  apply primeOfFastLucas 107 2 [2, 53]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_53
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_109 : Nat.Prime 109 := by
  apply primeOfFastLucas 109 6 [2, 2, 3, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_113 : Nat.Prime 113 := by
  apply primeOfFastLucas 113 3 [2, 2, 2, 2, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_127 : Nat.Prime 127 := by
  apply primeOfFastLucas 127 3 [2, 3, 3, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_131 : Nat.Prime 131 := by
  apply primeOfFastLucas 131 2 [2, 5, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_137 : Nat.Prime 137 := by
  apply primeOfFastLucas 137 3 [2, 2, 2, 17]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_17
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_139 : Nat.Prime 139 := by
  apply primeOfFastLucas 139 2 [2, 3, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_23
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_149 : Nat.Prime 149 := by
  apply primeOfFastLucas 149 2 [2, 2, 37]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_37
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_151 : Nat.Prime 151 := by
  apply primeOfFastLucas 151 6 [2, 3, 5, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_157 : Nat.Prime 157 := by
  apply primeOfFastLucas 157 5 [2, 2, 3, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_163 : Nat.Prime 163 := by
  apply primeOfFastLucas 163 2 [2, 3, 3, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_167 : Nat.Prime 167 := by
  apply primeOfFastLucas 167 5 [2, 83]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_83
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_173 : Nat.Prime 173 := by
  apply primeOfFastLucas 173 2 [2, 2, 43]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_43
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_179 : Nat.Prime 179 := by
  apply primeOfFastLucas 179 2 [2, 89]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_89
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_181 : Nat.Prime 181 := by
  apply primeOfFastLucas 181 2 [2, 2, 3, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_193 : Nat.Prime 193 := by
  apply primeOfFastLucas 193 5 [2, 2, 2, 2, 2, 2, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_199 : Nat.Prime 199 := by
  apply primeOfFastLucas 199 3 [2, 3, 3, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_211 : Nat.Prime 211 := by
  apply primeOfFastLucas 211 2 [2, 3, 5, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_223 : Nat.Prime 223 := by
  apply primeOfFastLucas 223 3 [2, 3, 37]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_37
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_227 : Nat.Prime 227 := by
  apply primeOfFastLucas 227 2 [2, 113]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_113
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_229 : Nat.Prime 229 := by
  apply primeOfFastLucas 229 6 [2, 2, 3, 19]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_19
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_233 : Nat.Prime 233 := by
  apply primeOfFastLucas 233 3 [2, 2, 2, 29]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_29
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_239 : Nat.Prime 239 := by
  apply primeOfFastLucas 239 7 [2, 7, 17]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_17
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_251 : Nat.Prime 251 := by
  apply primeOfFastLucas 251 6 [2, 5, 5, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_271 : Nat.Prime 271 := by
  apply primeOfFastLucas 271 6 [2, 3, 3, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_277 : Nat.Prime 277 := by
  apply primeOfFastLucas 277 5 [2, 2, 3, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_23
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_293 : Nat.Prime 293 := by
  apply primeOfFastLucas 293 2 [2, 2, 73]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_73
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_307 : Nat.Prime 307 := by
  apply primeOfFastLucas 307 5 [2, 3, 3, 17]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_17
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_311 : Nat.Prime 311 := by
  apply primeOfFastLucas 311 17 [2, 5, 31]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_31
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_313 : Nat.Prime 313 := by
  apply primeOfFastLucas 313 10 [2, 2, 2, 3, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_317 : Nat.Prime 317 := by
  apply primeOfFastLucas 317 2 [2, 2, 79]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_79
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_331 : Nat.Prime 331 := by
  apply primeOfFastLucas 331 3 [2, 3, 5, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_347 : Nat.Prime 347 := by
  apply primeOfFastLucas 347 2 [2, 173]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_173
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_359 : Nat.Prime 359 := by
  apply primeOfFastLucas 359 7 [2, 179]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_179
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_367 : Nat.Prime 367 := by
  apply primeOfFastLucas 367 6 [2, 3, 61]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_61
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_373 : Nat.Prime 373 := by
  apply primeOfFastLucas 373 2 [2, 2, 3, 31]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_31
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_379 : Nat.Prime 379 := by
  apply primeOfFastLucas 379 2 [2, 3, 3, 3, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_401 : Nat.Prime 401 := by
  apply primeOfFastLucas 401 3 [2, 2, 2, 2, 5, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_419 : Nat.Prime 419 := by
  apply primeOfFastLucas 419 2 [2, 11, 19]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_19
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_433 : Nat.Prime 433 := by
  apply primeOfFastLucas 433 5 [2, 2, 2, 2, 3, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_443 : Nat.Prime 443 := by
  apply primeOfFastLucas 443 2 [2, 13, 17]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
    · exact prime_cert_17
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_449 : Nat.Prime 449 := by
  apply primeOfFastLucas 449 3 [2, 2, 2, 2, 2, 2, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_467 : Nat.Prime 467 := by
  apply primeOfFastLucas 467 2 [2, 233]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_233
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_487 : Nat.Prime 487 := by
  apply primeOfFastLucas 487 3 [2, 3, 3, 3, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_491 : Nat.Prime 491 := by
  apply primeOfFastLucas 491 2 [2, 5, 7, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_503 : Nat.Prime 503 := by
  apply primeOfFastLucas 503 5 [2, 251]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_251
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_509 : Nat.Prime 509 := by
  apply primeOfFastLucas 509 2 [2, 2, 127]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_127
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_523 : Nat.Prime 523 := by
  apply primeOfFastLucas 523 2 [2, 3, 3, 29]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_29
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_541 : Nat.Prime 541 := by
  apply primeOfFastLucas 541 2 [2, 2, 3, 3, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_547 : Nat.Prime 547 := by
  apply primeOfFastLucas 547 2 [2, 3, 7, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_577 : Nat.Prime 577 := by
  apply primeOfFastLucas 577 5 [2, 2, 2, 2, 2, 2, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_593 : Nat.Prime 593 := by
  apply primeOfFastLucas 593 3 [2, 2, 2, 2, 37]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_37
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_607 : Nat.Prime 607 := by
  apply primeOfFastLucas 607 3 [2, 3, 101]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_101
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_613 : Nat.Prime 613 := by
  apply primeOfFastLucas 613 2 [2, 2, 3, 3, 17]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_17
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_647 : Nat.Prime 647 := by
  apply primeOfFastLucas 647 5 [2, 17, 19]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_17
    · exact prime_cert_19
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_653 : Nat.Prime 653 := by
  apply primeOfFastLucas 653 2 [2, 2, 163]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_163
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_709 : Nat.Prime 709 := by
  apply primeOfFastLucas 709 2 [2, 2, 3, 59]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_59
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_719 : Nat.Prime 719 := by
  apply primeOfFastLucas 719 11 [2, 359]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_359
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_727 : Nat.Prime 727 := by
  apply primeOfFastLucas 727 5 [2, 3, 11, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_773 : Nat.Prime 773 := by
  apply primeOfFastLucas 773 2 [2, 2, 193]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_193
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_809 : Nat.Prime 809 := by
  apply primeOfFastLucas 809 3 [2, 2, 2, 101]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_101
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_827 : Nat.Prime 827 := by
  apply primeOfFastLucas 827 2 [2, 7, 59]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_59
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_859 : Nat.Prime 859 := by
  apply primeOfFastLucas 859 2 [2, 3, 11, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_11
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_877 : Nat.Prime 877 := by
  apply primeOfFastLucas 877 2 [2, 2, 3, 73]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_73
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_911 : Nat.Prime 911 := by
  apply primeOfFastLucas 911 17 [2, 5, 7, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_7
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_929 : Nat.Prime 929 := by
  apply primeOfFastLucas 929 3 [2, 2, 2, 2, 2, 29]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_29
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_941 : Nat.Prime 941 := by
  apply primeOfFastLucas 941 2 [2, 2, 5, 47]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_47
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_967 : Nat.Prime 967 := by
  apply primeOfFastLucas 967 5 [2, 3, 7, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_23
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_983 : Nat.Prime 983 := by
  apply primeOfFastLucas 983 5 [2, 491]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_491
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_991 : Nat.Prime 991 := by
  apply primeOfFastLucas 991 6 [2, 3, 3, 5, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1009 : Nat.Prime 1009 := by
  apply primeOfFastLucas 1009 11 [2, 2, 2, 2, 3, 3, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1013 : Nat.Prime 1013 := by
  apply primeOfFastLucas 1013 3 [2, 2, 11, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_23
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1019 : Nat.Prime 1019 := by
  apply primeOfFastLucas 1019 2 [2, 509]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_509
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1031 : Nat.Prime 1031 := by
  apply primeOfFastLucas 1031 14 [2, 5, 103]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_103
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1039 : Nat.Prime 1039 := by
  apply primeOfFastLucas 1039 3 [2, 3, 173]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_173
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1049 : Nat.Prime 1049 := by
  apply primeOfFastLucas 1049 3 [2, 2, 2, 131]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_131
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1061 : Nat.Prime 1061 := by
  apply primeOfFastLucas 1061 2 [2, 2, 5, 53]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_53
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1087 : Nat.Prime 1087 := by
  apply primeOfFastLucas 1087 3 [2, 3, 181]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_181
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1129 : Nat.Prime 1129 := by
  apply primeOfFastLucas 1129 11 [2, 2, 2, 3, 47]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_47
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1153 : Nat.Prime 1153 := by
  apply primeOfFastLucas 1153 5 [2, 2, 2, 2, 2, 2, 2, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1171 : Nat.Prime 1171 := by
  apply primeOfFastLucas 1171 2 [2, 3, 3, 5, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1279 : Nat.Prime 1279 := by
  apply primeOfFastLucas 1279 3 [2, 3, 3, 71]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_71
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1409 : Nat.Prime 1409 := by
  apply primeOfFastLucas 1409 3 [2, 2, 2, 2, 2, 2, 2, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1429 : Nat.Prime 1429 := by
  apply primeOfFastLucas 1429 6 [2, 2, 3, 7, 17]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_17
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1439 : Nat.Prime 1439 := by
  apply primeOfFastLucas 1439 7 [2, 719]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_719
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1453 : Nat.Prime 1453 := by
  apply primeOfFastLucas 1453 2 [2, 2, 3, 11, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1481 : Nat.Prime 1481 := by
  apply primeOfFastLucas 1481 3 [2, 2, 2, 5, 37]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_37
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1553 : Nat.Prime 1553 := by
  apply primeOfFastLucas 1553 3 [2, 2, 2, 2, 97]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_97
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1621 : Nat.Prime 1621 := by
  apply primeOfFastLucas 1621 2 [2, 2, 3, 3, 3, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1709 : Nat.Prime 1709 := by
  apply primeOfFastLucas 1709 3 [2, 2, 7, 61]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_61
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1783 : Nat.Prime 1783 := by
  apply primeOfFastLucas 1783 10 [2, 3, 3, 3, 3, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1931 : Nat.Prime 1931 := by
  apply primeOfFastLucas 1931 2 [2, 5, 193]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_193
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1949 : Nat.Prime 1949 := by
  apply primeOfFastLucas 1949 2 [2, 2, 487]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_487
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2063 : Nat.Prime 2063 := by
  apply primeOfFastLucas 2063 5 [2, 1031]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_1031
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2081 : Nat.Prime 2081 := by
  apply primeOfFastLucas 2081 3 [2, 2, 2, 2, 2, 5, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2141 : Nat.Prime 2141 := by
  apply primeOfFastLucas 2141 2 [2, 2, 5, 107]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_107
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2161 : Nat.Prime 2161 := by
  apply primeOfFastLucas 2161 23 [2, 2, 2, 2, 3, 3, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2281 : Nat.Prime 2281 := by
  apply primeOfFastLucas 2281 7 [2, 2, 2, 3, 5, 19]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_19
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2339 : Nat.Prime 2339 := by
  apply primeOfFastLucas 2339 2 [2, 7, 167]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_167
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2341 : Nat.Prime 2341 := by
  apply primeOfFastLucas 2341 7 [2, 2, 3, 3, 5, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2399 : Nat.Prime 2399 := by
  apply primeOfFastLucas 2399 11 [2, 11, 109]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_109
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2729 : Nat.Prime 2729 := by
  apply primeOfFastLucas 2729 3 [2, 2, 2, 11, 31]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_31
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3019 : Nat.Prime 3019 := by
  apply primeOfFastLucas 3019 2 [2, 3, 503]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_503
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3251 : Nat.Prime 3251 := by
  apply primeOfFastLucas 3251 6 [2, 5, 5, 5, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_13
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3391 : Nat.Prime 3391 := by
  apply primeOfFastLucas 3391 3 [2, 3, 5, 113]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_113
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3463 : Nat.Prime 3463 := by
  apply primeOfFastLucas 3463 3 [2, 3, 577]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_577
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3517 : Nat.Prime 3517 := by
  apply primeOfFastLucas 3517 2 [2, 2, 3, 293]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_293
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3539 : Nat.Prime 3539 := by
  apply primeOfFastLucas 3539 2 [2, 29, 61]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_29
    · exact prime_cert_61
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3709 : Nat.Prime 3709 := by
  apply primeOfFastLucas 3709 2 [2, 2, 3, 3, 103]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_103
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3863 : Nat.Prime 3863 := by
  apply primeOfFastLucas 3863 5 [2, 1931]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_1931
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_4019 : Nat.Prime 4019 := by
  apply primeOfFastLucas 4019 2 [2, 7, 7, 41]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_41
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_4283 : Nat.Prime 4283 := by
  apply primeOfFastLucas 4283 2 [2, 2141]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2141
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_4327 : Nat.Prime 4327 := by
  apply primeOfFastLucas 4327 3 [2, 3, 7, 103]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_103
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_4583 : Nat.Prime 4583 := by
  apply primeOfFastLucas 4583 5 [2, 29, 79]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_29
    · exact prime_cert_79
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_4651 : Nat.Prime 4651 := by
  apply primeOfFastLucas 4651 3 [2, 3, 5, 5, 31]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_31
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_4679 : Nat.Prime 4679 := by
  apply primeOfFastLucas 4679 11 [2, 2339]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2339
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5107 : Nat.Prime 5107 := by
  apply primeOfFastLucas 5107 2 [2, 3, 23, 37]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_23
    · exact prime_cert_37
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5669 : Nat.Prime 5669 := by
  apply primeOfFastLucas 5669 3 [2, 2, 13, 109]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
    · exact prime_cert_109
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5717 : Nat.Prime 5717 := by
  apply primeOfFastLucas 5717 2 [2, 2, 1429]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_1429
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5813 : Nat.Prime 5813 := by
  apply primeOfFastLucas 5813 2 [2, 2, 1453]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_1453
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5839 : Nat.Prime 5839 := by
  apply primeOfFastLucas 5839 6 [2, 3, 7, 139]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_139
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5953 : Nat.Prime 5953 := by
  apply primeOfFastLucas 5953 7 [2, 2, 2, 2, 2, 2, 3, 31]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_31
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_6079 : Nat.Prime 6079 := by
  apply primeOfFastLucas 6079 17 [2, 3, 1013]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_1013
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_6373 : Nat.Prime 6373 := by
  apply primeOfFastLucas 6373 2 [2, 2, 3, 3, 3, 59]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_59
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_6397 : Nat.Prime 6397 := by
  apply primeOfFastLucas 6397 2 [2, 2, 3, 13, 41]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_13
    · exact prime_cert_41
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_7039 : Nat.Prime 7039 := by
  apply primeOfFastLucas 7039 3 [2, 3, 3, 17, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_17
    · exact prime_cert_23
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_8179 : Nat.Prime 8179 := by
  apply primeOfFastLucas 8179 2 [2, 3, 29, 47]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_29
    · exact prime_cert_47
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_8443 : Nat.Prime 8443 := by
  apply primeOfFastLucas 8443 2 [2, 3, 3, 7, 67]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_67
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_8761 : Nat.Prime 8761 := by
  apply primeOfFastLucas 8761 23 [2, 2, 2, 3, 5, 73]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_73
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_9421 : Nat.Prime 9421 := by
  apply primeOfFastLucas 9421 2 [2, 2, 3, 5, 157]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_157
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_10781 : Nat.Prime 10781 := by
  apply primeOfFastLucas 10781 10 [2, 2, 5, 7, 7, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_7
    · exact prime_cert_11
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_11579 : Nat.Prime 11579 := by
  apply primeOfFastLucas 11579 2 [2, 7, 827]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_827
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_12739 : Nat.Prime 12739 := by
  apply primeOfFastLucas 12739 2 [2, 3, 11, 193]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_11
    · exact prime_cert_193
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_12743 : Nat.Prime 12743 := by
  apply primeOfFastLucas 12743 5 [2, 23, 277]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_23
    · exact prime_cert_277
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_12791 : Nat.Prime 12791 := by
  apply primeOfFastLucas 12791 7 [2, 5, 1279]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_1279
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_13367 : Nat.Prime 13367 := by
  apply primeOfFastLucas 13367 5 [2, 41, 163]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_41
    · exact prime_cert_163
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_14251 : Nat.Prime 14251 := by
  apply primeOfFastLucas 14251 3 [2, 3, 5, 5, 5, 19]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_19
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_16649 : Nat.Prime 16649 := by
  apply primeOfFastLucas 16649 3 [2, 2, 2, 2081]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_2081
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_17497 : Nat.Prime 17497 := by
  apply primeOfFastLucas 17497 5 [2, 2, 2, 3, 3, 3, 3, 3, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_17659 : Nat.Prime 17659 := by
  apply primeOfFastLucas 17659 3 [2, 3, 3, 3, 3, 109]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_109
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_17791 : Nat.Prime 17791 := by
  apply primeOfFastLucas 17791 3 [2, 3, 5, 593]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_593
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_17921 : Nat.Prime 17921 := by
  apply primeOfFastLucas 17921 3 [2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_7
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_20981 : Nat.Prime 20981 := by
  apply primeOfFastLucas 20981 2 [2, 2, 5, 1049]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_1049
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_22073 : Nat.Prime 22073 := by
  apply primeOfFastLucas 22073 3 [2, 2, 2, 31, 89]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_31
    · exact prime_cert_89
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_23159 : Nat.Prime 23159 := by
  apply primeOfFastLucas 23159 11 [2, 11579]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11579
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_25583 : Nat.Prime 25583 := by
  apply primeOfFastLucas 25583 5 [2, 12791]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_12791
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_25889 : Nat.Prime 25889 := by
  apply primeOfFastLucas 25889 3 [2, 2, 2, 2, 2, 809]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_809
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_25903 : Nat.Prime 25903 := by
  apply primeOfFastLucas 25903 5 [2, 3, 3, 1439]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_1439
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_31397 : Nat.Prime 31397 := by
  apply primeOfFastLucas 31397 2 [2, 2, 47, 167]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_47
    · exact prime_cert_167
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_33073 : Nat.Prime 33073 := by
  apply primeOfFastLucas 33073 5 [2, 2, 2, 2, 3, 13, 53]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_13
    · exact prime_cert_53
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_33773 : Nat.Prime 33773 := by
  apply primeOfFastLucas 33773 2 [2, 2, 8443]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_8443
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_38069 : Nat.Prime 38069 := by
  apply primeOfFastLucas 38069 2 [2, 2, 31, 307]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_31
    · exact prime_cert_307
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_46591 : Nat.Prime 46591 := by
  apply primeOfFastLucas 46591 6 [2, 3, 5, 1553]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_1553
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_49123 : Nat.Prime 49123 := by
  apply primeOfFastLucas 49123 2 [2, 3, 3, 2729]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_2729
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_53639 : Nat.Prime 53639 := by
  apply primeOfFastLucas 53639 11 [2, 13, 2063]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
    · exact prime_cert_2063
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_68449 : Nat.Prime 68449 := by
  apply primeOfFastLucas 68449 7 [2, 2, 2, 2, 2, 3, 23, 31]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_23
    · exact prime_cert_31
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_71129 : Nat.Prime 71129 := by
  apply primeOfFastLucas 71129 3 [2, 2, 2, 17, 523]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_17
    · exact prime_cert_523
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_79367 : Nat.Prime 79367 := by
  apply primeOfFastLucas 79367 5 [2, 7, 5669]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_5669
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_93059 : Nat.Prime 93059 := by
  apply primeOfFastLucas 93059 2 [2, 7, 17, 17, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_17
    · exact prime_cert_23
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_106019 : Nat.Prime 106019 := by
  apply primeOfFastLucas 106019 2 [2, 11, 61, 79]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_61
    · exact prime_cert_79
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_118189 : Nat.Prime 118189 := by
  apply primeOfFastLucas 118189 13 [2, 2, 3, 3, 7, 7, 67]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_67
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_130517 : Nat.Prime 130517 := by
  apply primeOfFastLucas 130517 2 [2, 2, 67, 487]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_67
    · exact prime_cert_487
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_147517 : Nat.Prime 147517 := by
  apply primeOfFastLucas 147517 2 [2, 2, 3, 19, 647]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_19
    · exact prime_cert_647
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_173741 : Nat.Prime 173741 := by
  apply primeOfFastLucas 173741 3 [2, 2, 5, 7, 17, 73]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_7
    · exact prime_cert_17
    · exact prime_cert_73
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_192743 : Nat.Prime 192743 := by
  apply primeOfFastLucas 192743 5 [2, 11, 8761]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_8761
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_194867 : Nat.Prime 194867 := by
  apply primeOfFastLucas 194867 5 [2, 7, 31, 449]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_31
    · exact prime_cert_449
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_241271 : Nat.Prime 241271 := by
  apply primeOfFastLucas 241271 7 [2, 5, 23, 1049]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_23
    · exact prime_cert_1049
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_273797 : Nat.Prime 273797 := by
  apply primeOfFastLucas 273797 2 [2, 2, 68449]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_68449
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_302567 : Nat.Prime 302567 := by
  apply primeOfFastLucas 302567 5 [2, 11, 17, 809]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_17
    · exact prime_cert_809
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_331319 : Nat.Prime 331319 := by
  apply primeOfFastLucas 331319 7 [2, 13, 12743]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
    · exact prime_cert_12743
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_388499 : Nat.Prime 388499 := by
  apply primeOfFastLucas 388499 2 [2, 11, 17659]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_17659
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_449699 : Nat.Prime 449699 := by
  apply primeOfFastLucas 449699 2 [2, 37, 59, 103]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_37
    · exact prime_cert_59
    · exact prime_cert_103
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_458663 : Nat.Prime 458663 := by
  apply primeOfFastLucas 458663 5 [2, 53, 4327]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_53
    · exact prime_cert_4327
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_502807 : Nat.Prime 502807 := by
  apply primeOfFastLucas 502807 3 [2, 3, 47, 1783]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_47
    · exact prime_cert_1783
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_761381 : Nat.Prime 761381 := by
  apply primeOfFastLucas 761381 2 [2, 2, 5, 38069]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_38069
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_810553 : Nat.Prime 810553 := by
  apply primeOfFastLucas 810553 10 [2, 2, 2, 3, 33773]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_33773
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_862481 : Nat.Prime 862481 := by
  apply primeOfFastLucas 862481 3 [2, 2, 2, 2, 5, 10781]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_10781
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_917327 : Nat.Prime 917327 := by
  apply primeOfFastLucas 917327 5 [2, 458663]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_458663
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_938953 : Nat.Prime 938953 := by
  apply primeOfFastLucas 938953 10 [2, 2, 2, 3, 3, 3, 3, 3, 3, 7, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_23
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1331921 : Nat.Prime 1331921 := by
  apply primeOfFastLucas 1331921 3 [2, 2, 2, 2, 5, 16649]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_16649
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1755527 : Nat.Prime 1755527 := by
  apply primeOfFastLucas 1755527 5 [2, 151, 5813]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_151
    · exact prime_cert_5813
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1815403 : Nat.Prime 1815403 := by
  apply primeOfFastLucas 1815403 5 [2, 3, 302567]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_302567
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2062381 : Nat.Prime 2062381 := by
  apply primeOfFastLucas 2062381 2 [2, 2, 3, 5, 37, 929]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_37
    · exact prime_cert_929
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2484863 : Nat.Prime 2484863 := by
  apply primeOfFastLucas 2484863 5 [2, 1061, 1171]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_1061
    · exact prime_cert_1171
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2675557 : Nat.Prime 2675557 := by
  apply primeOfFastLucas 2675557 2 [2, 2, 3, 3, 13, 5717]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_13
    · exact prime_cert_5717
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2992711 : Nat.Prime 2992711 := by
  apply primeOfFastLucas 2992711 3 [2, 3, 5, 7, 14251]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_7
    · exact prime_cert_14251
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3147049 : Nat.Prime 3147049 := by
  apply primeOfFastLucas 3147049 19 [2, 2, 2, 3, 3, 109, 401]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_109
    · exact prime_cert_401
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3175009 : Nat.Prime 3175009 := by
  apply primeOfFastLucas 3175009 7 [2, 2, 2, 2, 2, 3, 33073]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_33073
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3411949 : Nat.Prime 3411949 := by
  apply primeOfFastLucas 3411949 2 [2, 2, 3, 331, 859]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_331
    · exact prime_cert_859
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_4226527 : Nat.Prime 4226527 := by
  apply primeOfFastLucas 4226527 5 [2, 3, 3, 3, 23, 41, 83]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_23
    · exact prime_cert_41
    · exact prime_cert_83
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_4786213 : Nat.Prime 4786213 := by
  apply primeOfFastLucas 4786213 2 [2, 2, 3, 67, 5953]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_67
    · exact prime_cert_5953
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5088913 : Nat.Prime 5088913 := by
  apply primeOfFastLucas 5088913 13 [2, 2, 2, 2, 3, 106019]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_106019
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_5782291 : Nat.Prime 5782291 := by
  apply primeOfFastLucas 5782291 2 [2, 3, 5, 192743]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_192743
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_6372139 : Nat.Prime 6372139 := by
  apply primeOfFastLucas 6372139 2 [2, 3, 41, 25903]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_41
    · exact prime_cert_25903
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_11123771 : Nat.Prime 11123771 := by
  apply primeOfFastLucas 11123771 2 [2, 5, 7, 367, 433]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_7
    · exact prime_cert_367
    · exact prime_cert_433
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_14909179 : Nat.Prime 14909179 := by
  apply primeOfFastLucas 14909179 2 [2, 3, 2484863]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_2484863
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_15748121 : Nat.Prime 15748121 := by
  apply primeOfFastLucas 15748121 3 [2, 2, 2, 5, 17, 23159]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_17
    · exact prime_cert_23159
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_28949093 : Nat.Prime 28949093 := by
  apply primeOfFastLucas 28949093 2 [2, 2, 67, 109, 991]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_67
    · exact prime_cert_109
    · exact prime_cert_991
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_31219729 : Nat.Prime 31219729 := by
  apply primeOfFastLucas 31219729 11 [2, 2, 2, 2, 3, 31, 20981]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_31
    · exact prime_cert_20981
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_31636373 : Nat.Prime 31636373 := by
  apply primeOfFastLucas 31636373 2 [2, 2, 967, 8179]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_967
    · exact prime_cert_8179
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_36802267 : Nat.Prime 36802267 := by
  apply primeOfFastLucas 36802267 5 [2, 3, 1009, 6079]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_1009
    · exact prime_cert_6079
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_92745739 : Nat.Prime 92745739 := by
  apply primeOfFastLucas 92745739 2 [2, 3, 3, 31, 71, 2341]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_31
    · exact prime_cert_71
    · exact prime_cert_2341
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_496501723 : Nat.Prime 496501723 := by
  apply primeOfFastLucas 496501723 2 [2, 3, 3, 71, 388499]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_71
    · exact prime_cert_388499
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_745292533 : Nat.Prime 745292533 := by
  apply primeOfFastLucas 745292533 5 [2, 2, 3, 2399, 25889]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_2399
    · exact prime_cert_25889
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_835996339 : Nat.Prime 835996339 := by
  apply primeOfFastLucas 835996339 3 [2, 3, 3, 61, 761381]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_61
    · exact prime_cert_761381
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1034726207 : Nat.Prime 1034726207 := by
  apply primeOfFastLucas 1034726207 5 [2, 19, 29, 938953]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_19
    · exact prime_cert_29
    · exact prime_cert_938953
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1130063089 : Nat.Prime 1130063089 := by
  apply primeOfFastLucas 1130063089 17 [2, 2, 2, 2, 3, 7, 7, 11, 31, 1409]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_11
    · exact prime_cert_31
    · exact prime_cert_1409
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2084656339 : Nat.Prime 2084656339 := by
  apply primeOfFastLucas 2084656339 3 [2, 3, 3, 3, 3, 503, 25583]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_503
    · exact prime_cert_25583
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2567746039 : Nat.Prime 2567746039 := by
  apply primeOfFastLucas 2567746039 12 [2, 3, 11, 13, 2992711]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_11
    · exact prime_cert_13
    · exact prime_cert_2992711
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3610337981 : Nat.Prime 3610337981 := by
  apply primeOfFastLucas 3610337981 2 [2, 2, 5, 1039, 173741]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_1039
    · exact prime_cert_173741
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_8000145211 : Nat.Prime 8000145211 := by
  apply primeOfFastLucas 8000145211 7 [2, 3, 5, 593, 449699]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_593
    · exact prime_cert_449699
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_22815088913 : Nat.Prime 22815088913 := by
  apply primeOfFastLucas 22815088913 5 [2, 2, 2, 2, 7, 11, 199, 93059]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
    · exact prime_cert_11
    · exact prime_cert_199
    · exact prime_cert_93059
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_43011938251 : Nat.Prime 43011938251 := by
  apply primeOfFastLucas 43011938251 2 [2, 3, 3, 3, 5, 5, 5, 6372139]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_6372139
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_162420596027 : Nat.Prime 162420596027 := by
  apply primeOfFastLucas 162420596027 2 [2, 13, 419, 14909179]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
    · exact prime_cert_419
    · exact prime_cert_14909179
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_472551614939 : Nat.Prime 472551614939 := by
  apply primeOfFastLucas 472551614939 2 [2, 13, 13, 1621, 862481]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
    · exact prime_cert_1621
    · exact prime_cert_862481
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_655857429041 : Nat.Prime 655857429041 := by
  apply primeOfFastLucas 655857429041 3 [2, 2, 2, 2, 5, 11, 745292533]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
    · exact prime_cert_11
    · exact prime_cert_745292533
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1562918674957 : Nat.Prime 1562918674957 := by
  apply primeOfFastLucas 1562918674957 2 [2, 2, 3, 3539, 36802267]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_3539
    · exact prime_cert_36802267
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1832651281459 : Nat.Prime 1832651281459 := by
  apply primeOfFastLucas 1832651281459 2 [2, 3, 3, 3517, 28949093]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_3517
    · exact prime_cert_28949093
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2952795526741 : Nat.Prime 2952795526741 := by
  apply primeOfFastLucas 2952795526741 2 [2, 2, 3, 3, 5, 137, 157, 163, 4679]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
    · exact prime_cert_137
    · exact prime_cert_157
    · exact prime_cert_163
    · exact prime_cert_4679
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3314192745739 : Nat.Prime 3314192745739 := by
  apply primeOfFastLucas 3314192745739 3 [2, 3, 7, 313, 1709, 147517]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_313
    · exact prime_cert_1709
    · exact prime_cert_147517
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_8496358995643 : Nat.Prime 8496358995643 := by
  apply primeOfFastLucas 8496358995643 2 [2, 3, 7, 23, 2081, 4226527]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_23
    · exact prime_cert_2081
    · exact prime_cert_4226527
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_54898161457127 : Nat.Prime 54898161457127 := by
  apply primeOfFastLucas 54898161457127 5 [2, 13, 13, 162420596027]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
    · exact prime_cert_162420596027
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1051653891994613 : Nat.Prime 1051653891994613 := by
  apply primeOfFastLucas 1051653891994613 2 [2, 2, 89, 9421, 17497, 17921]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_89
    · exact prime_cert_9421
    · exact prime_cert_17497
    · exact prime_cert_17921
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1591356884791277 : Nat.Prime 1591356884791277 := by
  apply primeOfFastLucas 1591356884791277 2 [2, 2, 223, 223, 8000145211]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_223
    · exact prime_cert_8000145211
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_2688237874641409 : Nat.Prime 2688237874641409 := by
  apply primeOfFastLucas 2688237874641409 7 [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 101, 983, 3019, 5839]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_101
    · exact prime_cert_983
    · exact prime_cert_3019
    · exact prime_cert_5839
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_8308475676071413 : Nat.Prime 8308475676071413 := by
  apply primeOfFastLucas 8308475676071413 5 [2, 2, 3, 443, 1562918674957]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_443
    · exact prime_cert_1562918674957
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_11251223678242069 : Nat.Prime 11251223678242069 := by
  apply primeOfFastLucas 11251223678242069 2 [2, 2, 3, 103, 773, 3709, 3175009]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_103
    · exact prime_cert_773
    · exact prime_cert_3709
    · exact prime_cert_3175009
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3318308475676071413 : Nat.Prime 3318308475676071413 := by
  apply primeOfFastLucas 3318308475676071413 2 [2, 2, 1755527, 472551614939]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_1755527
    · exact prime_cert_472551614939
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_3331113965338635107 : Nat.Prime 3331113965338635107 := by
  apply primeOfFastLucas 3331113965338635107 2 [2, 487, 1331921, 2567746039]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_487
    · exact prime_cert_1331921
    · exact prime_cert_2567746039
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_1540447897839221197819 : Nat.Prime 1540447897839221197819 := by
  apply primeOfFastLucas 1540447897839221197819 2 [2, 3, 3, 19, 4283, 1051653891994613]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_19
    · exact prime_cert_4283
    · exact prime_cert_1051653891994613
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel
    · decide +kernel

set_option maxRecDepth 8192 in
theorem prime_cert_6161791591356884791277 : Nat.Prime 6161791591356884791277 := by
  apply primeOfFastLucas 6161791591356884791277 2 [2, 2, 1540447897839221197819]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_1540447897839221197819
  · decide +kernel
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · decide +kernel
    · decide +kernel



/- Verified factorization and splicing lemmas for all starts 2 through 48. -/


open OeisA37274

set_option maxRecDepth 8192 in
private theorem fac_cert (n : ℕ) (f : List ℕ) (hprod : f.prod = n)
    (hprime : ∀ p ∈ f, p.Prime) (hsorted : f.SortedLE) :
    n.primeFactorsList = f := by
  exact (Nat.primeFactorsList_unique hprod hprime).symm.eq_of_sortedLE
    (Nat.primeFactorsList_sorted n) hsorted

set_option maxRecDepth 8192 in
private theorem splice_cert (n r : ℕ) (f : List ℕ) (hprod : f.prod = n)
    (hprime : ∀ p ∈ f, p.Prime) (hsorted : f.SortedLE)
    (hsplice : f.foldl decimalAppend 0 = r) :
    primeFactorSplice n = r := by
  unfold primeFactorSplice
  rw [fac_cert n f hprod hprime hsorted]
  exact hsplice

set_option maxRecDepth 8192 in
private theorem splice_4 : primeFactorSplice 4 = 22 := by
  apply splice_cert 4 22 [2, 2]
  · norm_num
  · intro q hq
    simp at hq
    rw [hq]
    exact prime_cert_2
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_6 : primeFactorSplice 6 = 23 := by
  apply splice_cert 6 23 [2, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_8 : primeFactorSplice 8 = 222 := by
  apply splice_cert 8 222 [2, 2, 2]
  · norm_num
  · intro q hq
    simp at hq
    rw [hq]
    exact prime_cert_2
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_9 : primeFactorSplice 9 = 33 := by
  apply splice_cert 9 33 [3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rw [hq]
    exact prime_cert_3
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_10 : primeFactorSplice 10 = 25 := by
  apply splice_cert 10 25 [2, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_12 : primeFactorSplice 12 = 223 := by
  apply splice_cert 12 223 [2, 2, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_14 : primeFactorSplice 14 = 27 := by
  apply splice_cert 14 27 [2, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_15 : primeFactorSplice 15 = 35 := by
  apply splice_cert 15 35 [3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_16 : primeFactorSplice 16 = 2222 := by
  apply splice_cert 16 2222 [2, 2, 2, 2]
  · norm_num
  · intro q hq
    simp at hq
    rw [hq]
    exact prime_cert_2
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_18 : primeFactorSplice 18 = 233 := by
  apply splice_cert 18 233 [2, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_20 : primeFactorSplice 20 = 225 := by
  apply splice_cert 20 225 [2, 2, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_21 : primeFactorSplice 21 = 37 := by
  apply splice_cert 21 37 [3, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_7
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_22 : primeFactorSplice 22 = 211 := by
  apply splice_cert 22 211 [2, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_24 : primeFactorSplice 24 = 2223 := by
  apply splice_cert 24 2223 [2, 2, 2, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_25 : primeFactorSplice 25 = 55 := by
  apply splice_cert 25 55 [5, 5]
  · norm_num
  · intro q hq
    simp at hq
    rw [hq]
    exact prime_cert_5
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_26 : primeFactorSplice 26 = 213 := by
  apply splice_cert 26 213 [2, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_13
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_27 : primeFactorSplice 27 = 333 := by
  apply splice_cert 27 333 [3, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rw [hq]
    exact prime_cert_3
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_28 : primeFactorSplice 28 = 227 := by
  apply splice_cert 28 227 [2, 2, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_7
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_30 : primeFactorSplice 30 = 235 := by
  apply splice_cert 30 235 [2, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_32 : primeFactorSplice 32 = 22222 := by
  apply splice_cert 32 22222 [2, 2, 2, 2, 2]
  · norm_num
  · intro q hq
    simp at hq
    rw [hq]
    exact prime_cert_2
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_33 : primeFactorSplice 33 = 311 := by
  apply splice_cert 33 311 [3, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_11
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_34 : primeFactorSplice 34 = 217 := by
  apply splice_cert 34 217 [2, 17]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_17
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_35 : primeFactorSplice 35 = 57 := by
  apply splice_cert 35 57 [5, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_5
    · exact prime_cert_7
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_36 : primeFactorSplice 36 = 2233 := by
  apply splice_cert 36 2233 [2, 2, 3, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_38 : primeFactorSplice 38 = 219 := by
  apply splice_cert 38 219 [2, 19]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_19
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_39 : primeFactorSplice 39 = 313 := by
  apply splice_cert 39 313 [3, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_13
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_40 : primeFactorSplice 40 = 2225 := by
  apply splice_cert 40 2225 [2, 2, 2, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_5
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_42 : primeFactorSplice 42 = 237 := by
  apply splice_cert 42 237 [2, 3, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_7
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_44 : primeFactorSplice 44 = 2211 := by
  apply splice_cert 44 2211 [2, 2, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_45 : primeFactorSplice 45 = 335 := by
  apply splice_cert 45 335 [3, 3, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_46 : primeFactorSplice 46 = 223 := by
  apply splice_cert 46 223 [2, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_23
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_48 : primeFactorSplice 48 = 22223 := by
  apply splice_cert 48 22223 [2, 2, 2, 2, 3]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_55 : primeFactorSplice 55 = 511 := by
  apply splice_cert 55 511 [5, 11]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_5
    · exact prime_cert_11
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_57 : primeFactorSplice 57 = 319 := by
  apply splice_cert 57 319 [3, 19]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_19
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_213 : primeFactorSplice 213 = 371 := by
  apply splice_cert 213 371 [3, 71]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_71
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_217 : primeFactorSplice 217 = 731 := by
  apply splice_cert 217 731 [7, 31]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_7
    · exact prime_cert_31
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_219 : primeFactorSplice 219 = 373 := by
  apply splice_cert 219 373 [3, 73]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_73
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_222 : primeFactorSplice 222 = 2337 := by
  apply splice_cert 222 2337 [2, 3, 37]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_3
    · exact prime_cert_37
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_225 : primeFactorSplice 225 = 3355 := by
  apply splice_cert 225 3355 [3, 3, 5, 5]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_5
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_235 : primeFactorSplice 235 = 547 := by
  apply splice_cert 235 547 [5, 47]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_5
    · exact prime_cert_47
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_237 : primeFactorSplice 237 = 379 := by
  apply splice_cert 237 379 [3, 79]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_79
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_319 : primeFactorSplice 319 = 1129 := by
  apply splice_cert 319 1129 [11, 29]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_11
    · exact prime_cert_29
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_333 : primeFactorSplice 333 = 3337 := by
  apply splice_cert 333 3337 [3, 3, 37]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_37
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_335 : primeFactorSplice 335 = 567 := by
  apply splice_cert 335 567 [5, 67]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_5
    · exact prime_cert_67
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_371 : primeFactorSplice 371 = 753 := by
  apply splice_cert 371 753 [7, 53]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_7
    · exact prime_cert_53
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_511 : primeFactorSplice 511 = 773 := by
  apply splice_cert 511 773 [7, 73]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_7
    · exact prime_cert_73
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_567 : primeFactorSplice 567 = 33337 := by
  apply splice_cert 567 33337 [3, 3, 3, 3, 7]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_7
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_731 : primeFactorSplice 731 = 1743 := by
  apply splice_cert 731 1743 [17, 43]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_17
    · exact prime_cert_43
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_753 : primeFactorSplice 753 = 3251 := by
  apply splice_cert 753 3251 [3, 251]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_251
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_1743 : primeFactorSplice 1743 = 3783 := by
  apply splice_cert 1743 3783 [3, 7, 83]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_83
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_2211 : primeFactorSplice 2211 = 31167 := by
  apply splice_cert 2211 31167 [3, 11, 67]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_11
    · exact prime_cert_67
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_2222 : primeFactorSplice 2222 = 211101 := by
  apply splice_cert 2222 211101 [2, 11, 101]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_11
    · exact prime_cert_101
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_2223 : primeFactorSplice 2223 = 331319 := by
  apply splice_cert 2223 331319 [3, 3, 13, 19]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_13
    · exact prime_cert_19
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_2225 : primeFactorSplice 2225 = 5589 := by
  apply splice_cert 2225 5589 [5, 5, 89]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_5
    · exact prime_cert_89
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_2233 : primeFactorSplice 2233 = 71129 := by
  apply splice_cert 2233 71129 [7, 11, 29]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_7
    · exact prime_cert_11
    · exact prime_cert_29
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_2337 : primeFactorSplice 2337 = 31941 := by
  apply splice_cert 2337 31941 [3, 19, 41]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_19
    · exact prime_cert_41
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3337 : primeFactorSplice 3337 = 4771 := by
  apply splice_cert 3337 4771 [47, 71]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_47
    · exact prime_cert_71
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3355 : primeFactorSplice 3355 = 51161 := by
  apply splice_cert 3355 51161 [5, 11, 61]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_5
    · exact prime_cert_11
    · exact prime_cert_61
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3783 : primeFactorSplice 3783 = 31397 := by
  apply splice_cert 3783 31397 [3, 13, 97]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_13
    · exact prime_cert_97
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_4771 : primeFactorSplice 4771 = 13367 := by
  apply splice_cert 4771 13367 [13, 367]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_13
    · exact prime_cert_367
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_5589 : primeFactorSplice 5589 = 3333323 := by
  apply splice_cert 5589 3333323 [3, 3, 3, 3, 3, 23]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_23
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_22222 : primeFactorSplice 22222 = 241271 := by
  apply splice_cert 22222 241271 [2, 41, 271]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_2
    · exact prime_cert_41
    · exact prime_cert_271
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_22223 : primeFactorSplice 22223 = 71313 := by
  apply splice_cert 22223 71313 [71, 313]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_71
    · exact prime_cert_313
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_31167 : primeFactorSplice 31167 = 333463 := by
  apply splice_cert 31167 333463 [3, 3, 3463]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_3463
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_31941 : primeFactorSplice 31941 = 33371313 := by
  apply splice_cert 31941 33371313 [3, 3, 3, 7, 13, 13]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_13
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_33337 : primeFactorSplice 33337 = 173753 := by
  apply splice_cert 33337 173753 [17, 37, 53]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_17
    · exact prime_cert_37
    · exact prime_cert_53
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_51161 : primeFactorSplice 51161 = 114651 := by
  apply splice_cert 51161 114651 [11, 4651]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_11
    · exact prime_cert_4651
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_71313 : primeFactorSplice 71313 = 3112161 := by
  apply splice_cert 71313 3112161 [3, 11, 2161]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_11
    · exact prime_cert_2161
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_114651 : primeFactorSplice 114651 = 3312739 := by
  apply splice_cert 114651 3312739 [3, 3, 12739]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_12739
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_173753 : primeFactorSplice 173753 = 239727 := by
  apply splice_cert 173753 239727 [239, 727]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_239
    · exact prime_cert_727
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_211101 : primeFactorSplice 211101 = 3116397 := by
  apply splice_cert 211101 3116397 [3, 11, 6397]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_11
    · exact prime_cert_6397
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_239727 : primeFactorSplice 239727 = 3411949 := by
  apply splice_cert 239727 3411949 [3, 41, 1949]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_41
    · exact prime_cert_1949
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_333463 : primeFactorSplice 333463 = 13113227 := by
  apply splice_cert 333463 13113227 [13, 113, 227]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_13
    · exact prime_cert_113
    · exact prime_cert_227
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3112161 : primeFactorSplice 3112161 = 313199401 := by
  apply splice_cert 3112161 313199401 [3, 13, 199, 401]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_13
    · exact prime_cert_199
    · exact prime_cert_401
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3116397 : primeFactorSplice 3116397 = 31636373 := by
  apply splice_cert 3116397 31636373 [3, 163, 6373]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_163
    · exact prime_cert_6373
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3312739 : primeFactorSplice 3312739 = 17194867 := by
  apply splice_cert 3312739 17194867 [17, 194867]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_17
    · exact prime_cert_194867
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3333323 : primeFactorSplice 3333323 = 77591153 := by
  apply splice_cert 3333323 77591153 [7, 7, 59, 1153]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_7
    · exact prime_cert_59
    · exact prime_cert_1153
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_13113227 : primeFactorSplice 13113227 = 173229331 := by
  apply splice_cert 13113227 173229331 [173, 229, 331]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_173
    · exact prime_cert_229
    · exact prime_cert_331
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_17194867 : primeFactorSplice 17194867 = 194122073 := by
  apply splice_cert 17194867 194122073 [19, 41, 22073]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_19
    · exact prime_cert_41
    · exact prime_cert_22073
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_33371313 : primeFactorSplice 33371313 = 311123771 := by
  apply splice_cert 33371313 311123771 [3, 11123771]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_11123771
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_77591153 : primeFactorSplice 77591153 = 292675557 := by
  apply splice_cert 77591153 292675557 [29, 2675557]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_29
    · exact prime_cert_2675557
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_173229331 : primeFactorSplice 173229331 = 1115748121 := by
  apply splice_cert 173229331 1115748121 [11, 15748121]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_11
    · exact prime_cert_15748121
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_194122073 : primeFactorSplice 194122073 = 709273797 := by
  apply splice_cert 194122073 709273797 [709, 273797]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_709
    · exact prime_cert_273797
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_292675557 : primeFactorSplice 292675557 = 3313147049 := by
  apply splice_cert 292675557 3313147049 [3, 31, 3147049]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_31
    · exact prime_cert_3147049
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_311123771 : primeFactorSplice 311123771 = 7149317941 := by
  apply splice_cert 311123771 7149317941 [7, 149, 317, 941]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_7
    · exact prime_cert_149
    · exact prime_cert_317
    · exact prime_cert_941
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_313199401 : primeFactorSplice 313199401 = 19431093517 := by
  apply splice_cert 313199401 19431093517 [19, 43, 109, 3517]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_19
    · exact prime_cert_43
    · exact prime_cert_109
    · exact prime_cert_3517
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_709273797 : primeFactorSplice 709273797 = 39713717791 := by
  apply splice_cert 709273797 39713717791 [3, 97, 137, 17791]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_97
    · exact prime_cert_137
    · exact prime_cert_17791
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_1115748121 : primeFactorSplice 1115748121 = 5412062381 := by
  apply splice_cert 1115748121 5412062381 [541, 2062381]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_541
    · exact prime_cert_2062381
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3313147049 : primeFactorSplice 3313147049 = 80910194019 := by
  apply splice_cert 3313147049 80910194019 [809, 1019, 4019]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_809
    · exact prime_cert_1019
    · exact prime_cert_4019
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_5412062381 : primeFactorSplice 5412062381 = 11607810553 := by
  apply splice_cert 5412062381 11607810553 [11, 607, 810553]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_11
    · exact prime_cert_607
    · exact prime_cert_810553
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_7149317941 : primeFactorSplice 7149317941 = 22931219729 := by
  apply splice_cert 7149317941 22931219729 [229, 31219729]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_229
    · exact prime_cert_31219729
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_11607810553 : primeFactorSplice 11607810553 = 22815088913 := by
  apply splice_cert 11607810553 22815088913 [2281, 5088913]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_2281
    · exact prime_cert_5088913
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_19431093517 : primeFactorSplice 19431093517 = 11171098771087 := by
  apply splice_cert 19431093517 11171098771087 [11, 17, 109, 877, 1087]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_11
    · exact prime_cert_17
    · exact prime_cert_109
    · exact prime_cert_877
    · exact prime_cert_1087
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_22931219729 : primeFactorSplice 22931219729 = 112084656339 := by
  apply splice_cert 22931219729 112084656339 [11, 2084656339]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_11
    · exact prime_cert_2084656339
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_39713717791 : primeFactorSplice 39713717791 = 113610337981 := by
  apply splice_cert 39713717791 113610337981 [11, 3610337981]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_11
    · exact prime_cert_3610337981
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_80910194019 : primeFactorSplice 80910194019 = 353639502807 := by
  apply splice_cert 80910194019 353639502807 [3, 53639, 502807]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_53639
    · exact prime_cert_502807
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_112084656339 : primeFactorSplice 112084656339 = 3347911118189 := by
  apply splice_cert 112084656339 3347911118189 [3, 347, 911, 118189]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_347
    · exact prime_cert_911
    · exact prime_cert_118189
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_113610337981 : primeFactorSplice 113610337981 = 733914786213 := by
  apply splice_cert 113610337981 733914786213 [7, 3391, 4786213]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_7
    · exact prime_cert_3391
    · exact prime_cert_4786213
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_353639502807 : primeFactorSplice 353639502807 = 3314192745739 := by
  apply splice_cert 353639502807 3314192745739 [3, 31, 41, 92745739]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_31
    · exact prime_cert_41
    · exact prime_cert_92745739
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_733914786213 : primeFactorSplice 733914786213 = 3333723311815403 := by
  apply splice_cert 733914786213 3333723311815403 [3, 3, 3, 3, 7, 23, 31, 1815403]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_23
    · exact prime_cert_31
    · exact prime_cert_1815403
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3347911118189 : primeFactorSplice 3347911118189 = 11613496501723 := by
  apply splice_cert 3347911118189 11613496501723 [11, 613, 496501723]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_11
    · exact prime_cert_613
    · exact prime_cert_496501723
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_11171098771087 : primeFactorSplice 11171098771087 = 231481703946591 := by
  apply splice_cert 11171098771087 231481703946591 [23, 1481, 7039, 46591]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_23
    · exact prime_cert_1481
    · exact prime_cert_7039
    · exact prime_cert_46591
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_11613496501723 : primeFactorSplice 11613496501723 = 97130517917327 := by
  apply splice_cert 11613496501723 97130517917327 [97, 130517, 917327]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_97
    · exact prime_cert_130517
    · exact prime_cert_917327
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_97130517917327 : primeFactorSplice 97130517917327 = 531832651281459 := by
  apply splice_cert 97130517917327 531832651281459 [53, 1832651281459]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_53
    · exact prime_cert_1832651281459
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_231481703946591 : primeFactorSplice 231481703946591 = 33753671034726207 := by
  apply splice_cert 231481703946591 33753671034726207 [3, 3, 7, 53, 67, 1034726207]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_7
    · exact prime_cert_53
    · exact prime_cert_67
    · exact prime_cert_1034726207
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_531832651281459 : primeFactorSplice 531832651281459 = 3331113965338635107 := by
  apply splice_cert 531832651281459 3331113965338635107 [3, 3, 3, 11, 139, 653, 3863, 5107]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_11
    · exact prime_cert_139
    · exact prime_cert_653
    · exact prime_cert_3863
    · exact prime_cert_5107
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_3333723311815403 : primeFactorSplice 3333723311815403 = 131723655857429041 := by
  apply splice_cert 3333723311815403 131723655857429041 [13, 17, 23, 655857429041]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact prime_cert_13
    · exact prime_cert_17
    · exact prime_cert_23
    · exact prime_cert_655857429041
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_33753671034726207 : primeFactorSplice 33753671034726207 = 311251223678242069 := by
  apply splice_cert 33753671034726207 311251223678242069 [3, 11251223678242069]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_11251223678242069
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_131723655857429041 : primeFactorSplice 131723655857429041 = 772688237874641409 := by
  apply splice_cert 131723655857429041 772688237874641409 [7, 7, 2688237874641409]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_7
    · exact prime_cert_2688237874641409
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_311251223678242069 : primeFactorSplice 311251223678242069 = 2345832952795526741 := by
  apply splice_cert 311251223678242069 2345832952795526741 [23, 4583, 2952795526741]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_23
    · exact prime_cert_4583
    · exact prime_cert_2952795526741
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_772688237874641409 : primeFactorSplice 772688237874641409 = 3318308475676071413 := by
  apply splice_cert 772688237874641409 3318308475676071413 [3, 31, 8308475676071413]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_3
    · exact prime_cert_31
    · exact prime_cert_8308475676071413
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_2345832952795526741 : primeFactorSplice 2345832952795526741 = 35957822911130063089 := by
  apply splice_cert 2345832952795526741 35957822911130063089 [359, 5782291, 1130063089]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_359
    · exact prime_cert_5782291
    · exact prime_cert_1130063089
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_35957822911130063089 : primeFactorSplice 35957822911130063089 = 83599633943011938251 := by
  apply splice_cert 35957822911130063089 83599633943011938251 [835996339, 43011938251]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl
    · exact prime_cert_835996339
    · exact prime_cert_43011938251
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_83599633943011938251 : primeFactorSplice 83599633943011938251 = 314912354898161457127 := by
  apply splice_cert 83599633943011938251 314912354898161457127 [31, 49123, 54898161457127]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_31
    · exact prime_cert_49123
    · exact prime_cert_54898161457127
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_314912354898161457127 : primeFactorSplice 314912354898161457127 = 467793678496358995643 := by
  apply splice_cert 314912354898161457127 467793678496358995643 [467, 79367, 8496358995643]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_467
    · exact prime_cert_79367
    · exact prime_cert_8496358995643
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem splice_467793678496358995643 : primeFactorSplice 467793678496358995643 = 6161791591356884791277 := by
  apply splice_cert 467793678496358995643 6161791591356884791277 [61, 61, 79, 1591356884791277]
  · norm_num
  · intro q hq
    simp at hq
    rcases hq with rfl | rfl | rfl
    · exact prime_cert_61
    · exact prime_cert_79
    · exact prime_cert_1591356884791277
  · decide +kernel
  · norm_num [decimalAppend, decimalDigitCount]

set_option maxRecDepth 8192 in
private theorem home_2 : ReachesPrime 2 := by
  exact ⟨0, prime_cert_2⟩

set_option maxRecDepth 8192 in
private theorem home_3 : ReachesPrime 3 := by
  exact ⟨0, prime_cert_3⟩

set_option maxRecDepth 8192 in
private theorem home_4 : ReachesPrime 4 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_4, splice_22]
  exact prime_cert_211

set_option maxRecDepth 8192 in
private theorem home_5 : ReachesPrime 5 := by
  exact ⟨0, prime_cert_5⟩

set_option maxRecDepth 8192 in
private theorem home_6 : ReachesPrime 6 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_6]
  exact prime_cert_23

set_option maxRecDepth 8192 in
private theorem home_7 : ReachesPrime 7 := by
  exact ⟨0, prime_cert_7⟩

set_option maxRecDepth 8192 in
private theorem home_8 : ReachesPrime 8 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_8, splice_222, splice_2337, splice_31941, splice_33371313, splice_311123771, splice_7149317941, splice_22931219729, splice_112084656339, splice_3347911118189, splice_11613496501723, splice_97130517917327, splice_531832651281459]
  exact prime_cert_3331113965338635107

set_option maxRecDepth 8192 in
private theorem home_9 : ReachesPrime 9 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_9, splice_33]
  exact prime_cert_311

set_option maxRecDepth 8192 in
private theorem home_10 : ReachesPrime 10 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_10, splice_25, splice_55, splice_511]
  exact prime_cert_773

set_option maxRecDepth 8192 in
private theorem home_11 : ReachesPrime 11 := by
  exact ⟨0, prime_cert_11⟩

set_option maxRecDepth 8192 in
private theorem home_12 : ReachesPrime 12 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_12]
  exact prime_cert_223

set_option maxRecDepth 8192 in
private theorem home_13 : ReachesPrime 13 := by
  exact ⟨0, prime_cert_13⟩

set_option maxRecDepth 8192 in
private theorem home_14 : ReachesPrime 14 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_14, splice_27, splice_333, splice_3337, splice_4771]
  exact prime_cert_13367

set_option maxRecDepth 8192 in
private theorem home_15 : ReachesPrime 15 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_15, splice_35, splice_57, splice_319]
  exact prime_cert_1129

set_option maxRecDepth 8192 in
private theorem home_16 : ReachesPrime 16 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_16, splice_2222, splice_211101, splice_3116397]
  exact prime_cert_31636373

set_option maxRecDepth 8192 in
private theorem home_17 : ReachesPrime 17 := by
  exact ⟨0, prime_cert_17⟩

set_option maxRecDepth 8192 in
private theorem home_18 : ReachesPrime 18 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_18]
  exact prime_cert_233

set_option maxRecDepth 8192 in
private theorem home_19 : ReachesPrime 19 := by
  exact ⟨0, prime_cert_19⟩

set_option maxRecDepth 8192 in
private theorem home_20 : ReachesPrime 20 := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_20, splice_225, splice_3355, splice_51161, splice_114651, splice_3312739, splice_17194867, splice_194122073, splice_709273797, splice_39713717791, splice_113610337981, splice_733914786213, splice_3333723311815403, splice_131723655857429041, splice_772688237874641409]
  exact prime_cert_3318308475676071413

set_option maxRecDepth 8192 in
private theorem home_21 : ReachesPrime 21 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_21]
  exact prime_cert_37

set_option maxRecDepth 8192 in
private theorem home_22 : ReachesPrime 22 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_22]
  exact prime_cert_211

set_option maxRecDepth 8192 in
private theorem home_23 : ReachesPrime 23 := by
  exact ⟨0, prime_cert_23⟩

set_option maxRecDepth 8192 in
private theorem home_24 : ReachesPrime 24 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_24, splice_2223]
  exact prime_cert_331319

set_option maxRecDepth 8192 in
private theorem home_25 : ReachesPrime 25 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_25, splice_55, splice_511]
  exact prime_cert_773

set_option maxRecDepth 8192 in
private theorem home_26 : ReachesPrime 26 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_26, splice_213, splice_371, splice_753]
  exact prime_cert_3251

set_option maxRecDepth 8192 in
private theorem home_27 : ReachesPrime 27 := by
  refine ⟨4, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_27, splice_333, splice_3337, splice_4771]
  exact prime_cert_13367

set_option maxRecDepth 8192 in
private theorem home_28 : ReachesPrime 28 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_28]
  exact prime_cert_227

set_option maxRecDepth 8192 in
private theorem home_29 : ReachesPrime 29 := by
  exact ⟨0, prime_cert_29⟩

set_option maxRecDepth 8192 in
private theorem home_30 : ReachesPrime 30 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_30, splice_235]
  exact prime_cert_547

set_option maxRecDepth 8192 in
private theorem home_31 : ReachesPrime 31 := by
  exact ⟨0, prime_cert_31⟩

set_option maxRecDepth 8192 in
private theorem home_32 : ReachesPrime 32 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_32, splice_22222]
  exact prime_cert_241271

set_option maxRecDepth 8192 in
private theorem home_33 : ReachesPrime 33 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_33]
  exact prime_cert_311

set_option maxRecDepth 8192 in
private theorem home_34 : ReachesPrime 34 := by
  refine ⟨5, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_34, splice_217, splice_731, splice_1743, splice_3783]
  exact prime_cert_31397

set_option maxRecDepth 8192 in
private theorem home_35 : ReachesPrime 35 := by
  refine ⟨3, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_35, splice_57, splice_319]
  exact prime_cert_1129

set_option maxRecDepth 8192 in
private theorem home_36 : ReachesPrime 36 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_36, splice_2233]
  exact prime_cert_71129

set_option maxRecDepth 8192 in
private theorem home_37 : ReachesPrime 37 := by
  exact ⟨0, prime_cert_37⟩

set_option maxRecDepth 8192 in
private theorem home_38 : ReachesPrime 38 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_38, splice_219]
  exact prime_cert_373

set_option maxRecDepth 8192 in
private theorem home_39 : ReachesPrime 39 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_39]
  exact prime_cert_313

set_option maxRecDepth 8192 in
private theorem home_40 : ReachesPrime 40 := by
  refine ⟨9, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_40, splice_2225, splice_5589, splice_3333323, splice_77591153, splice_292675557, splice_3313147049, splice_80910194019, splice_353639502807]
  exact prime_cert_3314192745739

set_option maxRecDepth 8192 in
private theorem home_41 : ReachesPrime 41 := by
  exact ⟨0, prime_cert_41⟩

set_option maxRecDepth 8192 in
private theorem home_42 : ReachesPrime 42 := by
  refine ⟨2, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_42, splice_237]
  exact prime_cert_379

set_option maxRecDepth 8192 in
private theorem home_43 : ReachesPrime 43 := by
  exact ⟨0, prime_cert_43⟩

set_option maxRecDepth 8192 in
private theorem home_44 : ReachesPrime 44 := by
  refine ⟨9, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_44, splice_2211, splice_31167, splice_333463, splice_13113227, splice_173229331, splice_1115748121, splice_5412062381, splice_11607810553]
  exact prime_cert_22815088913

set_option maxRecDepth 8192 in
private theorem home_45 : ReachesPrime 45 := by
  refine ⟨6, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_45, splice_335, splice_567, splice_33337, splice_173753, splice_239727]
  exact prime_cert_3411949

set_option maxRecDepth 8192 in
private theorem home_46 : ReachesPrime 46 := by
  refine ⟨1, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_46]
  exact prime_cert_223

set_option maxRecDepth 8192 in
private theorem home_47 : ReachesPrime 47 := by
  exact ⟨0, prime_cert_47⟩

set_option maxRecDepth 8192 in
private theorem home_48 : ReachesPrime 48 := by
  refine ⟨15, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [splice_48, splice_22223, splice_71313, splice_3112161, splice_313199401, splice_19431093517, splice_11171098771087, splice_231481703946591, splice_33753671034726207, splice_311251223678242069, splice_2345832952795526741, splice_35957822911130063089, splice_83599633943011938251, splice_314912354898161457127, splice_467793678496358995643]
  exact prime_cert_6161791591356884791277

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_OeisA37274_home_prime_conjecture_R1.H1 := by
  intro n hn hbound
  interval_cases n
  · exact home_2
  · exact home_3
  · exact home_4
  · exact home_5
  · exact home_6
  · exact home_7
  · exact home_8
  · exact home_9
  · exact home_10
  · exact home_11
  · exact home_12
  · exact home_13
  · exact home_14
  · exact home_15
  · exact home_16
  · exact home_17
  · exact home_18
  · exact home_19
  · exact home_20
  · exact home_21
  · exact home_22
  · exact home_23
  · exact home_24
  · exact home_25
  · exact home_26
  · exact home_27
  · exact home_28
  · exact home_29
  · exact home_30
  · exact home_31
  · exact home_32
  · exact home_33
  · exact home_34
  · exact home_35
  · exact home_36
  · exact home_37
  · exact home_38
  · exact home_39
  · exact home_40
  · exact home_41
  · exact home_42
  · exact home_43
  · exact home_44
  · exact home_45
  · exact home_46
  · exact home_47
  · exact home_48


