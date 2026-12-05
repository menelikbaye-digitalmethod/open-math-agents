import OMAReductions.R_oeis_a000225_R1_H1_R1

namespace MersenneCert

private def powLoop (n : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, k, a, acc =>
      powLoop n fuel (k / 2) (a ^ 2 % n)
        (if k % 2 = 0 then acc else acc * a % n)

private theorem powLoop_sound {n fuel k a acc : ℕ} (hk : k < 2 ^ fuel) :
    powLoop n fuel k a acc ≡ acc * a ^ k [MOD n] := by
  induction fuel generalizing k a acc with
  | zero =>
    have : k = 0 := by simp at hk; omega
    subst k
    simp [powLoop, Nat.ModEq.refl]
  | succ fuel ih =>
    have hhalf : k / 2 < 2 ^ fuel := by rw [pow_succ] at hk; omega
    have hs := (Nat.mod_modEq (a ^ 2) n).pow (k / 2)
    rw [← pow_mul] at hs
    simp only [powLoop]
    split_ifs with hbit
    · have he : 2 * (k / 2) = k := by omega
      rw [he] at hs
      exact (ih hhalf).trans ((Nat.ModEq.refl acc).mul hs)
    · have he : 1 + 2 * (k / 2) = k := by omega
      have hh := (Nat.mod_modEq (acc * a) n).mul hs
      have heq : (acc * a) * a ^ (2 * (k / 2)) = acc * a ^ k := by
        calc
          _ = acc * (a ^ 1 * a ^ (2 * (k / 2))) := by rw [pow_one, mul_assoc]
          _ = acc * a ^ k := by rw [← pow_add, he]
      exact (ih hhalf).trans (heq ▸ hh)

/-- Modular exponentiation by repeated squaring. -/
def powMod (n a k : ℕ) : ℕ :=
  powLoop n (k.log2 + 1) k (a % n) (1 % n) % n

theorem powMod_eq (n a k : ℕ) : powMod n a k = a ^ k % n := by
  have h := powLoop_sound (n := n) (k := k) (a := a % n) (acc := 1 % n)
    (Nat.lt_log2_self (n := k))
  have h' := (Nat.mod_modEq 1 n).mul ((Nat.mod_modEq a n).pow k)
  simpa [powMod, Nat.ModEq] using h.trans h'

/-- A list of prime factors, with one entry for each occurrence. -/
def FactorsPrime : List ℕ → Prop
  | [] => True
  | q :: qs => q.Prime ∧ FactorsPrime qs

private theorem mem_of_prime_dvd_prod {q : ℕ} (hq : q.Prime) {fs : List ℕ}
    (hprime : FactorsPrime fs) (hd : q ∣ fs.prod) : q ∈ fs := by
  induction fs with
  | nil => exact (hq.not_dvd_one (by simpa using hd)).elim
  | cons r rest ih =>
    rcases hprime with ⟨hr, hrest⟩
    rw [List.prod_cons, hq.dvd_mul] at hd
    rcases hd with hd | hd
    · exact List.mem_cons.mpr (Or.inl ((Nat.dvd_prime_two_le hr hq.two_le).mp hd))
    · exact List.mem_cons_of_mem _ (ih hrest hd)

private theorem zmod_pow_eq_one_iff {n : ℕ} (hn : 1 < n) (a k : ℕ) :
    (a : ZMod n) ^ k = 1 ↔ powMod n a k = 1 := by
  rw [powMod_eq, ← Nat.cast_pow, ← Nat.cast_one,
    ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hn]

/-- Lucas primality using a complete prime factorization of the predecessor. -/
theorem prime_of_lucas {n a : ℕ} {fs : List ℕ} (hn : 1 < n)
    (hprod : fs.prod = n - 1) (hprime : FactorsPrime fs)
    (hpow : powMod n a (n - 1) = 1)
    (htest : fs.all (fun q => powMod n a ((n - 1) / q) != 1) = true) :
    Nat.Prime n := by
  apply lucas_primality n (a : ZMod n) ((zmod_pow_eq_one_iff hn a _).mpr hpow)
  intro q hq hd heq
  have hdprod : q ∣ fs.prod := by simpa [hprod] using hd
  have hmem := mem_of_prime_dvd_prod hq hprime hdprod
  have hb := List.all_eq_true.mp htest q hmem
  simp [(zmod_pow_eq_one_iff hn a _).mp heq] at hb

end MersenneCert

/-!
A prime witness refutes AllComposite in each of the cases up to 128
outside the Mersenne sequence. The Lucas certificates below share the
primality proofs for predecessor factors.
-/

namespace MersenneCert

private theorem p2 : Nat.Prime 2 := by decide +kernel
private theorem p3 : Nat.Prime 3 := by decide +kernel
private theorem p5 : Nat.Prime 5 := by decide +kernel
private theorem p7 : Nat.Prime 7 := by decide +kernel
private theorem p11 : Nat.Prime 11 := by decide +kernel
private theorem p13 : Nat.Prime 13 := by decide +kernel
private theorem p17 : Nat.Prime 17 := by decide +kernel
private theorem p19 : Nat.Prime 19 := by decide +kernel
private theorem p23 : Nat.Prime 23 := by decide +kernel
private theorem p29 : Nat.Prime 29 := by decide +kernel
private theorem p31 : Nat.Prime 31 := by decide +kernel
private theorem p37 : Nat.Prime 37 := by decide +kernel
private theorem p41 : Nat.Prime 41 := by decide +kernel
private theorem p43 : Nat.Prime 43 := by decide +kernel
private theorem p47 : Nat.Prime 47 := by decide +kernel
private theorem p53 : Nat.Prime 53 := by decide +kernel
private theorem p59 : Nat.Prime 59 := by decide +kernel
private theorem p61 : Nat.Prime 61 := by decide +kernel
private theorem p67 : Nat.Prime 67 := by decide +kernel
private theorem p71 : Nat.Prime 71 := by decide +kernel
private theorem p73 : Nat.Prime 73 := by decide +kernel
private theorem p79 : Nat.Prime 79 := by decide +kernel
private theorem p83 : Nat.Prime 83 := by decide +kernel
private theorem p89 : Nat.Prime 89 := by decide +kernel
private theorem p97 : Nat.Prime 97 := by decide +kernel
private theorem p101 : Nat.Prime 101 := by decide +kernel
private theorem p103 : Nat.Prime 103 := by decide +kernel
private theorem p107 : Nat.Prime 107 := by decide +kernel
private theorem p109 : Nat.Prime 109 := by decide +kernel
private theorem p113 : Nat.Prime 113 := by decide +kernel
private theorem p127 : Nat.Prime 127 := by decide +kernel
private theorem p131 : Nat.Prime 131 := by decide +kernel
private theorem p137 : Nat.Prime 137 := by decide +kernel
private theorem p139 : Nat.Prime 139 := by decide +kernel
private theorem p149 : Nat.Prime 149 := by decide +kernel
private theorem p151 : Nat.Prime 151 := by decide +kernel
private theorem p157 : Nat.Prime 157 := by decide +kernel
private theorem p163 : Nat.Prime 163 := by decide +kernel
private theorem p167 : Nat.Prime 167 := by decide +kernel
private theorem p173 : Nat.Prime 173 := by decide +kernel
private theorem p179 : Nat.Prime 179 := by decide +kernel
private theorem p181 : Nat.Prime 181 := by decide +kernel
private theorem p191 : Nat.Prime 191 := by decide +kernel
private theorem p193 : Nat.Prime 193 := by decide +kernel
private theorem p197 : Nat.Prime 197 := by decide +kernel
private theorem p199 : Nat.Prime 199 := by decide +kernel

private theorem p211 : Nat.Prime 211 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 5, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p223 : Nat.Prime 223 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p227 : Nat.Prime 227 :=
  prime_of_lucas (a := 2) (fs := [2, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p229 : Nat.Prime 229 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p233 : Nat.Prime 233 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p239 : Nat.Prime 239 :=
  prime_of_lucas (a := 7) (fs := [2, 7, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p241 : Nat.Prime 241 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 3, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p251 : Nat.Prime 251 :=
  prime_of_lucas (a := 6) (fs := [2, 5, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p257 : Nat.Prime 257 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 2])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p263 : Nat.Prime 263 :=
  prime_of_lucas (a := 5) (fs := [2, 131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p131, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p269 : Nat.Prime 269 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 67])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p67, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p271 : Nat.Prime 271 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 3, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p277 : Nat.Prime 277 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p281 : Nat.Prime 281 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p283 : Nat.Prime 283 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p293 : Nat.Prime 293 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p307 : Nat.Prime 307 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p311 : Nat.Prime 311 :=
  prime_of_lucas (a := 17) (fs := [2, 5, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p313 : Nat.Prime 313 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p317 : Nat.Prime 317 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 79])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p79, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p331 : Nat.Prime 331 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p347 : Nat.Prime 347 :=
  prime_of_lucas (a := 2) (fs := [2, 173])
    (by decide +kernel) (by decide +kernel) ⟨p2, p173, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p349 : Nat.Prime 349 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p353 : Nat.Prime 353 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p359 : Nat.Prime 359 :=
  prime_of_lucas (a := 7) (fs := [2, 179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p179, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p373 : Nat.Prime 373 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p379 : Nat.Prime 379 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p383 : Nat.Prime 383 :=
  prime_of_lucas (a := 5) (fs := [2, 191])
    (by decide +kernel) (by decide +kernel) ⟨p2, p191, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p401 : Nat.Prime 401 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p409 : Nat.Prime 409 :=
  prime_of_lucas (a := 21) (fs := [2, 2, 2, 3, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p419 : Nat.Prime 419 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p431 : Nat.Prime 431 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p439 : Nat.Prime 439 :=
  prime_of_lucas (a := 15) (fs := [2, 3, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p443 : Nat.Prime 443 :=
  prime_of_lucas (a := 2) (fs := [2, 13, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p457 : Nat.Prime 457 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p463 : Nat.Prime 463 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p479 : Nat.Prime 479 :=
  prime_of_lucas (a := 13) (fs := [2, 239])
    (by decide +kernel) (by decide +kernel) ⟨p2, p239, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p491 : Nat.Prime 491 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 7, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p499 : Nat.Prime 499 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 83])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p83, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p503 : Nat.Prime 503 :=
  prime_of_lucas (a := 5) (fs := [2, 251])
    (by decide +kernel) (by decide +kernel) ⟨p2, p251, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p509 : Nat.Prime 509 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 127])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p127, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p521 : Nat.Prime 521 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p541 : Nat.Prime 541 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p547 : Nat.Prime 547 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 7, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p557 : Nat.Prime 557 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 139])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p139, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p563 : Nat.Prime 563 :=
  prime_of_lucas (a := 2) (fs := [2, 281])
    (by decide +kernel) (by decide +kernel) ⟨p2, p281, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p569 : Nat.Prime 569 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 71])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p71, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p577 : Nat.Prime 577 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 2, 2, 3, 3])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p3, p3, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p593 : Nat.Prime 593 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p599 : Nat.Prime 599 :=
  prime_of_lucas (a := 7) (fs := [2, 13, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p607 : Nat.Prime 607 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p101, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p613 : Nat.Prime 613 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p617 : Nat.Prime 617 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 7, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p619 : Nat.Prime 619 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 103])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p103, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p643 : Nat.Prime 643 :=
  prime_of_lucas (a := 11) (fs := [2, 3, 107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p107, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p647 : Nat.Prime 647 :=
  prime_of_lucas (a := 5) (fs := [2, 17, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p659 : Nat.Prime 659 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p661 : Nat.Prime 661 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p673 : Nat.Prime 673 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 2, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p683 : Nat.Prime 683 :=
  prime_of_lucas (a := 5) (fs := [2, 11, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p691 : Nat.Prime 691 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p739 : Nat.Prime 739 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 41])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p41, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p743 : Nat.Prime 743 :=
  prime_of_lucas (a := 5) (fs := [2, 7, 53])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p53, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p751 : Nat.Prime 751 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p757 : Nat.Prime 757 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p761 : Nat.Prime 761 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 2, 5, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p769 : Nat.Prime 769 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 3])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, p3, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p773 : Nat.Prime 773 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 193])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p193, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p787 : Nat.Prime 787 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p131, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p797 : Nat.Prime 797 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 199])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p199, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p809 : Nat.Prime 809 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p101, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p811 : Nat.Prime 811 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 3, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p821 : Nat.Prime 821 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 41])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p41, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p823 : Nat.Prime 823 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 137])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p137, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p839 : Nat.Prime 839 :=
  prime_of_lucas (a := 11) (fs := [2, 419])
    (by decide +kernel) (by decide +kernel) ⟨p2, p419, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p853 : Nat.Prime 853 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 71])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p71, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p857 : Nat.Prime 857 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p107, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p877 : Nat.Prime 877 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p881 : Nat.Prime 881 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 5, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p5, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p883 : Nat.Prime 883 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 7, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p887 : Nat.Prime 887 :=
  prime_of_lucas (a := 5) (fs := [2, 443])
    (by decide +kernel) (by decide +kernel) ⟨p2, p443, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p911 : Nat.Prime 911 :=
  prime_of_lucas (a := 17) (fs := [2, 5, 7, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p919 : Nat.Prime 919 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 3, 3, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p929 : Nat.Prime 929 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p941 : Nat.Prime 941 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p947 : Nat.Prime 947 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p953 : Nat.Prime 953 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 7, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p7, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p971 : Nat.Prime 971 :=
  prime_of_lucas (a := 6) (fs := [2, 5, 97])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p97, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p977 : Nat.Prime 977 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 61])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p61, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p997 : Nat.Prime 997 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 3, 83])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p83, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1009 : Nat.Prime 1009 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 3, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1013 : Nat.Prime 1013 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 11, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1031 : Nat.Prime 1031 :=
  prime_of_lucas (a := 14) (fs := [2, 5, 103])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p103, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1033 : Nat.Prime 1033 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1049 : Nat.Prime 1049 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p131, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1061 : Nat.Prime 1061 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 53])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p53, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1087 : Nat.Prime 1087 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 181])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p181, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1093 : Nat.Prime 1093 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 7, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1103 : Nat.Prime 1103 :=
  prime_of_lucas (a := 5) (fs := [2, 19, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1117 : Nat.Prime 1117 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1123 : Nat.Prime 1123 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 11, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1151 : Nat.Prime 1151 :=
  prime_of_lucas (a := 17) (fs := [2, 5, 5, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1171 : Nat.Prime 1171 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 5, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1193 : Nat.Prime 1193 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 149])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p149, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1201 : Nat.Prime 1201 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 3, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1223 : Nat.Prime 1223 :=
  prime_of_lucas (a := 5) (fs := [2, 13, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1277 : Nat.Prime 1277 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 11, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1321 : Nat.Prime 1321 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 5, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1381 : Nat.Prime 1381 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1399 : Nat.Prime 1399 :=
  prime_of_lucas (a := 13) (fs := [2, 3, 233])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p233, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1409 : Nat.Prime 1409 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1433 : Nat.Prime 1433 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p179, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1499 : Nat.Prime 1499 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p107, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1559 : Nat.Prime 1559 :=
  prime_of_lucas (a := 19) (fs := [2, 19, 41])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p41, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1583 : Nat.Prime 1583 :=
  prime_of_lucas (a := 5) (fs := [2, 7, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1597 : Nat.Prime 1597 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 3, 7, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p7, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1601 : Nat.Prime 1601 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1613 : Nat.Prime 1613 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 13, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1667 : Nat.Prime 1667 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 7, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p7, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1753 : Nat.Prime 1753 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1783 : Nat.Prime 1783 :=
  prime_of_lucas (a := 10) (fs := [2, 3, 3, 3, 3, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1823 : Nat.Prime 1823 :=
  prime_of_lucas (a := 5) (fs := [2, 911])
    (by decide +kernel) (by decide +kernel) ⟨p2, p911, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1831 : Nat.Prime 1831 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 61])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p61, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1867 : Nat.Prime 1867 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 311])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p311, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2029 : Nat.Prime 2029 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 13, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p13, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2089 : Nat.Prime 2089 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 3, 29])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p29, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2111 : Nat.Prime 2111 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 211])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p211, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2137 : Nat.Prime 2137 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 89])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p89, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2207 : Nat.Prime 2207 :=
  prime_of_lucas (a := 5) (fs := [2, 1103])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1103, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2237 : Nat.Prime 2237 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2251 : Nat.Prime 2251 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 3, 5, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2333 : Nat.Prime 2333 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 11, 53])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p53, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2339 : Nat.Prime 2339 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p167, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2399 : Nat.Prime 2399 :=
  prime_of_lucas (a := 11) (fs := [2, 11, 109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2447 : Nat.Prime 2447 :=
  prime_of_lucas (a := 5) (fs := [2, 1223])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1223, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2473 : Nat.Prime 2473 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 103])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p103, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2503 : Nat.Prime 2503 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 139])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p139, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2521 : Nat.Prime 2521 :=
  prime_of_lucas (a := 17) (fs := [2, 2, 2, 3, 3, 5, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2617 : Nat.Prime 2617 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2687 : Nat.Prime 2687 :=
  prime_of_lucas (a := 5) (fs := [2, 17, 79])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p79, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2711 : Nat.Prime 2711 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 271])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p271, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2729 : Nat.Prime 2729 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 11, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p11, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2819 : Nat.Prime 2819 :=
  prime_of_lucas (a := 2) (fs := [2, 1409])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1409, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2957 : Nat.Prime 2957 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 739])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p739, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2999 : Nat.Prime 2999 :=
  prime_of_lucas (a := 17) (fs := [2, 1499])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1499, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3011 : Nat.Prime 3011 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 7, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p7, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3019 : Nat.Prime 3019 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 503])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p503, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3119 : Nat.Prime 3119 :=
  prime_of_lucas (a := 7) (fs := [2, 1559])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1559, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3121 : Nat.Prime 3121 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 3, 5, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3167 : Nat.Prime 3167 :=
  prime_of_lucas (a := 5) (fs := [2, 1583])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1583, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3187 : Nat.Prime 3187 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 59])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p59, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3203 : Nat.Prime 3203 :=
  prime_of_lucas (a := 2) (fs := [2, 1601])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1601, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3217 : Nat.Prime 3217 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 3, 67])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p67, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3229 : Nat.Prime 3229 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 269])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p269, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3251 : Nat.Prime 3251 :=
  prime_of_lucas (a := 6) (fs := [2, 5, 5, 5, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3253 : Nat.Prime 3253 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 271])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p271, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3389 : Nat.Prime 3389 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 7, 11, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p11, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3391 : Nat.Prime 3391 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3581 : Nat.Prime 3581 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p179, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3793 : Nat.Prime 3793 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 3, 79])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p79, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3797 : Nat.Prime 3797 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3853 : Nat.Prime 3853 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p107, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4051 : Nat.Prime 4051 :=
  prime_of_lucas (a := 10) (fs := [2, 3, 3, 3, 3, 5, 5])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p5, p5, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4099 : Nat.Prime 4099 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p683, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4217 : Nat.Prime 4217 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 17, 31])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p17, p31, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4481 : Nat.Prime 4481 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 5, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4643 : Nat.Prime 4643 :=
  prime_of_lucas (a := 5) (fs := [2, 11, 211])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p211, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4657 : Nat.Prime 4657 :=
  prime_of_lucas (a := 15) (fs := [2, 2, 2, 2, 3, 97])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p97, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4663 : Nat.Prime 4663 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 7, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4729 : Nat.Prime 4729 :=
  prime_of_lucas (a := 17) (fs := [2, 2, 2, 3, 197])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p197, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5081 : Nat.Prime 5081 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 127])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p127, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5419 : Nat.Prime 5419 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 7, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5647 : Nat.Prime 5647 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 941])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p941, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5783 : Nat.Prime 5783 :=
  prime_of_lucas (a := 7) (fs := [2, 7, 7, 59])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p7, p59, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5791 : Nat.Prime 5791 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 5, 193])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p193, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5987 : Nat.Prime 5987 :=
  prime_of_lucas (a := 2) (fs := [2, 41, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p41, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6329 : Nat.Prime 6329 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 7, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p7, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6367 : Nat.Prime 6367 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 1061])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p1061, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6397 : Nat.Prime 6397 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 13, 41])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p13, p41, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6703 : Nat.Prime 6703 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 1117])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p1117, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6779 : Nat.Prime 6779 :=
  prime_of_lucas (a := 2) (fs := [2, 3389])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3389, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6907 : Nat.Prime 6907 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 1151])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p1151, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6917 : Nat.Prime 6917 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 13, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p13, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7127 : Nat.Prime 7127 :=
  prime_of_lucas (a := 5) (fs := [2, 7, 509])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p509, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7349 : Nat.Prime 7349 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 11, 167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p167, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7393 : Nat.Prime 7393 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 2, 3, 7, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7549 : Nat.Prime 7549 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 17, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p17, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7577 : Nat.Prime 7577 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 947])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p947, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7933 : Nat.Prime 7933 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 661])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p661, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8179 : Nat.Prime 8179 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 29, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p29, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8741 : Nat.Prime 8741 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 19, 23])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p19, p23, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8821 : Nat.Prime 8821 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 5, 7, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p7, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9133 : Nat.Prime 9133 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 761])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p761, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9241 : Nat.Prime 9241 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 5, 7, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9257 : Nat.Prime 9257 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 13, 89])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p13, p89, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9293 : Nat.Prime 9293 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 23, 101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p23, p101, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9547 : Nat.Prime 9547 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 37, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p37, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9811 : Nat.Prime 9811 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 5, 109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p10163 : Nat.Prime 10163 :=
  prime_of_lucas (a := 2) (fs := [2, 5081])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5081, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p10651 : Nat.Prime 10651 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 5, 5, 71])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p5, p71, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p10861 : Nat.Prime 10861 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 181])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p181, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p11059 : Nat.Prime 11059 :=
  prime_of_lucas (a := 10) (fs := [2, 3, 19, 97])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p19, p97, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p11519 : Nat.Prime 11519 :=
  prime_of_lucas (a := 7) (fs := [2, 13, 443])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p443, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p11677 : Nat.Prime 11677 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 7, 139])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p7, p139, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p12853 : Nat.Prime 12853 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 3, 3, 7, 17])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p7, p17, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13001 : Nat.Prime 13001 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 5, 5, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p5, p5, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13099 : Nat.Prime 13099 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 37, 59])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p37, p59, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13109 : Nat.Prime 13109 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 29, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p29, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13907 : Nat.Prime 13907 :=
  prime_of_lucas (a := 2) (fs := [2, 17, 409])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p409, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13933 : Nat.Prime 13933 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 3, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p3, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13963 : Nat.Prime 13963 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 13, 179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p13, p179, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13999 : Nat.Prime 13999 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 2333])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p2333, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14251 : Nat.Prime 14251 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 5, 5, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p5, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14519 : Nat.Prime 14519 :=
  prime_of_lucas (a := 13) (fs := [2, 7, 17, 61])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p17, p61, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14563 : Nat.Prime 14563 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 809])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p809, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14683 : Nat.Prime 14683 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 2447])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p2447, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p15971 : Nat.Prime 15971 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 1597])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p1597, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p16349 : Nat.Prime 16349 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 61, 67])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p61, p67, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p16427 : Nat.Prime 16427 :=
  prime_of_lucas (a := 2) (fs := [2, 43, 191])
    (by decide +kernel) (by decide +kernel) ⟨p2, p43, p191, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p16823 : Nat.Prime 16823 :=
  prime_of_lucas (a := 5) (fs := [2, 13, 647])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p647, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p18191 : Nat.Prime 18191 :=
  prime_of_lucas (a := 29) (fs := [2, 5, 17, 107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p17, p107, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p18671 : Nat.Prime 18671 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 1867])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p1867, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p18713 : Nat.Prime 18713 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2339])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2339, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p19219 : Nat.Prime 19219 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3203])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3203, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p19751 : Nat.Prime 19751 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 5, 5, 79])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p5, p79, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p20143 : Nat.Prime 20143 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 3, 373])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p373, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p20161 : Nat.Prime 20161 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 2, 2, 2, 3, 3, 5, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p3, p3, p5, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p20899 : Nat.Prime 20899 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 3, 3, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p3, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p20983 : Nat.Prime 20983 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 13, 269])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p13, p269, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p21157 : Nat.Prime 21157 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 41, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p41, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p21269 : Nat.Prime 21269 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13, 409])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p409, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p21277 : Nat.Prime 21277 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 3, 197])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p197, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p21841 : Nat.Prime 21841 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 3, 5, 7, 13])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, p7, p13, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p22783 : Nat.Prime 22783 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3797])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3797, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p24049 : Nat.Prime 24049 :=
  prime_of_lucas (a := 19) (fs := [2, 2, 2, 2, 3, 3, 167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p3, p167, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p25523 : Nat.Prime 25523 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 1823])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p1823, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p25801 : Nat.Prime 25801 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 5, 5, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p5, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p26003 : Nat.Prime 26003 :=
  prime_of_lucas (a := 2) (fs := [2, 13001])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13001, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p28661 : Nat.Prime 28661 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 1433])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p1433, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p28859 : Nat.Prime 28859 :=
  prime_of_lucas (a := 2) (fs := [2, 47, 307])
    (by decide +kernel) (by decide +kernel) ⟨p2, p47, p307, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p31223 : Nat.Prime 31223 :=
  prime_of_lucas (a := 5) (fs := [2, 67, 233])
    (by decide +kernel) (by decide +kernel) ⟨p2, p67, p233, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p32257 : Nat.Prime 32257 :=
  prime_of_lucas (a := 15) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p7, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p32341 : Nat.Prime 32341 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 7, 7, 11])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p7, p7, p11, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p32749 : Nat.Prime 32749 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 2729])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p2729, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p33479 : Nat.Prime 33479 :=
  prime_of_lucas (a := 17) (fs := [2, 19, 881])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p881, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p33577 : Nat.Prime 33577 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 1399])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p1399, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p33647 : Nat.Prime 33647 :=
  prime_of_lucas (a := 5) (fs := [2, 16823])
    (by decide +kernel) (by decide +kernel) ⟨p2, p16823, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p36973 : Nat.Prime 36973 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 13, 79])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p13, p79, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p37889 : Nat.Prime 37889 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 37])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p37, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p38873 : Nat.Prime 38873 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 43, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p43, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p39503 : Nat.Prime 39503 :=
  prime_of_lucas (a := 5) (fs := [2, 19751])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19751, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p39659 : Nat.Prime 39659 :=
  prime_of_lucas (a := 2) (fs := [2, 79, 251])
    (by decide +kernel) (by decide +kernel) ⟨p2, p79, p251, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p40087 : Nat.Prime 40087 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 17, 131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p17, p131, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p40361 : Nat.Prime 40361 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 1009])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p1009, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p41399 : Nat.Prime 41399 :=
  prime_of_lucas (a := 7) (fs := [2, 7, 2957])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p2957, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p41443 : Nat.Prime 41443 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 6907])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p6907, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p41887 : Nat.Prime 41887 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 13, 179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p13, p179, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p44741 : Nat.Prime 44741 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 2237])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p2237, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p50777 : Nat.Prime 50777 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 11, 577])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p11, p577, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p51421 : Nat.Prime 51421 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 857])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p857, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p51797 : Nat.Prime 51797 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 23, 563])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p23, p563, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p52747 : Nat.Prime 52747 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 59, 149])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p59, p149, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p54013 : Nat.Prime 54013 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 7, 643])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p7, p643, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p54721 : Nat.Prime 54721 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 2, 2, 3, 3, 5, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p3, p3, p5, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p55717 : Nat.Prime 55717 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 4643])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p4643, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p55733 : Nat.Prime 55733 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13933])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13933, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p57241 : Nat.Prime 57241 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 3, 3, 3, 5, 53])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p3, p5, p53, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p68501 : Nat.Prime 68501 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 5, 5, 5, 137])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p5, p137, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p68891 : Nat.Prime 68891 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 83, 83])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p83, p83, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p73783 : Nat.Prime 73783 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 4099])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p4099, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p83869 : Nat.Prime 83869 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 29, 241])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p29, p241, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p83933 : Nat.Prime 83933 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 20983])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p20983, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p91331 : Nat.Prime 91331 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 9133])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p9133, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p100621 : Nat.Prime 100621 :=
  prime_of_lucas (a := 18) (fs := [2, 2, 3, 3, 5, 13, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p13, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p101399 : Nat.Prime 101399 :=
  prime_of_lucas (a := 7) (fs := [2, 11, 11, 419])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p11, p419, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p106781 : Nat.Prime 106781 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 19, 281])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p19, p281, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p111467 : Nat.Prime 111467 :=
  prime_of_lucas (a := 2) (fs := [2, 55733])
    (by decide +kernel) (by decide +kernel) ⟨p2, p55733, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p128221 : Nat.Prime 128221 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 5, 2137])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p2137, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p131059 : Nat.Prime 131059 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 3, 809])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p809, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p151787 : Nat.Prime 151787 :=
  prime_of_lucas (a := 2) (fs := [2, 29, 2617])
    (by decide +kernel) (by decide +kernel) ⟨p2, p29, p2617, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p154807 : Nat.Prime 154807 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 25801])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p25801, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p154873 : Nat.Prime 154873 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 3, 3, 3, 239])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p3, p3, p239, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p157189 : Nat.Prime 157189 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 13099])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p13099, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p172807 : Nat.Prime 172807 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 83, 347])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p83, p347, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p173039 : Nat.Prime 173039 :=
  prime_of_lucas (a := 11) (fs := [2, 241, 359])
    (by decide +kernel) (by decide +kernel) ⟨p2, p241, p359, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p173777 : Nat.Prime 173777 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 10861])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p10861, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p174761 : Nat.Prime 174761 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 17, 257])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p17, p257, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p186587 : Nat.Prime 186587 :=
  prime_of_lucas (a := 2) (fs := [2, 29, 3217])
    (by decide +kernel) (by decide +kernel) ⟨p2, p29, p3217, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p190633 : Nat.Prime 190633 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 13, 13, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p13, p13, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p193993 : Nat.Prime 193993 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 59, 137])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p59, p137, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p209701 : Nat.Prime 209701 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 5, 5, 233])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p5, p233, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p212869 : Nat.Prime 212869 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 3, 3, 3, 73])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p3, p3, p3, p73, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p249229 : Nat.Prime 249229 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 3, 7, 23, 43])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p7, p23, p43, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p254161 : Nat.Prime 254161 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 3, 3, 5, 353])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p3, p5, p353, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p262133 : Nat.Prime 262133 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13, 71, 71])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p71, p71, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p266839 : Nat.Prime 266839 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 11, 13, 311])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p13, p311, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p281747 : Nat.Prime 281747 :=
  prime_of_lucas (a := 2) (fs := [2, 179, 787])
    (by decide +kernel) (by decide +kernel) ⟨p2, p179, p787, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p301901 : Nat.Prime 301901 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 5, 3019])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p3019, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p307189 : Nat.Prime 307189 :=
  prime_of_lucas (a := 14) (fs := [2, 2, 3, 3, 7, 23, 53])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p7, p23, p53, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p311027 : Nat.Prime 311027 :=
  prime_of_lucas (a := 2) (fs := [2, 41, 3793])
    (by decide +kernel) (by decide +kernel) ⟨p2, p41, p3793, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p321367 : Nat.Prime 321367 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 19, 2819])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p19, p2819, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p322571 : Nat.Prime 322571 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 32257])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p32257, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p323027 : Nat.Prime 323027 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 14683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p14683, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p328327 : Nat.Prime 328327 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 54721])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p54721, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p335771 : Nat.Prime 335771 :=
  prime_of_lucas (a := 6) (fs := [2, 5, 33577])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p33577, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p394249 : Nat.Prime 394249 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 16427])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p16427, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p399433 : Nat.Prime 399433 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 11, 17, 89])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p11, p17, p89, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p400871 : Nat.Prime 400871 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 40087])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p40087, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p411007 : Nat.Prime 411007 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 68501])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p68501, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p418871 : Nat.Prime 418871 :=
  prime_of_lucas (a := 19) (fs := [2, 5, 41887])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p41887, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p422753 : Nat.Prime 422753 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 11, 1201])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p11, p1201, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p485447 : Nat.Prime 485447 :=
  prime_of_lucas (a := 7) (fs := [2, 13, 18671])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p18671, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p490741 : Nat.Prime 490741 :=
  prime_of_lucas (a := 18) (fs := [2, 2, 3, 5, 8179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p8179, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p517457 : Nat.Prime 517457 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 32341])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p32341, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p524269 : Nat.Prime 524269 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 14563])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p14563, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p537143 : Nat.Prime 537143 :=
  prime_of_lucas (a := 5) (fs := [2, 23, 11677])
    (by decide +kernel) (by decide +kernel) ⟨p2, p23, p11677, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p578399 : Nat.Prime 578399 :=
  prime_of_lucas (a := 19) (fs := [2, 19, 31, 491])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p31, p491, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p590131 : Nat.Prime 590131 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 5, 79, 83])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p79, p83, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p637603 : Nat.Prime 637603 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 17, 19, 47])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p17, p19, p47, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p718547 : Nat.Prime 718547 :=
  prime_of_lucas (a := 2) (fs := [2, 443, 811])
    (by decide +kernel) (by decide +kernel) ⟨p2, p443, p811, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p910369 : Nat.Prime 910369 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 2, 2, 3, 3, 29, 109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p3, p29, p109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p924101 : Nat.Prime 924101 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 5, 9241])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p9241, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1040381 : Nat.Prime 1040381 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 11, 4729])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p11, p4729, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1092307 : Nat.Prime 1092307 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 307, 593])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p307, p593, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1143799 : Nat.Prime 1143799 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 190633])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p190633, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1456391 : Nat.Prime 1456391 :=
  prime_of_lucas (a := 23) (fs := [2, 5, 13, 17, 659])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p13, p17, p659, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1805591 : Nat.Prime 1805591 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 103, 1753])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p103, p1753, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1825183 : Nat.Prime 1825183 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 101399])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p101399, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1832543 : Nat.Prime 1832543 :=
  prime_of_lucas (a := 5) (fs := [2, 887, 1033])
    (by decide +kernel) (by decide +kernel) ⟨p2, p887, p1033, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2097133 : Nat.Prime 2097133 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 174761])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p174761, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2288267 : Nat.Prime 2288267 :=
  prime_of_lucas (a := 2) (fs := [2, 359, 3187])
    (by decide +kernel) (by decide +kernel) ⟨p2, p359, p3187, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2396567 : Nat.Prime 2396567 :=
  prime_of_lucas (a := 5) (fs := [2, 311, 3853])
    (by decide +kernel) (by decide +kernel) ⟨p2, p311, p3853, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2471071 : Nat.Prime 2471071 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 5, 7, 7, 41, 41])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p7, p7, p41, p41, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2531869 : Nat.Prime 2531869 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 101, 2089])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p101, p2089, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2796203 : Nat.Prime 2796203 :=
  prime_of_lucas (a := 5) (fs := [2, 23, 89, 683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p23, p89, p683, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2991673 : Nat.Prime 2991673 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 3, 37, 1123])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p37, p1123, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3101279 : Nat.Prime 3101279 :=
  prime_of_lucas (a := 11) (fs := [2, 211, 7349])
    (by decide +kernel) (by decide +kernel) ⟨p2, p211, p7349, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3266209 : Nat.Prime 3266209 :=
  prime_of_lucas (a := 47) (fs := [2, 2, 2, 2, 2, 3, 3, 11, 1031])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p3, p11, p1031, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4174609 : Nat.Prime 4174609 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 3, 29, 2999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p29, p2999, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4194173 : Nat.Prime 4194173 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 17, 37, 1667])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p17, p37, p1667, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4311283 : Nat.Prime 4311283 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 718547])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p718547, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4332299 : Nat.Prime 4332299 :=
  prime_of_lucas (a := 2) (fs := [2, 293, 7393])
    (by decide +kernel) (by decide +kernel) ⟨p2, p293, p7393, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4726031 : Nat.Prime 4726031 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 197, 2399])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p197, p2399, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4955179 : Nat.Prime 4955179 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 41, 20143])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p41, p20143, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5263439 : Nat.Prime 5263439 :=
  prime_of_lucas (a := 11) (fs := [2, 17, 154807])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p154807, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5274701 : Nat.Prime 5274701 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 5, 52747])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p52747, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5393959 : Nat.Prime 5393959 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 857, 1049])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p857, p1049, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6263161 : Nat.Prime 6263161 :=
  prime_of_lucas (a := 29) (fs := [2, 2, 2, 3, 5, 19, 41, 67])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p19, p41, p67, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7378603 : Nat.Prime 7378603 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 7, 11, 15971])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p11, p15971, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7529603 : Nat.Prime 7529603 :=
  prime_of_lucas (a := 2) (fs := [2, 23, 191, 857])
    (by decide +kernel) (by decide +kernel) ⟨p2, p23, p191, p857, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7668029 : Nat.Prime 7668029 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 37, 197, 263])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p37, p197, p263, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8185951 : Nat.Prime 8185951 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 5, 5, 18191])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p5, p18191, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8387581 : Nat.Prime 8387581 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 43, 3251])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p43, p3251, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8966101 : Nat.Prime 8966101 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 5, 11, 11, 13, 19])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p5, p11, p11, p13, p19, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9295849 : Nat.Prime 9295849 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 3, 3, 41, 47, 67])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p41, p47, p67, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p11474849 : Nat.Prime 11474849 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 7, 11, 4657])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p7, p11, p4657, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13421747 : Nat.Prime 13421747 :=
  prime_of_lucas (a := 2) (fs := [2, 13, 163, 3167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p163, p3167, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p13750519 : Nat.Prime 13750519 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 17, 113, 1193])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p17, p113, p1193, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14260523 : Nat.Prime 14260523 :=
  prime_of_lucas (a := 2) (fs := [2, 619, 11519])
    (by decide +kernel) (by decide +kernel) ⟨p2, p619, p11519, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14404021 : Nat.Prime 14404021 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 431, 557])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p431, p557, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14571553 : Nat.Prime 14571553 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 2, 3, 151787])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p151787, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p16776187 : Nat.Prime 16776187 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 7, 399433])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p399433, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p16777213 : Nat.Prime 16777213 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 23, 89, 683])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p23, p89, p683, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p19810289 : Nat.Prime 19810289 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 179, 6917])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p179, p6917, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p22744031 : Nat.Prime 22744031 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 599, 3797])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p599, p3797, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p24677623 : Nat.Prime 24677623 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 3, 3, 50777])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p3, p50777, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p24744719 : Nat.Prime 24744719 :=
  prime_of_lucas (a := 17) (fs := [2, 59, 209701])
    (by decide +kernel) (by decide +kernel) ⟨p2, p59, p209701, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p26354701 : Nat.Prime 26354701 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 3, 5, 5, 43, 227])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p5, p5, p43, p227, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p32322523 : Nat.Prime 32322523 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 31, 173777])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p31, p173777, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p38105957 : Nat.Prime 38105957 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 241, 5647])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p241, p5647, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p55823941 : Nat.Prime 55823941 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 5, 103, 3011])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p103, p3011, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p57984337 : Nat.Prime 57984337 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 3, 3, 3, 3, 44741])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p3, p3, p3, p44741, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p59837539 : Nat.Prime 59837539 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 1559, 6397])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p1559, p6397, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p62678087 : Nat.Prime 62678087 :=
  prime_of_lucas (a := 5) (fs := [2, 757, 41399])
    (by decide +kernel) (by decide +kernel) ⟨p2, p757, p41399, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p64103989 : Nat.Prime 64103989 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 13, 163, 2521])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p13, p163, p2521, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p66840941 : Nat.Prime 66840941 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 5, 17, 29, 6779])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p17, p29, p6779, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p67106813 : Nat.Prime 67106813 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 29, 257, 2251])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p29, p257, p2251, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p69384697 : Nat.Prime 69384697 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 31, 179, 521])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p31, p179, p521, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p71213143 : Nat.Prime 71213143 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 11, 13, 71, 167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p11, p13, p71, p167, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p74871449 : Nat.Prime 74871449 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 31, 301901])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p31, p301901, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p77471279 : Nat.Prime 77471279 :=
  prime_of_lucas (a := 7) (fs := [2, 17, 1123, 2029])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p1123, p2029, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p93857773 : Nat.Prime 93857773 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 61, 128221])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p61, p128221, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p94051589 : Nat.Prime 94051589 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 97, 223, 1087])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p97, p223, p1087, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p95326999 : Nat.Prime 95326999 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 13, 47, 26003])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p13, p47, p26003, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p101716243 : Nat.Prime 101716243 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 43, 394249])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p43, p394249, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p109561373 : Nat.Prime 109561373 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 19, 151, 9547])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p19, p151, p9547, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p115089463 : Nat.Prime 115089463 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 37, 172807])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p37, p172807, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p130397489 : Nat.Prime 130397489 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 13, 23, 97, 281])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p13, p23, p97, p281, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p134152189 : Nat.Prime 134152189 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 283, 39503])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p283, p39503, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p138969239 : Nat.Prime 138969239 :=
  prime_of_lucas (a := 13) (fs := [2, 137, 277, 1831])
    (by decide +kernel) (by decide +kernel) ⟨p2, p137, p277, p1831, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p175272463 : Nat.Prime 175272463 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 29, 335771])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p29, p335771, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p193603309 : Nat.Prime 193603309 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 31, 59, 8821])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p31, p59, p8821, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p237219337 : Nat.Prime 237219337 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 3, 137, 24049])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p137, p24049, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p239457187 : Nat.Prime 239457187 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 23, 578399])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p23, p578399, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p268434941 : Nat.Prime 268434941 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 13421747])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p13421747, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p295244461 : Nat.Prime 295244461 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 3, 5, 7, 37, 2111])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p5, p7, p37, p2111, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p306226241 : Nat.Prime 306226241 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 5, 73, 13109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p5, p73, p13109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p330220859 : Nat.Prime 330220859 :=
  prime_of_lucas (a := 6) (fs := [2, 11, 11, 71, 19219])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p11, p71, p19219, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p333105239 : Nat.Prime 333105239 :=
  prime_of_lucas (a := 11) (fs := [2, 41, 79, 51421])
    (by decide +kernel) (by decide +kernel) ⟨p2, p41, p79, p51421, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p357267863 : Nat.Prime 357267863 :=
  prime_of_lucas (a := 5) (fs := [2, 7, 79, 323027])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p79, p323027, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p419824891 : Nat.Prime 419824891 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 5, 347, 4481])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p5, p347, p4481, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p512828321 : Nat.Prime 512828321 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 5, 43, 131, 569])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p5, p43, p131, p569, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p536870779 : Nat.Prime 536870779 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 17, 5263439])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p17, p5263439, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p536903681 : Nat.Prime 536903681 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 29, 113])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p5, p29, p113, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p603384973 : Nat.Prime 603384973 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 2207, 22783])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p2207, p22783, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p686859223 : Nat.Prime 686859223 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 47, 349, 997])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p47, p349, p997, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p687839617 : Nat.Prime 687839617 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 2, 2, 2, 3, 3, 41, 14563])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p41, p14563, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p700722509 : Nat.Prime 700722509 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 19, 23, 400871])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p19, p23, p400871, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p704296993 : Nat.Prime 704296993 :=
  prime_of_lucas (a := 15) (fs := [2, 2, 2, 2, 2, 3, 7, 7, 7, 73, 293])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p7, p7, p7, p73, p293, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p715827883 : Nat.Prime 715827883 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 7, 11, 31, 151, 331])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p11, p31, p151, p331, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p801356713 : Nat.Prime 801356713 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 13, 89, 28859])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p13, p89, p28859, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p851591927 : Nat.Prime 851591927 :=
  prime_of_lucas (a := 5) (fs := [2, 37, 37, 311027])
    (by decide +kernel) (by decide +kernel) ⟨p2, p37, p37, p311027, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p891596789 : Nat.Prime 891596789 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 877, 254161])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p877, p254161, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p905177017 : Nat.Prime 905177017 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 3, 317, 39659])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p317, p39659, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p971471117 : Nat.Prime 971471117 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 11, 29, 61, 1783])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p11, p29, p61, p1783, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p972112007 : Nat.Prime 972112007 :=
  prime_of_lucas (a := 5) (fs := [2, 5791, 83933])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5791, p83933, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1073741309 : Nat.Prime 1073741309 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 547, 490741])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p547, p490741, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1164819169 : Nat.Prime 1164819169 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 2, 3, 3, 19, 212869])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p3, p19, p212869, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1251154999 : Nat.Prime 1251154999 :=
  prime_of_lucas (a := 15) (fs := [2, 3, 3, 3, 3, 3, 3, 347, 2473])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p3, p3, p347, p2473, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1290582589 : Nat.Prime 1290582589 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 47, 2288267])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p47, p2288267, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1423316023 : Nat.Prime 1423316023 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 237219337])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p237219337, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1466701073 : Nat.Prime 1466701073 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 1093, 83869])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p1093, p83869, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1945569347 : Nat.Prime 1945569347 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 138969239])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p138969239, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2134673311 : Nat.Prime 2134673311 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 5, 7, 11, 924101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p7, p11, p924101, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2147482621 : Nat.Prime 2147482621 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 5, 53, 163, 1381])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p53, p163, p1381, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2381767307 : Nat.Prime 2381767307 :=
  prime_of_lucas (a := 2) (fs := [2, 19, 62678087])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p62678087, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2407761107 : Nat.Prime 2407761107 :=
  prime_of_lucas (a := 2) (fs := [2, 157, 7668029])
    (by decide +kernel) (by decide +kernel) ⟨p2, p157, p7668029, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2817187973 : Nat.Prime 2817187973 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 704296993])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p704296993, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3807243409 : Nat.Prime 3807243409 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 2, 3, 19, 4174609])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p19, p4174609, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3817746887 : Nat.Prime 3817746887 :=
  prime_of_lucas (a := 5) (fs := [2, 131, 14571553])
    (by decide +kernel) (by decide +kernel) ⟨p2, p131, p14571553, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4030319681 : Nat.Prime 4030319681 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 5, 41, 307189])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p5, p41, p307189, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4304863463 : Nat.Prime 4304863463 :=
  prime_of_lucas (a := 5) (fs := [2, 659, 3266209])
    (by decide +kernel) (by decide +kernel) ⟨p2, p659, p3266209, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4398506381 : Nat.Prime 4398506381 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 89, 2471071])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p89, p2471071, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5609753203 : Nat.Prime 5609753203 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 233, 409, 9811])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p233, p409, p9811, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7198300469 : Nat.Prime 7198300469 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 239, 7529603])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p239, p7529603, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8122225679 : Nat.Prime 8122225679 :=
  prime_of_lucas (a := 14) (fs := [2, 7, 19, 59, 673, 769])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p19, p59, p673, p769, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8589930491 : Nat.Prime 8589930491 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 751, 1143799])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p751, p1143799, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8831418697 : Nat.Prime 8831418697 :=
  prime_of_lucas (a := 15) (fs := [2, 2, 2, 3, 3, 41, 2991673])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p41, p2991673, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9292958833 : Nat.Prime 9292958833 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 3, 193603309])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p193603309, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p12887190917 : Nat.Prime 12887190917 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 31, 557, 186587])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p31, p557, p186587, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p16655261951 : Nat.Prime 16655261951 :=
  prime_of_lucas (a := 22) (fs := [2, 5, 5, 333105239])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p333105239, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p17168164567 : Nat.Prime 17168164567 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 761, 537143])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p761, p537143, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p17179869053 : Nat.Prime 17179869053 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 67, 64103989])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p67, p64103989, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p20258117483 : Nat.Prime 20258117483 :=
  prime_of_lucas (a := 2) (fs := [2, 283, 691, 51797])
    (by decide +kernel) (by decide +kernel) ⟨p2, p283, p691, p51797, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p21790685003 : Nat.Prime 21790685003 :=
  prime_of_lucas (a := 2) (fs := [2, 19, 41, 139, 100621])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p41, p139, p100621, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p24348803497 : Nat.Prime 24348803497 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 41, 24744719])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p41, p24744719, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p25401971219 : Nat.Prime 25401971219 :=
  prime_of_lucas (a := 2) (fs := [2, 13, 13, 29, 83, 31223])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p13, p29, p83, p31223, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p28515033607 : Nat.Prime 28515033607 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 17, 53, 5274701])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p17, p53, p5274701, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p32735129351 : Nat.Prime 32735129351 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 5, 7, 11, 53, 137, 1171])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p7, p11, p53, p137, p1171, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p34359672829 : Nat.Prime 34359672829 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 13, 521, 422753])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p13, p521, p422753, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p38286382829 : Nat.Prime 38286382829 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 43, 10651, 20899])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p43, p10651, p20899, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p39244719581 : Nat.Prime 39244719581 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 5, 11, 101, 127, 13907])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p11, p101, p127, p13907, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p43387542949 : Nat.Prime 43387542949 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 19, 463, 411007])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p19, p463, p411007, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p44812605433 : Nat.Prime 44812605433 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 7, 7, 38105957])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p7, p7, p38105957, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p55245100879 : Nat.Prime 55245100879 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 11, 59, 107, 193, 229])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p11, p59, p107, p193, p229, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p56690094893 : Nat.Prime 56690094893 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 151, 93857773])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p151, p93857773, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p57162415369 : Nat.Prime 57162415369 :=
  prime_of_lucas (a := 14) (fs := [2, 2, 2, 3, 2381767307])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p2381767307, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p58326720421 : Nat.Prime 58326720421 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 972112007])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p972112007, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p62829235873 : Nat.Prime 62829235873 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 2, 3, 3, 3, 13, 19, 37, 73, 109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p3, p3, p13, p19, p37, p73, p109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p65404294913 : Nat.Prime 65404294913 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 11, 613, 37889])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, p11, p613, p37889, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p65470258703 : Nat.Prime 65470258703 :=
  prime_of_lucas (a := 5) (fs := [2, 32735129351])
    (by decide +kernel) (by decide +kernel) ⟨p2, p32735129351, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p68685922301 : Nat.Prime 68685922301 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 5, 686859223])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p686859223, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p77112495599 : Nat.Prime 77112495599 :=
  prime_of_lucas (a := 29) (fs := [2, 31, 251, 4955179])
    (by decide +kernel) (by decide +kernel) ⟨p2, p31, p251, p4955179, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p81575127251 : Nat.Prime 81575127251 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 5, 5, 19, 41, 418871])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p5, p19, p41, p418871, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p83759354999 : Nat.Prime 83759354999 :=
  prime_of_lucas (a := 11) (fs := [2, 11, 3807243409])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p3807243409, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p84577817521 : Nat.Prime 84577817521 :=
  prime_of_lucas (a := 44) (fs := [2, 2, 2, 2, 3, 3, 3, 5, 7, 19, 37, 73, 109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p3, p3, p5, p7, p19, p37, p73, p109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p106676526403 : Nat.Prime 106676526403 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 431, 13750519])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p431, p13750519, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p136444436599 : Nat.Prime 136444436599 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 109, 191, 1092307])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p109, p191, p1092307, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p137438887933 : Nat.Prime 137438887933 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3817746887])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3817746887, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p138743056783 : Nat.Prime 138743056783 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 11, 700722509])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p11, p700722509, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p146092820983 : Nat.Prime 146092820983 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 24348803497])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p24348803497, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p154450059347 : Nat.Prime 154450059347 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 61, 115089463])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p61, p115089463, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p173863562771 : Nat.Prime 173863562771 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 19, 37, 107, 181, 1277])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p19, p37, p107, p181, p1277, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p234899583713 : Nat.Prime 234899583713 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 2, 67, 109561373])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p67, p109561373, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p255445311949 : Nat.Prime 255445311949 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 107, 109, 1825183])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p107, p109, p1825183, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p258411317123 : Nat.Prime 258411317123 :=
  prime_of_lucas (a := 5) (fs := [2, 7, 19, 971471117])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p19, p971471117, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p274877906813 : Nat.Prime 274877906813 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 17, 31, 130397489])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p17, p31, p130397489, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p370216069253 : Nat.Prime 370216069253 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 743, 8741, 14251])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p743, p8741, p14251, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p448799378857 : Nat.Prime 448799378857 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 23, 83, 463, 21157])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p23, p83, p463, p21157, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p454633517381 : Nat.Prime 454633517381 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 7, 283, 11474849])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p7, p283, p11474849, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p513270604927 : Nat.Prime 513270604927 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 28515033607])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p28515033607, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p549755813881 : Nat.Prime 549755813881 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 3, 3, 3, 5, 7, 13, 19, 37, 73, 109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p3, p5, p7, p13, p19, p37, p73, p109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p612043202581 : Nat.Prime 612043202581 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 29, 73, 239, 20161])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p29, p73, p239, p20161, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p736696169449 : Nat.Prime 736696169449 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 47, 4217, 154873])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p47, p4217, p154873, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p883470018227 : Nat.Prime 883470018227 :=
  prime_of_lucas (a := 2) (fs := [2, 31, 179, 3119, 25523])
    (by decide +kernel) (by decide +kernel) ⟨p2, p31, p179, p3119, p25523, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p948625513817 : Nat.Prime 948625513817 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 131, 905177017])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p131, p905177017, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1099507417087 : Nat.Prime 1099507417087 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 13, 37, 211, 1805591])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p13, p37, p211, p1805591, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1133801897861 : Nat.Prime 1133801897861 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 5, 56690094893])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p56690094893, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1170912812959 : Nat.Prime 1170912812959 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 7, 9292958833])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p9292958833, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1241338461749 : Nat.Prime 1241338461749 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 11, 4030319681])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p11, p4030319681, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1571286208873 : Nat.Prime 1571286208873 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 2, 3, 65470258703])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p65470258703, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2193252397393 : Nat.Prime 2193252397393 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 3, 7, 7, 41, 22744031])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p7, p7, p41, p22744031, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2198889037819 : Nat.Prime 2198889037819 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 11, 257, 14404021])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p11, p257, p14404021, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2288413353601 : Nat.Prime 2288413353601 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 31, 43, 5419])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p3, p3, p5, p5, p11, p31, p43, p5419, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2512946873159 : Nat.Prime 2512946873159 :=
  prime_of_lucas (a := 7) (fs := [2, 38873, 32322523])
    (by decide +kernel) (by decide +kernel) ⟨p2, p38873, p32322523, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2550395264957 : Nat.Prime 2550395264957 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 11, 1013, 1753, 4663])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p11, p1013, p1753, p4663, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3063205348837 : Nat.Prime 3063205348837 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 54013, 4726031])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p54013, p4726031, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4382784629491 : Nat.Prime 4382784629491 :=
  prime_of_lucas (a := 11) (fs := [2, 3, 5, 146092820983])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p146092820983, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4398046511093 : Nat.Prime 4398046511093 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13, 84577817521])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p84577817521, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6704873678771 : Nat.Prime 6704873678771 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 929, 1223, 590131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p929, p1223, p590131, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7041805416131 : Nat.Prime 7041805416131 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 83, 89, 95326999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p83, p89, p95326999, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7935420455701 : Nat.Prime 7935420455701 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 5, 47, 307, 317, 5783])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p5, p47, p307, p317, p5783, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8796093022141 : Nat.Prime 8796093022141 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 5, 103, 1423316023])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p103, p1423316023, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9427717253239 : Nat.Prime 9427717253239 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 1571286208873])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p1571286208873, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p17592186027967 : Nat.Prime 17592186027967 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 11, 313, 851591927])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p313, p851591927, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p17592186042367 : Nat.Prime 17592186042367 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 13, 683, 330220859])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p13, p683, p330220859, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p23085754894513 : Nat.Prime 23085754894513 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 3, 3, 3, 181, 295244461])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p3, p3, p181, p295244461, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p27329760754319 : Nat.Prime 27329760754319 :=
  prime_of_lucas (a := 11) (fs := [2, 11, 11, 269, 419824891])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p11, p269, p419824891, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p34173816839593 : Nat.Prime 34173816839593 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 17, 83759354999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p17, p83759354999, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p35184372023293 : Nat.Prime 35184372023293 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 43, 127, 536903681])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p43, p127, p536903681, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p43249412717453 : Nat.Prime 43249412717453 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 839, 12887190917])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p839, p12887190917, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p70368744169469 : Nat.Prime 70368744169469 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 17592186042367])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p17592186042367, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p82736602353659 : Nat.Prime 82736602353659 :=
  prime_of_lucas (a := 2) (fs := [2, 11, 36973, 101716243])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p36973, p101716243, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p96014850662639 : Nat.Prime 96014850662639 :=
  prime_of_lucas (a := 19) (fs := [2, 41, 1170912812959])
    (by decide +kernel) (by decide +kernel) ⟨p2, p41, p1170912812959, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p102396542214431 : Nat.Prime 102396542214431 :=
  prime_of_lucas (a := 11) (fs := [2, 5, 28661, 357267863])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p28661, p357267863, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p124405761071771 : Nat.Prime 124405761071771 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 317, 39244719581])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p317, p39244719581, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p140737488338939 : Nat.Prime 140737488338939 :=
  prime_of_lucas (a := 2) (fs := [2, 70368744169469])
    (by decide +kernel) (by decide +kernel) ⟨p2, p70368744169469, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p174579250025423 : Nat.Prime 174579250025423 :=
  prime_of_lucas (a := 5) (fs := [2, 11, 7935420455701])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p7935420455701, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p188838076235999 : Nat.Prime 188838076235999 :=
  prime_of_lucas (a := 7) (fs := [2, 7, 619, 21790685003])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p619, p21790685003, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p241359850370153 : Nat.Prime 241359850370153 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 59, 439, 1164819169])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p59, p439, p1164819169, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p281440616447999 : Nat.Prime 281440616447999 :=
  prime_of_lucas (a := 13) (fs := [2, 7, 17, 71, 16655261951])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p17, p71, p16655261951, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p282744426298723 : Nat.Prime 282744426298723 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 853, 55245100879])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p853, p55245100879, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p301464823641721 : Nat.Prime 301464823641721 :=
  prime_of_lucas (a := 19) (fs := [2, 2, 2, 3, 5, 349, 7198300469])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p349, p7198300469, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p377676152471999 : Nat.Prime 377676152471999 :=
  prime_of_lucas (a := 19) (fs := [2, 188838076235999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p188838076235999, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p381630216513421 : Nat.Prime 381630216513421 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 3, 5, 7, 7, 7, 71, 103, 281747])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p5, p7, p7, p7, p71, p103, p281747, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p408784449176297 : Nat.Prime 408784449176297 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 479, 106676526403])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p479, p106676526403, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p455742751136297 : Nat.Prime 455742751136297 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 13, 101, 43387542949])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p13, p101, p43387542949, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p488619603172133 : Nat.Prime 488619603172133 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 31, 7549, 7577, 68891])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p31, p7549, p7577, p68891, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p562949684985847 : Nat.Prime 562949684985847 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 41, 2288413353601])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p41, p2288413353601, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p708746028588799 : Nat.Prime 708746028588799 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 193, 612043202581])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p193, p612043202581, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p923434607867311 : Nat.Prime 923434607867311 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 3, 5, 7, 7, 11, 11, 31, 55823941])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p7, p7, p11, p11, p31, p55823941, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1125899906318303 : Nat.Prime 1125899906318303 :=
  prime_of_lucas (a := 5) (fs := [2, 67, 103, 81575127251])
    (by decide +kernel) (by decide +kernel) ⟨p2, p67, p103, p81575127251, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2251799811588091 : Nat.Prime 2251799811588091 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 5, 541, 138743056783])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p541, p138743056783, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2522428602881023 : Nat.Prime 2522428602881023 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 11, 11, 11, 23, 107, 14260523])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p11, p11, p11, p23, p107, p14260523, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4503599623176187 : Nat.Prime 4503599623176187 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 13, 127, 454633517381])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p13, p127, p454633517381, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5632924194261173 : Nat.Prime 5632924194261173 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 61, 23085754894513])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p61, p23085754894513, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8989607068696511 : Nat.Prime 8989607068696511 :=
  prime_of_lucas (a := 23) (fs := [2, 5, 43, 89, 234899583713])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p43, p89, p234899583713, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9590938976770423 : Nat.Prime 9590938976770423 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 227, 7041805416131])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p227, p7041805416131, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p10293313751405129 : Nat.Prime 10293313751405129 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 19, 97, 111467, 6263161])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p19, p97, p111467, p6263161, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p11265848388522347 : Nat.Prime 11265848388522347 :=
  prime_of_lucas (a := 2) (fs := [2, 5632924194261173])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5632924194261173, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p12009587552900437 : Nat.Prime 12009587552900437 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 383, 607, 4304863463])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p383, p607, p4304863463, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14026608724466903 : Nat.Prime 14026608724466903 :=
  prime_of_lucas (a := 5) (fs := [2, 103, 883, 77112495599])
    (by decide +kernel) (by decide +kernel) ⟨p2, p103, p883, p77112495599, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p15330945155778167 : Nat.Prime 15330945155778167 :=
  prime_of_lucas (a := 5) (fs := [2, 19, 6917, 58326720421])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p6917, p58326720421, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p16266134864805589 : Nat.Prime 16266134864805589 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 7, 11059, 1945569347])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p7, p11059, p1945569347, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p18014398508433403 : Nat.Prime 18014398508433403 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 23, 971, 44812605433])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p23, p971, p44812605433, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p32772875179256711 : Nat.Prime 32772875179256711 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 47, 83, 191, 4398506381])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p47, p83, p191, p4398506381, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p36028797014769661 : Nat.Prime 36028797014769661 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 5, 211, 948625513817])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p5, p211, p948625513817, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p53721440996757371 : Nat.Prime 53721440996757371 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 19, 282744426298723])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p19, p282744426298723, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p72057525317402623 : Nat.Prime 72057525317402623 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 12009587552900437])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p12009587552900437, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p77717156064099353 : Nat.Prime 77717156064099353 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 17, 23, 109, 197, 457, 2531869])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p17, p23, p109, p197, p457, p2531869, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p82761417505601767 : Nat.Prime 82761417505601767 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 3, 73, 107, 65404294913])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p73, p107, p65404294913, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p105891856811990833 : Nat.Prime 105891856811990833 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 2, 3, 11, 11, 19, 19, 23, 227, 691, 13999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p11, p11, p19, p19, p23, p227, p691, p13999, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p117138117808419581 : Nat.Prime 117138117808419581 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 61, 96014850662639])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p61, p96014850662639, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p117331705060561001 : Nat.Prime 117331705060561001 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 5, 5, 5, 31, 149, 25401971219])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p5, p5, p5, p31, p149, p25401971219, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p144115188075854843 : Nat.Prime 144115188075854843 :=
  prime_of_lucas (a := 2) (fs := [2, 7, 11, 73, 83, 154450059347])
    (by decide +kernel) (by decide +kernel) ⟨p2, p7, p11, p73, p83, p154450059347, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p162661348648055891 : Nat.Prime 162661348648055891 :=
  prime_of_lucas (a := 6) (fs := [2, 5, 16266134864805589])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p16266134864805589, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p196637251075540267 : Nat.Prime 196637251075540267 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 32772875179256711])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p32772875179256711, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p230936478373995551 : Nat.Prime 230936478373995551 :=
  prime_of_lucas (a := 22) (fs := [2, 5, 5, 13, 13, 27329760754319])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p13, p13, p27329760754319, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p262268787409410799 : Nat.Prime 262268787409410799 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 71, 181, 1133801897861])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p71, p181, p1133801897861, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p288212783965667263 : Nat.Prime 288212783965667263 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 13, 29, 743, 57162415369])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p13, p29, p743, p57162415369, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p312065041252928107 : Nat.Prime 312065041252928107 :=
  prime_of_lucas (a := 28) (fs := [2, 3, 11, 13, 293, 1241338461749])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p13, p293, p1241338461749, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p410878624914807677 : Nat.Prime 410878624914807677 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 11, 17, 910369, 603384973])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p11, p17, p910369, p603384973, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p436572386620805737 : Nat.Prime 436572386620805737 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 3, 7, 3391, 255445311949])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p7, p3391, p255445311949, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p455447362316116271 : Nat.Prime 455447362316116271 :=
  prime_of_lucas (a := 17) (fs := [2, 5, 23, 79, 97, 258411317123])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p23, p79, p97, p258411317123, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p576460683583946747 : Nat.Prime 576460683583946747 :=
  prime_of_lucas (a := 2) (fs := [2, 13, 127, 174579250025423])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p127, p174579250025423, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p692163235081391417 : Nat.Prime 692163235081391417 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 7, 41, 301464823641721])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p7, p41, p301464823641721, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1143914305352105471 : Nat.Prime 1143914305352105471 :=
  prime_of_lucas (a := 14) (fs := [2, 5, 251, 455742751136297])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p251, p455742751136297, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1236820117856631983 : Nat.Prime 1236820117856631983 :=
  prime_of_lucas (a := 5) (fs := [2, 1009, 8185951, 74871449])
    (by decide +kernel) (by decide +kernel) ⟨p2, p1009, p8185951, p74871449, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1386435180365343109 : Nat.Prime 1386435180365343109 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 3, 7, 11, 13, 19, 29, 29, 2407761107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p7, p11, p13, p19, p29, p29, p2407761107, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1405657413701034973 : Nat.Prime 1405657413701034973 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 117138117808419581])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p117138117808419581, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1872390247517568643 : Nat.Prime 1872390247517568643 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 312065041252928107])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p312065041252928107, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2017612633061982079 : Nat.Prime 2017612633061982079 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 17, 53, 124405761071771])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p17, p53, p124405761071771, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2256300521863809583 : Nat.Prime 2256300521863809583 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 7, 53721440996757371])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p53721440996757371, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2305913380105420801 : Nat.Prime 2305913380105420801 :=
  prime_of_lucas (a := 19) (fs := [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 5, 11, 13, 41, 61, 331, 1321])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p2, p3, p3, p5, p5, p11, p13, p41, p61, p331, p1321, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4441720463841765911 : Nat.Prime 4441720463841765911 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 13, 37, 923434607867311])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p13, p37, p923434607867311, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4447457986103614987 : Nat.Prime 4447457986103614987 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 7, 105891856811990833])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p105891856811990833, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4524634646510892817 : Nat.Prime 4524634646510892817 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 2, 3, 7, 19, 708746028588799])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p7, p19, p708746028588799, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4611686018426339311 : Nat.Prime 4611686018426339311 :=
  prime_of_lucas (a := 39) (fs := [2, 3, 3, 5, 61, 383, 2193252397393])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p61, p383, p2193252397393, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8973118989740248337 : Nat.Prime 8973118989740248337 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 7, 43, 19810289, 94051589])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p7, p43, p19810289, p94051589, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9223372032559808509 : Nat.Prime 9223372032559808509 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 3, 3, 7, 11, 31, 151, 331, 715827883])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p7, p11, p31, p151, p331, p715827883, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p14195924490177767587 : Nat.Prime 14195924490177767587 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 151, 21269, 736696169449])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p151, p21269, p736696169449, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p23390405631126787223 : Nat.Prime 23390405631126787223 :=
  prime_of_lucas (a := 5) (fs := [2, 17, 41, 491, 34173816839593])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p41, p491, p34173816839593, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p35071253032631224819 : Nat.Prime 35071253032631224819 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 79, 181, 408784449176297])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p79, p181, p408784449176297, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p36893488113059364847 : Nat.Prime 36893488113059364847 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 79, 101, 103, 173, 547, 26354701])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p79, p101, p103, p173, p547, p26354701, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p73782472695210835903 : Nat.Prime 73782472695210835903 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 3, 455447362316116271])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p455447362316116271, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p107792953951703155279 : Nat.Prime 107792953951703155279 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 11, 13, 17, 269, 331, 9257, 8966101])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p13, p17, p269, p331, p9257, p8966101, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p147429837401600556991 : Nat.Prime 147429837401600556991 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 3, 5, 11, 617, 241359850370153])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p11, p617, p241359850370153, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p229884967885698504539 : Nat.Prime 229884967885698504539 :=
  prime_of_lucas (a := 2) (fs := [2, 599, 239457187, 801356713])
    (by decide +kernel) (by decide +kernel) ⟨p2, p599, p239457187, p801356713, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p295147900780232572927 : Nat.Prime 295147900780232572927 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 7, 167, 14026608724466903])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p167, p14026608724466903, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p307046982064737533767 : Nat.Prime 307046982064737533767 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 59, 73, 79, 181, 211, 307, 1832543])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p59, p73, p79, p181, p211, p307, p1832543, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p338445078279571437451 : Nat.Prime 338445078279571437451 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 5, 5, 2256300521863809583])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p5, p2256300521863809583, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p550074312189320631961 : Nat.Prime 550074312189320631961 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 3, 5, 13, 23, 15330945155778167])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p13, p23, p15330945155778167, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p553730588065113133601 : Nat.Prime 553730588065113133601 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 2, 2, 2, 5, 5, 692163235081391417])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p5, p5, p692163235081391417, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p589288725135086119753 : Nat.Prime 589288725135086119753 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 7, 47, 179, 929, 448799378857])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p7, p47, p179, p929, p448799378857, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p590295810358680485887 : Nat.Prime 590295810358680485887 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 23, 89, 683, 2796203, 2796203])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p23, p89, p683, p2796203, p2796203, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p828551860982289879601 : Nat.Prime 828551860982289879601 :=
  prime_of_lucas (a := 28) (fs := [2, 2, 2, 2, 3, 5, 5, 11, 613, 102396542214431])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p3, p5, p5, p11, p613, p102396542214431, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1063665301356703505381 : Nat.Prime 1063665301356703505381 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 43, 1236820117856631983])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p43, p1236820117856631983, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1180591616319364792063 : Nat.Prime 1180591616319364792063 :=
  prime_of_lucas (a := 11) (fs := [2, 3, 3, 13, 43, 117331705060561001])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p13, p43, p117331705060561001, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2361183241434818412511 : Nat.Prime 2361183241434818412511 :=
  prime_of_lucas (a := 7) (fs := [2, 3, 3, 5, 317, 82761417505601767])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p5, p317, p82761417505601767, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2778140070946910787937 : Nat.Prime 2778140070946910787937 :=
  prime_of_lucas (a := 11) (fs := [2, 2, 2, 2, 2, 3, 7, 13, 17, 17, 6329, 173863562771])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p7, p13, p17, p17, p6329, p173863562771, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3512604104342958774269 : Nat.Prime 3512604104342958774269 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 7, 67, 1872390247517568643])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p67, p1872390247517568643, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4722366482869645082621 : Nat.Prime 4722366482869645082621 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 7, 29, 113, 10293313751405129])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p7, p29, p113, p10293313751405129, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5681542991286258420679 : Nat.Prime 5681542991286258420679 :=
  prime_of_lucas (a := 11) (fs := [2, 3, 3, 3, 3, 35071253032631224819])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p3, p35071253032631224819, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6190911500358029702953 : Nat.Prime 6190911500358029702953 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 2, 3, 19, 19, 193, 21277, 40361, 4311283])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p19, p19, p193, p21277, p40361, p4311283, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p7131694406218819612519 : Nat.Prime 7131694406218819612519 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 7, 2687, 6703, 9427717253239])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p2687, p6703, p9427717253239, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p8144342363719607070601 : Nat.Prime 8144342363719607070601 :=
  prime_of_lucas (a := 19) (fs := [2, 2, 2, 3, 3, 5, 5, 4524634646510892817])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p3, p5, p5, p4524634646510892817, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9444732965739290165183 : Nat.Prime 9444732965739290165183 :=
  prime_of_lucas (a := 5) (fs := [2, 17, 29, 241, 919, 43249412717453])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p29, p241, p919, p43249412717453, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p18889465650003604144063 : Nat.Prime 18889465650003604144063 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 3, 7, 643, 77717156064099353])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p7, p643, p77717156064099353, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p27781400709469107879371 : Nat.Prime 27781400709469107879371 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 2778140070946910787937])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p2778140070946910787937, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p37778931862819722756091 : Nat.Prime 37778931862819722756091 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 5, 7, 7, 7, 13, 19, 37, 73, 109, 5609753203])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p5, p7, p7, p7, p13, p19, p37, p73, p109, p5609753203, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p67162545534084981282119 : Nat.Prime 67162545534084981282119 :=
  prime_of_lucas (a := 11) (fs := [2, 431, 479, 162661348648055891])
    (by decide +kernel) (by decide +kernel) ⟨p2, p431, p479, p162661348648055891, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p75557863725776347594751 : Nat.Prime 75557863725776347594751 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 5, 5, 29, 53, 196637251075540267])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p5, p29, p53, p196637251075540267, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p114788245427577428708483 : Nat.Prime 114788245427577428708483 :=
  prime_of_lucas (a := 2) (fs := [2, 13, 311, 14195924490177767587])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p311, p14195924490177767587, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p151115727451828630028287 : Nat.Prime 151115727451828630028287 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 809, 4447457986103614987])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p809, p4447457986103614987, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p169441559947924618881907 : Nat.Prime 169441559947924618881907 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 17, 553730588065113133601])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p17, p553730588065113133601, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p302231454903657293545469 : Nat.Prime 302231454903657293545469 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 7, 31, 151, 2305913380105420801])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p7, p31, p151, p2305913380105420801, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p604462909807314587287487 : Nat.Prime 604462909807314587287487 :=
  prime_of_lucas (a := 5) (fs := [2, 19, 47, 338445078279571437451])
    (by decide +kernel) (by decide +kernel) ⟨p2, p19, p47, p338445078279571437451, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p958470368890168998113881 : Nat.Prime 958470368890168998113881 :=
  prime_of_lucas (a := 13) (fs := [2, 2, 2, 3, 5, 7, 823, 1386435180365343109])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p5, p7, p823, p1386435180365343109, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1173315994287513199517939 : Nat.Prime 1173315994287513199517939 :=
  prime_of_lucas (a := 2) (fs := [2, 269, 491, 4441720463841765911])
    (by decide +kernel) (by decide +kernel) ⟨p2, p269, p491, p4441720463841765911, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1208925819613529663078143 : Nat.Prime 1208925819613529663078143 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 3, 67162545534084981282119])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p67162545534084981282119, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1220968105675820095948219 : Nat.Prime 1220968105675820095948219 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 3, 67, 773, 436572386620805737])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p3, p67, p773, p436572386620805737, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1770059389752160945953373 : Nat.Prime 1770059389752160945953373 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 11, 13, 19, 23, 262268787409410799])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p11, p13, p19, p23, p262268787409410799, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2417851638103358442567679 : Nat.Prime 2417851638103358442567679 :=
  prime_of_lucas (a := 6) (fs := [2, 3, 43, 59, 113, 1405657413701034973])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p43, p59, p113, p1405657413701034973, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4835703278458516698693119 : Nat.Prime 4835703278458516698693119 :=
  prime_of_lucas (a := 11) (fs := [2, 11, 373, 589288725135086119753])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p373, p589288725135086119753, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9671369663428885978284031 : Nat.Prime 9671369663428885978284031 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 5, 13, 17, 107, 139, 257, 381630216513421])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p13, p17, p107, p139, p257, p381630216513421, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p15922058383091707715744363 : Nat.Prime 15922058383091707715744363 :=
  prime_of_lucas (a := 2) (fs := [2, 29, 31, 31, 2503, 2711, 33647, 1251154999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p29, p31, p31, p2503, p2711, p33647, p1251154999, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p19342813113834066795298781 : Nat.Prime 19342813113834066795298781 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 7, 23, 139, 687839617, 62829235873])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p7, p23, p139, p687839617, p62829235873, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p26782518298555418572811657 : Nat.Prime 26782518298555418572811657 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 14563, 229884967885698504539])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p14563, p229884967885698504539, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p38685626227668133585354751 : Nat.Prime 38685626227668133585354751 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 5, 5, 19, 8144342363719607070601])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p5, p19, p8144342363719607070601, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p77371252455336267172806623 : Nat.Prime 77371252455336267172806623 :=
  prime_of_lucas (a := 5) (fs := [2, 11, 619, 5681542991286258420679])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p619, p5681542991286258420679, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p154742504910672534093955069 : Nat.Prime 154742504910672534093955069 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 11, 137, 797, 953, 11265848388522347])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p11, p137, p797, p953, p11265848388522347, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p309485009821345060134846461 : Nat.Prime 309485009821345060134846461 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 5, 13963, 8122225679, 136444436599])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p13963, p8122225679, p136444436599, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p618970019642690137449037567 : Nat.Prime 618970019642690137449037567 :=
  prime_of_lucas (a := 5) (fs := [2, 3, 43, 683, 3512604104342958774269])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p43, p683, p3512604104342958774269, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1237940036979537265551212543 : Nat.Prime 1237940036979537265551212543 :=
  prime_of_lucas (a := 5) (fs := [2, 13, 281, 169441559947924618881907])
    (by decide +kernel) (by decide +kernel) ⟨p2, p13, p281, p169441559947924618881907, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2475880078570760549798182909 : Nat.Prime 2475880078570760549798182909 :=
  prime_of_lucas (a := 6) (fs := [2, 2, 3, 3, 11, 331, 2817187973, 6704873678771])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p11, p331, p2817187973, p6704873678771, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p4951457925686613044256309247 : Nat.Prime 4951457925686613044256309247 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 3, 7, 41, 958470368890168998113881])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p7, p41, p958470368890168998113881, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p6944479252059789228019875067 : Nat.Prime 6944479252059789228019875067 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 3, 41, 41, 277, 828551860982289879601])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p3, p41, p41, p277, p828551860982289879601, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p9903444756419316284869574653 : Nat.Prime 9903444756419316284869574653 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 97, 33479, 57984337, 4382784629491])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p97, p33479, p57984337, p4382784629491, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p16103540773046185323661100569 : Nat.Prime 16103540773046185323661100569 :=
  prime_of_lucas (a := 7) (fs := [2, 2, 2, 3, 11, 257, 773, 307046982064737533767])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p3, p11, p257, p773, p307046982064737533767, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p19807040628566084398385987573 : Nat.Prime 19807040628566084398385987573 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 311, 15922058383091707715744363])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p311, p15922058383091707715744363, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p31075037007432132746802580237 : Nat.Prime 31075037007432132746802580237 :=
  prime_of_lucas (a := 5) (fs := [2, 2, 3, 3, 3, 7, 1753, 9295849, 2522428602881023])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p7, p1753, p9295849, p2522428602881023, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p39614081257132168796503539709 : Nat.Prime 39614081257132168796503539709 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 13, 1456391, 69384697, 2512946873159])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p13, p1456391, p69384697, p2512946873159, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p79228162514259833993915531263 : Nat.Prime 79228162514259833993915531263 :=
  prime_of_lucas (a := 10) (fs := [2, 3, 7, 13, 821, 1559, 306226241, 370216069253])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p13, p821, p1559, p306226241, p370216069253, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p158456325028528657594897661951 : Nat.Prime 158456325028528657594897661951 :=
  prime_of_lucas (a := 7) (fs := [2, 5, 5, 37, 73, 1173315994287513199517939])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p37, p73, p1173315994287513199517939, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p316912650057057315189795323903 : Nat.Prime 316912650057057315189795323903 :=
  prime_of_lucas (a := 5) (fs := [2, 158456325028528657594897661951])
    (by decide +kernel) (by decide +kernel) ⟨p2, p158456325028528657594897661951, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p633825300114114700748350554109 : Nat.Prime 633825300114114700748350554109 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 7, 29, 131, 73783, 8973118989740248337])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p7, p29, p131, p73783, p8973118989740248337, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1267650600228229401496703074301 : Nat.Prime 1267650600228229401496703074301 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 5, 29, 113, 1321, 7127, 410878624914807677])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p29, p113, p1321, p7127, p410878624914807677, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2142036657807501194539916270129 : Nat.Prime 2142036657807501194539916270129 :=
  prime_of_lucas (a := 3) (fs := [2, 2, 2, 2, 13, 179, 9293, 6190911500358029702953])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p13, p179, p9293, p6190911500358029702953, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2535301200456458802993406410493 : Nat.Prime 2535301200456458802993406410493 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 173039, 1220968105675820095948219])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p173039, p1220968105675820095948219, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5070602400617769700807459991551 : Nat.Prime 5070602400617769700807459991551 :=
  prime_of_lucas (a := 17) (fs := [2, 3, 5, 5, 13, 23, 23, 89, 311, 769, 230936478373995551])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p5, p5, p13, p23, p23, p89, p311, p769, p230936478373995551, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p10141204801825835211972551835647 : Nat.Prime 10141204801825835211972551835647 :=
  prime_of_lucas (a := 5) (fs := [2, 37, 139, 557, 1770059389752160945953373])
    (by decide +kernel) (by decide +kernel) ⟨p2, p37, p139, p557, p1770059389752160945953373, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p20282409603651670388762879197151 : Nat.Prime 20282409603651670388762879197151 :=
  prime_of_lucas (a := 29) (fs := [2, 5, 5, 379, 419, 57241, 91331, 488619603172133])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p5, p379, p419, p57241, p91331, p488619603172133, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p34595041857893574673792883343883 : Nat.Prime 34595041857893574673792883343883 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 7, 61, 3797, 14519, 322571, 4332299, 175272463])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p7, p61, p3797, p14519, p322571, p4332299, p175272463, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p40564819207303340777525758394303 : Nat.Prime 40564819207303340777525758394303 :=
  prime_of_lucas (a := 5) (fs := [2, 20282409603651670388762879197151])
    (by decide +kernel) (by decide +kernel) ⟨p2, p20282409603651670388762879197151, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p81129638414606681660604624666623 : Nat.Prime 81129638414606681660604624666623 :=
  prime_of_lucas (a := 5) (fs := [2, 11, 229, 16103540773046185323661100569])
    (by decide +kernel) (by decide +kernel) ⟨p2, p11, p229, p16103540773046185323661100569, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p162258967344203542046509285507069 : Nat.Prime 162258967344203542046509285507069 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 3, 11, 13, 193993, 1290582589, 377676152471999])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p11, p13, p193993, p1290582589, p377676152471999, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p324518553658426726783156020575711 : Nat.Prime 324518553658426726783156020575711 :=
  prime_of_lucas (a := 13) (fs := [2, 5, 53, 109, 401, 613, 977, 23390405631126787223])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p53, p109, p401, p613, p977, p23390405631126787223, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p649037107316853453566312041148411 : Nat.Prime 649037107316853453566312041148411 :=
  prime_of_lucas (a := 2) (fs := [2, 5, 328327, 5393959, 2134673311, 17168164567])
    (by decide +kernel) (by decide +kernel) ⟨p2, p5, p328327, p5393959, p2134673311, p17168164567, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1298074214633706907132624082302973 : Nat.Prime 1298074214633706907132624082302973 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 29, 24677623, 513270604927, 883470018227])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p29, p24677623, p513270604927, p883470018227, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2596148429262691447782378519396349 : Nat.Prime 2596148429262691447782378519396349 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 101, 2142036657807501194539916270129])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p101, p2142036657807501194539916270129, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p3340293377188417459696003174522081 : Nat.Prime 3340293377188417459696003174522081 :=
  prime_of_lucas (a := 26) (fs := [2, 2, 2, 2, 2, 3, 5, 7, 11, 37, 643, 517457, 2396567, 3063205348837])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p2, p2, p2, p3, p5, p7, p11, p37, p643, p517457, p2396567, p3063205348837, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5192296858534827626278696515534839 : Nat.Prime 5192296858534827626278696515534839 :=
  prime_of_lucas (a := 11) (fs := [2, 17, 3229, 7378603, 77471279, 82736602353659])
    (by decide +kernel) (by decide +kernel) ⟨p2, p17, p3229, p7378603, p77471279, p82736602353659, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p10384593717069655257060992658440059 : Nat.Prime 10384593717069655257060992658440059 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 249229, 6944479252059789228019875067])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p249229, p6944479252059789228019875067, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p20769187434139310514121985316880373 : Nat.Prime 20769187434139310514121985316880373 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 13, 12853, 31075037007432132746802580237])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p13, p12853, p31075037007432132746802580237, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p41538374868259731562312492052905981 : Nat.Prime 41538374868259731562312492052905981 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 17, 38286382829, 1063665301356703505381])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p17, p38286382829, p1063665301356703505381, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p66461399789245793645190353014017203 : Nat.Prime 66461399789245793645190353014017203 :=
  prime_of_lucas (a := 2) (fs := [2, 106781, 485447, 66840941, 9590938976770423])
    (by decide +kernel) (by decide +kernel) ⟨p2, p106781, p485447, p66840941, p9590938976770423, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p83076749697871615828819807676923901 : Nat.Prime 83076749697871615828819807676923901 :=
  prime_of_lucas (a := 10) (fs := [2, 2, 5, 5, 619, 877, 5987, 157189, 637603, 2550395264957])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p5, p619, p877, p5987, p157189, p637603, p2550395264957, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p166153499395743231657639615353847803 : Nat.Prime 166153499395743231657639615353847803 :=
  prime_of_lucas (a := 2) (fs := [2, 83076749697871615828819807676923901])
    (by decide +kernel) (by decide +kernel) ⟨p2, p83076749697871615828819807676923901, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p332306998946228968225951765067988989 : Nat.Prime 332306998946228968225951765067988989 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 10163, 71213143, 114788245427577428708483])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p10163, p71213143, p114788245427577428708483, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p664613997892457936451903530135977981 : Nat.Prime 664613997892457936451903530135977981 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 67, 71, 1613, 3121, 3253, 21841, 321367, 20258117483])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p67, p71, p1613, p3121, p3253, p21841, p321367, p20258117483, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p1329227995784915872903807060280344061 : Nat.Prime 1329227995784915872903807060280344061 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 66461399789245793645190353014017203])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p66461399789245793645190353014017203, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p2658455991569793966875751163398979579 : Nat.Prime 2658455991569793966875751163398979579 :=
  prime_of_lucas (a := 3) (fs := [2, 3, 79, 97, 257, 673, 3101279, 107792953951703155279])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p79, p97, p257, p673, p3101279, p107792953951703155279, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p5316911903911500977350890647577427963 : Nat.Prime 5316911903911500977350890647577427963 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 11, 311, 607, 59837539, 7131694406218819612519])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p11, p311, p607, p59837539, p7131694406218819612519, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p10633823966279326983230456482242756541 : Nat.Prime 10633823966279326983230456482242756541 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 5, 47, 109, 34595041857893574673792883343883])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p5, p47, p109, p34595041857893574673792883343883, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p21267647932558653966451905765230772221 : Nat.Prime 21267647932558653966451905765230772221 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 5, 149, 191, 55717, 512828321, 891596789, 1466701073])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p5, p149, p191, p55717, p512828321, p891596789, p1466701073, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p42535295865117307932921808336784982013 : Nat.Prime 42535295865117307932921808336784982013 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 59, 83, 149, 8831418697, 550074312189320631961])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p59, p83, p149, p8831418697, p550074312189320631961, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p85070591730234615863537808848728358909 : Nat.Prime 85070591730234615863537808848728358909 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 6367, 3340293377188417459696003174522081])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p6367, p3340293377188417459696003174522081, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p170141183460469231731687303715615670269 : Nat.Prime 170141183460469231731687303715615670269 :=
  prime_of_lucas (a := 2) (fs := [2, 2, 3, 3, 3, 11, 19, 251, 4051, 266839, 27781400709469107879371])
    (by decide +kernel) (by decide +kernel) ⟨p2, p2, p3, p3, p3, p11, p19, p251, p4051, p266839, p27781400709469107879371, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem p680564733841876924565565973428713816059 : Nat.Prime 680564733841876924565565973428713816059 :=
  prime_of_lucas (a := 2) (fs := [2, 3, 43, 127, 18713, 41443, 26782518298555418572811657])
    (by decide +kernel) (by decide +kernel) ⟨p2, p3, p43, p127, p18713, p41443, p26782518298555418572811657, trivial⟩
    (by decide +kernel) (by decide +kernel)

private theorem rejects {m j k p : ℕ} (hj : j < k) (hk : k ≤ m)
    (hp : p.Prime) (heq : 2 ^ (m + 1) - 2 ^ j - 2 ^ k - 1 = p) :
    ¬ OMA.S_oeis_a000225.AllComposite m := by
  intro hc
  apply hc j k hj hk
  rwa [heq]

end MersenneCert

open MersenneCert in
theorem OMA.solution : OMA.R_oeis_a000225_R1_H1_R1.H1 := by
  intro m hm hc
  interval_cases m
  · exact ⟨0, by decide +kernel⟩
  · exact ⟨1, by decide +kernel⟩
  · exact (rejects (m := 2) (j := 0) (k := 2)
      (by decide +kernel) (by decide +kernel) p2 (by decide +kernel) hc).elim
  · exact ⟨2, by decide +kernel⟩
  · exact (rejects (m := 4) (j := 1) (k := 4)
      (by decide +kernel) (by decide +kernel) p13 (by decide +kernel) hc).elim
  · exact (rejects (m := 5) (j := 1) (k := 3)
      (by decide +kernel) (by decide +kernel) p53 (by decide +kernel) hc).elim
  · exact (rejects (m := 6) (j := 1) (k := 4)
      (by decide +kernel) (by decide +kernel) p109 (by decide +kernel) hc).elim
  · exact ⟨3, by decide +kernel⟩
  · exact (rejects (m := 8) (j := 2) (k := 3)
      (by decide +kernel) (by decide +kernel) p499 (by decide +kernel) hc).elim
  · exact (rejects (m := 9) (j := 1) (k := 3)
      (by decide +kernel) (by decide +kernel) p1013 (by decide +kernel) hc).elim
  · exact (rejects (m := 10) (j := 1) (k := 4)
      (by decide +kernel) (by decide +kernel) p2029 (by decide +kernel) hc).elim
  · exact (rejects (m := 11) (j := 1) (k := 9)
      (by decide +kernel) (by decide +kernel) p3581 (by decide +kernel) hc).elim
  · exact (rejects (m := 12) (j := 1) (k := 8)
      (by decide +kernel) (by decide +kernel) p7933 (by decide +kernel) hc).elim
  · exact (rejects (m := 13) (j := 1) (k := 5)
      (by decide +kernel) (by decide +kernel) p16349 (by decide +kernel) hc).elim
  · exact (rejects (m := 14) (j := 1) (k := 4)
      (by decide +kernel) (by decide +kernel) p32749 (by decide +kernel) hc).elim
  · exact ⟨4, by decide +kernel⟩
  · exact (rejects (m := 16) (j := 2) (k := 3)
      (by decide +kernel) (by decide +kernel) p131059 (by decide +kernel) hc).elim
  · exact (rejects (m := 17) (j := 1) (k := 3)
      (by decide +kernel) (by decide +kernel) p262133 (by decide +kernel) hc).elim
  · exact (rejects (m := 18) (j := 1) (k := 4)
      (by decide +kernel) (by decide +kernel) p524269 (by decide +kernel) hc).elim
  · exact (rejects (m := 19) (j := 1) (k := 13)
      (by decide +kernel) (by decide +kernel) p1040381 (by decide +kernel) hc).elim
  · exact (rejects (m := 20) (j := 1) (k := 4)
      (by decide +kernel) (by decide +kernel) p2097133 (by decide +kernel) hc).elim
  · exact (rejects (m := 21) (j := 1) (k := 7)
      (by decide +kernel) (by decide +kernel) p4194173 (by decide +kernel) hc).elim
  · exact (rejects (m := 22) (j := 1) (k := 10)
      (by decide +kernel) (by decide +kernel) p8387581 (by decide +kernel) hc).elim
  · exact (rejects (m := 23) (j := 2) (k := 10)
      (by decide +kernel) (by decide +kernel) p16776187 (by decide +kernel) hc).elim
  · exact (rejects (m := 24) (j := 1) (k := 24)
      (by decide +kernel) (by decide +kernel) p16777213 (by decide +kernel) hc).elim
  · exact (rejects (m := 25) (j := 1) (k := 11)
      (by decide +kernel) (by decide +kernel) p67106813 (by decide +kernel) hc).elim
  · exact (rejects (m := 26) (j := 1) (k := 16)
      (by decide +kernel) (by decide +kernel) p134152189 (by decide +kernel) hc).elim
  · exact (rejects (m := 27) (j := 1) (k := 9)
      (by decide +kernel) (by decide +kernel) p268434941 (by decide +kernel) hc).elim
  · exact (rejects (m := 28) (j := 2) (k := 7)
      (by decide +kernel) (by decide +kernel) p536870779 (by decide +kernel) hc).elim
  · exact (rejects (m := 29) (j := 1) (k := 9)
      (by decide +kernel) (by decide +kernel) p1073741309 (by decide +kernel) hc).elim
  · exact (rejects (m := 30) (j := 1) (k := 10)
      (by decide +kernel) (by decide +kernel) p2147482621 (by decide +kernel) hc).elim
  · exact ⟨5, by decide +kernel⟩
  · exact (rejects (m := 32) (j := 2) (k := 12)
      (by decide +kernel) (by decide +kernel) p8589930491 (by decide +kernel) hc).elim
  · exact (rejects (m := 33) (j := 1) (k := 7)
      (by decide +kernel) (by decide +kernel) p17179869053 (by decide +kernel) hc).elim
  · exact (rejects (m := 34) (j := 1) (k := 16)
      (by decide +kernel) (by decide +kernel) p34359672829 (by decide +kernel) hc).elim
  · exact (rejects (m := 35) (j := 1) (k := 25)
      (by decide +kernel) (by decide +kernel) p68685922301 (by decide +kernel) hc).elim
  · exact (rejects (m := 36) (j := 1) (k := 16)
      (by decide +kernel) (by decide +kernel) p137438887933 (by decide +kernel) hc).elim
  · exact (rejects (m := 37) (j := 1) (k := 7)
      (by decide +kernel) (by decide +kernel) p274877906813 (by decide +kernel) hc).elim
  · exact (rejects (m := 38) (j := 1) (k := 2)
      (by decide +kernel) (by decide +kernel) p549755813881 (by decide +kernel) hc).elim
  · exact (rejects (m := 39) (j := 14) (k := 22)
      (by decide +kernel) (by decide +kernel) p1099507417087 (by decide +kernel) hc).elim
  · exact (rejects (m := 40) (j := 2) (k := 27)
      (by decide +kernel) (by decide +kernel) p2198889037819 (by decide +kernel) hc).elim
  · exact (rejects (m := 41) (j := 1) (k := 3)
      (by decide +kernel) (by decide +kernel) p4398046511093 (by decide +kernel) hc).elim
  · exact (rejects (m := 42) (j := 1) (k := 6)
      (by decide +kernel) (by decide +kernel) p8796093022141 (by decide +kernel) hc).elim
  · exact (rejects (m := 43) (j := 6) (k := 14)
      (by decide +kernel) (by decide +kernel) p17592186027967 (by decide +kernel) hc).elim
  · exact (rejects (m := 44) (j := 1) (k := 16)
      (by decide +kernel) (by decide +kernel) p35184372023293 (by decide +kernel) hc).elim
  · exact (rejects (m := 45) (j := 1) (k := 13)
      (by decide +kernel) (by decide +kernel) p70368744169469 (by decide +kernel) hc).elim
  · exact (rejects (m := 46) (j := 2) (k := 14)
      (by decide +kernel) (by decide +kernel) p140737488338939 (by decide +kernel) hc).elim
  · exact (rejects (m := 47) (j := 19) (k := 35)
      (by decide +kernel) (by decide +kernel) p281440616447999 (by decide +kernel) hc).elim
  · exact (rejects (m := 48) (j := 3) (k := 28)
      (by decide +kernel) (by decide +kernel) p562949684985847 (by decide +kernel) hc).elim
  · exact (rejects (m := 49) (j := 5) (k := 19)
      (by decide +kernel) (by decide +kernel) p1125899906318303 (by decide +kernel) hc).elim
  · exact (rejects (m := 50) (j := 2) (k := 21)
      (by decide +kernel) (by decide +kernel) p2251799811588091 (by decide +kernel) hc).elim
  · exact (rejects (m := 51) (j := 2) (k := 22)
      (by decide +kernel) (by decide +kernel) p4503599623176187 (by decide +kernel) hc).elim
  · exact (rejects (m := 52) (j := 6) (k := 44)
      (by decide +kernel) (by decide +kernel) p8989607068696511 (by decide +kernel) hc).elim
  · exact (rejects (m := 53) (j := 2) (k := 20)
      (by decide +kernel) (by decide +kernel) p18014398508433403 (by decide +kernel) hc).elim
  · exact (rejects (m := 54) (j := 1) (k := 22)
      (by decide +kernel) (by decide +kernel) p36028797014769661 (by decide +kernel) hc).elim
  · exact (rejects (m := 55) (j := 20) (k := 36)
      (by decide +kernel) (by decide +kernel) p72057525317402623 (by decide +kernel) hc).elim
  · exact (rejects (m := 56) (j := 2) (k := 10)
      (by decide +kernel) (by decide +kernel) p144115188075854843 (by decide +kernel) hc).elim
  · exact (rejects (m := 57) (j := 6) (k := 44)
      (by decide +kernel) (by decide +kernel) p288212783965667263 (by decide +kernel) hc).elim
  · exact (rejects (m := 58) (j := 2) (k := 36)
      (by decide +kernel) (by decide +kernel) p576460683583946747 (by decide +kernel) hc).elim
  · exact (rejects (m := 59) (j := 9) (k := 53)
      (by decide +kernel) (by decide +kernel) p1143914305352105471 (by decide +kernel) hc).elim
  · exact (rejects (m := 60) (j := 7) (k := 58)
      (by decide +kernel) (by decide +kernel) p2017612633061982079 (by decide +kernel) hc).elim
  · exact (rejects (m := 61) (j := 4) (k := 20)
      (by decide +kernel) (by decide +kernel) p4611686018426339311 (by decide +kernel) hc).elim
  · exact (rejects (m := 62) (j := 1) (k := 32)
      (by decide +kernel) (by decide +kernel) p9223372032559808509 (by decide +kernel) hc).elim
  · exact ⟨6, by decide +kernel⟩
  · exact (rejects (m := 64) (j := 4) (k := 35)
      (by decide +kernel) (by decide +kernel) p36893488113059364847 (by decide +kernel) hc).elim
  · exact (rejects (m := 65) (j := 6) (k := 52)
      (by decide +kernel) (by decide +kernel) p73782472695210835903 (by decide +kernel) hc).elim
  · exact (rejects (m := 66) (j := 6) (k := 57)
      (by decide +kernel) (by decide +kernel) p147429837401600556991 (by decide +kernel) hc).elim
  · exact (rejects (m := 67) (j := 30) (k := 42)
      (by decide +kernel) (by decide +kernel) p295147900780232572927 (by decide +kernel) hc).elim
  · exact (rejects (m := 68) (j := 23) (k := 24)
      (by decide +kernel) (by decide +kernel) p590295810358680485887 (by decide +kernel) hc).elim
  · exact (rejects (m := 69) (j := 8) (k := 42)
      (by decide +kernel) (by decide +kernel) p1180591616319364792063 (by decide +kernel) hc).elim
  · exact (rejects (m := 70) (j := 5) (k := 22)
      (by decide +kernel) (by decide +kernel) p2361183241434818412511 (by decide +kernel) hc).elim
  · exact (rejects (m := 71) (j := 1) (k := 17)
      (by decide +kernel) (by decide +kernel) p4722366482869645082621 (by decide +kernel) hc).elim
  · exact (rejects (m := 72) (j := 6) (k := 18)
      (by decide +kernel) (by decide +kernel) p9444732965739290165183 (by decide +kernel) hc).elim
  · exact (rejects (m := 73) (j := 6) (k := 48)
      (by decide +kernel) (by decide +kernel) p18889465650003604144063 (by decide +kernel) hc).elim
  · exact (rejects (m := 74) (j := 2) (k := 37)
      (by decide +kernel) (by decide +kernel) p37778931862819722756091 (by decide +kernel) hc).elim
  · exact (rejects (m := 75) (j := 29) (k := 37)
      (by decide +kernel) (by decide +kernel) p75557863725776347594751 (by decide +kernel) hc).elim
  · exact (rejects (m := 76) (j := 15) (k := 24)
      (by decide +kernel) (by decide +kernel) p151115727451828630028287 (by decide +kernel) hc).elim
  · exact (rejects (m := 77) (j := 1) (k := 17)
      (by decide +kernel) (by decide +kernel) p302231454903657293545469 (by decide +kernel) hc).elim
  · exact (rejects (m := 78) (j := 6) (k := 16)
      (by decide +kernel) (by decide +kernel) p604462909807314587287487 (by decide +kernel) hc).elim
  · exact (rejects (m := 79) (j := 8) (k := 40)
      (by decide +kernel) (by decide +kernel) p1208925819613529663078143 (by decide +kernel) hc).elim
  · exact (rejects (m := 80) (j := 11) (k := 50)
      (by decide +kernel) (by decide +kernel) p2417851638103358442567679 (by decide +kernel) hc).elim
  · exact (rejects (m := 81) (j := 9) (k := 17)
      (by decide +kernel) (by decide +kernel) p4835703278458516698693119 (by decide +kernel) hc).elim
  · exact (rejects (m := 82) (j := 18) (k := 65)
      (by decide +kernel) (by decide +kernel) p9671369663428885978284031 (by decide +kernel) hc).elim
  · exact (rejects (m := 83) (j := 1) (k := 5)
      (by decide +kernel) (by decide +kernel) p19342813113834066795298781 (by decide +kernel) hc).elim
  · exact (rejects (m := 84) (j := 20) (k := 22)
      (by decide +kernel) (by decide +kernel) p38685626227668133585354751 (by decide +kernel) hc).elim
  · exact (rejects (m := 85) (j := 5) (k := 23)
      (by decide +kernel) (by decide +kernel) p77371252455336267172806623 (by decide +kernel) hc).elim
  · exact (rejects (m := 86) (j := 1) (k := 28)
      (by decide +kernel) (by decide +kernel) p154742504910672534093955069 (by decide +kernel) hc).elim
  · exact (rejects (m := 87) (j := 1) (k := 33)
      (by decide +kernel) (by decide +kernel) p309485009821345060134846461 (by decide +kernel) hc).elim
  · exact (rejects (m := 88) (j := 8) (k := 19)
      (by decide +kernel) (by decide +kernel) p618970019642690137449037567 (by decide +kernel) hc).elim
  · exact (rejects (m := 89) (j := 27) (k := 61)
      (by decide +kernel) (by decide +kernel) p1237940036979537265551212543 (by decide +kernel) hc).elim
  · exact (rejects (m := 90) (j := 1) (k := 16)
      (by decide +kernel) (by decide +kernel) p2475880078570760549798182909 (by decide +kernel) hc).elim
  · exact (rejects (m := 91) (j := 42) (k := 78)
      (by decide +kernel) (by decide +kernel) p4951457925686613044256309247 (by decide +kernel) hc).elim
  · exact (rejects (m := 92) (j := 1) (k := 76)
      (by decide +kernel) (by decide +kernel) p9903444756419316284869574653 (by decide +kernel) hc).elim
  · exact (rejects (m := 93) (j := 1) (k := 3)
      (by decide +kernel) (by decide +kernel) p19807040628566084398385987573 (by decide +kernel) hc).elim
  · exact (rejects (m := 94) (j := 1) (k := 28)
      (by decide +kernel) (by decide +kernel) p39614081257132168796503539709 (by decide +kernel) hc).elim
  · exact (rejects (m := 95) (j := 20) (k := 52)
      (by decide +kernel) (by decide +kernel) p79228162514259833993915531263 (by decide +kernel) hc).elim
  · exact (rejects (m := 96) (j := 22) (k := 44)
      (by decide +kernel) (by decide +kernel) p158456325028528657594897661951 (by decide +kernel) hc).elim
  · exact (rejects (m := 97) (j := 23) (k := 45)
      (by decide +kernel) (by decide +kernel) p316912650057057315189795323903 (by decide +kernel) hc).elim
  · exact (rejects (m := 98) (j := 1) (k := 20)
      (by decide +kernel) (by decide +kernel) p633825300114114700748350554109 (by decide +kernel) hc).elim
  · exact (rejects (m := 99) (j := 1) (k := 17)
      (by decide +kernel) (by decide +kernel) p1267650600228229401496703074301 (by decide +kernel) hc).elim
  · exact (rejects (m := 100) (j := 1) (k := 8)
      (by decide +kernel) (by decide +kernel) p2535301200456458802993406410493 (by decide +kernel) hc).elim
  · exact (rejects (m := 101) (j := 12) (k := 68)
      (by decide +kernel) (by decide +kernel) p5070602400617769700807459991551 (by decide +kernel) hc).elim
  · exact (rejects (m := 102) (j := 16) (k := 30)
      (by decide +kernel) (by decide +kernel) p10141204801825835211972551835647 (by decide +kernel) hc).elim
  · exact (rejects (m := 103) (j := 5) (k := 45)
      (by decide +kernel) (by decide +kernel) p20282409603651670388762879197151 (by decide +kernel) hc).elim
  · exact (rejects (m := 104) (j := 6) (k := 46)
      (by decide +kernel) (by decide +kernel) p40564819207303340777525758394303 (by decide +kernel) hc).elim
  · exact (rejects (m := 105) (j := 23) (k := 45)
      (by decide +kernel) (by decide +kernel) p81129638414606681660604624666623 (by decide +kernel) hc).elim
  · exact (rejects (m := 106) (j := 1) (k := 88)
      (by decide +kernel) (by decide +kernel) p162258967344203542046509285507069 (by decide +kernel) hc).elim
  · exact (rejects (m := 107) (j := 5) (k := 9)
      (by decide +kernel) (by decide +kernel) p324518553658426726783156020575711 (by decide +kernel) hc).elim
  · exact (rejects (m := 108) (j := 2) (k := 12)
      (by decide +kernel) (by decide +kernel) p649037107316853453566312041148411 (by decide +kernel) hc).elim
  · exact (rejects (m := 109) (j := 1) (k := 11)
      (by decide +kernel) (by decide +kernel) p1298074214633706907132624082302973 (by decide +kernel) hc).elim
  · exact (rejects (m := 110) (j := 1) (k := 72)
      (by decide +kernel) (by decide +kernel) p2596148429262691447782378519396349 (by decide +kernel) hc).elim
  · exact (rejects (m := 111) (j := 3) (k := 51)
      (by decide +kernel) (by decide +kernel) p5192296858534827626278696515534839 (by decide +kernel) hc).elim
  · exact (rejects (m := 112) (j := 2) (k := 7)
      (by decide +kernel) (by decide +kernel) p10384593717069655257060992658440059 (by decide +kernel) hc).elim
  · exact (rejects (m := 113) (j := 1) (k := 3)
      (by decide +kernel) (by decide +kernel) p20769187434139310514121985316880373 (by decide +kernel) hc).elim
  · exact (rejects (m := 114) (j := 1) (k := 74)
      (by decide +kernel) (by decide +kernel) p41538374868259731562312492052905981 (by decide +kernel) hc).elim
  · exact (rejects (m := 115) (j := 1) (k := 85)
      (by decide +kernel) (by decide +kernel) p83076749697871615828819807676923901 (by decide +kernel) hc).elim
  · exact (rejects (m := 116) (j := 2) (k := 86)
      (by decide +kernel) (by decide +kernel) p166153499395743231657639615353847803 (by decide +kernel) hc).elim
  · exact (rejects (m := 117) (j := 1) (k := 21)
      (by decide +kernel) (by decide +kernel) p332306998946228968225951765067988989 (by decide +kernel) hc).elim
  · exact (rejects (m := 118) (j := 1) (k := 22)
      (by decide +kernel) (by decide +kernel) p664613997892457936451903530135977981 (by decide +kernel) hc).elim
  · exact (rejects (m := 119) (j := 1) (k := 9)
      (by decide +kernel) (by decide +kernel) p1329227995784915872903807060280344061 (by decide +kernel) hc).elim
  · exact (rejects (m := 120) (j := 2) (k := 75)
      (by decide +kernel) (by decide +kernel) p2658455991569793966875751163398979579 (by decide +kernel) hc).elim
  · exact (rejects (m := 121) (j := 2) (k := 96)
      (by decide +kernel) (by decide +kernel) p5316911903911500977350890647577427963 (by decide +kernel) hc).elim
  · exact (rejects (m := 122) (j := 1) (k := 6)
      (by decide +kernel) (by decide +kernel) p10633823966279326983230456482242756541 (by decide +kernel) hc).elim
  · exact (rejects (m := 123) (j := 1) (k := 53)
      (by decide +kernel) (by decide +kernel) p21267647932558653966451905765230772221 (by decide +kernel) hc).elim
  · exact (rejects (m := 124) (j := 1) (k := 44)
      (by decide +kernel) (by decide +kernel) p42535295865117307932921808336784982013 (by decide +kernel) hc).elim
  · exact (rejects (m := 125) (j := 1) (k := 61)
      (by decide +kernel) (by decide +kernel) p85070591730234615863537808848728358909 (by decide +kernel) hc).elim
  · exact (rejects (m := 126) (j := 1) (k := 28)
      (by decide +kernel) (by decide +kernel) p170141183460469231731687303715615670269 (by decide +kernel) hc).elim
  · exact ⟨7, by decide +kernel⟩
  · exact (rejects (m := 128) (j := 2) (k := 71)
      (by decide +kernel) (by decide +kernel) p680564733841876924565565973428713816059 (by decide +kernel) hc).elim
