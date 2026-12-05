import OMAStatements.S_oeis_a394885

-- Problem: oeis-a394885
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a394885.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A394885

open OMA.S_oeis_a394885

theorem dZero : arithmeticDerivative 0 = 0 := by simp [arithmeticDerivative]

theorem dOne : arithmeticDerivative 1 = 0 := by simp [arithmeticDerivative]

theorem dPrime {p : ℕ} (hp : p.Prime) : arithmeticDerivative p = 1 := by
  simp [arithmeticDerivative, hp.primeFactors, hp.factorization, Nat.div_self hp.pos]

private def summand (n p : ℕ) := n.factorization p * (n / p)

private theorem scaledSummand (n p : ℕ) :
    p * summand n p = n.factorization p * n := by
  by_cases h : p ∣ n
  · unfold summand
    calc
      _ = n.factorization p * (n / p * p) := by ring
      _ = _ := by rw [Nat.div_mul_cancel h]
  · simp [summand, Nat.factorization_eq_zero_of_not_dvd h]

private theorem extendSum {n : ℕ} {s : Finset ℕ} (h : n.primeFactors ⊆ s) :
    arithmeticDerivative n = ∑ p ∈ s, summand n p := by
  apply Finset.sum_subset h
  intro p _ hp
  have hz : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
  simp [hz]

theorem dMul (a b : ℕ) :
    arithmeticDerivative (a*b) = a*arithmeticDerivative b + b*arithmeticDerivative a := by
  by_cases ha : a = 0
  · simp [ha, dZero]
  by_cases hb : b = 0
  · simp [hb, dZero]
  let s := a.primeFactors ∪ b.primeFactors
  have hA : a.primeFactors ⊆ s := Finset.subset_union_left
  have hB : b.primeFactors ⊆ s := Finset.subset_union_right
  have hAB : (a*b).primeFactors ⊆ s := by rw [Nat.primeFactors_mul ha hb]
  rw [extendSum hAB, extendSum hA, extendSum hB, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have pos : 0 < p := by
    rcases Finset.mem_union.mp hp with h | h <;> exact (Nat.prime_of_mem_primeFactors h).pos
  apply Nat.eq_of_mul_eq_mul_left pos
  calc
    _ = (a*b).factorization p * (a*b) := scaledSummand _ _
    _ = a*(p*summand b p) + b*(p*summand a p) := by
      rw [scaledSummand, scaledSummand, Nat.factorization_mul ha hb, Finsupp.add_apply]
      ring
    _ = _ := by ring

theorem dPowMul {p : ℕ} (hp : p.Prime) (k m : ℕ) :
    arithmeticDerivative (p^(k+1)*m) =
      p^k*((k+1)*m+p*arithmeticDerivative m) := by
  induction k generalizing m with
  | zero => simp [dMul, dPrime hp, add_comm]
  | succ k ih =>
    rw [pow_succ p (k+1), mul_assoc, ih (p*m), dMul, dPrime hp, pow_succ]
    ring

theorem trap {q x : ℕ} (hq : q.Prime) (hx : 0 < x) (hd : q^q ∣ x) :
    ∀ k : ℕ, (arithmeticDerivative^[k]) x ≠ 0 := by
  obtain ⟨m, rfl⟩ := hd
  have step (u : ℕ) : arithmeticDerivative (q^q*u) = q^q*(u+arithmeticDerivative u) := by
    obtain ⟨k,hk⟩ : ∃ k : ℕ, q = k+1 := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    conv_lhs => arg 1; lhs; rhs; rw [hk]
    rw [dPowMul hq]
    conv_rhs => lhs; rhs; rw [hk]
    rw [pow_succ, ← hk]
    ring
  intro t
  induction t generalizing m with
  | zero => exact hx.ne'
  | succ t ih =>
    rw [Function.iterate_succ_apply, step]
    apply ih
    have hm : 0 < m := Nat.pos_of_mul_pos_left hx
    exact Nat.mul_pos (pow_pos hq.pos _) (by omega)

theorem maxWitness : maxExponent (58*19^18) = 18 := by
  change maxExponent ((2*29)*19^18) = 18
  have h2 : (2:ℕ) ≠ 0 := by decide
  have h29 : (29:ℕ) ≠ 0 := by decide
  have h58 : (2:ℕ)*29 ≠ 0 := by decide
  have h19 : (19:ℕ)^18 ≠ 0 := by decide
  unfold maxExponent
  simp only [Nat.primeFactors_mul h58 h19, Nat.primeFactors_mul h2 h29,
    Nat.primeFactors_prime_pow (by decide : 18 ≠ 0) (by decide : Nat.Prime 19),
    Nat.factorization_mul h58 h19, Nat.factorization_mul h2 h29,
    (show Nat.Prime 19 by decide).factorization_pow]
  have p2 : Nat.Prime 2 := by decide
  have p29 : Nat.Prime 29 := by decide
  simp only [p2.primeFactors, p29.primeFactors, p2.factorization, p29.factorization,
    Finset.sup_union, Finset.sup_singleton, Finsupp.add_apply, Finsupp.single_apply]
  decide

theorem smallCases {x : ℕ} (hx : 0 < x) (hw : x < 58*19^18) (he : maxExponent x = 17) :
    (∃ q : ℕ, q.Prime ∧ q^q ∣ x) ∨
    (∃ m : ℕ, 0 < m ∧ m ≤ 1101 ∧ ¬ 19 ∣ m ∧ x = 19^17*m) ∨
    (∃ m : ℕ, 0 < m ∧ m ≤ 42 ∧ ¬ 23 ∣ m ∧ x = 23^17*m) := by
  have hne : x.primeFactors.Nonempty := by
    by_contra h
    simp [maxExponent, Finset.not_nonempty_iff_eq_empty.mp h] at he
  obtain ⟨p,hp,hh⟩ := Finset.exists_mem_eq_sup x.primeFactors hne (fun r => x.factorization r)
  have hP := Nat.prime_of_mem_primeFactors hp
  have h17 : x.factorization p = 17 := hh.symm.trans he
  by_cases hsmall : p ≤ 17
  · exact Or.inl ⟨p,hP,(hP.pow_dvd_iff_le_factorization hx.ne').2 (h17 ▸ hsmall)⟩
  have hdiv : p^17 ∣ x := (hP.pow_dvd_iff_le_factorization hx.ne').2 h17.ge
  have hlt : p < 29 := by
    by_contra! h
    have h1 : 29^17 ≤ p^17 := Nat.pow_le_pow_left h _
    have h2 := Nat.le_of_dvd hx hdiv
    have h3 : 58*19^18 < 29^17 := by decide
    omega
  obtain ⟨m,hm⟩ := hdiv
  have hpos : 0 < m := by
    rw [hm] at hx
    exact Nat.pos_of_mul_pos_left hx
  have hnd : ¬ p ∣ m := by
    rintro ⟨u,hu⟩
    have h18 : p^18 ∣ x := ⟨u, by rw [hm,hu]; ring⟩
    have := (hP.pow_dvd_iff_le_factorization hx.ne').1 h18
    omega
  have hchoice : p = 19 ∨ p = 23 := by
    have : 18 ≤ p := by omega
    interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | exact False.elim ((by decide : ¬ Nat.Prime _) hP)
  rcases hchoice with rfl | rfl
  · right; left
    refine ⟨m,hpos,?_,hnd,hm⟩
    rw [hm] at hw
    norm_num at hw
    omega
  · right; right
    refine ⟨m,hpos,?_,hnd,hm⟩
    rw [hm] at hw
    norm_num at hw
    omega

end A394885

namespace A394885

abbrev PN := {n : ℕ // n.Prime}

def productP : List PN → ℕ
  | [] => 1
  | r :: t => r.val * productP t

theorem factor_in {q : ℕ} (hq : q.Prime) {l : List PN} (h : q ∣ productP l) :
    ∃ r ∈ l, r.val = q := by
  induction l with
  | nil => exact (hq.not_dvd_one h).elim
  | cons r t ih =>
    rcases hq.dvd_mul.mp h with h | h
    · exact ⟨r, List.mem_cons_self, ((Nat.prime_dvd_prime_iff_eq hq r.property).mp h).symm⟩
    · obtain ⟨s, hs, he⟩ := ih h
      exact ⟨s, List.mem_cons_of_mem _ hs, he⟩

def modPower (m : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, v => v
  | k+1, a, e, v =>
    if e = 0 then v else
    modPower m k (a*a%m) (e/2) (if e%2 = 0 then v else v*a%m)

theorem modPower_spec (m k a e v : ℕ) (h : e < 2^k) :
    (modPower m k a e v : ZMod m) = (v : ZMod m) * (a : ZMod m)^e := by
  induction k generalizing a e v with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, modPower]
  | succ k ih =>
    rw [pow_succ] at h
    have hk : e / 2 < 2^k := by omega
    by_cases ez : e = 0
    · simp [modPower, ez]
    rw [modPower, if_neg ez, ih _ _ _ hk, ZMod.natCast_mod, Nat.cast_mul, ← sq, ← pow_mul]
    split_ifs with he
    · rw [show 2*(e/2) = e by omega]
    · rw [ZMod.natCast_mod, Nat.cast_mul, mul_assoc, ← pow_succ']
      congr 2
      omega

def powerRes (n g e : ℕ) := modPower n 96 g e 1 % n

theorem powerRes_spec {n g e : ℕ} (h : e < 2^96) :
    (powerRes n g e : ZMod n) = (g : ZMod n)^e := by
  simp [powerRes, ZMod.natCast_mod, modPower_spec _ _ _ _ _ h]

def primeTest (n g : ℕ) (fs : List PN) : Bool :=
  decide (n-1 < 2^96) && (productP fs == n-1) && (powerRes n g (n-1) == 1 % n) &&
    fs.all (fun r => powerRes n g ((n-1)/r.val) != 1 % n)

theorem primeTest_sound {n g : ℕ} {fs : List PN} (h : primeTest n g fs = true) : n.Prime := by
  simp only [primeTest, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne] at h
  obtain ⟨⟨⟨hb, hf⟩, he⟩, hall⟩ := h
  apply lucas_primality n (g : ZMod n)
  · rw [← powerRes_spec hb, he, ZMod.natCast_mod, Nat.cast_one]
  · intro q hq hd heq
    obtain ⟨r, hr, rfl⟩ := factor_in hq (hf.symm ▸ hd)
    apply hall r hr
    have hb' : (n-1)/r.val < 2^96 := lt_of_le_of_lt (Nat.div_le_self _ _) hb
    rw [← powerRes_spec hb'] at heq
    have hmod := (ZMod.natCast_eq_natCast_iff' _ 1 n).mp (heq.trans (Nat.cast_one.symm))
    simpa only [powerRes, Nat.mod_mod] using hmod

def cp (n g : ℕ) (fs : List PN) (h : primeTest n g fs = true) : PN := ⟨n, primeTest_sound h⟩

end A394885

namespace A394885
open OMA.S_oeis_a394885

abbrev D := arithmeticDerivative

def pairP : List PN → ℕ × ℕ
  | [] => (1, 0)
  | r :: t =>
    let z := pairP t
    (r.val*z.1, z.1+r.val*z.2)

theorem pairP_spec (mulD : ∀ a b, D (a*b) = a*D b+b*D a)
    (primeD : ∀ {p : ℕ}, p.Prime → D p = 1) (l : List PN) :
    D (pairP l).1 = (pairP l).2 := by
  induction l with
  | nil => simp [pairP, D, arithmeticDerivative]
  | cons r t ih => simp [pairP, mulD, primeD r.property, ih, add_comm]

def target (z : Bool) (x : ℕ) : Prop :=
  if z then ∃ k : ℕ, (D^[k]) x = 0 else ∀ k : ℕ, (D^[k]) x ≠ 0

theorem target_step {z : Bool} {x : ℕ} (hx : 0 < x) (h : target z (D x)) : target z x := by
  cases z
  · intro k
    cases k with
    | zero => exact Nat.ne_of_gt hx
    | succ k => exact (h : ∀ k, (D^[k]) (D x) ≠ 0) k
  · obtain ⟨k, hk⟩ := h
    exact ⟨k+1,hk⟩

def finish (z : Bool) (x : ℕ) :=
  if z then x == 0 else
    decide (0 < x) && (x % 4 == 0 || x % 27 == 0 || x % 3125 == 0)

theorem finish_spec (trapD : ∀ {q x : ℕ}, q.Prime → 0 < x → q^q ∣ x → ∀ k : ℕ, (D^[k]) x ≠ 0)
    {z : Bool} {x : ℕ} (h : finish z x = true) : target z x := by
  cases z
  · simp only [finish, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq,
      Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hx, hm⟩ := h
    rcases hm with (h|h)|h
    · exact trapD Nat.prime_two hx (Nat.dvd_of_mod_eq_zero h)
    · exact trapD Nat.prime_three hx (Nat.dvd_of_mod_eq_zero h)
    · exact trapD (by decide : Nat.Prime 5) hx (Nat.dvd_of_mod_eq_zero h)
  · simp [finish] at h
    exact ⟨0,h⟩

def walk (z : Bool) (p : ℕ) : List (List PN) → ℕ → ℕ → Bool
  | [], k, m => finish z (p^k*m)
  | f :: t, k, m =>
    let v := pairP f
    v.1 == m && decide (0 < m) &&
      match k with
      | 0 => walk z p t 0 v.2
      | j+1 => walk z p t j ((j+1)*m + p*v.2)

theorem walk_spec (mulD : ∀ a b, D (a*b) = a*D b+b*D a)
    (primeD : ∀ {p : ℕ}, p.Prime → D p = 1)
    (powD : ∀ {p : ℕ}, p.Prime → ∀ k m : ℕ, D (p^(k+1)*m) = p^k*((k+1)*m+p*D m))
    (trapD : ∀ {q x : ℕ}, q.Prime → 0 < x → q^q ∣ x → ∀ k : ℕ, (D^[k]) x ≠ 0)
    {z : Bool} {p : ℕ} (hp : p.Prime) (l : List (List PN)) (k m : ℕ)
    (h : walk z p l k m = true) : target z (p^k*m) := by
  induction l generalizing k m with
  | nil => exact finish_spec trapD h
  | cons f t ih =>
    simp only [walk, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨hf, hm⟩, ht⟩ := h
    apply target_step (Nat.mul_pos (pow_pos hp.pos _) hm)
    have hd := pairP_spec mulD primeD f
    rw [hf] at hd
    cases k with
    | zero => simpa [hd] using ih 0 _ ht
    | succ j => rw [powD hp, hd]; exact ih _ _ ht

def batch (p : ℕ) : ℕ → List (List (List PN)) → Bool
  | _, [] => true
  | s, r :: t => (s % p == 0 || walk false p r 17 s) && batch p (s+1) t

theorem batch_spec {p : ℕ}
    (hw : ∀ l k m, walk false p l k m = true → target false (p^k*m))
    (s : ℕ) (rows : List (List (List PN))) (h : batch p s rows = true)
    (m : ℕ) (hl : s ≤ m) (hh : m < s+rows.length) (hn : ¬ p ∣ m) :
    target false (p^17*m) := by
  induction rows generalizing s with
  | nil => simp at hh; omega
  | cons r t ih =>
    simp only [batch, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    simp only [List.length_cons] at hh
    by_cases he : m = s
    · subst m
      exact hw _ _ _ (h.1.resolve_left (fun hz => hn (Nat.dvd_of_mod_eq_zero hz)))
    · exact ih (s+1) h.2 (by omega) (by omega)

end A394885

namespace A394885
open OMA.S_oeis_a394885
def c0 : PN := ⟨2,Nat.prime_two⟩
def c1 := cp 3 2 [c0] rfl
def c2 := cp 5 2 [c0,c0] rfl
def c3 := cp 7 3 [c0,c1] rfl
def c4 := cp 11 2 [c0,c2] rfl
def c5 := cp 13 2 [c0,c0,c1] rfl
def c6 := cp 17 3 [c0,c0,c0,c0] rfl
def c7 := cp 19 2 [c0,c1,c1] rfl
def c8 := cp 23 5 [c0,c4] rfl
def c9 := cp 29 2 [c0,c0,c3] rfl
def c10 := cp 31 3 [c0,c1,c2] rfl
def c11 := cp 37 2 [c0,c0,c1,c1] rfl
def c12 := cp 41 6 [c0,c0,c0,c2] rfl
def c13 := cp 43 3 [c0,c1,c3] rfl
def c14 := cp 47 5 [c0,c8] rfl
def c15 := cp 53 2 [c0,c0,c5] rfl
def c16 := cp 59 2 [c0,c9] rfl
def c17 := cp 61 2 [c0,c0,c1,c2] rfl
def c18 := cp 67 2 [c0,c1,c4] rfl
def c19 := cp 71 7 [c0,c2,c3] rfl
def c20 := cp 73 5 [c0,c0,c0,c1,c1] rfl
def c21 := cp 79 3 [c0,c1,c5] rfl
def c22 := cp 83 2 [c0,c12] rfl
def c23 := cp 89 3 [c0,c0,c0,c4] rfl
def c24 := cp 97 5 [c0,c0,c0,c0,c0,c1] rfl
def c25 := cp 101 2 [c0,c0,c2,c2] rfl
def c26 := cp 103 5 [c0,c1,c6] rfl
def c27 := cp 107 2 [c0,c15] rfl
def c28 := cp 109 6 [c0,c0,c1,c1,c1] rfl
def c29 := cp 113 3 [c0,c0,c0,c0,c3] rfl
def c30 := cp 127 3 [c0,c1,c1,c3] rfl
def c31 := cp 131 2 [c0,c2,c5] rfl
def c32 := cp 137 3 [c0,c0,c0,c6] rfl
def c33 := cp 139 2 [c0,c1,c8] rfl
def c34 := cp 149 2 [c0,c0,c11] rfl
def c35 := cp 151 6 [c0,c1,c2,c2] rfl
def c36 := cp 157 5 [c0,c0,c1,c5] rfl
def c37 := cp 163 2 [c0,c1,c1,c1,c1] rfl
def c38 := cp 167 5 [c0,c22] rfl
def c39 := cp 173 2 [c0,c0,c13] rfl
def c40 := cp 179 2 [c0,c23] rfl
def c41 := cp 181 2 [c0,c0,c1,c1,c2] rfl
def c42 := cp 191 19 [c0,c2,c7] rfl
def c43 := cp 193 5 [c0,c0,c0,c0,c0,c0,c1] rfl
def c44 := cp 197 2 [c0,c0,c3,c3] rfl
def c45 := cp 199 3 [c0,c1,c1,c4] rfl
def c46 := cp 211 2 [c0,c1,c2,c3] rfl
def c47 := cp 223 3 [c0,c1,c11] rfl
def c48 := cp 227 2 [c0,c29] rfl
def c49 := cp 229 6 [c0,c0,c1,c7] rfl
def c50 := cp 233 3 [c0,c0,c0,c9] rfl
def c51 := cp 239 7 [c0,c3,c6] rfl
def c52 := cp 241 7 [c0,c0,c0,c0,c1,c2] rfl
def c53 := cp 251 6 [c0,c2,c2,c2] rfl
def c54 := cp 257 3 [c0,c0,c0,c0,c0,c0,c0,c0] rfl
def c55 := cp 263 5 [c0,c31] rfl
def c56 := cp 269 2 [c0,c0,c18] rfl
def c57 := cp 271 6 [c0,c1,c1,c1,c2] rfl
def c58 := cp 277 5 [c0,c0,c1,c8] rfl
def c59 := cp 281 3 [c0,c0,c0,c2,c3] rfl
def c60 := cp 283 3 [c0,c1,c14] rfl
def c61 := cp 293 2 [c0,c0,c20] rfl
def c62 := cp 307 5 [c0,c1,c1,c6] rfl
def c63 := cp 311 17 [c0,c2,c10] rfl
def c64 := cp 313 10 [c0,c0,c0,c1,c5] rfl
def c65 := cp 317 2 [c0,c0,c21] rfl
def c66 := cp 331 3 [c0,c1,c2,c4] rfl
def c67 := cp 337 10 [c0,c0,c0,c0,c1,c3] rfl
def c68 := cp 347 2 [c0,c39] rfl
def c69 := cp 349 2 [c0,c0,c1,c9] rfl
def c70 := cp 353 3 [c0,c0,c0,c0,c0,c4] rfl
def c71 := cp 359 7 [c0,c40] rfl
def c72 := cp 367 6 [c0,c1,c17] rfl
def c73 := cp 373 2 [c0,c0,c1,c10] rfl
def c74 := cp 379 2 [c0,c1,c1,c1,c3] rfl
def c75 := cp 383 5 [c0,c42] rfl
def c76 := cp 389 2 [c0,c0,c24] rfl
def c77 := cp 397 5 [c0,c0,c1,c1,c4] rfl
def c78 := cp 401 3 [c0,c0,c0,c0,c2,c2] rfl
def c79 := cp 409 21 [c0,c0,c0,c1,c6] rfl
def c80 := cp 419 2 [c0,c4,c7] rfl
def c81 := cp 421 2 [c0,c0,c1,c2,c3] rfl
def c82 := cp 431 7 [c0,c2,c13] rfl
def c83 := cp 433 5 [c0,c0,c0,c0,c1,c1,c1] rfl
def c84 := cp 439 15 [c0,c1,c20] rfl
def c85 := cp 443 2 [c0,c5,c6] rfl
def c86 := cp 449 3 [c0,c0,c0,c0,c0,c0,c3] rfl
def c87 := cp 457 13 [c0,c0,c0,c1,c7] rfl
def c88 := cp 461 2 [c0,c0,c2,c8] rfl
def c89 := cp 463 3 [c0,c1,c3,c4] rfl
def c90 := cp 467 2 [c0,c50] rfl
def c91 := cp 479 13 [c0,c51] rfl
def c92 := cp 487 3 [c0,c1,c1,c1,c1,c1] rfl
def c93 := cp 491 2 [c0,c2,c3,c3] rfl
def c94 := cp 499 7 [c0,c1,c22] rfl
def c95 := cp 503 5 [c0,c53] rfl
def c96 := cp 509 2 [c0,c0,c30] rfl
def c97 := cp 521 3 [c0,c0,c0,c2,c5] rfl
def c98 := cp 523 2 [c0,c1,c1,c9] rfl
def c99 := cp 541 2 [c0,c0,c1,c1,c1,c2] rfl
def c100 := cp 547 2 [c0,c1,c3,c5] rfl
def c101 := cp 557 2 [c0,c0,c33] rfl
def c102 := cp 563 2 [c0,c59] rfl
def c103 := cp 569 3 [c0,c0,c0,c19] rfl
def c104 := cp 571 3 [c0,c1,c2,c7] rfl
def c105 := cp 577 5 [c0,c0,c0,c0,c0,c0,c1,c1] rfl
def c106 := cp 587 2 [c0,c61] rfl
def c107 := cp 593 3 [c0,c0,c0,c0,c11] rfl
def c108 := cp 599 7 [c0,c5,c8] rfl
def c109 := cp 601 7 [c0,c0,c0,c1,c2,c2] rfl
def c110 := cp 607 3 [c0,c1,c25] rfl
def c111 := cp 613 2 [c0,c0,c1,c1,c6] rfl
def c112 := cp 617 3 [c0,c0,c0,c3,c4] rfl
def c113 := cp 619 2 [c0,c1,c26] rfl
def c114 := cp 631 3 [c0,c1,c1,c2,c3] rfl
def c115 := cp 641 3 [c0,c0,c0,c0,c0,c0,c0,c2] rfl
def c116 := cp 643 11 [c0,c1,c27] rfl
def c117 := cp 647 5 [c0,c6,c7] rfl
def c118 := cp 653 2 [c0,c0,c37] rfl
def c119 := cp 659 2 [c0,c3,c14] rfl
def c120 := cp 661 2 [c0,c0,c1,c2,c4] rfl
def c121 := cp 673 5 [c0,c0,c0,c0,c0,c1,c3] rfl
def c122 := cp 677 2 [c0,c0,c5,c5] rfl
def c123 := cp 683 5 [c0,c4,c10] rfl
def c124 := cp 691 3 [c0,c1,c2,c8] rfl
def c125 := cp 701 2 [c0,c0,c2,c2,c3] rfl
def c126 := cp 709 2 [c0,c0,c1,c16] rfl
def c127 := cp 719 11 [c0,c71] rfl
def c128 := cp 727 5 [c0,c1,c4,c4] rfl
def c129 := cp 733 6 [c0,c0,c1,c17] rfl
def c130 := cp 739 3 [c0,c1,c1,c12] rfl
def c131 := cp 743 5 [c0,c3,c15] rfl
def c132 := cp 751 3 [c0,c1,c2,c2,c2] rfl
def c133 := cp 757 2 [c0,c0,c1,c1,c1,c3] rfl
def c134 := cp 761 6 [c0,c0,c0,c2,c7] rfl
def c135 := cp 769 11 [c0,c0,c0,c0,c0,c0,c0,c0,c1] rfl
def c136 := cp 773 2 [c0,c0,c43] rfl
def c137 := cp 787 2 [c0,c1,c31] rfl
def c138 := cp 797 2 [c0,c0,c45] rfl
def c139 := cp 809 3 [c0,c0,c0,c25] rfl
def c140 := cp 811 3 [c0,c1,c1,c1,c1,c2] rfl
def c141 := cp 821 2 [c0,c0,c2,c12] rfl
def c142 := cp 823 3 [c0,c1,c32] rfl
def c143 := cp 827 2 [c0,c3,c16] rfl
def c144 := cp 829 2 [c0,c0,c1,c1,c8] rfl
def c145 := cp 839 11 [c0,c80] rfl
def c146 := cp 853 2 [c0,c0,c1,c19] rfl
def c147 := cp 857 3 [c0,c0,c0,c27] rfl
def c148 := cp 859 2 [c0,c1,c4,c5] rfl
def c149 := cp 863 5 [c0,c82] rfl
def c150 := cp 877 2 [c0,c0,c1,c20] rfl
def c151 := cp 881 3 [c0,c0,c0,c0,c2,c4] rfl
def c152 := cp 883 2 [c0,c1,c1,c3,c3] rfl
def c153 := cp 887 5 [c0,c85] rfl
def c154 := cp 907 2 [c0,c1,c35] rfl
def c155 := cp 911 17 [c0,c2,c3,c5] rfl
def c156 := cp 919 7 [c0,c1,c1,c1,c6] rfl
def c157 := cp 929 3 [c0,c0,c0,c0,c0,c9] rfl
def c158 := cp 937 5 [c0,c0,c0,c1,c1,c5] rfl
def c159 := cp 941 2 [c0,c0,c2,c14] rfl
def c160 := cp 947 2 [c0,c4,c13] rfl
def c161 := cp 953 3 [c0,c0,c0,c3,c6] rfl
def c162 := cp 967 5 [c0,c1,c3,c8] rfl
def c163 := cp 971 6 [c0,c2,c24] rfl
def c164 := cp 977 3 [c0,c0,c0,c0,c17] rfl
def c165 := cp 983 5 [c0,c93] rfl
def c166 := cp 991 6 [c0,c1,c1,c2,c4] rfl
def c167 := cp 997 7 [c0,c0,c1,c22] rfl
def c168 := cp 1009 11 [c0,c0,c0,c0,c1,c1,c3] rfl
def c169 := cp 1013 3 [c0,c0,c4,c8] rfl
def c170 := cp 1019 2 [c0,c96] rfl
def c171 := cp 1021 10 [c0,c0,c1,c2,c6] rfl
def c172 := cp 1031 14 [c0,c2,c26] rfl
def c173 := cp 1033 5 [c0,c0,c0,c1,c13] rfl
def c174 := cp 1039 3 [c0,c1,c39] rfl
def c175 := cp 1049 3 [c0,c0,c0,c31] rfl
def c176 := cp 1051 7 [c0,c1,c2,c2,c3] rfl
def c177 := cp 1061 2 [c0,c0,c2,c15] rfl
def c178 := cp 1063 3 [c0,c1,c1,c16] rfl
def c179 := cp 1069 6 [c0,c0,c1,c23] rfl
def c180 := cp 1087 3 [c0,c1,c41] rfl
def c181 := cp 1091 2 [c0,c2,c28] rfl
def c182 := cp 1093 5 [c0,c0,c1,c3,c5] rfl
def c183 := cp 1097 3 [c0,c0,c0,c32] rfl
def c184 := cp 1103 5 [c0,c7,c9] rfl
def c185 := cp 1109 2 [c0,c0,c58] rfl
def c186 := cp 1117 2 [c0,c0,c1,c1,c10] rfl
def c187 := cp 1123 2 [c0,c1,c4,c6] rfl
def c188 := cp 1129 11 [c0,c0,c0,c1,c14] rfl
def c189 := cp 1151 17 [c0,c2,c2,c8] rfl
def c190 := cp 1153 5 [c0,c0,c0,c0,c0,c0,c0,c1,c1] rfl
def c191 := cp 1163 5 [c0,c3,c22] rfl
def c192 := cp 1171 2 [c0,c1,c1,c2,c5] rfl
def c193 := cp 1181 7 [c0,c0,c2,c16] rfl
def c194 := cp 1187 2 [c0,c107] rfl
def c195 := cp 1193 3 [c0,c0,c0,c34] rfl
def c196 := cp 1201 11 [c0,c0,c0,c0,c1,c2,c2] rfl
def c197 := cp 1213 2 [c0,c0,c1,c25] rfl
def c198 := cp 1217 3 [c0,c0,c0,c0,c0,c0,c7] rfl
def c199 := cp 1223 5 [c0,c5,c14] rfl
def c200 := cp 1229 2 [c0,c0,c62] rfl
def c201 := cp 1231 3 [c0,c1,c2,c12] rfl
def c202 := cp 1237 2 [c0,c0,c1,c26] rfl
def c203 := cp 1249 7 [c0,c0,c0,c0,c0,c1,c5] rfl
def c204 := cp 1259 2 [c0,c6,c11] rfl
def c205 := cp 1277 2 [c0,c0,c4,c9] rfl
def c206 := cp 1279 3 [c0,c1,c1,c19] rfl
def c207 := cp 1283 2 [c0,c115] rfl
def c208 := cp 1289 6 [c0,c0,c0,c3,c8] rfl
def c209 := cp 1291 2 [c0,c1,c2,c13] rfl
def c210 := cp 1297 10 [c0,c0,c0,c0,c1,c1,c1,c1] rfl
def c211 := cp 1301 2 [c0,c0,c2,c2,c5] rfl
def c212 := cp 1307 2 [c0,c118] rfl
def c213 := cp 1319 13 [c0,c119] rfl
def c214 := cp 1321 13 [c0,c0,c0,c1,c2,c4] rfl
def c215 := cp 1327 3 [c0,c1,c5,c6] rfl
def c216 := cp 1361 3 [c0,c0,c0,c0,c2,c6] rfl
def c217 := cp 1367 5 [c0,c123] rfl
def c218 := cp 1373 2 [c0,c0,c3,c3,c3] rfl
def c219 := cp 1381 2 [c0,c0,c1,c2,c8] rfl
def c220 := cp 1399 13 [c0,c1,c50] rfl
def c221 := cp 1409 3 [c0,c0,c0,c0,c0,c0,c0,c4] rfl
def c222 := cp 1423 3 [c0,c1,c1,c21] rfl
def c223 := cp 1427 2 [c0,c8,c10] rfl
def c224 := cp 1429 6 [c0,c0,c1,c3,c6] rfl
def c225 := cp 1433 3 [c0,c0,c0,c40] rfl
def c226 := cp 1439 7 [c0,c127] rfl
def c227 := cp 1447 3 [c0,c1,c52] rfl
def c228 := cp 1451 2 [c0,c2,c2,c9] rfl
def c229 := cp 1453 2 [c0,c0,c1,c4,c4] rfl
def c230 := cp 1459 3 [c0,c1,c1,c1,c1,c1,c1] rfl
def c231 := cp 1471 6 [c0,c1,c2,c3,c3] rfl
def c232 := cp 1481 3 [c0,c0,c0,c2,c11] rfl
def c233 := cp 1483 2 [c0,c1,c5,c7] rfl
def c234 := cp 1487 5 [c0,c131] rfl
def c235 := cp 1489 14 [c0,c0,c0,c0,c1,c10] rfl
def c236 := cp 1493 2 [c0,c0,c73] rfl
def c237 := cp 1499 2 [c0,c3,c27] rfl
def c238 := cp 1511 11 [c0,c2,c35] rfl
def c239 := cp 1523 2 [c0,c134] rfl
def c240 := cp 1531 2 [c0,c1,c1,c2,c6] rfl
def c241 := cp 1543 5 [c0,c1,c54] rfl
def c242 := cp 1549 2 [c0,c0,c1,c1,c13] rfl
def c243 := cp 1553 3 [c0,c0,c0,c0,c24] rfl
def c244 := cp 1559 19 [c0,c7,c12] rfl
def c245 := cp 1567 3 [c0,c1,c1,c1,c9] rfl
def c246 := cp 1571 2 [c0,c2,c36] rfl
def c247 := cp 1579 3 [c0,c1,c55] rfl
def c248 := cp 1583 5 [c0,c3,c29] rfl
def c249 := cp 1597 11 [c0,c0,c1,c3,c7] rfl
def c250 := cp 1601 3 [c0,c0,c0,c0,c0,c0,c2,c2] rfl
def c251 := cp 1607 5 [c0,c4,c20] rfl
def c252 := cp 1613 3 [c0,c0,c5,c10] rfl
def c253 := cp 1619 2 [c0,c139] rfl
def c254 := cp 1621 2 [c0,c0,c1,c1,c1,c1,c2] rfl
def c255 := cp 1627 3 [c0,c1,c57] rfl
def c256 := cp 1637 2 [c0,c0,c79] rfl
def c257 := cp 1657 11 [c0,c0,c0,c1,c1,c8] rfl
def c258 := cp 1663 3 [c0,c1,c58] rfl
def c259 := cp 1667 2 [c0,c3,c3,c6] rfl
def c260 := cp 1669 2 [c0,c0,c1,c33] rfl
def c261 := cp 1693 2 [c0,c0,c1,c1,c14] rfl
def c262 := cp 1697 3 [c0,c0,c0,c0,c0,c15] rfl
def c263 := cp 1699 3 [c0,c1,c60] rfl
def c264 := cp 1709 3 [c0,c0,c3,c17] rfl
def c265 := cp 1721 3 [c0,c0,c0,c2,c13] rfl
def c266 := cp 1723 3 [c0,c1,c3,c12] rfl
def c267 := cp 1733 2 [c0,c0,c83] rfl
def c268 := cp 1741 2 [c0,c0,c1,c2,c9] rfl
def c269 := cp 1747 2 [c0,c1,c1,c24] rfl
def c270 := cp 1753 7 [c0,c0,c0,c1,c20] rfl
def c271 := cp 1759 6 [c0,c1,c61] rfl
def c272 := cp 1777 5 [c0,c0,c0,c0,c1,c11] rfl
def c273 := cp 1783 10 [c0,c1,c1,c1,c1,c4] rfl
def c274 := cp 1787 2 [c0,c7,c14] rfl
def c275 := cp 1789 6 [c0,c0,c1,c34] rfl
def c276 := cp 1801 11 [c0,c0,c0,c1,c1,c2,c2] rfl
def c277 := cp 1811 6 [c0,c2,c41] rfl
def c278 := cp 1823 5 [c0,c155] rfl
def c279 := cp 1831 3 [c0,c1,c2,c17] rfl
def c280 := cp 1847 5 [c0,c5,c19] rfl
def c281 := cp 1861 2 [c0,c0,c1,c2,c10] rfl
def c282 := cp 1867 2 [c0,c1,c63] rfl
def c283 := cp 1871 14 [c0,c2,c4,c6] rfl
def c284 := cp 1873 10 [c0,c0,c0,c0,c1,c1,c5] rfl
def c285 := cp 1877 2 [c0,c0,c3,c18] rfl
def c286 := cp 1879 6 [c0,c1,c64] rfl
def c287 := cp 1889 3 [c0,c0,c0,c0,c0,c16] rfl
def c288 := cp 1901 2 [c0,c0,c2,c2,c7] rfl
def c289 := cp 1907 2 [c0,c161] rfl
def c290 := cp 1913 3 [c0,c0,c0,c51] rfl
def c291 := cp 1931 2 [c0,c2,c43] rfl
def c292 := cp 1933 5 [c0,c0,c1,c3,c8] rfl
def c293 := cp 1949 2 [c0,c0,c92] rfl
def c294 := cp 1951 3 [c0,c1,c2,c2,c5] rfl
def c295 := cp 1973 2 [c0,c0,c6,c9] rfl
def c296 := cp 1979 2 [c0,c8,c13] rfl
def c297 := cp 1987 2 [c0,c1,c66] rfl
def c298 := cp 1993 5 [c0,c0,c0,c1,c22] rfl
def c299 := cp 1997 2 [c0,c0,c94] rfl
def c300 := cp 1999 3 [c0,c1,c1,c1,c11] rfl
def c301 := cp 2003 5 [c0,c3,c4,c5] rfl
def c302 := cp 2011 3 [c0,c1,c2,c18] rfl
def c303 := cp 2017 5 [c0,c0,c0,c0,c0,c1,c1,c3] rfl
def c304 := cp 2027 2 [c0,c169] rfl
def c305 := cp 2029 2 [c0,c0,c1,c5,c5] rfl
def c306 := cp 2053 2 [c0,c0,c1,c1,c1,c7] rfl
def c307 := cp 2063 5 [c0,c172] rfl
def c308 := cp 2069 2 [c0,c0,c4,c14] rfl
def c309 := cp 2081 3 [c0,c0,c0,c0,c0,c2,c5] rfl
def c310 := cp 2083 2 [c0,c1,c68] rfl
def c311 := cp 2087 5 [c0,c3,c34] rfl
def c312 := cp 2089 7 [c0,c0,c0,c1,c1,c9] rfl
def c313 := cp 2099 2 [c0,c175] rfl
def c314 := cp 2111 7 [c0,c2,c46] rfl
def c315 := cp 2113 5 [c0,c0,c0,c0,c0,c0,c1,c4] rfl
def c316 := cp 2129 3 [c0,c0,c0,c0,c3,c7] rfl
def c317 := cp 2131 2 [c0,c1,c2,c19] rfl
def c318 := cp 2137 10 [c0,c0,c0,c1,c23] rfl
def c319 := cp 2141 2 [c0,c0,c2,c27] rfl
def c320 := cp 2143 3 [c0,c1,c1,c3,c6] rfl
def c321 := cp 2153 3 [c0,c0,c0,c56] rfl
def c322 := cp 2161 23 [c0,c0,c0,c0,c1,c1,c1,c2] rfl
def c323 := cp 2203 5 [c0,c1,c72] rfl
def c324 := cp 2207 5 [c0,c184] rfl
def c325 := cp 2213 2 [c0,c0,c3,c21] rfl
def c326 := cp 2221 2 [c0,c0,c1,c2,c11] rfl
def c327 := cp 2237 2 [c0,c0,c5,c13] rfl
def c328 := cp 2239 3 [c0,c1,c73] rfl
def c329 := cp 2243 2 [c0,c7,c16] rfl
def c330 := cp 2251 7 [c0,c1,c1,c2,c2,c2] rfl
def c331 := cp 2267 2 [c0,c4,c26] rfl
def c332 := cp 2269 2 [c0,c0,c1,c1,c1,c1,c3] rfl
def c333 := cp 2273 3 [c0,c0,c0,c0,c0,c19] rfl
def c334 := cp 2281 7 [c0,c0,c0,c1,c2,c7] rfl
def c335 := cp 2287 19 [c0,c1,c1,c30] rfl
def c336 := cp 2297 5 [c0,c0,c0,c3,c12] rfl
def c337 := cp 2309 2 [c0,c0,c105] rfl
def c338 := cp 2311 3 [c0,c1,c2,c3,c4] rfl
def c339 := cp 2339 2 [c0,c3,c38] rfl
def c340 := cp 2341 7 [c0,c0,c1,c1,c2,c5] rfl
def c341 := cp 2347 3 [c0,c1,c6,c8] rfl
def c342 := cp 2351 13 [c0,c2,c2,c14] rfl
def c343 := cp 2357 2 [c0,c0,c7,c10] rfl
def c344 := cp 2371 2 [c0,c1,c2,c21] rfl
def c345 := cp 2377 5 [c0,c0,c0,c1,c1,c1,c4] rfl
def c346 := cp 2381 3 [c0,c0,c2,c3,c6] rfl
def c347 := cp 2383 5 [c0,c1,c77] rfl
def c348 := cp 2389 2 [c0,c0,c1,c45] rfl
def c349 := cp 2393 3 [c0,c0,c0,c5,c8] rfl
def c350 := cp 2399 11 [c0,c4,c28] rfl
def c351 := cp 2411 6 [c0,c2,c52] rfl
def c352 := cp 2417 3 [c0,c0,c0,c0,c35] rfl
def c353 := cp 2423 5 [c0,c3,c39] rfl
def c354 := cp 2437 2 [c0,c0,c1,c3,c9] rfl
def c355 := cp 2441 6 [c0,c0,c0,c2,c17] rfl
def c356 := cp 2447 5 [c0,c199] rfl
def c357 := cp 2459 2 [c0,c200] rfl
def c358 := cp 2473 5 [c0,c0,c0,c1,c26] rfl
def c359 := cp 2477 2 [c0,c0,c113] rfl
def c360 := cp 2503 3 [c0,c1,c1,c33] rfl
def c361 := cp 2521 17 [c0,c0,c0,c1,c1,c2,c3] rfl
def c362 := cp 2531 2 [c0,c2,c4,c8] rfl
def c363 := cp 2539 2 [c0,c1,c1,c1,c14] rfl
def c364 := cp 2543 5 [c0,c10,c12] rfl
def c365 := cp 2549 2 [c0,c0,c3,c3,c5] rfl
def c366 := cp 2551 6 [c0,c1,c2,c2,c6] rfl
def c367 := cp 2557 2 [c0,c0,c1,c1,c19] rfl
def c368 := cp 2579 2 [c0,c208] rfl
def c369 := cp 2591 7 [c0,c2,c3,c11] rfl
def c370 := cp 2593 7 [c0,c0,c0,c0,c0,c1,c1,c1,c1] rfl
def c371 := cp 2609 3 [c0,c0,c0,c0,c37] rfl
def c372 := cp 2617 5 [c0,c0,c0,c1,c28] rfl
def c373 := cp 2621 2 [c0,c0,c2,c31] rfl
def c374 := cp 2633 3 [c0,c0,c0,c3,c14] rfl
def c375 := cp 2647 3 [c0,c1,c1,c1,c3,c3] rfl
def c376 := cp 2663 5 [c0,c4,c4,c4] rfl
def c377 := cp 2671 7 [c0,c1,c2,c23] rfl
def c378 := cp 2677 2 [c0,c0,c1,c47] rfl
def c379 := cp 2683 2 [c0,c1,c1,c34] rfl
def c380 := cp 2687 5 [c0,c6,c21] rfl
def c381 := cp 2689 19 [c0,c0,c0,c0,c0,c0,c0,c1,c3] rfl
def c382 := cp 2693 2 [c0,c0,c121] rfl
def c383 := cp 2699 2 [c0,c7,c19] rfl
def c384 := cp 2707 2 [c0,c1,c4,c12] rfl
def c385 := cp 2711 7 [c0,c2,c57] rfl
def c386 := cp 2713 5 [c0,c0,c0,c1,c29] rfl
def c387 := cp 2719 3 [c0,c1,c1,c35] rfl
def c388 := cp 2731 3 [c0,c1,c2,c3,c5] rfl
def c389 := cp 2741 2 [c0,c0,c2,c32] rfl
def c390 := cp 2749 6 [c0,c0,c1,c49] rfl
def c391 := cp 2753 3 [c0,c0,c0,c0,c0,c0,c13] rfl
def c392 := cp 2767 3 [c0,c1,c88] rfl
def c393 := cp 2777 3 [c0,c0,c0,c68] rfl
def c394 := cp 2789 2 [c0,c0,c6,c12] rfl
def c395 := cp 2791 6 [c0,c1,c1,c2,c10] rfl
def c396 := cp 2797 2 [c0,c0,c1,c50] rfl
def c397 := cp 2801 3 [c0,c0,c0,c0,c2,c2,c3] rfl
def c398 := cp 2803 2 [c0,c1,c90] rfl
def c399 := cp 2833 5 [c0,c0,c0,c0,c1,c16] rfl
def c400 := cp 2843 2 [c0,c3,c3,c9] rfl
def c401 := cp 2851 2 [c0,c1,c2,c2,c7] rfl
def c402 := cp 2857 11 [c0,c0,c0,c1,c3,c6] rfl
def c403 := cp 2879 7 [c0,c226] rfl
def c404 := cp 2887 5 [c0,c1,c5,c11] rfl
def c405 := cp 2903 5 [c0,c228] rfl
def c406 := cp 2909 2 [c0,c0,c128] rfl
def c407 := cp 2917 5 [c0,c0,c1,c1,c1,c1,c1,c1] rfl
def c408 := cp 2927 5 [c0,c3,c4,c7] rfl
def c409 := cp 2939 2 [c0,c5,c29] rfl
def c410 := cp 2953 13 [c0,c0,c0,c1,c1,c12] rfl
def c411 := cp 2957 2 [c0,c0,c130] rfl
def c412 := cp 2963 2 [c0,c232] rfl
def c413 := cp 2969 3 [c0,c0,c0,c3,c15] rfl
def c414 := cp 2971 10 [c0,c1,c1,c1,c2,c4] rfl
def c415 := cp 2999 17 [c0,c237] rfl
def c416 := cp 3001 14 [c0,c0,c0,c1,c2,c2,c2] rfl
def c417 := cp 3011 2 [c0,c2,c3,c13] rfl
def c418 := cp 3019 2 [c0,c1,c95] rfl
def c419 := cp 3023 5 [c0,c238] rfl
def c420 := cp 3037 2 [c0,c0,c1,c4,c8] rfl
def c421 := cp 3041 3 [c0,c0,c0,c0,c0,c2,c7] rfl
def c422 := cp 3061 6 [c0,c0,c1,c1,c2,c6] rfl
def c423 := cp 3067 2 [c0,c1,c3,c20] rfl
def c424 := cp 3079 6 [c0,c1,c1,c1,c1,c7] rfl
def c425 := cp 3083 2 [c0,c8,c18] rfl
def c426 := cp 3089 3 [c0,c0,c0,c0,c43] rfl
def c427 := cp 3109 6 [c0,c0,c1,c3,c11] rfl
def c428 := cp 3119 7 [c0,c244] rfl
def c429 := cp 3121 7 [c0,c0,c0,c0,c1,c2,c5] rfl
def c430 := cp 3163 3 [c0,c1,c6,c10] rfl
def c431 := cp 3167 5 [c0,c248] rfl
def c432 := cp 3169 7 [c0,c0,c0,c0,c0,c1,c1,c4] rfl
def c433 := cp 3181 7 [c0,c0,c1,c2,c15] rfl
def c434 := cp 3187 2 [c0,c1,c1,c1,c16] rfl
def c435 := cp 3191 11 [c0,c2,c4,c9] rfl
def c436 := cp 3203 2 [c0,c250] rfl
def c437 := cp 3209 3 [c0,c0,c0,c78] rfl
def c438 := cp 3229 6 [c0,c0,c1,c56] rfl
def c439 := cp 3253 2 [c0,c0,c1,c57] rfl
def c440 := cp 3257 3 [c0,c0,c0,c4,c11] rfl
def c441 := cp 3259 3 [c0,c1,c1,c41] rfl
def c442 := cp 3271 3 [c0,c1,c2,c28] rfl
def c443 := cp 3299 2 [c0,c6,c24] rfl
def c444 := cp 3301 6 [c0,c0,c1,c2,c2,c4] rfl
def c445 := cp 3307 2 [c0,c1,c7,c9] rfl
def c446 := cp 3313 10 [c0,c0,c0,c0,c1,c1,c8] rfl
def c447 := cp 3319 6 [c0,c1,c3,c21] rfl
def c448 := cp 3323 2 [c0,c4,c35] rfl
def c449 := cp 3329 3 [c0,c0,c0,c0,c0,c0,c0,c0,c5] rfl
def c450 := cp 3331 3 [c0,c1,c1,c2,c11] rfl
def c451 := cp 3343 5 [c0,c1,c101] rfl
def c452 := cp 3347 2 [c0,c3,c51] rfl
def c453 := cp 3359 11 [c0,c8,c20] rfl
def c454 := cp 3361 22 [c0,c0,c0,c0,c0,c1,c2,c3] rfl
def c455 := cp 3373 5 [c0,c0,c1,c59] rfl
def c456 := cp 3389 3 [c0,c0,c3,c4,c4] rfl
def c457 := cp 3391 3 [c0,c1,c2,c29] rfl
def c458 := cp 3407 5 [c0,c5,c31] rfl
def c459 := cp 3413 2 [c0,c0,c146] rfl
def c460 := cp 3433 5 [c0,c0,c0,c1,c4,c5] rfl
def c461 := cp 3449 3 [c0,c0,c0,c82] rfl
def c462 := cp 3457 7 [c0,c0,c0,c0,c0,c0,c0,c1,c1,c1] rfl
def c463 := cp 3461 2 [c0,c0,c2,c39] rfl
def c464 := cp 3463 3 [c0,c1,c105] rfl
def c465 := cp 3467 2 [c0,c267] rfl
def c466 := cp 3469 2 [c0,c0,c1,c6,c6] rfl
def c467 := cp 3491 2 [c0,c2,c69] rfl
def c468 := cp 3499 2 [c0,c1,c4,c15] rfl
def c469 := cp 3511 7 [c0,c1,c1,c1,c2,c5] rfl
def c470 := cp 3527 5 [c0,c12,c13] rfl
def c471 := cp 3529 17 [c0,c0,c0,c1,c1,c3,c3] rfl
def c472 := cp 3533 2 [c0,c0,c152] rfl
def c473 := cp 3539 2 [c0,c9,c17] rfl
def c474 := cp 3541 7 [c0,c0,c1,c2,c16] rfl
def c475 := cp 3547 2 [c0,c1,c1,c44] rfl
def c476 := cp 3571 2 [c0,c1,c2,c3,c6] rfl
def c477 := cp 3581 2 [c0,c0,c2,c40] rfl
def c478 := cp 3593 3 [c0,c0,c0,c86] rfl
def c479 := cp 3607 5 [c0,c1,c109] rfl
def c480 := cp 3613 2 [c0,c0,c1,c3,c13] rfl
def c481 := cp 3617 3 [c0,c0,c0,c0,c0,c29] rfl
def c482 := cp 3631 15 [c0,c1,c2,c4,c4] rfl
def c483 := cp 3637 2 [c0,c0,c1,c1,c25] rfl
def c484 := cp 3643 2 [c0,c1,c110] rfl
def c485 := cp 3659 2 [c0,c10,c16] rfl
def c486 := cp 3671 13 [c0,c2,c72] rfl
def c487 := cp 3673 5 [c0,c0,c0,c1,c1,c1,c6] rfl
def c488 := cp 3677 2 [c0,c0,c156] rfl
def c489 := cp 3697 5 [c0,c0,c0,c0,c1,c3,c4] rfl
def c490 := cp 3701 2 [c0,c0,c2,c2,c11] rfl
def c491 := cp 3709 2 [c0,c0,c1,c1,c26] rfl
def c492 := cp 3719 7 [c0,c4,c5,c5] rfl
def c493 := cp 3739 7 [c0,c1,c3,c23] rfl
def c494 := cp 3761 3 [c0,c0,c0,c0,c2,c14] rfl
def c495 := cp 3767 5 [c0,c3,c56] rfl
def c496 := cp 3769 7 [c0,c0,c0,c1,c36] rfl
def c497 := cp 3793 5 [c0,c0,c0,c0,c1,c21] rfl
def c498 := cp 3797 2 [c0,c0,c5,c20] rfl
def c499 := cp 3803 2 [c0,c288] rfl
def c500 := cp 3821 3 [c0,c0,c2,c42] rfl
def c501 := cp 3823 3 [c0,c1,c3,c3,c5] rfl
def c502 := cp 3833 3 [c0,c0,c0,c91] rfl
def c503 := cp 3851 2 [c0,c2,c2,c3,c4] rfl
def c504 := cp 3853 2 [c0,c0,c1,c1,c27] rfl
def c505 := cp 3863 5 [c0,c291] rfl
def c506 := cp 3877 2 [c0,c0,c1,c6,c7] rfl
def c507 := cp 3881 13 [c0,c0,c0,c2,c24] rfl
def c508 := cp 3889 11 [c0,c0,c0,c0,c1,c1,c1,c1,c1] rfl
def c509 := cp 3907 2 [c0,c1,c1,c3,c10] rfl
def c510 := cp 3911 13 [c0,c2,c6,c8] rfl
def c511 := cp 3917 2 [c0,c0,c4,c23] rfl
def c512 := cp 3923 2 [c0,c11,c15] rfl
def c513 := cp 3929 3 [c0,c0,c0,c93] rfl
def c514 := cp 3931 2 [c0,c1,c2,c31] rfl
def c515 := cp 3943 3 [c0,c1,c1,c1,c20] rfl
def c516 := cp 3947 2 [c0,c295] rfl
def c517 := cp 3967 6 [c0,c1,c120] rfl
def c518 := cp 3989 2 [c0,c0,c167] rfl
def c519 := cp 4001 3 [c0,c0,c0,c0,c0,c2,c2,c2] rfl
def c520 := cp 4003 2 [c0,c1,c8,c9] rfl
def c521 := cp 4013 2 [c0,c0,c6,c16] rfl
def c522 := cp 4019 2 [c0,c3,c3,c12] rfl
def c523 := cp 4021 2 [c0,c0,c1,c2,c18] rfl
def c524 := cp 4027 3 [c0,c1,c4,c17] rfl
def c525 := cp 4049 3 [c0,c0,c0,c0,c4,c8] rfl
def c526 := cp 4057 5 [c0,c0,c0,c1,c5,c5] rfl
def c527 := cp 4073 3 [c0,c0,c0,c96] rfl
def c528 := cp 4093 2 [c0,c0,c1,c4,c10] rfl
def c529 := cp 4099 2 [c0,c1,c123] rfl
def c530 := cp 4111 12 [c0,c1,c2,c32] rfl
def c531 := cp 4129 13 [c0,c0,c0,c0,c0,c1,c13] rfl
def c532 := cp 4133 2 [c0,c0,c173] rfl
def c533 := cp 4139 2 [c0,c308] rfl
def c534 := cp 4153 5 [c0,c0,c0,c1,c39] rfl
def c535 := cp 4157 2 [c0,c0,c174] rfl
def c536 := cp 4177 5 [c0,c0,c0,c0,c1,c1,c9] rfl
def c537 := cp 4201 11 [c0,c0,c0,c1,c2,c2,c3] rfl
def c538 := cp 4211 6 [c0,c2,c81] rfl
def c539 := cp 4217 3 [c0,c0,c0,c6,c10] rfl
def c540 := cp 4219 2 [c0,c1,c7,c11] rfl
def c541 := cp 4229 2 [c0,c0,c3,c35] rfl
def c542 := cp 4241 3 [c0,c0,c0,c0,c2,c15] rfl
def c543 := cp 4259 2 [c0,c316] rfl
def c544 := cp 4261 2 [c0,c0,c1,c2,c19] rfl
def c545 := cp 4273 5 [c0,c0,c0,c0,c1,c23] rfl
def c546 := cp 4283 2 [c0,c319] rfl
def c547 := cp 4289 3 [c0,c0,c0,c0,c0,c0,c18] rfl
def c548 := cp 4297 5 [c0,c0,c0,c1,c40] rfl
def c549 := cp 4327 3 [c0,c1,c3,c26] rfl
def c550 := cp 4337 3 [c0,c0,c0,c0,c57] rfl
def c551 := cp 4339 10 [c0,c1,c1,c52] rfl
def c552 := cp 4357 2 [c0,c0,c1,c1,c4,c4] rfl
def c553 := cp 4363 2 [c0,c1,c128] rfl
def c554 := cp 4373 2 [c0,c0,c182] rfl
def c555 := cp 4391 14 [c0,c2,c84] rfl
def c556 := cp 4397 2 [c0,c0,c3,c36] rfl
def c557 := cp 4409 3 [c0,c0,c0,c7,c9] rfl
def c558 := cp 4421 3 [c0,c0,c2,c5,c6] rfl
def c559 := cp 4441 21 [c0,c0,c0,c1,c2,c11] rfl
def c560 := cp 4447 3 [c0,c1,c1,c5,c7] rfl
def c561 := cp 4451 2 [c0,c2,c2,c23] rfl
def c562 := cp 4463 5 [c0,c8,c24] rfl
def c563 := cp 4483 2 [c0,c1,c1,c1,c22] rfl
def c564 := cp 4493 2 [c0,c0,c187] rfl
def c565 := cp 4507 2 [c0,c1,c132] rfl
def c566 := cp 4513 7 [c0,c0,c0,c0,c0,c1,c14] rfl
def c567 := cp 4517 2 [c0,c0,c188] rfl
def c568 := cp 4523 5 [c0,c3,c6,c7] rfl
def c569 := cp 4549 6 [c0,c0,c1,c74] rfl
def c570 := cp 4561 11 [c0,c0,c0,c0,c1,c2,c7] rfl
def c571 := cp 4567 3 [c0,c1,c134] rfl
def c572 := cp 4591 11 [c0,c1,c1,c1,c2,c6] rfl
def c573 := cp 4597 5 [c0,c0,c1,c75] rfl
def c574 := cp 4603 2 [c0,c1,c5,c16] rfl
def c575 := cp 4621 2 [c0,c0,c1,c2,c3,c4] rfl
def c576 := cp 4637 2 [c0,c0,c7,c17] rfl
def c577 := cp 4639 3 [c0,c1,c136] rfl
def c578 := cp 4643 5 [c0,c4,c46] rfl
def c579 := cp 4649 3 [c0,c0,c0,c3,c22] rfl
def c580 := cp 4651 3 [c0,c1,c2,c2,c10] rfl
def c581 := cp 4657 15 [c0,c0,c0,c0,c1,c24] rfl
def c582 := cp 4663 3 [c0,c1,c1,c3,c11] rfl
def c583 := cp 4679 11 [c0,c339] rfl
def c584 := cp 4691 2 [c0,c2,c3,c18] rfl
def c585 := cp 4721 6 [c0,c0,c0,c0,c2,c16] rfl
def c586 := cp 4733 5 [c0,c0,c3,c5,c5] rfl
def c587 := cp 4751 19 [c0,c2,c2,c2,c7] rfl
def c588 := cp 4783 6 [c0,c1,c138] rfl
def c589 := cp 4787 2 [c0,c349] rfl
def c590 := cp 4789 2 [c0,c0,c1,c1,c3,c7] rfl
def c591 := cp 4793 3 [c0,c0,c0,c108] rfl
def c592 := cp 4799 7 [c0,c350] rfl
def c593 := cp 4813 2 [c0,c0,c1,c78] rfl
def c594 := cp 4817 3 [c0,c0,c0,c0,c3,c13] rfl
def c595 := cp 4871 11 [c0,c2,c92] rfl
def c596 := cp 4877 2 [c0,c0,c8,c15] rfl
def c597 := cp 4919 13 [c0,c357] rfl
def c598 := cp 4933 2 [c0,c0,c1,c1,c32] rfl
def c599 := cp 4937 3 [c0,c0,c0,c112] rfl
def c600 := cp 4951 6 [c0,c1,c1,c2,c2,c4] rfl
def c601 := cp 4967 5 [c0,c5,c42] rfl
def c602 := cp 4969 11 [c0,c0,c0,c1,c1,c1,c8] rfl
def c603 := cp 4987 2 [c0,c1,c1,c58] rfl
def c604 := cp 4993 5 [c0,c0,c0,c0,c0,c0,c0,c1,c5] rfl
def c605 := cp 4999 3 [c0,c1,c3,c3,c6] rfl
def c606 := cp 5003 2 [c0,c12,c17] rfl
def c607 := cp 5021 3 [c0,c0,c2,c53] rfl
def c608 := cp 5023 3 [c0,c1,c1,c1,c1,c10] rfl
def c609 := cp 5051 2 [c0,c2,c2,c25] rfl
def c610 := cp 5059 2 [c0,c1,c1,c59] rfl
def c611 := cp 5077 2 [c0,c0,c1,c1,c1,c14] rfl
def c612 := cp 5081 3 [c0,c0,c0,c2,c30] rfl
def c613 := cp 5087 5 [c0,c364] rfl
def c614 := cp 5099 2 [c0,c365] rfl
def c615 := cp 5101 6 [c0,c0,c1,c2,c2,c6] rfl
def c616 := cp 5107 2 [c0,c1,c8,c11] rfl
def c617 := cp 5113 19 [c0,c0,c0,c1,c1,c19] rfl
def c618 := cp 5147 2 [c0,c10,c22] rfl
def c619 := cp 5153 5 [c0,c0,c0,c0,c0,c3,c8] rfl
def c620 := cp 5167 6 [c0,c1,c1,c3,c12] rfl
def c621 := cp 5171 2 [c0,c2,c4,c14] rfl
def c622 := cp 5179 2 [c0,c1,c149] rfl
def c623 := cp 5189 2 [c0,c0,c210] rfl
def c624 := cp 5197 7 [c0,c0,c1,c83] rfl
def c625 := cp 5209 17 [c0,c0,c0,c1,c3,c10] rfl
def c626 := cp 5231 7 [c0,c2,c98] rfl
def c627 := cp 5233 10 [c0,c0,c0,c0,c1,c28] rfl
def c628 := cp 5237 3 [c0,c0,c3,c4,c6] rfl
def c629 := cp 5261 2 [c0,c0,c2,c55] rfl
def c630 := cp 5279 7 [c0,c3,c5,c9] rfl
def c631 := cp 5281 7 [c0,c0,c0,c0,c0,c1,c2,c4] rfl
def c632 := cp 5297 3 [c0,c0,c0,c0,c66] rfl
def c633 := cp 5333 2 [c0,c0,c10,c13] rfl
def c634 := cp 5381 3 [c0,c0,c2,c56] rfl
def c635 := cp 5387 2 [c0,c382] rfl
def c636 := cp 5393 3 [c0,c0,c0,c0,c67] rfl
def c637 := cp 5413 5 [c0,c0,c1,c4,c12] rfl
def c638 := cp 5417 3 [c0,c0,c0,c122] rfl
def c639 := cp 5431 3 [c0,c1,c2,c41] rfl
def c640 := cp 5441 3 [c0,c0,c0,c0,c0,c0,c2,c6] rfl
def c641 := cp 5471 7 [c0,c2,c100] rfl
def c642 := cp 5477 2 [c0,c0,c11,c11] rfl
def c643 := cp 5483 2 [c0,c389] rfl
def c644 := cp 5503 3 [c0,c1,c3,c31] rfl
def c645 := cp 5507 2 [c0,c391] rfl
def c646 := cp 5519 13 [c0,c10,c23] rfl
def c647 := cp 5527 5 [c0,c1,c1,c62] rfl
def c648 := cp 5531 10 [c0,c2,c3,c21] rfl
def c649 := cp 5557 2 [c0,c0,c1,c89] rfl
def c650 := cp 5563 2 [c0,c1,c1,c1,c26] rfl
def c651 := cp 5581 6 [c0,c0,c1,c1,c2,c10] rfl
def c652 := cp 5647 3 [c0,c1,c159] rfl
def c653 := cp 5651 2 [c0,c2,c2,c29] rfl
def c654 := cp 5653 5 [c0,c0,c1,c1,c36] rfl
def c655 := cp 5657 3 [c0,c0,c0,c3,c25] rfl
def c656 := cp 5659 2 [c0,c1,c8,c12] rfl
def c657 := cp 5669 3 [c0,c0,c5,c28] rfl
def c658 := cp 5683 2 [c0,c1,c160] rfl
def c659 := cp 5689 11 [c0,c0,c0,c1,c1,c21] rfl
def c660 := cp 5701 2 [c0,c0,c1,c2,c2,c7] rfl
def c661 := cp 5711 19 [c0,c2,c104] rfl
def c662 := cp 5717 2 [c0,c0,c224] rfl
def c663 := cp 5737 5 [c0,c0,c0,c1,c51] rfl
def c664 := cp 5741 2 [c0,c0,c2,c3,c12] rfl
def c665 := cp 5749 2 [c0,c0,c1,c91] rfl
def c666 := cp 5779 2 [c0,c1,c1,c1,c27] rfl
def c667 := cp 5783 7 [c0,c3,c3,c16] rfl
def c668 := cp 5791 6 [c0,c1,c2,c43] rfl
def c669 := cp 5807 5 [c0,c405] rfl
def c670 := cp 5813 2 [c0,c0,c229] rfl
def c671 := cp 5821 6 [c0,c0,c1,c2,c24] rfl
def c672 := cp 5827 2 [c0,c1,c163] rfl
def c673 := cp 5843 2 [c0,c8,c30] rfl
def c674 := cp 5849 3 [c0,c0,c0,c6,c13] rfl
def c675 := cp 5851 2 [c0,c1,c1,c2,c2,c5] rfl
def c676 := cp 5861 3 [c0,c0,c2,c61] rfl
def c677 := cp 5867 5 [c0,c3,c80] rfl
def c678 := cp 5869 2 [c0,c0,c1,c1,c37] rfl
def c679 := cp 5879 11 [c0,c409] rfl
def c680 := cp 5897 3 [c0,c0,c0,c4,c18] rfl
def c681 := cp 5923 2 [c0,c1,c1,c3,c14] rfl
def c682 := cp 5927 5 [c0,c412] rfl
def c683 := cp 5953 7 [c0,c0,c0,c0,c0,c0,c1,c10] rfl
def c684 := cp 5981 3 [c0,c0,c2,c5,c8] rfl
def c685 := cp 5987 2 [c0,c12,c20] rfl
def c686 := cp 6007 3 [c0,c1,c3,c4,c5] rfl
def c687 := cp 6029 2 [c0,c0,c4,c32] rfl
def c688 := cp 6037 5 [c0,c0,c1,c95] rfl
def c689 := cp 6043 5 [c0,c1,c7,c15] rfl
def c690 := cp 6047 5 [c0,c419] rfl
def c691 := cp 6053 2 [c0,c0,c6,c23] rfl
def c692 := cp 6067 2 [c0,c1,c1,c67] rfl
def c693 := cp 6073 10 [c0,c0,c0,c1,c4,c8] rfl
def c694 := cp 6079 17 [c0,c1,c169] rfl
def c695 := cp 6091 7 [c0,c1,c2,c3,c9] rfl
def c696 := cp 6101 2 [c0,c0,c2,c2,c17] rfl
def c697 := cp 6113 3 [c0,c0,c0,c0,c0,c42] rfl
def c698 := cp 6121 7 [c0,c0,c0,c1,c1,c2,c6] rfl
def c699 := cp 6131 2 [c0,c2,c111] rfl
def c700 := cp 6143 5 [c0,c11,c22] rfl
def c701 := cp 6173 2 [c0,c0,c241] rfl
def c702 := cp 6197 2 [c0,c0,c242] rfl
def c703 := cp 6211 2 [c0,c1,c1,c1,c2,c8] rfl
def c704 := cp 6217 5 [c0,c0,c0,c1,c3,c11] rfl
def c705 := cp 6221 3 [c0,c0,c2,c63] rfl
def c706 := cp 6247 5 [c0,c1,c1,c68] rfl
def c707 := cp 6257 3 [c0,c0,c0,c0,c6,c8] rfl
def c708 := cp 6269 2 [c0,c0,c245] rfl
def c709 := cp 6287 7 [c0,c3,c86] rfl
def c710 := cp 6299 2 [c0,c14,c18] rfl
def c711 := cp 6317 2 [c0,c0,c247] rfl
def c712 := cp 6323 2 [c0,c9,c28] rfl
def c713 := cp 6329 3 [c0,c0,c0,c3,c29] rfl
def c714 := cp 6353 3 [c0,c0,c0,c0,c77] rfl
def c715 := cp 6359 13 [c0,c4,c6,c6] rfl
def c716 := cp 6361 19 [c0,c0,c0,c1,c2,c15] rfl
def c717 := cp 6373 2 [c0,c0,c1,c1,c1,c16] rfl
def c718 := cp 6379 2 [c0,c1,c178] rfl
def c719 := cp 6389 2 [c0,c0,c249] rfl
def c720 := cp 6451 3 [c0,c1,c2,c2,c13] rfl
def c721 := cp 6481 7 [c0,c0,c0,c0,c1,c1,c1,c1,c2] rfl
def c722 := cp 6551 17 [c0,c2,c2,c31] rfl
def c723 := cp 6553 10 [c0,c0,c0,c1,c1,c3,c5] rfl
def c724 := cp 6563 5 [c0,c6,c43] rfl
def c725 := cp 6569 3 [c0,c0,c0,c141] rfl
def c726 := cp 6571 3 [c0,c1,c1,c2,c20] rfl
def c727 := cp 6577 5 [c0,c0,c0,c0,c1,c32] rfl
def c728 := cp 6607 3 [c0,c1,c1,c72] rfl
def c729 := cp 6619 2 [c0,c1,c184] rfl
def c730 := cp 6637 2 [c0,c0,c1,c3,c21] rfl
def c731 := cp 6653 2 [c0,c0,c258] rfl
def c732 := cp 6673 5 [c0,c0,c0,c0,c1,c33] rfl
def c733 := cp 6679 7 [c0,c1,c1,c3,c15] rfl
def c734 := cp 6689 3 [c0,c0,c0,c0,c0,c4,c7] rfl
def c735 := cp 6691 2 [c0,c1,c2,c47] rfl
def c736 := cp 6701 2 [c0,c0,c2,c2,c18] rfl
def c737 := cp 6709 2 [c0,c0,c1,c5,c13] rfl
def c738 := cp 6719 11 [c0,c453] rfl
def c739 := cp 6733 2 [c0,c0,c1,c1,c4,c6] rfl
def c740 := cp 6779 2 [c0,c456] rfl
def c741 := cp 6781 2 [c0,c0,c1,c2,c29] rfl
def c742 := cp 6791 7 [c0,c2,c3,c24] rfl
def c743 := cp 6833 3 [c0,c0,c0,c0,c3,c17] rfl
def c744 := cp 6841 22 [c0,c0,c0,c1,c1,c2,c7] rfl
def c745 := cp 6857 3 [c0,c0,c0,c147] rfl
def c746 := cp 6871 3 [c0,c1,c2,c49] rfl
def c747 := cp 6883 2 [c0,c1,c10,c11] rfl
def c748 := cp 6907 2 [c0,c1,c189] rfl
def c749 := cp 6911 7 [c0,c2,c124] rfl
def c750 := cp 6947 2 [c0,c8,c35] rfl
def c751 := cp 6959 7 [c0,c3,c3,c19] rfl
def c752 := cp 6961 13 [c0,c0,c0,c0,c1,c2,c9] rfl
def c753 := cp 6967 5 [c0,c1,c1,c1,c1,c13] rfl
def c754 := cp 6977 3 [c0,c0,c0,c0,c0,c0,c28] rfl
def c755 := cp 7013 2 [c0,c0,c270] rfl
def c756 := cp 7027 2 [c0,c1,c192] rfl
def c757 := cp 7039 3 [c0,c1,c1,c6,c8] rfl
def c758 := cp 7043 2 [c0,c3,c95] rfl
def c759 := cp 7057 5 [c0,c0,c0,c0,c1,c1,c3,c3] rfl
def c760 := cp 7069 2 [c0,c0,c1,c7,c10] rfl
def c761 := cp 7103 5 [c0,c15,c18] rfl
def c762 := cp 7121 3 [c0,c0,c0,c0,c2,c23] rfl
def c763 := cp 7127 5 [c0,c3,c96] rfl
def c764 := cp 7151 7 [c0,c2,c2,c4,c5] rfl
def c765 := cp 7159 3 [c0,c1,c195] rfl
def c766 := cp 7177 10 [c0,c0,c0,c1,c5,c8] rfl
def c767 := cp 7187 2 [c0,c478] rfl
def c768 := cp 7207 3 [c0,c1,c196] rfl
def c769 := cp 7211 2 [c0,c2,c3,c26] rfl
def c770 := cp 7219 2 [c0,c1,c1,c78] rfl
def c771 := cp 7229 2 [c0,c0,c5,c33] rfl
def c772 := cp 7237 2 [c0,c0,c1,c1,c1,c18] rfl
def c773 := cp 7243 2 [c0,c1,c6,c19] rfl
def c774 := cp 7283 2 [c0,c4,c66] rfl
def c775 := cp 7309 6 [c0,c0,c1,c1,c3,c9] rfl
def c776 := cp 7321 7 [c0,c0,c0,c1,c2,c17] rfl
def c777 := cp 7333 6 [c0,c0,c1,c5,c14] rfl
def c778 := cp 7349 2 [c0,c0,c4,c38] rfl
def c779 := cp 7369 7 [c0,c0,c0,c1,c62] rfl
def c780 := cp 7411 2 [c0,c1,c2,c5,c7] rfl
def c781 := cp 7417 5 [c0,c0,c0,c1,c1,c26] rfl
def c782 := cp 7433 3 [c0,c0,c0,c157] rfl
def c783 := cp 7459 2 [c0,c1,c4,c29] rfl
def c784 := cp 7477 2 [c0,c0,c1,c3,c23] rfl
def c785 := cp 7487 5 [c0,c7,c44] rfl
def c786 := cp 7489 7 [c0,c0,c0,c0,c0,c0,c1,c1,c5] rfl
def c787 := cp 7507 2 [c0,c1,c1,c1,c33] rfl
def c788 := cp 7517 2 [c0,c0,c286] rfl
def c789 := cp 7537 7 [c0,c0,c0,c0,c1,c36] rfl
def c790 := cp 7541 2 [c0,c0,c2,c5,c9] rfl
def c791 := cp 7547 2 [c0,c3,c3,c3,c4] rfl
def c792 := cp 7549 2 [c0,c0,c1,c6,c11] rfl
def c793 := cp 7577 3 [c0,c0,c0,c160] rfl
def c794 := cp 7589 2 [c0,c0,c3,c57] rfl
def c795 := cp 7591 6 [c0,c1,c2,c4,c8] rfl
def c796 := cp 7603 2 [c0,c1,c3,c41] rfl
def c797 := cp 7643 2 [c0,c500] rfl
def c798 := cp 7687 6 [c0,c1,c1,c3,c17] rfl
def c799 := cp 7691 2 [c0,c2,c135] rfl
def c800 := cp 7717 2 [c0,c0,c1,c116] rfl
def c801 := cp 7727 5 [c0,c505] rfl
def c802 := cp 7753 10 [c0,c0,c0,c1,c6,c7] rfl
def c803 := cp 7793 3 [c0,c0,c0,c0,c92] rfl
def c804 := cp 7841 12 [c0,c0,c0,c0,c0,c2,c3,c3] rfl
def c805 := cp 7853 2 [c0,c0,c5,c35] rfl
def c806 := cp 7873 5 [c0,c0,c0,c0,c0,c0,c1,c12] rfl
def c807 := cp 7879 3 [c0,c1,c5,c25] rfl
def c808 := cp 7901 2 [c0,c0,c2,c2,c21] rfl
def c809 := cp 7933 2 [c0,c0,c1,c120] rfl
def c810 := cp 7951 6 [c0,c1,c2,c2,c15] rfl
def c811 := cp 7963 5 [c0,c1,c215] rfl
def c812 := cp 8017 5 [c0,c0,c0,c0,c1,c38] rfl
def c813 := cp 8059 3 [c0,c1,c6,c21] rfl
def c814 := cp 8081 3 [c0,c0,c0,c0,c2,c25] rfl
def c815 := cp 8089 17 [c0,c0,c0,c1,c67] rfl
def c816 := cp 8093 2 [c0,c0,c3,c6,c6] rfl
def c817 := cp 8101 6 [c0,c0,c1,c1,c1,c1,c2,c2] rfl
def c818 := cp 8117 2 [c0,c0,c305] rfl
def c819 := cp 8147 2 [c0,c527] rfl
def c820 := cp 8179 2 [c0,c1,c9,c14] rfl
def c821 := cp 8191 17 [c0,c1,c1,c2,c3,c5] rfl
def c822 := cp 8209 7 [c0,c0,c0,c0,c1,c1,c1,c7] rfl
def c823 := cp 8219 2 [c0,c3,c106] rfl
def c824 := cp 8233 10 [c0,c0,c0,c1,c3,c3,c3] rfl
def c825 := cp 8243 2 [c0,c5,c65] rfl
def c826 := cp 8263 3 [c0,c1,c1,c1,c1,c1,c6] rfl
def c827 := cp 8273 3 [c0,c0,c0,c0,c4,c14] rfl
def c828 := cp 8287 3 [c0,c1,c219] rfl
def c829 := cp 8311 3 [c0,c1,c2,c58] rfl
def c830 := cp 8317 6 [c0,c0,c1,c1,c1,c3,c4] rfl
def c831 := cp 8353 5 [c0,c0,c0,c0,c0,c1,c1,c9] rfl
def c832 := cp 8363 2 [c0,c11,c29] rfl
def c833 := cp 8369 3 [c0,c0,c0,c0,c98] rfl
def c834 := cp 8377 5 [c0,c0,c0,c1,c69] rfl
def c835 := cp 8429 2 [c0,c0,c3,c3,c13] rfl
def c836 := cp 8447 5 [c0,c12,c26] rfl
def c837 := cp 8501 7 [c0,c0,c2,c2,c2,c6] rfl
def c838 := cp 8537 3 [c0,c0,c0,c4,c24] rfl
def c839 := cp 8581 6 [c0,c0,c1,c2,c4,c5] rfl
def c840 := cp 8609 3 [c0,c0,c0,c0,c0,c56] rfl
def c841 := cp 8623 3 [c0,c1,c1,c91] rfl
def c842 := cp 8627 2 [c0,c7,c48] rfl
def c843 := cp 8641 17 [c0,c0,c0,c0,c0,c0,c1,c1,c1,c2] rfl
def c844 := cp 8647 3 [c0,c1,c4,c31] rfl
def c845 := cp 8677 2 [c0,c0,c1,c1,c52] rfl
def c846 := cp 8681 15 [c0,c0,c0,c2,c3,c10] rfl
def c847 := cp 8689 13 [c0,c0,c0,c0,c1,c41] rfl
def c848 := cp 8707 5 [c0,c1,c228] rfl
def c849 := cp 8713 5 [c0,c0,c0,c1,c1,c4,c4] rfl
def c850 := cp 8741 2 [c0,c0,c2,c7,c8] rfl
def c851 := cp 8747 2 [c0,c554] rfl
def c852 := cp 8753 3 [c0,c0,c0,c0,c100] rfl
def c853 := cp 8783 5 [c0,c555] rfl
def c854 := cp 8807 5 [c0,c3,c6,c11] rfl
def c855 := cp 8819 2 [c0,c557] rfl
def c856 := cp 8837 2 [c0,c0,c14,c14] rfl
def c857 := cp 8849 3 [c0,c0,c0,c0,c3,c21] rfl
def c858 := cp 8863 3 [c0,c1,c3,c46] rfl
def c859 := cp 8867 2 [c0,c4,c5,c10] rfl
def c860 := cp 8893 5 [c0,c0,c1,c1,c5,c7] rfl
def c861 := cp 8933 2 [c0,c0,c3,c4,c9] rfl
def c862 := cp 8951 13 [c0,c2,c2,c40] rfl
def c863 := cp 9007 3 [c0,c1,c7,c21] rfl
def c864 := cp 9029 2 [c0,c0,c11,c17] rfl
def c865 := cp 9041 3 [c0,c0,c0,c0,c2,c29] rfl
def c866 := cp 9067 3 [c0,c1,c238] rfl
def c867 := cp 9127 3 [c0,c1,c1,c1,c5,c5] rfl
def c868 := cp 9137 3 [c0,c0,c0,c0,c104] rfl
def c869 := cp 9157 6 [c0,c0,c1,c3,c28] rfl
def c870 := cp 9181 2 [c0,c0,c1,c1,c1,c2,c6] rfl
def c871 := cp 9187 3 [c0,c1,c240] rfl
def c872 := cp 9221 2 [c0,c0,c2,c88] rfl
def c873 := cp 9227 2 [c0,c3,c119] rfl
def c874 := cp 9239 19 [c0,c10,c34] rfl
def c875 := cp 9277 5 [c0,c0,c1,c136] rfl
def c876 := cp 9281 3 [c0,c0,c0,c0,c0,c0,c2,c9] rfl
def c877 := cp 9283 2 [c0,c1,c3,c5,c6] rfl
def c878 := cp 9293 2 [c0,c0,c8,c25] rfl
def c879 := cp 9311 7 [c0,c2,c3,c3,c7] rfl
def c880 := cp 9319 3 [c0,c1,c243] rfl
def c881 := cp 9337 5 [c0,c0,c0,c1,c76] rfl
def c882 := cp 9349 2 [c0,c0,c1,c7,c12] rfl
def c883 := cp 9371 2 [c0,c2,c158] rfl
def c884 := cp 9377 3 [c0,c0,c0,c0,c0,c61] rfl
def c885 := cp 9397 2 [c0,c0,c1,c1,c1,c1,c9] rfl
def c886 := cp 9403 3 [c0,c1,c245] rfl
def c887 := cp 9419 2 [c0,c6,c58] rfl
def c888 := cp 9431 7 [c0,c2,c8,c12] rfl
def c889 := cp 9437 2 [c0,c0,c3,c67] rfl
def c890 := cp 9497 3 [c0,c0,c0,c194] rfl
def c891 := cp 9521 3 [c0,c0,c0,c0,c2,c3,c6] rfl
def c892 := cp 9547 2 [c0,c1,c11,c13] rfl
def c893 := cp 9631 3 [c0,c1,c1,c2,c27] rfl
def c894 := cp 9643 2 [c0,c1,c251] rfl
def c895 := cp 9697 10 [c0,c0,c0,c0,c0,c1,c25] rfl
def c896 := cp 9743 5 [c0,c595] rfl
def c897 := cp 9749 2 [c0,c0,c354] rfl
def c898 := cp 9781 6 [c0,c0,c1,c2,c37] rfl
def c899 := cp 9787 3 [c0,c1,c3,c50] rfl
def c900 := cp 9791 11 [c0,c2,c4,c23] rfl
def c901 := cp 9839 7 [c0,c597] rfl
def c902 := cp 9859 2 [c0,c1,c10,c15] rfl
def c903 := cp 9871 3 [c0,c1,c2,c3,c14] rfl
def c904 := cp 9901 2 [c0,c0,c1,c1,c2,c2,c4] rfl
def c905 := cp 9931 10 [c0,c1,c2,c66] rfl
def c906 := cp 9941 2 [c0,c0,c2,c3,c19] rfl
def c907 := cp 9967 3 [c0,c1,c4,c35] rfl
def c908 := cp 10007 5 [c0,c606] rfl
def c909 := cp 10009 11 [c0,c0,c0,c1,c1,c33] rfl
def c910 := cp 10067 2 [c0,c3,c127] rfl
def c911 := cp 10091 2 [c0,c2,c168] rfl
def c912 := cp 10099 2 [c0,c1,c1,c1,c4,c6] rfl
def c913 := cp 10111 12 [c0,c1,c2,c67] rfl
def c914 := cp 10139 2 [c0,c11,c32] rfl
def c915 := cp 10141 2 [c0,c0,c1,c2,c5,c5] rfl
def c916 := cp 10163 2 [c0,c612] rfl
def c917 := cp 10169 3 [c0,c0,c0,c10,c12] rfl
def c918 := cp 10177 7 [c0,c0,c0,c0,c0,c0,c1,c15] rfl
def c919 := cp 10247 5 [c0,c14,c28] rfl
def c920 := cp 10253 2 [c0,c0,c4,c50] rfl
def c921 := cp 10267 2 [c0,c1,c9,c16] rfl
def c922 := cp 10333 5 [c0,c0,c1,c1,c3,c12] rfl
def c923 := cp 10343 5 [c0,c621] rfl
def c924 := cp 10357 2 [c0,c0,c1,c149] rfl
def c925 := cp 10369 13 [c0,c0,c0,c0,c0,c0,c0,c1,c1,c1,c1] rfl
def c926 := cp 10391 19 [c0,c2,c174] rfl
def c927 := cp 10453 5 [c0,c0,c1,c5,c18] rfl
def c928 := cp 10457 3 [c0,c0,c0,c212] rfl
def c929 := cp 10459 2 [c0,c1,c1,c3,c22] rfl
def c930 := cp 10477 2 [c0,c0,c1,c1,c1,c24] rfl
def c931 := cp 10487 5 [c0,c3,c3,c27] rfl
def c932 := cp 10531 3 [c0,c1,c1,c1,c1,c2,c5] rfl
def c933 := cp 10559 23 [c0,c630] rfl
def c934 := cp 10567 6 [c0,c1,c1,c106] rfl
def c935 := cp 10597 5 [c0,c0,c1,c152] rfl
def c936 := cp 10627 5 [c0,c1,c3,c4,c8] rfl
def c937 := cp 10631 11 [c0,c2,c178] rfl
def c938 := cp 10639 6 [c0,c1,c1,c1,c44] rfl
def c939 := cp 10651 7 [c0,c1,c2,c2,c19] rfl
def c940 := cp 10663 3 [c0,c1,c272] rfl
def c941 := cp 10667 2 [c0,c633] rfl
def c942 := cp 10687 5 [c0,c1,c5,c32] rfl
def c943 := cp 10691 2 [c0,c2,c179] rfl
def c944 := cp 10709 2 [c0,c0,c378] rfl
def c945 := cp 10723 2 [c0,c1,c274] rfl
def c946 := cp 10729 7 [c0,c0,c0,c1,c1,c34] rfl
def c947 := cp 10739 6 [c0,c3,c5,c16] rfl
def c948 := cp 10771 3 [c0,c1,c2,c71] rfl
def c949 := cp 10847 5 [c0,c4,c6,c9] rfl
def c950 := cp 10853 2 [c0,c0,c386] rfl
def c951 := cp 10883 2 [c0,c640] rfl
def c952 := cp 10891 2 [c0,c1,c1,c2,c4,c4] rfl
def c953 := cp 10993 7 [c0,c0,c0,c0,c1,c49] rfl
def c954 := cp 11047 3 [c0,c1,c3,c55] rfl
def c955 := cp 11071 3 [c0,c1,c1,c1,c2,c12] rfl
def c956 := cp 11113 13 [c0,c0,c0,c1,c89] rfl
def c957 := cp 11159 7 [c0,c3,c138] rfl
def c958 := cp 11161 7 [c0,c0,c0,c1,c1,c2,c10] rfl
def c959 := cp 11171 2 [c0,c2,c186] rfl
def c960 := cp 11173 5 [c0,c0,c1,c3,c3,c7] rfl
def c961 := cp 11213 2 [c0,c0,c398] rfl
def c962 := cp 11239 3 [c0,c1,c284] rfl
def c963 := cp 11257 10 [c0,c0,c0,c1,c3,c18] rfl
def c964 := cp 11261 2 [c0,c0,c2,c102] rfl
def c965 := cp 11299 3 [c0,c1,c3,c56] rfl
def c966 := cp 11311 3 [c0,c1,c2,c5,c9] rfl
def c967 := cp 11317 2 [c0,c0,c1,c8,c12] rfl
def c968 := cp 11321 3 [c0,c0,c0,c2,c60] rfl
def c969 := cp 11329 7 [c0,c0,c0,c0,c0,c0,c1,c16] rfl
def c970 := cp 11351 7 [c0,c2,c2,c48] rfl
def c971 := cp 11353 7 [c0,c0,c0,c1,c4,c13] rfl
def c972 := cp 11369 3 [c0,c0,c0,c3,c3,c9] rfl
def c973 := cp 11467 5 [c0,c1,c1,c3,c3,c5] rfl
def c974 := cp 11471 11 [c0,c2,c10,c11] rfl
def c975 := cp 11483 2 [c0,c664] rfl
def c976 := cp 11489 3 [c0,c0,c0,c0,c0,c71] rfl
def c977 := cp 11491 3 [c0,c1,c2,c75] rfl
def c978 := cp 11497 7 [c0,c0,c0,c1,c91] rfl
def c979 := cp 11503 3 [c0,c1,c1,c1,c1,c19] rfl
def c980 := cp 11519 7 [c0,c5,c85] rfl
def c981 := cp 11527 5 [c0,c1,c6,c29] rfl
def c982 := cp 11549 2 [c0,c0,c404] rfl
def c983 := cp 11579 2 [c0,c3,c143] rfl
def c984 := cp 11587 2 [c0,c1,c291] rfl
def c985 := cp 11593 5 [c0,c0,c0,c1,c1,c3,c8] rfl
def c986 := cp 11617 10 [c0,c0,c0,c0,c0,c1,c4,c4] rfl
def c987 := cp 11633 3 [c0,c0,c0,c0,c128] rfl
def c988 := cp 11657 3 [c0,c0,c0,c10,c14] rfl
def c989 := cp 11699 2 [c0,c674] rfl
def c990 := cp 11719 6 [c0,c1,c1,c1,c3,c10] rfl
def c991 := cp 11779 2 [c0,c1,c5,c35] rfl
def c992 := cp 11801 3 [c0,c0,c0,c2,c2,c16] rfl
def c993 := cp 11813 2 [c0,c0,c410] rfl
def c994 := cp 11831 7 [c0,c2,c3,c5,c5] rfl
def c995 := cp 11863 3 [c0,c1,c1,c119] rfl
def c996 := cp 11903 5 [c0,c4,c99] rfl
def c997 := cp 11909 2 [c0,c0,c5,c49] rfl
def c998 := cp 11939 2 [c0,c14,c30] rfl
def c999 := cp 11959 3 [c0,c1,c298] rfl
def c1000 := cp 11981 2 [c0,c0,c2,c108] rfl
def c1001 := cp 12007 13 [c0,c1,c1,c8,c9] rfl
def c1002 := cp 12011 2 [c0,c2,c196] rfl
def c1003 := cp 12041 3 [c0,c0,c0,c2,c3,c13] rfl
def c1004 := cp 12049 13 [c0,c0,c0,c0,c1,c53] rfl
def c1005 := cp 12073 7 [c0,c0,c0,c1,c95] rfl
def c1006 := cp 12107 2 [c0,c691] rfl
def c1007 := cp 12113 3 [c0,c0,c0,c0,c133] rfl
def c1008 := cp 12149 2 [c0,c0,c420] rfl
def c1009 := cp 12157 2 [c0,c0,c1,c169] rfl
def c1010 := cp 12163 5 [c0,c1,c304] rfl
def c1011 := cp 12203 2 [c0,c696] rfl
def c1012 := cp 12227 2 [c0,c697] rfl
def c1013 := cp 12251 2 [c0,c2,c2,c2,c3,c3] rfl
def c1014 := cp 12263 5 [c0,c699] rfl
def c1015 := cp 12373 2 [c0,c0,c1,c172] rfl
def c1016 := cp 12377 6 [c0,c0,c0,c3,c5,c6] rfl
def c1017 := cp 12391 26 [c0,c1,c2,c3,c16] rfl
def c1018 := cp 12401 3 [c0,c0,c0,c0,c2,c2,c10] rfl
def c1019 := cp 12421 7 [c0,c0,c1,c1,c1,c2,c8] rfl
def c1020 := cp 12487 3 [c0,c1,c309] rfl
def c1021 := cp 12541 14 [c0,c0,c1,c2,c4,c7] rfl
def c1022 := cp 12569 3 [c0,c0,c0,c246] rfl
def c1023 := cp 12577 10 [c0,c0,c0,c0,c0,c1,c31] rfl
def c1024 := cp 12583 5 [c0,c1,c1,c1,c50] rfl
def c1025 := cp 12613 2 [c0,c0,c1,c176] rfl
def c1026 := cp 12647 5 [c0,c712] rfl
def c1027 := cp 12659 2 [c0,c713] rfl
def c1028 := cp 12703 3 [c0,c1,c9,c20] rfl
def c1029 := cp 12713 3 [c0,c0,c0,c3,c48] rfl
def c1030 := cp 12721 13 [c0,c0,c0,c0,c1,c2,c15] rfl
def c1031 := cp 12763 2 [c0,c1,c1,c126] rfl
def c1032 := cp 12791 7 [c0,c2,c206] rfl
def c1033 := cp 12799 13 [c0,c1,c1,c1,c1,c21] rfl
def c1034 := cp 12821 2 [c0,c0,c2,c115] rfl
def c1035 := cp 12853 5 [c0,c0,c1,c1,c1,c3,c6] rfl
def c1036 := cp 12893 3 [c0,c0,c4,c61] rfl
def c1037 := cp 12923 2 [c0,c3,c5,c19] rfl
def c1038 := cp 12941 2 [c0,c0,c2,c117] rfl
def c1039 := cp 12959 7 [c0,c4,c7,c10] rfl
def c1040 := cp 12967 3 [c0,c1,c322] rfl
def c1041 := cp 13003 5 [c0,c1,c4,c44] rfl
def c1042 := cp 13007 5 [c0,c3,c157] rfl
def c1043 := cp 13037 2 [c0,c0,c441] rfl
def c1044 := cp 13049 3 [c0,c0,c0,c3,c50] rfl
def c1045 := cp 13063 5 [c0,c1,c3,c63] rfl
def c1046 := cp 13147 2 [c0,c1,c3,c64] rfl
def c1047 := cp 13171 11 [c0,c1,c2,c84] rfl
def c1048 := cp 13177 5 [c0,c0,c0,c1,c1,c1,c17] rfl
def c1049 := cp 13187 2 [c0,c7,c68] rfl
def c1050 := cp 13219 3 [c0,c1,c323] rfl
def c1051 := cp 13267 3 [c0,c1,c1,c4,c18] rfl
def c1052 := cp 13291 2 [c0,c1,c2,c85] rfl
def c1053 := cp 13297 5 [c0,c0,c0,c0,c1,c58] rfl
def c1054 := cp 13313 3 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c5] rfl
def c1055 := cp 13397 2 [c0,c0,c6,c44] rfl
def c1056 := cp 13399 3 [c0,c1,c3,c4,c9] rfl
def c1057 := cp 13441 11 [c0,c0,c0,c0,c0,c0,c0,c1,c2,c3] rfl
def c1058 := cp 13499 6 [c0,c6,c77] rfl
def c1059 := cp 13567 3 [c0,c1,c3,c6,c7] rfl
def c1060 := cp 13577 3 [c0,c0,c0,c262] rfl
def c1061 := cp 13597 5 [c0,c0,c1,c4,c26] rfl
def c1062 := cp 13619 2 [c0,c4,c113] rfl
def c1063 := cp 13691 2 [c0,c2,c11,c11] rfl
def c1064 := cp 13697 3 [c0,c0,c0,c0,c0,c0,c0,c27] rfl
def c1065 := cp 13711 6 [c0,c1,c2,c87] rfl
def c1066 := cp 13721 3 [c0,c0,c0,c2,c3,c3,c3] rfl
def c1067 := cp 13723 2 [c0,c1,c335] rfl
def c1068 := cp 13751 11 [c0,c2,c2,c2,c2,c4] rfl
def c1069 := cp 13763 2 [c0,c3,c165] rfl
def c1070 := cp 13829 2 [c0,c0,c462] rfl
def c1071 := cp 13841 6 [c0,c0,c0,c0,c2,c39] rfl
def c1072 := cp 13873 5 [c0,c0,c0,c0,c1,c6,c6] rfl
def c1073 := cp 13901 2 [c0,c0,c2,c2,c33] rfl
def c1074 := cp 13921 7 [c0,c0,c0,c0,c0,c1,c2,c9] rfl
def c1075 := cp 13931 2 [c0,c2,c3,c45] rfl
def c1076 := cp 13963 3 [c0,c1,c5,c40] rfl
def c1077 := cp 14009 3 [c0,c0,c0,c6,c26] rfl
def c1078 := cp 14011 2 [c0,c1,c2,c90] rfl
def c1079 := cp 14033 3 [c0,c0,c0,c0,c150] rfl
def c1080 := cp 14051 2 [c0,c2,c2,c59] rfl
def c1081 := cp 14071 7 [c0,c1,c2,c3,c18] rfl
def c1082 := cp 14081 3 [c0,c0,c0,c0,c0,c0,c0,c0,c2,c4] rfl
def c1083 := cp 14083 3 [c0,c1,c341] rfl
def c1084 := cp 14087 5 [c0,c758] rfl
def c1085 := cp 14173 2 [c0,c0,c1,c193] rfl
def c1086 := cp 14197 11 [c0,c0,c1,c3,c5,c5] rfl
def c1087 := cp 14243 2 [c0,c762] rfl
def c1088 := cp 14251 3 [c0,c1,c2,c2,c2,c7] rfl
def c1089 := cp 14303 5 [c0,c764] rfl
def c1090 := cp 14321 3 [c0,c0,c0,c0,c2,c40] rfl
def c1091 := cp 14327 5 [c0,c5,c7,c9] rfl
def c1092 := cp 14347 3 [c0,c1,c1,c138] rfl
def c1093 := cp 14389 2 [c0,c0,c1,c4,c28] rfl
def c1094 := cp 14401 11 [c0,c0,c0,c0,c0,c0,c1,c1,c2,c2] rfl
def c1095 := cp 14407 19 [c0,c1,c3,c3,c3,c3] rfl
def c1096 := cp 14431 3 [c0,c1,c2,c5,c11] rfl
def c1097 := cp 14437 5 [c0,c0,c1,c1,c78] rfl
def c1098 := cp 14447 5 [c0,c10,c50] rfl
def c1099 := cp 14449 22 [c0,c0,c0,c0,c1,c3,c13] rfl
def c1100 := cp 14551 3 [c0,c1,c2,c2,c24] rfl
def c1101 := cp 14557 2 [c0,c0,c1,c197] rfl
def c1102 := cp 14561 6 [c0,c0,c0,c0,c0,c2,c3,c5] rfl
def c1103 := cp 14591 11 [c0,c2,c230] rfl
def c1104 := cp 14621 2 [c0,c0,c2,c6,c13] rfl
def c1105 := cp 14633 3 [c0,c0,c0,c10,c16] rfl
def c1106 := cp 14657 3 [c0,c0,c0,c0,c0,c0,c49] rfl
def c1107 := cp 14731 10 [c0,c1,c2,c93] rfl
def c1108 := cp 14737 10 [c0,c0,c0,c0,c1,c62] rfl
def c1109 := cp 14741 2 [c0,c0,c2,c4,c18] rfl
def c1110 := cp 14759 17 [c0,c14,c36] rfl
def c1111 := cp 14771 2 [c0,c2,c3,c46] rfl
def c1112 := cp 14783 5 [c0,c7,c76] rfl
def c1113 := cp 14821 2 [c0,c0,c1,c2,c5,c7] rfl
def c1114 := cp 14827 2 [c0,c1,c3,c70] rfl
def c1115 := cp 14851 2 [c0,c1,c1,c1,c2,c2,c4] rfl
def c1116 := cp 14867 2 [c0,c782] rfl
def c1117 := cp 14879 7 [c0,c13,c39] rfl
def c1118 := cp 14887 3 [c0,c1,c1,c143] rfl
def c1119 := cp 14929 7 [c0,c0,c0,c0,c1,c63] rfl
def c1120 := cp 14939 2 [c0,c3,c4,c24] rfl
def c1121 := cp 14947 2 [c0,c1,c14,c15] rfl
def c1122 := cp 14951 19 [c0,c2,c2,c5,c8] rfl
def c1123 := cp 15017 3 [c0,c0,c0,c285] rfl
def c1124 := cp 15031 3 [c0,c1,c1,c2,c38] rfl
def c1125 := cp 15061 2 [c0,c0,c1,c2,c53] rfl
def c1126 := cp 15083 2 [c0,c790] rfl
def c1127 := cp 15091 2 [c0,c1,c2,c95] rfl
def c1128 := cp 15101 2 [c0,c0,c2,c2,c35] rfl
def c1129 := cp 15137 3 [c0,c0,c0,c0,c0,c4,c13] rfl
def c1130 := cp 15173 2 [c0,c0,c497] rfl
def c1131 := cp 15187 2 [c0,c1,c362] rfl
def c1132 := cp 15193 5 [c0,c0,c0,c1,c1,c46] rfl
def c1133 := cp 15199 6 [c0,c1,c6,c34] rfl
def c1134 := cp 15217 10 [c0,c0,c0,c0,c1,c65] rfl
def c1135 := cp 15259 2 [c0,c1,c364] rfl
def c1136 := cp 15271 11 [c0,c1,c2,c96] rfl
def c1137 := cp 15287 5 [c0,c797] rfl
def c1138 := cp 15329 3 [c0,c0,c0,c0,c0,c91] rfl
def c1139 := cp 15331 2 [c0,c1,c2,c3,c20] rfl
def c1140 := cp 15349 2 [c0,c0,c1,c206] rfl
def c1141 := cp 15359 11 [c0,c3,c183] rfl
def c1142 := cp 15439 3 [c0,c1,c10,c22] rfl
def c1143 := cp 15541 6 [c0,c0,c1,c2,c3,c11] rfl
def c1144 := cp 15607 3 [c0,c1,c1,c1,c6,c6] rfl
def c1145 := cp 15619 7 [c0,c1,c7,c32] rfl
def c1146 := cp 15667 2 [c0,c1,c3,c73] rfl
def c1147 := cp 15671 13 [c0,c2,c245] rfl
def c1148 := cp 15683 2 [c0,c804] rfl
def c1149 := cp 15727 3 [c0,c1,c373] rfl
def c1150 := cp 15731 2 [c0,c2,c4,c4,c5] rfl
def c1151 := cp 15739 2 [c0,c1,c13,c17] rfl
def c1152 := cp 15797 2 [c0,c0,c4,c71] rfl
def c1153 := cp 15803 2 [c0,c808] rfl
def c1154 := cp 15817 5 [c0,c0,c0,c1,c119] rfl
def c1155 := cp 15881 3 [c0,c0,c0,c2,c77] rfl
def c1156 := cp 15913 5 [c0,c0,c0,c1,c1,c5,c6] rfl
def c1157 := cp 15973 7 [c0,c0,c1,c4,c4,c4] rfl
def c1158 := cp 15991 12 [c0,c1,c2,c5,c12] rfl
def c1159 := cp 16001 3 [c0,c0,c0,c0,c0,c0,c0,c2,c2,c2] rfl
def c1160 := cp 16087 5 [c0,c1,c3,c75] rfl
def c1161 := cp 16097 3 [c0,c0,c0,c0,c0,c95] rfl
def c1162 := cp 16127 5 [c0,c4,c129] rfl
def c1163 := cp 16217 3 [c0,c0,c0,c304] rfl
def c1164 := cp 16249 17 [c0,c0,c0,c1,c122] rfl
def c1165 := cp 16253 2 [c0,c0,c6,c51] rfl
def c1166 := cp 16273 7 [c0,c0,c0,c0,c1,c1,c29] rfl
def c1167 := cp 16369 7 [c0,c0,c0,c0,c1,c4,c10] rfl
def c1168 := cp 16411 3 [c0,c1,c2,c100] rfl
def c1169 := cp 16427 2 [c0,c13,c42] rfl
def c1170 := cp 16433 3 [c0,c0,c0,c0,c5,c21] rfl
def c1171 := cp 16451 7 [c0,c2,c2,c3,c14] rfl
def c1172 := cp 16481 6 [c0,c0,c0,c0,c0,c2,c26] rfl
def c1173 := cp 16487 5 [c0,c825] rfl
def c1174 := cp 16519 3 [c0,c1,c391] rfl
def c1175 := cp 16529 3 [c0,c0,c0,c0,c173] rfl
def c1176 := cp 16561 7 [c0,c0,c0,c0,c1,c1,c2,c8] rfl
def c1177 := cp 16619 2 [c0,c3,c194] rfl
def c1178 := cp 16633 15 [c0,c0,c0,c1,c1,c1,c3,c4] rfl
def c1179 := cp 16657 5 [c0,c0,c0,c0,c1,c68] rfl
def c1180 := cp 16741 6 [c0,c0,c1,c1,c1,c2,c10] rfl
def c1181 := cp 16747 2 [c0,c1,c395] rfl
def c1182 := cp 16759 3 [c0,c1,c1,c3,c3,c7] rfl
def c1183 := cp 16787 2 [c0,c3,c4,c28] rfl
def c1184 := cp 16823 5 [c0,c5,c117] rfl
def c1185 := cp 16829 2 [c0,c0,c3,c109] rfl
def c1186 := cp 16883 2 [c0,c8,c72] rfl
def c1187 := cp 16901 2 [c0,c0,c2,c2,c5,c5] rfl
def c1188 := cp 16927 6 [c0,c1,c3,c5,c10] rfl
def c1189 := cp 17047 3 [c0,c1,c1,c160] rfl
def c1190 := cp 17093 2 [c0,c0,c545] rfl
def c1191 := cp 17099 2 [c0,c22,c26] rfl
def c1192 := cp 17137 5 [c0,c0,c0,c0,c1,c1,c3,c6] rfl
def c1193 := cp 17159 7 [c0,c8,c73] rfl
def c1194 := cp 17183 5 [c0,c4,c4,c19] rfl
def c1195 := cp 17203 2 [c0,c1,c14,c17] rfl
def c1196 := cp 17291 6 [c0,c2,c3,c5,c7] rfl
def c1197 := cp 17299 2 [c0,c1,c1,c10,c10] rfl
def c1198 := cp 17443 2 [c0,c1,c1,c1,c6,c7] rfl
def c1199 := cp 17509 2 [c0,c0,c1,c230] rfl
def c1200 := cp 17539 3 [c0,c1,c11,c21] rfl
def c1201 := cp 17573 2 [c0,c0,c8,c42] rfl
def c1202 := cp 17579 2 [c0,c4,c6,c14] rfl
def c1203 := cp 17581 10 [c0,c0,c1,c2,c61] rfl
def c1204 := cp 17609 3 [c0,c0,c0,c10,c19] rfl
def c1205 := cp 17623 3 [c0,c1,c1,c4,c23] rfl
def c1206 := cp 17627 2 [c0,c3,c204] rfl
def c1207 := cp 17659 3 [c0,c1,c1,c1,c1,c28] rfl
def c1208 := cp 17669 2 [c0,c0,c3,c114] rfl
def c1209 := cp 17683 5 [c0,c1,c3,c81] rfl
def c1210 := cp 17881 7 [c0,c0,c0,c1,c2,c34] rfl
def c1211 := cp 17903 5 [c0,c862] rfl
def c1212 := cp 17921 3 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c2,c3] rfl
def c1213 := cp 17923 2 [c0,c1,c9,c26] rfl
def c1214 := cp 17971 3 [c0,c1,c2,c108] rfl
def c1215 := cp 17989 2 [c0,c0,c1,c237] rfl
def c1216 := cp 18043 2 [c0,c1,c10,c24] rfl
def c1217 := cp 18047 5 [c0,c3,c208] rfl
def c1218 := cp 18089 3 [c0,c0,c0,c3,c6,c7] rfl
def c1219 := cp 18121 23 [c0,c0,c0,c1,c2,c35] rfl
def c1220 := cp 18211 7 [c0,c1,c2,c110] rfl
def c1221 := cp 18217 7 [c0,c0,c0,c1,c1,c4,c8] rfl
def c1222 := cp 18253 5 [c0,c0,c1,c1,c1,c5,c5] rfl
def c1223 := cp 18287 5 [c0,c12,c47] rfl
def c1224 := cp 18397 6 [c0,c0,c1,c1,c3,c20] rfl
def c1225 := cp 18401 3 [c0,c0,c0,c0,c0,c2,c2,c8] rfl
def c1226 := cp 18413 2 [c0,c0,c574] rfl
def c1227 := cp 18427 2 [c0,c1,c11,c22] rfl
def c1228 := cp 18433 5 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c1,c1] rfl
def c1229 := cp 18439 3 [c0,c1,c3,c84] rfl
def c1230 := cp 18517 6 [c0,c0,c1,c241] rfl
def c1231 := cp 18541 6 [c0,c0,c1,c1,c2,c26] rfl
def c1232 := cp 18587 2 [c0,c878] rfl
def c1233 := cp 18671 7 [c0,c2,c282] rfl
def c1234 := cp 18701 2 [c0,c0,c2,c2,c4,c6] rfl
def c1235 := cp 18719 7 [c0,c3,c3,c42] rfl
def c1236 := cp 18839 7 [c0,c887] rfl
def c1237 := cp 18859 2 [c0,c1,c3,c86] rfl
def c1238 := cp 18919 3 [c0,c1,c1,c176] rfl
def c1239 := cp 19051 2 [c0,c1,c2,c2,c30] rfl
def c1240 := cp 19073 3 [c0,c0,c0,c0,c0,c0,c0,c34] rfl
def c1241 := cp 19121 6 [c0,c0,c0,c0,c2,c51] rfl
def c1242 := cp 19141 2 [c0,c0,c1,c2,c4,c9] rfl
def c1243 := cp 19163 2 [c0,c4,c5,c18] rfl
def c1244 := cp 19181 2 [c0,c0,c2,c3,c32] rfl
def c1245 := cp 19207 5 [c0,c1,c1,c4,c24] rfl
def c1246 := cp 19237 2 [c0,c0,c1,c3,c49] rfl
def c1247 := cp 19249 7 [c0,c0,c0,c0,c1,c78] rfl
def c1248 := cp 19417 5 [c0,c0,c0,c1,c139] rfl
def c1249 := cp 19447 3 [c0,c1,c3,c89] rfl
def c1250 := cp 19469 2 [c0,c0,c10,c36] rfl
def c1251 := cp 19489 19 [c0,c0,c0,c0,c0,c1,c3,c9] rfl
def c1252 := cp 19577 3 [c0,c0,c0,c356] rfl
def c1253 := cp 19597 2 [c0,c0,c1,c8,c19] rfl
def c1254 := cp 19603 2 [c0,c1,c1,c1,c1,c4,c4] rfl
def c1255 := cp 19661 2 [c0,c0,c2,c165] rfl
def c1256 := cp 19681 11 [c0,c0,c0,c0,c0,c1,c2,c12] rfl
def c1257 := cp 19697 3 [c0,c0,c0,c0,c201] rfl
def c1258 := cp 19727 5 [c0,c3,c221] rfl
def c1259 := cp 19861 11 [c0,c0,c1,c2,c66] rfl
def c1260 := cp 19867 2 [c0,c1,c3,c4,c13] rfl
def c1261 := cp 19889 3 [c0,c0,c0,c0,c4,c29] rfl
def c1262 := cp 19973 2 [c0,c0,c604] rfl
def c1263 := cp 19993 10 [c0,c0,c0,c1,c3,c3,c6] rfl
def c1264 := cp 20011 12 [c0,c1,c2,c8,c9] rfl
def c1265 := cp 20023 3 [c0,c1,c14,c19] rfl
def c1266 := cp 20147 6 [c0,c3,c226] rfl
def c1267 := cp 20173 2 [c0,c0,c1,c12,c12] rfl
def c1268 := cp 20183 5 [c0,c911] rfl
def c1269 := cp 20269 2 [c0,c0,c1,c1,c102] rfl
def c1270 := cp 20441 3 [c0,c0,c0,c2,c3,c20] rfl
def c1271 := cp 20443 2 [c0,c1,c458] rfl
def c1272 := cp 20507 2 [c0,c920] rfl
def c1273 := cp 20563 3 [c0,c1,c8,c34] rfl
def c1274 := cp 20681 3 [c0,c0,c0,c2,c4,c14] rfl
def c1275 := cp 20749 2 [c0,c0,c1,c3,c5,c7] rfl
def c1276 := cp 20807 5 [c0,c25,c26] rfl
def c1277 := cp 20897 3 [c0,c0,c0,c0,c0,c118] rfl
def c1278 := cp 20921 3 [c0,c0,c0,c2,c98] rfl
def c1279 := cp 20959 7 [c0,c1,c3,c94] rfl
def c1280 := cp 21121 19 [c0,c0,c0,c0,c0,c0,c0,c1,c2,c4] rfl
def c1281 := cp 21143 10 [c0,c4,c10,c10] rfl
def c1282 := cp 21157 2 [c0,c0,c1,c12,c13] rfl
def c1283 := cp 21187 2 [c0,c1,c1,c4,c27] rfl
def c1284 := cp 21193 11 [c0,c0,c0,c1,c152] rfl
def c1285 := cp 21323 5 [c0,c3,c239] rfl
def c1286 := cp 21383 5 [c0,c943] rfl
def c1287 := cp 21407 5 [c0,c3,c4,c33] rfl
def c1288 := cp 21433 5 [c0,c0,c0,c1,c7,c14] rfl
def c1289 := cp 21503 5 [c0,c5,c143] rfl
def c1290 := cp 21517 5 [c0,c0,c1,c4,c37] rfl
def c1291 := cp 21577 5 [c0,c0,c0,c1,c9,c10] rfl
def c1292 := cp 21587 2 [c0,c13,c53] rfl
def c1293 := cp 21661 2 [c0,c0,c1,c2,c7,c7] rfl
def c1294 := cp 21683 2 [c0,c11,c61] rfl
def c1295 := cp 21799 7 [c0,c1,c1,c3,c39] rfl
def c1296 := cp 21803 2 [c0,c4,c166] rfl
def c1297 := cp 21871 6 [c0,c1,c1,c1,c1,c1,c1,c1,c2] rfl
def c1298 := cp 21943 5 [c0,c1,c1,c8,c15] rfl
def c1299 := cp 21977 3 [c0,c0,c0,c12,c18] rfl
def c1300 := cp 21991 3 [c0,c1,c2,c129] rfl
def c1301 := cp 22037 2 [c0,c0,c3,c137] rfl
def c1302 := cp 22039 6 [c0,c1,c487] rfl
def c1303 := cp 22073 3 [c0,c0,c0,c10,c23] rfl
def c1304 := cp 22079 7 [c0,c3,c7,c22] rfl
def c1305 := cp 22133 2 [c0,c0,c4,c95] rfl
def c1306 := cp 22247 5 [c0,c3,c3,c48] rfl
def c1307 := cp 22259 2 [c0,c10,c71] rfl
def c1308 := cp 22279 3 [c0,c1,c14,c21] rfl
def c1309 := cp 22283 2 [c0,c5,c147] rfl
def c1310 := cp 22307 2 [c0,c7,c106] rfl
def c1311 := cp 22343 5 [c0,c959] rfl
def c1312 := cp 22391 13 [c0,c2,c328] rfl
def c1313 := cp 22433 3 [c0,c0,c0,c0,c0,c125] rfl
def c1314 := cp 22541 3 [c0,c0,c2,c3,c3,c8] rfl
def c1315 := cp 22621 2 [c0,c0,c1,c2,c5,c9] rfl
def c1316 := cp 22783 3 [c0,c1,c498] rfl
def c1317 := cp 22817 3 [c0,c0,c0,c0,c0,c8,c10] rfl
def c1318 := cp 22963 3 [c0,c1,c13,c23] rfl
def c1319 := cp 23029 2 [c0,c0,c1,c7,c25] rfl
def c1320 := cp 23057 5 [c0,c0,c0,c0,c4,c31] rfl
def c1321 := cp 23099 2 [c0,c982] rfl
def c1322 := cp 23117 2 [c0,c0,c666] rfl
def c1323 := cp 23143 5 [c0,c1,c3,c7,c9] rfl
def c1324 := cp 23159 11 [c0,c983] rfl
def c1325 := cp 23173 5 [c0,c0,c1,c291] rfl
def c1326 := cp 23227 3 [c0,c1,c3,c3,c21] rfl
def c1327 := cp 23269 6 [c0,c0,c1,c3,c58] rfl
def c1328 := cp 23279 7 [c0,c26,c29] rfl
def c1329 := cp 23399 17 [c0,c989] rfl
def c1330 := cp 23627 2 [c0,c993] rfl
def c1331 := cp 23719 6 [c0,c1,c16,c18] rfl
def c1332 := cp 23813 2 [c0,c0,c683] rfl
def c1333 := cp 23879 7 [c0,c998] rfl
def c1334 := cp 24007 17 [c0,c1,c519] rfl
def c1335 := cp 24023 5 [c0,c1002] rfl
def c1336 := cp 24029 2 [c0,c0,c686] rfl
def c1337 := cp 24083 2 [c0,c1003] rfl
def c1338 := cp 24137 3 [c0,c0,c0,c3,c82] rfl
def c1339 := cp 24151 6 [c0,c1,c2,c2,c3,c8] rfl
def c1340 := cp 24223 3 [c0,c1,c4,c72] rfl
def c1341 := cp 24251 6 [c0,c2,c2,c2,c24] rfl
def c1342 := cp 24281 3 [c0,c0,c0,c2,c110] rfl
def c1343 := cp 24421 7 [c0,c0,c1,c2,c4,c11] rfl
def c1344 := cp 24527 5 [c0,c1014] rfl
def c1345 := cp 24551 7 [c0,c2,c2,c93] rfl
def c1346 := cp 24623 5 [c0,c5,c160] rfl
def c1347 := cp 24767 5 [c0,c3,c9,c17] rfl
def c1348 := cp 24799 6 [c0,c1,c532] rfl
def c1349 := cp 24847 3 [c0,c1,c12,c25] rfl
def c1350 := cp 24851 2 [c0,c2,c2,c3,c19] rfl
def c1351 := cp 24907 2 [c0,c1,c3,c107] rfl
def c1352 := cp 25073 3 [c0,c0,c0,c0,c245] rfl
def c1353 := cp 25153 10 [c0,c0,c0,c0,c0,c0,c1,c31] rfl
def c1354 := cp 25163 2 [c0,c8,c100] rfl
def c1355 := cp 25253 2 [c0,c0,c16,c27] rfl
def c1356 := cp 25339 3 [c0,c1,c12,c26] rfl
def c1357 := cp 25457 3 [c0,c0,c0,c0,c11,c13] rfl
def c1358 := cp 25601 3 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c2,c2] rfl
def c1359 := cp 25603 2 [c0,c1,c6,c53] rfl
def c1360 := cp 25673 3 [c0,c0,c0,c437] rfl
def c1361 := cp 25679 11 [c0,c11,c68] rfl
def c1362 := cp 25747 2 [c0,c1,c3,c111] rfl
def c1363 := cp 25793 3 [c0,c0,c0,c0,c0,c0,c5,c10] rfl
def c1364 := cp 25847 5 [c0,c1037] rfl
def c1365 := cp 25849 7 [c0,c0,c0,c1,c1,c71] rfl
def c1366 := cp 26029 6 [c0,c0,c1,c1,c1,c52] rfl
def c1367 := cp 26083 7 [c0,c1,c1,c1,c1,c3,c8] rfl
def c1368 := cp 26119 3 [c0,c1,c1,c228] rfl
def c1369 := cp 26153 3 [c0,c0,c0,c3,c90] rfl
def c1370 := cp 26249 3 [c0,c0,c0,c6,c43] rfl
def c1371 := cp 26251 2 [c0,c1,c2,c2,c2,c2,c3] rfl
def c1372 := cp 26263 3 [c0,c1,c1,c230] rfl
def c1373 := cp 26293 6 [c0,c0,c1,c3,c64] rfl
def c1374 := cp 26339 2 [c0,c5,c169] rfl
def c1375 := cp 26357 2 [c0,c0,c4,c108] rfl
def c1376 := cp 26387 2 [c0,c21,c38] rfl
def c1377 := cp 26497 5 [c0,c0,c0,c0,c0,c0,c0,c1,c1,c8] rfl
def c1378 := cp 26627 2 [c0,c1054] rfl
def c1379 := cp 26633 3 [c0,c0,c0,c449] rfl
def c1380 := cp 26687 5 [c0,c4,c197] rfl
def c1381 := cp 26717 2 [c0,c0,c733] rfl
def c1382 := cp 26723 2 [c0,c10,c82] rfl
def c1383 := cp 26801 3 [c0,c0,c0,c0,c2,c2,c18] rfl
def c1384 := cp 27031 6 [c0,c1,c2,c6,c15] rfl
def c1385 := cp 27061 2 [c0,c0,c1,c2,c4,c12] rfl
def c1386 := cp 27103 3 [c0,c1,c567] rfl
def c1387 := cp 27211 10 [c0,c1,c2,c154] rfl
def c1388 := cp 27259 2 [c0,c1,c3,c4,c16] rfl
def c1389 := cp 27277 6 [c0,c0,c1,c333] rfl
def c1390 := cp 27361 7 [c0,c0,c0,c0,c0,c1,c1,c2,c7] rfl
def c1391 := cp 27367 3 [c0,c1,c570] rfl
def c1392 := cp 27437 2 [c0,c0,c7,c7,c7] rfl
def c1393 := cp 27479 7 [c0,c4,c203] rfl
def c1394 := cp 27487 3 [c0,c1,c1,c1,c96] rfl
def c1395 := cp 27527 5 [c0,c1069] rfl
def c1396 := cp 27529 7 [c0,c0,c0,c1,c10,c11] rfl
def c1397 := cp 27539 2 [c0,c3,c3,c59] rfl
def c1398 := cp 27691 3 [c0,c1,c2,c5,c19] rfl
def c1399 := cp 27793 5 [c0,c0,c0,c0,c1,c1,c43] rfl
def c1400 := cp 27803 2 [c0,c1073] rfl
def c1401 := cp 27919 3 [c0,c1,c1,c1,c4,c14] rfl
def c1402 := cp 27941 2 [c0,c0,c2,c4,c30] rfl
def c1403 := cp 28019 2 [c0,c1077] rfl
def c1404 := cp 28069 7 [c0,c0,c1,c339] rfl
def c1405 := cp 28097 3 [c0,c0,c0,c0,c0,c0,c84] rfl
def c1406 := cp 28283 2 [c0,c21,c40] rfl
def c1407 := cp 28309 2 [c0,c0,c1,c3,c67] rfl
def c1408 := cp 28411 2 [c0,c1,c2,c160] rfl
def c1409 := cp 28463 5 [c0,c3,c7,c27] rfl
def c1410 := cp 28477 2 [c0,c0,c1,c1,c3,c29] rfl
def c1411 := cp 28541 2 [c0,c0,c2,c223] rfl
def c1412 := cp 28649 3 [c0,c0,c0,c477] rfl
def c1413 := cp 28669 6 [c0,c0,c1,c348] rfl
def c1414 := cp 28687 6 [c0,c1,c3,c123] rfl
def c1415 := cp 28711 3 [c0,c1,c1,c2,c4,c9] rfl
def c1416 := cp 28793 3 [c0,c0,c0,c16,c17] rfl
def c1417 := cp 28859 2 [c0,c14,c62] rfl
def c1418 := cp 28879 3 [c0,c1,c593] rfl
def c1419 := cp 28921 11 [c0,c0,c0,c1,c2,c52] rfl
def c1420 := cp 28949 2 [c0,c0,c772] rfl
def c1421 := cp 29009 3 [c0,c0,c0,c0,c3,c3,c11] rfl
def c1422 := cp 29101 2 [c0,c0,c1,c2,c2,c24] rfl
def c1423 := cp 29207 5 [c0,c6,c148] rfl
def c1424 := cp 29209 7 [c0,c0,c0,c1,c198] rfl
def c1425 := cp 29231 13 [c0,c2,c11,c21] rfl
def c1426 := cp 29251 2 [c0,c1,c1,c2,c2,c2,c5] rfl
def c1427 := cp 29311 3 [c0,c1,c2,c164] rfl
def c1428 := cp 29327 5 [c0,c4,c10,c13] rfl
def c1429 := cp 29333 2 [c0,c0,c777] rfl
def c1430 := cp 29347 3 [c0,c1,c18,c20] rfl
def c1431 := cp 29443 2 [c0,c1,c3,c125] rfl
def c1432 := cp 29473 5 [c0,c0,c0,c0,c0,c1,c62] rfl
def c1433 := cp 29483 2 [c0,c1109] rfl
def c1434 := cp 29581 10 [c0,c0,c1,c2,c6,c9] rfl
def c1435 := cp 29611 3 [c0,c1,c1,c2,c3,c14] rfl
def c1436 := cp 29669 2 [c0,c0,c781] rfl
def c1437 := cp 29741 2 [c0,c0,c2,c234] rfl
def c1438 := cp 29819 6 [c0,c6,c150] rfl
def c1439 := cp 30109 2 [c0,c0,c1,c5,c43] rfl
def c1440 := cp 30161 3 [c0,c0,c0,c0,c2,c5,c9] rfl
def c1441 := cp 30319 3 [c0,c1,c10,c37] rfl
def c1442 := cp 30341 2 [c0,c0,c2,c11,c12] rfl
def c1443 := cp 30367 5 [c0,c1,c1,c3,c52] rfl
def c1444 := cp 30389 2 [c0,c0,c19,c27] rfl
def c1445 := cp 30391 3 [c0,c1,c2,c169] rfl
def c1446 := cp 30469 2 [c0,c0,c1,c363] rfl
def c1447 := cp 30757 5 [c0,c0,c1,c4,c50] rfl
def c1448 := cp 30817 5 [c0,c0,c0,c0,c0,c1,c1,c27] rfl
def c1449 := cp 30977 3 [c0,c0,c0,c0,c0,c0,c0,c0,c4,c4] rfl
def c1450 := cp 31013 2 [c0,c0,c802] rfl
def c1451 := cp 31079 11 [c0,c12,c74] rfl
def c1452 := cp 31181 2 [c0,c0,c2,c244] rfl
def c1453 := cp 31193 5 [c0,c0,c0,c3,c101] rfl
def c1454 := cp 31267 2 [c0,c1,c1,c1,c1,c43] rfl
def c1455 := cp 31277 2 [c0,c0,c3,c186] rfl
def c1456 := cp 31333 5 [c0,c0,c1,c3,c73] rfl
def c1457 := cp 31357 2 [c0,c0,c1,c1,c5,c18] rfl
def c1458 := cp 31397 2 [c0,c0,c14,c38] rfl
def c1459 := cp 31477 6 [c0,c0,c1,c13,c17] rfl
def c1460 := cp 31481 6 [c0,c0,c0,c2,c137] rfl
def c1461 := cp 31567 6 [c0,c1,c629] rfl
def c1462 := cp 31601 3 [c0,c0,c0,c0,c2,c2,c21] rfl
def c1463 := cp 31657 5 [c0,c0,c0,c1,c213] rfl
def c1464 := cp 31723 3 [c0,c1,c6,c63] rfl
def c1465 := cp 31873 11 [c0,c0,c0,c0,c0,c0,c0,c1,c22] rfl
def c1466 := cp 31963 2 [c0,c1,c3,c134] rfl
def c1467 := cp 32003 2 [c0,c1159] rfl
def c1468 := cp 32141 2 [c0,c0,c2,c251] rfl
def c1469 := cp 32143 6 [c0,c1,c4,c92] rfl
def c1470 := cp 32257 15 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c1,c1,c3] rfl
def c1471 := cp 32363 2 [c0,c4,c231] rfl
def c1472 := cp 32441 3 [c0,c0,c0,c2,c140] rfl
def c1473 := cp 32507 2 [c0,c1165] rfl
def c1474 := cp 32611 3 [c0,c1,c2,c180] rfl
def c1475 := cp 32647 3 [c0,c1,c640] rfl
def c1476 := cp 32717 2 [c0,c0,c820] rfl
def c1477 := cp 32783 7 [c0,c11,c85] rfl
def c1478 := cp 32933 2 [c0,c0,c824] rfl
def c1479 := cp 32983 3 [c0,c1,c8,c51] rfl
def c1480 := cp 32993 3 [c0,c0,c0,c0,c0,c172] rfl
def c1481 := cp 33013 5 [c0,c0,c1,c1,c3,c31] rfl
def c1482 := cp 33029 2 [c0,c0,c8,c71] rfl
def c1483 := cp 33149 2 [c0,c0,c828] rfl
def c1484 := cp 33151 3 [c0,c1,c2,c2,c5,c6] rfl
def c1485 := cp 33359 7 [c0,c5,c207] rfl
def c1486 := cp 33413 2 [c0,c0,c831] rfl
def c1487 := cp 33479 17 [c0,c7,c151] rfl
def c1488 := cp 33589 2 [c0,c0,c1,c1,c1,c63] rfl
def c1489 := cp 33619 2 [c0,c1,c5,c82] rfl
def c1490 := cp 33767 5 [c0,c1186] rfl
def c1491 := cp 33893 2 [c0,c0,c11,c49] rfl
def c1492 := cp 33941 2 [c0,c0,c2,c262] rfl
def c1493 := cp 33967 3 [c0,c1,c1,c1,c6,c11] rfl
def c1494 := cp 34213 2 [c0,c0,c1,c401] rfl
def c1495 := cp 34319 19 [c0,c1193] rfl
def c1496 := cp 34469 10 [c0,c0,c3,c201] rfl
def c1497 := cp 34483 2 [c0,c1,c3,c141] rfl
def c1498 := cp 34519 3 [c0,c1,c4,c98] rfl
def c1499 := cp 34583 5 [c0,c1196] rfl
def c1500 := cp 34693 6 [c0,c0,c1,c3,c3,c16] rfl
def c1501 := cp 34981 2 [c0,c0,c1,c2,c4,c15] rfl
def c1502 := cp 35023 5 [c0,c1,c5,c86] rfl
def c1503 := cp 35051 2 [c0,c2,c2,c125] rfl
def c1504 := cp 35083 2 [c0,c1,c1,c293] rfl
def c1505 := cp 35089 11 [c0,c0,c0,c0,c1,c6,c13] rfl
def c1506 := cp 35159 11 [c0,c1202] rfl
def c1507 := cp 35617 11 [c0,c0,c0,c0,c0,c1,c3,c15] rfl
def c1508 := cp 35771 6 [c0,c2,c3,c3,c20] rfl
def c1509 := cp 35801 3 [c0,c0,c0,c2,c2,c40] rfl
def c1510 := cp 35839 6 [c0,c1,c1,c4,c41] rfl
def c1511 := cp 35851 2 [c0,c1,c2,c2,c51] rfl
def c1512 := cp 35969 3 [c0,c0,c0,c0,c0,c0,c0,c59] rfl
def c1513 := cp 35993 3 [c0,c0,c0,c4,c79] rfl
def c1514 := cp 36061 2 [c0,c0,c1,c2,c109] rfl
def c1515 := cp 36269 2 [c0,c0,c866] rfl
def c1516 := cp 36313 5 [c0,c0,c0,c1,c6,c23] rfl
def c1517 := cp 36319 6 [c0,c1,c691] rfl
def c1518 := cp 36343 13 [c0,c1,c1,c1,c121] rfl
def c1519 := cp 36541 10 [c0,c0,c1,c1,c2,c3,c9] rfl
def c1520 := cp 36551 7 [c0,c2,c2,c6,c13] rfl
def c1521 := cp 36913 5 [c0,c0,c0,c0,c1,c135] rfl
def c1522 := cp 37049 6 [c0,c0,c0,c4,c81] rfl
def c1523 := cp 37097 3 [c0,c0,c0,c576] rfl
def c1524 := cp 37309 7 [c0,c0,c1,c427] rfl
def c1525 := cp 37357 6 [c0,c0,c1,c4,c60] rfl
def c1526 := cp 37379 2 [c0,c4,c263] rfl
def c1527 := cp 37691 6 [c0,c2,c496] rfl
def c1528 := cp 37889 3 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c11] rfl
def c1529 := cp 38047 3 [c0,c1,c6,c73] rfl
def c1530 := cp 38189 2 [c0,c0,c892] rfl
def c1531 := cp 38317 2 [c0,c0,c1,c10,c26] rfl
def c1532 := cp 38327 5 [c0,c1243] rfl
def c1533 := cp 38333 2 [c0,c0,c3,c11,c11] rfl
def c1534 := cp 38693 2 [c0,c0,c6,c103] rfl
def c1535 := cp 38749 2 [c0,c0,c1,c438] rfl
def c1536 := cp 38803 5 [c0,c1,c9,c47] rfl
def c1537 := cp 38851 3 [c0,c1,c2,c2,c3,c11] rfl
def c1538 := cp 39097 5 [c0,c0,c0,c1,c1,c1,c41] rfl
def c1539 := cp 39103 5 [c0,c1,c3,c3,c3,c7] rfl
def c1540 := cp 39139 7 [c0,c1,c4,c107] rfl
def c1541 := cp 39163 2 [c0,c1,c17,c27] rfl
def c1542 := cp 39239 7 [c0,c8,c146] rfl
def c1543 := cp 39461 2 [c0,c0,c2,c295] rfl
def c1544 := cp 39511 3 [c0,c1,c1,c2,c84] rfl
def c1545 := cp 39733 2 [c0,c0,c1,c3,c4,c13] rfl
def c1546 := cp 39877 2 [c0,c0,c1,c448] rfl
def c1547 := cp 39901 2 [c0,c0,c1,c2,c2,c3,c7] rfl
def c1548 := cp 39953 3 [c0,c0,c0,c0,c4,c48] rfl
def c1549 := cp 39971 2 [c0,c2,c3,c104] rfl
def c1550 := cp 40429 14 [c0,c0,c1,c1,c187] rfl
def c1551 := cp 40639 7 [c0,c1,c5,c97] rfl
def c1552 := cp 40709 2 [c0,c0,c918] rfl
def c1553 := cp 40883 2 [c0,c1270] rfl
def c1554 := cp 40993 5 [c0,c0,c0,c0,c0,c1,c3,c17] rfl
def c1555 := cp 41201 3 [c0,c0,c0,c0,c2,c2,c26] rfl
def c1556 := cp 41203 3 [c0,c1,c1,c1,c3,c28] rfl
def c1557 := cp 41231 7 [c0,c2,c3,c7,c10] rfl
def c1558 := cp 41233 5 [c0,c0,c0,c0,c1,c148] rfl
def c1559 := cp 41269 2 [c0,c0,c1,c7,c41] rfl
def c1560 := cp 41381 3 [c0,c0,c2,c308] rfl
def c1561 := cp 41413 6 [c0,c0,c1,c3,c6,c9] rfl
def c1562 := cp 41467 14 [c0,c1,c749] rfl
def c1563 := cp 41617 5 [c0,c0,c0,c0,c1,c1,c6,c6] rfl
def c1564 := cp 41647 3 [c0,c1,c4,c114] rfl
def c1565 := cp 41687 5 [c0,c7,c183] rfl
def c1566 := cp 41801 3 [c0,c0,c0,c2,c2,c4,c7] rfl
def c1567 := cp 41849 3 [c0,c0,c0,c626] rfl
def c1568 := cp 41893 2 [c0,c0,c1,c467] rfl
def c1569 := cp 42071 7 [c0,c2,c3,c109] rfl
def c1570 := cp 42131 2 [c0,c2,c4,c75] rfl
def c1571 := cp 42209 3 [c0,c0,c0,c0,c0,c213] rfl
def c1572 := cp 42391 6 [c0,c1,c1,c1,c2,c36] rfl
def c1573 := cp 42409 14 [c0,c0,c0,c1,c1,c7,c10] rfl
def c1574 := cp 42463 3 [c0,c1,c1,c3,c67] rfl
def c1575 := cp 42589 2 [c0,c0,c1,c1,c3,c5,c5] rfl
def c1576 := cp 42641 3 [c0,c0,c0,c0,c2,c5,c12] rfl
def c1577 := cp 42719 19 [c0,c5,c10,c15] rfl
def c1578 := cp 43411 3 [c0,c1,c2,c227] rfl
def c1579 := cp 43573 2 [c0,c0,c1,c482] rfl
def c1580 := cp 43633 5 [c0,c0,c0,c0,c1,c1,c1,c25] rfl
def c1581 := cp 43649 3 [c0,c0,c0,c0,c0,c0,c0,c4,c10] rfl
def c1582 := cp 43789 6 [c0,c0,c1,c12,c23] rfl
def c1583 := cp 43913 3 [c0,c0,c0,c4,c94] rfl
def c1584 := cp 44017 11 [c0,c0,c0,c0,c1,c3,c31] rfl
def c1585 := cp 44131 2 [c0,c1,c2,c231] rfl
def c1586 := cp 44203 5 [c0,c1,c15,c33] rfl
def c1587 := cp 44267 2 [c0,c1305] rfl
def c1588 := cp 44453 2 [c0,c0,c956] rfl
def c1589 := cp 44519 13 [c0,c1307] rfl
def c1590 := cp 44549 2 [c0,c0,c3,c11,c13] rfl
def c1591 := cp 44617 5 [c0,c0,c0,c1,c4,c5,c5] rfl
def c1592 := cp 44687 5 [c0,c1311] rfl
def c1593 := cp 44839 6 [c0,c1,c1,c14,c15] rfl
def c1594 := cp 44843 5 [c0,c3,c436] rfl
def c1595 := cp 44851 10 [c0,c1,c2,c2,c5,c8] rfl
def c1596 := cp 44867 2 [c0,c1313] rfl
def c1597 := cp 45083 2 [c0,c1314] rfl
def c1598 := cp 45317 2 [c0,c0,c969] rfl
def c1599 := cp 45413 2 [c0,c0,c971] rfl
def c1600 := cp 45553 5 [c0,c0,c0,c0,c1,c5,c20] rfl
def c1601 := cp 45599 7 [c0,c3,c440] rfl
def c1602 := cp 46099 2 [c0,c1,c1,c5,c44] rfl
def c1603 := cp 46171 3 [c0,c1,c1,c1,c1,c1,c2,c7] rfl
def c1604 := cp 46183 3 [c0,c1,c13,c40] rfl
def c1605 := cp 46567 3 [c0,c1,c1,c5,c45] rfl
def c1606 := cp 46601 3 [c0,c0,c0,c2,c2,c50] rfl
def c1607 := cp 46751 11 [c0,c2,c2,c2,c4,c6] rfl
def c1608 := cp 46769 3 [c0,c0,c0,c0,c11,c21] rfl
def c1609 := cp 46817 3 [c0,c0,c0,c0,c0,c3,c4,c7] rfl
def c1610 := cp 47051 2 [c0,c2,c2,c159] rfl
def c1611 := cp 47057 3 [c0,c0,c0,c0,c6,c39] rfl
def c1612 := cp 47149 2 [c0,c0,c1,c513] rfl
def c1613 := cp 47221 6 [c0,c0,c1,c2,c137] rfl
def c1614 := cp 47497 5 [c0,c0,c0,c1,c296] rfl
def c1615 := cp 47543 5 [c0,c4,c322] rfl
def c1616 := cp 47609 6 [c0,c0,c0,c4,c99] rfl
def c1617 := cp 47653 13 [c0,c0,c1,c4,c7,c7] rfl
def c1618 := cp 47807 5 [c0,c4,c12,c15] rfl
def c1619 := cp 47947 2 [c0,c1,c17,c31] rfl
def c1620 := cp 47969 3 [c0,c0,c0,c0,c0,c237] rfl
def c1621 := cp 48029 2 [c0,c0,c1001] rfl
def c1622 := cp 48073 5 [c0,c0,c0,c1,c301] rfl
def c1623 := cp 48187 2 [c0,c1,c1,c378] rfl
def c1624 := cp 48341 3 [c0,c0,c2,c352] rfl
def c1625 := cp 48371 2 [c0,c2,c3,c124] rfl
def c1626 := cp 48397 5 [c0,c0,c1,c11,c28] rfl
def c1627 := cp 48731 6 [c0,c2,c4,c85] rfl
def c1628 := cp 48821 2 [c0,c0,c2,c355] rfl
def c1629 := cp 48883 2 [c0,c1,c819] rfl
def c1630 := cp 48889 34 [c0,c0,c0,c1,c1,c3,c24] rfl
def c1631 := cp 49193 3 [c0,c0,c0,c4,c5,c13] rfl
def c1632 := cp 49253 2 [c0,c0,c3,c271] rfl
def c1633 := cp 49261 2 [c0,c0,c1,c2,c141] rfl
def c1634 := cp 49277 2 [c0,c0,c24,c30] rfl
def c1635 := cp 49393 5 [c0,c0,c0,c0,c1,c1,c3,c3,c3] rfl
def c1636 := cp 49477 11 [c0,c0,c1,c3,c7,c10] rfl
def c1637 := cp 49481 3 [c0,c0,c0,c2,c202] rfl
def c1638 := cp 49559 11 [c0,c19,c69] rfl
def c1639 := cp 49639 3 [c0,c1,c827] rfl
def c1640 := cp 49919 7 [c0,c4,c332] rfl
def c1641 := cp 50047 6 [c0,c1,c7,c84] rfl
def c1642 := cp 50387 2 [c0,c3,c16,c17] rfl
def c1643 := cp 50683 2 [c0,c1,c836] rfl
def c1644 := cp 51133 2 [c0,c0,c1,c544] rfl
def c1645 := cp 51193 5 [c0,c0,c0,c1,c1,c1,c1,c21] rfl
def c1646 := cp 51263 5 [c0,c7,c7,c19] rfl
def c1647 := cp 51347 2 [c0,c1360] rfl
def c1648 := cp 51383 5 [c0,c8,c186] rfl
def c1649 := cp 51539 2 [c0,c20,c70] rfl
def c1650 := cp 51797 3 [c0,c0,c8,c102] rfl
def c1651 := cp 51803 2 [c0,c16,c84] rfl
def c1652 := cp 52163 2 [c0,c4,c344] rfl
def c1653 := cp 52201 17 [c0,c0,c0,c1,c1,c2,c2,c9] rfl
def c1654 := cp 52249 13 [c0,c0,c0,c1,c3,c63] rfl
def c1655 := cp 52253 2 [c0,c0,c1045] rfl
def c1656 := cp 52313 3 [c0,c0,c0,c5,c95] rfl
def c1657 := cp 52511 7 [c0,c2,c16,c23] rfl
def c1658 := cp 52541 2 [c0,c0,c2,c11,c19] rfl
def c1659 := cp 52543 3 [c0,c1,c1,c1,c3,c33] rfl
def c1660 := cp 52571 2 [c0,c2,c3,c132] rfl
def c1661 := cp 52667 2 [c0,c6,c242] rfl
def c1662 := cp 52709 2 [c0,c0,c1048] rfl
def c1663 := cp 52861 11 [c0,c0,c1,c2,c151] rfl
def c1664 := cp 53093 2 [c0,c0,c5,c171] rfl
def c1665 := cp 53267 2 [c0,c1379] rfl
def c1666 := cp 54121 13 [c0,c0,c0,c1,c2,c4,c12] rfl
def c1667 := cp 54133 5 [c0,c0,c1,c5,c68] rfl
def c1668 := cp 54151 6 [c0,c1,c2,c2,c7,c7] rfl
def c1669 := cp 54377 5 [c0,c0,c0,c3,c163] rfl
def c1670 := cp 54409 7 [c0,c0,c0,c1,c331] rfl
def c1671 := cp 54503 7 [c0,c3,c6,c49] rfl
def c1672 := cp 54583 5 [c0,c1,c4,c143] rfl
def c1673 := cp 54767 5 [c0,c33,c44] rfl
def c1674 := cp 54959 7 [c0,c1393] rfl
def c1675 := cp 54973 14 [c0,c0,c1,c1,c1,c96] rfl
def c1676 := cp 54979 3 [c0,c1,c3,c3,c4,c6] rfl
def c1677 := cp 55217 3 [c0,c0,c0,c0,c3,c6,c9] rfl
def c1678 := cp 55351 7 [c0,c1,c1,c1,c2,c2,c12] rfl
def c1679 := cp 55411 2 [c0,c1,c2,c280] rfl
def c1680 := cp 55673 3 [c0,c0,c0,c751] rfl
def c1681 := cp 56249 3 [c0,c0,c0,c21,c23] rfl
def c1682 := cp 56263 3 [c0,c1,c884] rfl
def c1683 := cp 56269 2 [c0,c0,c1,c1,c1,c97] rfl
def c1684 := cp 56359 3 [c0,c1,c1,c10,c25] rfl
def c1685 := cp 56503 3 [c0,c1,c1,c13,c20] rfl
def c1686 := cp 56509 2 [c0,c0,c1,c6,c58] rfl
def c1687 := cp 56731 2 [c0,c1,c2,c10,c17] rfl
def c1688 := cp 56911 3 [c0,c1,c2,c3,c57] rfl
def c1689 := cp 57047 7 [c0,c4,c370] rfl
def c1690 := cp 57397 2 [c0,c0,c1,c588] rfl
def c1691 := cp 57587 2 [c0,c1416] rfl
def c1692 := cp 57593 3 [c0,c0,c0,c8,c64] rfl
def c1693 := cp 57689 3 [c0,c0,c0,c769] rfl
def c1694 := cp 57859 2 [c0,c1,c894] rfl
def c1695 := cp 57901 2 [c0,c0,c1,c2,c2,c43] rfl
def c1696 := cp 57947 5 [c0,c3,c533] rfl
def c1697 := cp 58189 6 [c0,c0,c1,c5,c73] rfl
def c1698 := cp 58231 6 [c0,c1,c1,c2,c117] rfl
def c1699 := cp 58243 2 [c0,c1,c6,c104] rfl
def c1700 := cp 58309 6 [c0,c0,c1,c13,c29] rfl
def c1701 := cp 58337 3 [c0,c0,c0,c0,c0,c278] rfl
def c1702 := cp 58477 5 [c0,c0,c1,c4,c85] rfl
def c1703 := cp 58511 13 [c0,c2,c675] rfl
def c1704 := cp 58543 6 [c0,c1,c4,c153] rfl
def c1705 := cp 58579 2 [c0,c1,c5,c132] rfl
def c1706 := cp 58687 6 [c0,c1,c898] rfl
def c1707 := cp 58693 2 [c0,c0,c1,c18,c20] rfl
def c1708 := cp 58967 5 [c0,c1433] rfl
def c1709 := cp 58991 7 [c0,c2,c6,c68] rfl
def c1710 := cp 59023 5 [c0,c1,c1,c1,c182] rfl
def c1711 := cp 59093 3 [c0,c0,c4,c6,c21] rfl
def c1712 := cp 59263 3 [c0,c1,c3,c6,c22] rfl
def c1713 := cp 59627 2 [c0,c3,c543] rfl
def c1714 := cp 59671 12 [c0,c1,c1,c1,c2,c5,c6] rfl
def c1715 := cp 60091 2 [c0,c1,c2,c301] rfl
def c1716 := cp 60169 11 [c0,c0,c0,c1,c8,c28] rfl
def c1717 := cp 60251 6 [c0,c2,c2,c2,c52] rfl
def c1718 := cp 60259 3 [c0,c1,c4,c4,c22] rfl
def c1719 := cp 60527 5 [c0,c15,c104] rfl
def c1720 := cp 60637 2 [c0,c0,c1,c10,c37] rfl
def c1721 := cp 60869 2 [c0,c0,c1134] rfl
def c1722 := cp 61121 3 [c0,c0,c0,c0,c0,c0,c2,c42] rfl
def c1723 := cp 61283 2 [c0,c5,c343] rfl
def c1724 := cp 61381 6 [c0,c0,c1,c1,c2,c4,c10] rfl
def c1725 := cp 61559 7 [c0,c3,c556] rfl
def c1726 := cp 61757 2 [c0,c0,c1142] rfl
def c1727 := cp 61813 2 [c0,c0,c1,c1,c6,c25] rfl
def c1728 := cp 61861 2 [c0,c0,c1,c2,c172] rfl
def c1729 := cp 62017 10 [c0,c0,c0,c0,c0,c0,c1,c6,c7] rfl
def c1730 := cp 62119 7 [c0,c1,c1,c3,c6,c9] rfl
def c1731 := cp 62131 2 [c0,c1,c2,c7,c28] rfl
def c1732 := cp 62213 2 [c0,c0,c26,c35] rfl
def c1733 := cp 62219 2 [c0,c5,c349] rfl
def c1734 := cp 62417 3 [c0,c0,c0,c0,c14,c22] rfl
def c1735 := cp 62801 3 [c0,c0,c0,c0,c2,c2,c36] rfl
def c1736 := cp 62903 5 [c0,c3,c564] rfl
def c1737 := cp 62921 14 [c0,c0,c0,c2,c4,c4,c5] rfl
def c1738 := cp 62989 2 [c0,c0,c1,c9,c41] rfl
def c1739 := cp 63317 2 [c0,c0,c4,c226] rfl
def c1740 := cp 63337 5 [c0,c0,c0,c1,c3,c5,c9] rfl
def c1741 := cp 64091 2 [c0,c2,c5,c6,c9] rfl
def c1742 := cp 64901 2 [c0,c0,c2,c2,c4,c16] rfl
def c1743 := cp 65119 3 [c0,c1,c950] rfl
def c1744 := cp 65179 2 [c0,c1,c1,c1,c6,c19] rfl
def c1745 := cp 65257 5 [c0,c0,c0,c1,c387] rfl
def c1746 := cp 65287 3 [c0,c1,c1,c1,c1,c5,c10] rfl
def c1747 := cp 65327 5 [c0,c23,c72] rfl
def c1748 := cp 65633 3 [c0,c0,c0,c0,c0,c3,c61] rfl
def c1749 := cp 65713 10 [c0,c0,c0,c0,c1,c11,c11] rfl
def c1750 := cp 65981 2 [c0,c0,c2,c443] rfl
def c1751 := cp 66083 2 [c0,c7,c11,c14] rfl
def c1752 := cp 66109 2 [c0,c0,c1,c3,c137] rfl
def c1753 := cp 66179 2 [c0,c3,c9,c37] rfl
def c1754 := cp 66617 3 [c0,c0,c0,c4,c133] rfl
def c1755 := cp 66629 2 [c0,c0,c1179] rfl
def c1756 := cp 66749 3 [c0,c0,c4,c11,c12] rfl
def c1757 := cp 66931 3 [c0,c1,c2,c8,c24] rfl
def c1758 := cp 67073 3 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c31] rfl
def c1759 := cp 67181 2 [c0,c0,c2,c453] rfl
def c1760 := cp 67567 3 [c0,c1,c964] rfl
def c1761 := cp 67819 10 [c0,c1,c23,c30] rfl
def c1762 := cp 67901 3 [c0,c0,c2,c2,c3,c24] rfl
def c1763 := cp 68111 7 [c0,c2,c3,c3,c33] rfl
def c1764 := cp 68161 13 [c0,c0,c0,c0,c0,c0,c1,c2,c19] rfl
def c1765 := cp 68171 2 [c0,c2,c6,c78] rfl
def c1766 := cp 68219 2 [c0,c8,c233] rfl
def c1767 := cp 68279 7 [c0,c3,c596] rfl
def c1768 := cp 68389 2 [c0,c0,c1,c12,c33] rfl
def c1769 := cp 68399 7 [c0,c4,c427] rfl
def c1770 := cp 68891 2 [c0,c2,c22,c22] rfl
def c1771 := cp 69497 3 [c0,c0,c0,c3,c6,c20] rfl
def c1772 := cp 69661 6 [c0,c0,c1,c1,c1,c1,c2,c13] rfl
def c1773 := cp 69737 3 [c0,c0,c0,c8,c74] rfl
def c1774 := cp 70051 7 [c0,c1,c2,c2,c90] rfl
def c1775 := cp 70079 7 [c0,c11,c160] rfl
def c1776 := cp 70117 2 [c0,c0,c1,c673] rfl
def c1777 := cp 70241 6 [c0,c0,c0,c0,c0,c2,c84] rfl
def c1778 := cp 70313 3 [c0,c0,c0,c4,c6,c14] rfl
def c1779 := cp 70429 10 [c0,c0,c1,c678] rfl
def c1780 := cp 71069 2 [c0,c0,c28,c37] rfl
def c1781 := cp 71143 6 [c0,c1,c19,c38] rfl
def c1782 := cp 71399 11 [c0,c9,c201] rfl
def c1783 := cp 71789 2 [c0,c0,c31,c32] rfl
def c1784 := cp 72671 7 [c0,c2,c5,c5,c13] rfl
def c1785 := cp 72823 5 [c0,c1,c15,c49] rfl
def c1786 := cp 73091 2 [c0,c2,c775] rfl
def c1787 := cp 73363 5 [c0,c1,c1012] rfl
def c1788 := cp 73379 2 [c0,c7,c291] rfl
def c1789 := cp 73681 14 [c0,c0,c0,c0,c1,c2,c62] rfl
def c1790 := cp 74077 5 [c0,c0,c1,c701] rfl
def c1791 := cp 74201 6 [c0,c0,c0,c2,c2,c3,c15] rfl
def c1792 := cp 74323 5 [c0,c1,c1,c531] rfl
def c1793 := cp 74561 3 [c0,c0,c0,c0,c0,c0,c2,c50] rfl
def c1794 := cp 74587 2 [c0,c1,c10,c78] rfl
def c1795 := cp 74719 7 [c0,c1,c1,c3,c107] rfl
def c1796 := cp 74761 19 [c0,c0,c0,c1,c2,c3,c23] rfl
def c1797 := cp 74771 2 [c0,c2,c784] rfl
def c1798 := cp 74797 5 [c0,c0,c1,c8,c57] rfl
def c1799 := cp 74831 7 [c0,c2,c3,c179] rfl
def c1800 := cp 74923 5 [c0,c1,c1020] rfl
def c1801 := cp 75013 2 [c0,c0,c1,c3,c7,c14] rfl
def c1802 := cp 75167 5 [c0,c3,c3,c5,c16] rfl
def c1803 := cp 75353 3 [c0,c0,c0,c887] rfl
def c1804 := cp 75941 2 [c0,c0,c2,c498] rfl
def c1805 := cp 75979 2 [c0,c1,c1,c1,c1,c3,c18] rfl
def c1806 := cp 76081 7 [c0,c0,c0,c0,c1,c2,c65] rfl
def c1807 := cp 76103 5 [c0,c5,c408] rfl
def c1808 := cp 76379 2 [c0,c1530] rfl
def c1809 := cp 76493 2 [c0,c0,c5,c231] rfl
def c1810 := cp 76651 3 [c0,c1,c2,c2,c3,c20] rfl
def c1811 := cp 76667 2 [c0,c1533] rfl
def c1812 := cp 76679 7 [c0,c3,c642] rfl
def c1813 := cp 76913 3 [c0,c0,c0,c0,c4,c7,c8] rfl
def c1814 := cp 77137 13 [c0,c0,c0,c0,c1,c251] rfl
def c1815 := cp 77419 2 [c0,c1,c1,c4,c6,c8] rfl
def c1816 := cp 77527 5 [c0,c1,c1,c16,c20] rfl
def c1817 := cp 77761 11 [c0,c0,c0,c0,c0,c0,c1,c1,c1,c1,c1,c2] rfl
def c1818 := cp 78167 5 [c0,c4,c4,c6,c7] rfl
def c1819 := cp 78571 2 [c0,c1,c1,c1,c1,c2,c24] rfl
def c1820 := cp 79393 5 [c0,c0,c0,c0,c0,c1,c143] rfl
def c1821 := cp 79411 2 [c0,c1,c2,c375] rfl
def c1822 := cp 79943 5 [c0,c1549] rfl
def c1823 := cp 79999 3 [c0,c1,c18,c45] rfl
def c1824 := cp 80407 3 [c0,c1,c1,c1,c235] rfl
def c1825 := cp 80513 3 [c0,c0,c0,c0,c0,c0,c0,c6,c11] rfl
def c1826 := cp 80557 2 [c0,c0,c1,c3,c3,c32] rfl
def c1827 := cp 81281 3 [c0,c0,c0,c0,c0,c0,c0,c2,c30] rfl
def c1828 := cp 81353 3 [c0,c0,c0,c917] rfl
def c1829 := cp 81667 3 [c0,c1,c1,c5,c69] rfl
def c1830 := cp 82013 11 [c0,c0,c3,c9,c25] rfl
def c1831 := cp 82361 3 [c0,c0,c0,c2,c9,c19] rfl
def c1832 := cp 82463 5 [c0,c1557] rfl
def c1833 := cp 82763 2 [c0,c1560] rfl
def c1834 := cp 82883 2 [c0,c9,c224] rfl
def c1835 := cp 82913 3 [c0,c0,c0,c0,c0,c369] rfl
def c1836 := cp 82997 2 [c0,c0,c1275] rfl
def c1837 := cp 83641 7 [c0,c0,c0,c1,c2,c6,c12] rfl
def c1838 := cp 84059 2 [c0,c5,c15,c17] rfl
def c1839 := cp 84089 3 [c0,c0,c0,c8,c87] rfl
def c1840 := cp 84449 3 [c0,c0,c0,c0,c0,c3,c5,c9] rfl
def c1841 := cp 84463 5 [c0,c1,c3,c302] rfl
def c1842 := cp 84481 7 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c1,c2,c4] rfl
def c1843 := cp 84559 3 [c0,c1,c6,c144] rfl
def c1844 := cp 84629 2 [c0,c0,c1282] rfl
def c1845 := cp 85193 3 [c0,c0,c0,c8,c89] rfl
def c1846 := cp 85313 3 [c0,c0,c0,c0,c0,c0,c10,c13] rfl
def c1847 := cp 85447 3 [c0,c1,c1,c14,c25] rfl
def c1848 := cp 85619 6 [c0,c5,c11,c23] rfl
def c1849 := cp 85819 2 [c0,c1,c1089] rfl
def c1850 := cp 86111 11 [c0,c2,c21,c28] rfl
def c1851 := cp 86399 11 [c0,c5,c448] rfl
def c1852 := cp 86929 14 [c0,c0,c0,c0,c1,c277] rfl
def c1853 := cp 87049 19 [c0,c0,c0,c1,c1,c1,c5,c10] rfl
def c1854 := cp 87071 17 [c0,c2,c848] rfl
def c1855 := cp 87221 10 [c0,c0,c2,c3,c3,c23] rfl
def c1856 := cp 87299 2 [c0,c1581] rfl
def c1857 := cp 87359 19 [c0,c10,c221] rfl
def c1858 := cp 87743 5 [c0,c7,c337] rfl
def c1859 := cp 89203 2 [c0,c1,c1116] rfl
def c1860 := cp 89269 2 [c0,c0,c1,c13,c39] rfl
def c1861 := cp 89533 2 [c0,c0,c1,c1,c1,c144] rfl
def c1862 := cp 89563 2 [c0,c1,c4,c8,c16] rfl
def c1863 := cp 89671 6 [c0,c1,c2,c3,c3,c17] rfl
def c1864 := cp 89959 3 [c0,c1,c4,c9,c14] rfl
def c1865 := cp 89963 2 [c0,c10,c228] rfl
def c1866 := cp 90071 7 [c0,c2,c863] rfl
def c1867 := cp 90203 2 [c0,c3,c6,c74] rfl
def c1868 := cp 90823 6 [c0,c1,c1129] rfl
def c1869 := cp 90901 2 [c0,c0,c1,c1,c2,c2,c25] rfl
def c1870 := cp 91079 7 [c0,c5,c10,c29] rfl
def c1871 := cp 91159 6 [c0,c1,c1132] rfl
def c1872 := cp 91373 3 [c0,c0,c15,c82] rfl
def c1873 := cp 91397 2 [c0,c0,c20,c64] rfl
def c1874 := cp 91841 3 [c0,c0,c0,c0,c0,c0,c2,c3,c12] rfl
def c1875 := cp 92317 6 [c0,c0,c1,c3,c3,c36] rfl
def c1876 := cp 92431 6 [c0,c1,c1,c2,c5,c21] rfl
def c1877 := cp 92507 2 [c0,c8,c302] rfl
def c1878 := cp 92801 3 [c0,c0,c0,c0,c0,c0,c0,c2,c2,c9] rfl
def c1879 := cp 93053 2 [c0,c0,c13,c99] rfl
def c1880 := cp 93077 2 [c0,c0,c1327] rfl
def c1881 := cp 93251 2 [c0,c2,c2,c2,c73] rfl
def c1882 := cp 94099 2 [c0,c1,c1148] rfl
def c1883 := cp 94819 2 [c0,c1,c1153] rfl
def c1884 := cp 94903 3 [c0,c1,c1154] rfl
def c1885 := cp 95087 5 [c0,c1615] rfl
def c1886 := cp 95089 13 [c0,c0,c0,c0,c1,c3,c60] rfl
def c1887 := cp 95479 17 [c0,c1,c1156] rfl
def c1888 := cp 95881 13 [c0,c0,c0,c1,c2,c6,c14] rfl
def c1889 := cp 96337 5 [c0,c0,c0,c0,c1,c1,c1,c47] rfl
def c1890 := cp 96457 5 [c0,c0,c0,c1,c522] rfl
def c1891 := cp 96779 2 [c0,c4,c15,c22] rfl
def c1892 := cp 96973 2 [c0,c0,c1,c814] rfl
def c1893 := cp 97003 7 [c0,c1,c1,c6,c65] rfl
def c1894 := cp 97117 2 [c0,c0,c1,c816] rfl
def c1895 := cp 97151 13 [c0,c2,c2,c9,c18] rfl
def c1896 := cp 97459 2 [c0,c1,c11,c84] rfl
def c1897 := cp 97463 5 [c0,c1627] rfl
def c1898 := cp 97847 5 [c0,c3,c9,c52] rfl
def c1899 := cp 97861 2 [c0,c0,c1,c2,c3,c50] rfl
def c1900 := cp 97927 3 [c0,c1,c7,c148] rfl
def c1901 := cp 98369 3 [c0,c0,c0,c0,c0,c0,c9,c15] rfl
def c1902 := cp 98939 2 [c0,c3,c11,c42] rfl
def c1903 := cp 98963 2 [c0,c1637] rfl
def c1904 := cp 98981 3 [c0,c0,c2,c3,c3,c25] rfl
def c1905 := cp 99289 26 [c0,c0,c0,c1,c1,c3,c44] rfl
def c1906 := cp 99901 2 [c0,c0,c1,c1,c1,c2,c2,c11] rfl
def c1907 := cp 100483 3 [c0,c1,c1181] rfl
def c1908 := cp 100613 2 [c0,c0,c1353] rfl
def c1909 := cp 100913 3 [c0,c0,c0,c0,c3,c6,c15] rfl
def c1910 := cp 101197 2 [c0,c0,c1,c1,c1,c158] rfl
def c1911 := cp 101203 7 [c0,c1,c25,c38] rfl
def c1912 := cp 102497 3 [c0,c0,c0,c0,c0,c436] rfl
def c1913 := cp 102793 5 [c0,c0,c0,c1,c546] rfl
def c1914 := cp 104147 2 [c0,c3,c13,c39] rfl
def c1915 := cp 104639 13 [c0,c29,c89] rfl
def c1916 := cp 105683 2 [c0,c15,c167] rfl
def c1917 := cp 106363 2 [c0,c1,c1,c7,c63] rfl
def c1918 := cp 106441 7 [c0,c0,c0,c1,c2,c153] rfl
def c1919 := cp 106871 7 [c0,c2,c942] rfl
def c1920 := cp 107053 5 [c0,c0,c1,c4,c140] rfl
def c1921 := cp 107687 5 [c0,c8,c340] rfl
def c1922 := cp 107827 5 [c0,c1,c1214] rfl
def c1923 := cp 107941 6 [c0,c0,c1,c2,c3,c54] rfl
def c1924 := cp 108401 3 [c0,c0,c0,c0,c2,c2,c57] rfl
def c1925 := cp 109049 3 [c0,c0,c0,c13,c65] rfl
def c1926 := cp 109159 6 [c0,c1,c3,c8,c29] rfl
def c1927 := cp 109211 6 [c0,c2,c18,c37] rfl
def c1928 := cp 109331 2 [c0,c2,c5,c9,c9] rfl
def c1929 := cp 109481 3 [c0,c0,c0,c2,c3,c6,c8] rfl
def c1930 := cp 109919 17 [c0,c1674] rfl
def c1931 := cp 109937 3 [c0,c0,c0,c0,c746] rfl
def c1932 := cp 110479 3 [c0,c1,c1226] rfl
def c1933 := cp 111611 2 [c0,c2,c958] rfl
def c1934 := cp 111623 5 [c0,c3,c3,c6,c18] rfl
def c1935 := cp 111731 2 [c0,c2,c960] rfl
def c1936 := cp 111733 2 [c0,c0,c1,c879] rfl
def c1937 := cp 112361 3 [c0,c0,c0,c2,c15,c15] rfl
def c1938 := cp 112507 2 [c0,c1,c6,c184] rfl
def c1939 := cp 112807 3 [c0,c1,c1,c1,c312] rfl
def c1940 := cp 112913 3 [c0,c0,c0,c0,c759] rfl
def c1941 := cp 114473 3 [c0,c0,c0,c12,c69] rfl
def c1942 := cp 115211 2 [c0,c2,c12,c59] rfl
def c1943 := cp 115331 6 [c0,c2,c7,c110] rfl
def c1944 := cp 115361 6 [c0,c0,c0,c0,c0,c2,c3,c26] rfl
def c1945 := cp 115523 2 [c0,c4,c16,c23] rfl
def c1946 := cp 115903 3 [c0,c1,c1,c14,c32] rfl
def c1947 := cp 116177 3 [c0,c0,c0,c0,c15,c32] rfl
def c1948 := cp 116471 11 [c0,c2,c7,c111] rfl
def c1949 := cp 116959 3 [c0,c1,c25,c43] rfl
def c1950 := cp 116981 2 [c0,c0,c2,c674] rfl
def c1951 := cp 117041 3 [c0,c0,c0,c0,c2,c3,c4,c7] rfl
def c1952 := cp 117331 3 [c0,c1,c2,c510] rfl
def c1953 := cp 117389 2 [c0,c0,c1430] rfl
def c1954 := cp 117497 3 [c0,c0,c0,c7,c136] rfl
def c1955 := cp 117643 2 [c0,c1,c3,c397] rfl
def c1956 := cp 118891 10 [c0,c1,c1,c2,c214] rfl
def c1957 := cp 120041 3 [c0,c0,c0,c2,c416] rfl
def c1958 := cp 120503 5 [c0,c1717] rfl
def c1959 := cp 120647 5 [c0,c40,c67] rfl
def c1960 := cp 120943 3 [c0,c1,c1,c738] rfl
def c1961 := cp 121123 2 [c0,c1,c1,c1,c329] rfl
def c1962 := cp 121139 2 [c0,c11,c256] rfl
def c1963 := cp 121151 7 [c0,c2,c2,c353] rfl
def c1964 := cp 121259 2 [c0,c7,c435] rfl
def c1965 := cp 121349 2 [c0,c0,c8,c213] rfl
def c1966 := cp 121469 2 [c0,c0,c1443] rfl
def c1967 := cp 121591 3 [c0,c1,c1,c2,c3,c43] rfl
def c1968 := cp 122021 2 [c0,c0,c2,c696] rfl
def c1969 := cp 122201 3 [c0,c0,c0,c2,c2,c5,c14] rfl
def c1970 := cp 122963 5 [c0,c3,c853] rfl
def c1971 := cp 123269 2 [c0,c0,c1448] rfl
def c1972 := cp 123401 3 [c0,c0,c0,c2,c2,c112] rfl
def c1973 := cp 123631 3 [c0,c1,c2,c5,c65] rfl
def c1974 := cp 123719 7 [c0,c3,c856] rfl
def c1975 := cp 124021 2 [c0,c0,c1,c1,c2,c5,c15] rfl
def c1976 := cp 124067 2 [c0,c6,c12,c23] rfl
def c1977 := cp 124427 2 [c0,c1732] rfl
def c1978 := cp 124693 2 [c0,c0,c1,c926] rfl
def c1979 := cp 125141 3 [c0,c0,c2,c707] rfl
def c1980 := cp 125927 5 [c0,c21,c138] rfl
def c1981 := cp 126031 12 [c0,c1,c2,c537] rfl
def c1982 := cp 126037 2 [c0,c0,c1,c1,c1,c1,c76] rfl
def c1983 := cp 126307 2 [c0,c1,c1,c1,c339] rfl
def c1984 := cp 127453 2 [c0,c0,c1,c5,c7,c13] rfl
def c1985 := cp 127493 2 [c0,c0,c1465] rfl
def c1986 := cp 127747 2 [c0,c1,c1,c14,c35] rfl
def c1987 := cp 128221 10 [c0,c0,c1,c2,c318] rfl
def c1988 := cp 128273 3 [c0,c0,c0,c0,c812] rfl
def c1989 := cp 128437 5 [c0,c0,c1,c3,c4,c33] rfl
def c1990 := cp 128749 2 [c0,c0,c1,c946] rfl
def c1991 := cp 128873 3 [c0,c0,c0,c23,c41] rfl
def c1992 := cp 129187 2 [c0,c1,c1,c766] rfl
def c1993 := cp 129313 5 [c0,c0,c0,c0,c0,c1,c1,c86] rfl
def c1994 := cp 129491 2 [c0,c2,c8,c102] rfl
def c1995 := cp 129841 7 [c0,c0,c0,c0,c1,c2,c99] rfl
def c1996 := cp 129959 7 [c0,c41,c71] rfl
def c1997 := cp 129967 3 [c0,c1,c1293] rfl
def c1998 := cp 130439 11 [c0,c3,c3,c4,c4,c4] rfl
def c1999 := cp 130729 29 [c0,c0,c0,c1,c5,c80] rfl
def c2000 := cp 131731 10 [c0,c1,c2,c555] rfl
def c2001 := cp 131893 2 [c0,c0,c1,c9,c74] rfl
def c2002 := cp 132157 2 [c0,c0,c1,c1,c486] rfl
def c2003 := cp 132439 3 [c0,c1,c1303] rfl
def c2004 := cp 132511 3 [c0,c1,c2,c3,c114] rfl
def c2005 := cp 133087 5 [c0,c1,c12,c99] rfl
def c2006 := cp 133351 3 [c0,c1,c2,c2,c3,c30] rfl
def c2007 := cp 133387 2 [c0,c1,c4,c13,c14] rfl
def c2008 := cp 133853 2 [c0,c0,c28,c62] rfl
def c2009 := cp 134039 11 [c0,c9,c338] rfl
def c2010 := cp 134059 10 [c0,c1,c1311] rfl
def c2011 := cp 134363 2 [c0,c1759] rfl
def c2012 := cp 134669 2 [c0,c0,c31,c54] rfl
def c2013 := cp 135209 3 [c0,c0,c0,c1187] rfl
def c2014 := cp 135781 6 [c0,c0,c1,c2,c10,c20] rfl
def c2015 := cp 135929 3 [c0,c0,c0,c5,c212] rfl
def c2016 := cp 136333 2 [c0,c0,c1,c1,c3,c99] rfl
def c2017 := cp 136373 2 [c0,c0,c26,c66] rfl
def c2018 := cp 136559 11 [c0,c1767] rfl
def c2019 := cp 136711 11 [c0,c1,c1,c2,c3,c3,c10] rfl
def c2020 := cp 137653 2 [c0,c0,c1,c974] rfl
def c2021 := cp 137869 11 [c0,c0,c1,c976] rfl
def c2022 := cp 138077 2 [c0,c0,c1498] rfl
def c2023 := cp 138629 2 [c0,c0,c3,c600] rfl
def c2024 := cp 138679 3 [c0,c1,c9,c138] rfl
def c2025 := cp 139109 2 [c0,c0,c22,c80] rfl
def c2026 := cp 139861 6 [c0,c0,c1,c1,c1,c2,c3,c11] rfl
def c2027 := cp 140333 2 [c0,c0,c1504] rfl
def c2028 := cp 140423 5 [c0,c17,c189] rfl
def c2029 := cp 140627 2 [c0,c1778] rfl
def c2030 := cp 140813 2 [c0,c0,c3,c14,c27] rfl
def c2031 := cp 140939 2 [c0,c3,c910] rfl
def c2032 := cp 141731 2 [c0,c2,c1085] rfl
def c2033 := cp 142381 2 [c0,c0,c1,c1,c2,c3,c29] rfl
def c2034 := cp 142433 3 [c0,c0,c0,c0,c0,c561] rfl
def c2035 := cp 142757 2 [c0,c0,c23,c78] rfl
def c2036 := cp 143791 6 [c0,c1,c2,c591] rfl
def c2037 := cp 144139 3 [c0,c1,c1335] rfl
def c2038 := cp 144311 13 [c0,c2,c1096] rfl
def c2039 := cp 145091 2 [c0,c2,c4,c213] rfl
def c2040 := cp 145121 3 [c0,c0,c0,c0,c0,c2,c154] rfl
def c2041 := cp 145133 2 [c0,c0,c5,c395] rfl
def c2042 := cp 145759 6 [c0,c1,c6,c224] rfl
def c2043 := cp 145777 5 [c0,c0,c0,c0,c1,c420] rfl
def c2044 := cp 145969 13 [c0,c0,c0,c0,c1,c421] rfl
def c2045 := cp 146051 6 [c0,c2,c2,c8,c30] rfl
def c2046 := cp 146527 3 [c0,c1,c1343] rfl
def c2047 := cp 147163 11 [c0,c1,c1344] rfl
def c2048 := cp 147289 11 [c0,c0,c0,c1,c6,c7,c7] rfl
def c2049 := cp 149053 2 [c0,c0,c1,c1019] rfl
def c2050 := cp 149767 6 [c0,c1,c28,c49] rfl
def c2051 := cp 149971 3 [c0,c1,c2,c605] rfl
def c2052 := cp 150767 5 [c0,c3,c4,c4,c23] rfl
def c2053 := cp 151771 2 [c0,c1,c2,c610] rfl
def c2054 := cp 152197 5 [c0,c0,c1,c4,c190] rfl
def c2055 := cp 152791 3 [c0,c1,c2,c4,c89] rfl
def c2056 := cp 153073 5 [c0,c0,c0,c0,c1,c1,c178] rfl
def c2057 := cp 153941 2 [c0,c0,c2,c13,c40] rfl
def c2058 := cp 155443 5 [c0,c1,c3,c490] rfl
def c2059 := cp 157933 2 [c0,c0,c1,c1,c12,c27] rfl
def c2060 := cp 158803 2 [c0,c1,c3,c7,c45] rfl
def c2061 := cp 159311 11 [c0,c2,c23,c40] rfl
def c2062 := cp 159337 5 [c0,c0,c0,c1,c1,c325] rfl
def c2063 := cp 159853 22 [c0,c0,c1,c3,c4,c39] rfl
def c2064 := cp 159979 2 [c0,c1,c3,c5,c61] rfl
def c2065 := cp 160807 3 [c0,c1,c1383] rfl
def c2066 := cp 161659 2 [c0,c1,c1,c3,c207] rfl
def c2067 := cp 161731 2 [c0,c1,c1,c1,c2,c108] rfl
def c2068 := cp 162563 2 [c0,c1827] rfl
def c2069 := cp 163417 13 [c0,c0,c0,c1,c4,c113] rfl
def c2070 := cp 164291 2 [c0,c2,c3,c341] rfl
def c2071 := cp 165673 5 [c0,c0,c0,c1,c1,c1,c5,c16] rfl
def c2072 := cp 165931 3 [c0,c1,c2,c648] rfl
def c2073 := cp 166843 2 [c0,c1,c1,c5,c8,c10] rfl
def c2074 := cp 166853 2 [c0,c0,c3,c16,c25] rfl
def c2075 := cp 167021 2 [c0,c0,c2,c3,c195] rfl
def c2076 := cp 168281 6 [c0,c0,c0,c2,c3,c109] rfl
def c2077 := cp 169553 3 [c0,c0,c0,c0,c935] rfl
def c2078 := cp 171341 2 [c0,c0,c2,c5,c119] rfl
def c2079 := cp 172297 5 [c0,c0,c0,c1,c1,c349] rfl
def c2080 := cp 174599 23 [c0,c1856] rfl
def c2081 := cp 174931 2 [c0,c1,c2,c3,c3,c3,c6] rfl
def c2082 := cp 175493 2 [c0,c0,c20,c109] rfl
def c2083 := cp 176807 7 [c0,c3,c20,c39] rfl
def c2084 := cp 177811 10 [c0,c1,c2,c682] rfl
def c2085 := cp 178939 2 [c0,c1,c1,c906] rfl
def c2086 := cp 179441 3 [c0,c0,c0,c0,c2,c329] rfl
def c2087 := cp 181193 3 [c0,c0,c0,c4,c9,c19] rfl
def c2088 := cp 181301 10 [c0,c0,c2,c2,c3,c3,c11] rfl
def c2089 := cp 182159 19 [c0,c1870] rfl
def c2090 := cp 183067 5 [c0,c1,c5,c341] rfl
def c2091 := cp 183283 2 [c0,c1,c4,c393] rfl
def c2092 := cp 183683 2 [c0,c1874] rfl
def c2093 := cp 183881 3 [c0,c0,c0,c2,c573] rfl
def c2094 := cp 184081 22 [c0,c0,c0,c0,c1,c2,c5,c16] rfl
def c2095 := cp 184231 12 [c0,c1,c1,c2,c8,c23] rfl
def c2096 := cp 185057 3 [c0,c0,c0,c0,c0,c667] rfl
def c2097 := cp 185077 5 [c0,c0,c1,c1,c15,c24] rfl
def c2098 := cp 185819 2 [c0,c15,c270] rfl
def c2099 := cp 186107 2 [c0,c1879] rfl
def c2100 := cp 187049 3 [c0,c0,c0,c26,c48] rfl
def c2101 := cp 187361 6 [c0,c0,c0,c0,c0,c2,c192] rfl
def c2102 := cp 187763 2 [c0,c56,c69] rfl
def c2103 := cp 189043 2 [c0,c1,c3,c3,c116] rfl
def c2104 := cp 189617 3 [c0,c0,c0,c0,c3,c261] rfl
def c2105 := cp 190837 5 [c0,c0,c1,c1,c1,c1,c7,c10] rfl
def c2106 := cp 191519 11 [c0,c10,c426] rfl
def c2107 := cp 192229 2 [c0,c0,c1,c22,c43] rfl
def c2108 := cp 192341 3 [c0,c0,c2,c16,c37] rfl
def c2109 := cp 192749 2 [c0,c0,c1623] rfl
def c2110 := cp 193009 7 [c0,c0,c0,c0,c1,c523] rfl
def c2111 := cp 193559 7 [c0,c1891] rfl
def c2112 := cp 194179 3 [c0,c1,c1471] rfl
def c2113 := cp 194371 2 [c0,c1,c2,c4,c7,c10] rfl
def c2114 := cp 194609 3 [c0,c0,c0,c0,c1010] rfl
def c2115 := cp 196739 2 [c0,c1901] rfl
def c2116 := cp 196771 2 [c0,c1,c2,c3,c158] rfl
def c2117 := cp 197599 3 [c0,c1,c1478] rfl
def c2118 := cp 197779 3 [c0,c1,c3,c6,c58] rfl
def c2119 := cp 197927 5 [c0,c1903] rfl
def c2120 := cp 198841 7 [c0,c0,c0,c1,c2,c257] rfl
def c2121 := cp 199429 2 [c0,c0,c1,c1177] rfl
def c2122 := cp 199799 13 [c0,c60,c70] rfl
def c2123 := cp 200443 2 [c0,c1,c4,c420] rfl
def c2124 := cp 200597 2 [c0,c0,c4,c14,c24] rfl
def c2125 := cp 201827 2 [c0,c1909] rfl
def c2126 := cp 202021 2 [c0,c0,c1,c2,c3,c5,c11] rfl
def c2127 := cp 202343 5 [c0,c3,c24,c34] rfl
def c2128 := cp 202999 3 [c0,c1,c8,c231] rfl
def c2129 := cp 203249 3 [c0,c0,c0,c0,c1028] rfl
def c2130 := cp 203857 5 [c0,c0,c0,c0,c1,c10,c32] rfl
def c2131 := cp 204749 2 [c0,c0,c6,c417] rfl
def c2132 := cp 207073 5 [c0,c0,c0,c0,c0,c1,c1,c127] rfl
def c2133 := cp 207491 2 [c0,c2,c1275] rfl
def c2134 := cp 207541 2 [c0,c0,c1,c1,c2,c190] rfl
def c2135 := cp 208699 3 [c0,c1,c3,c602] rfl
def c2136 := cp 208997 2 [c0,c0,c1654] rfl
def c2137 := cp 209233 5 [c0,c0,c0,c0,c1,c1,c229] rfl
def c2138 := cp 209357 2 [c0,c0,c3,c784] rfl
def c2139 := cp 209659 2 [c0,c1,c22,c81] rfl
def c2140 := cp 210109 6 [c0,c0,c1,c1199] rfl
def c2141 := cp 210209 3 [c0,c0,c0,c0,c0,c725] rfl
def c2142 := cp 210823 5 [c0,c1,c12,c147] rfl
def c2143 := cp 211369 13 [c0,c0,c0,c1,c854] rfl
def c2144 := cp 211433 3 [c0,c0,c0,c5,c7,c27] rfl
def c2145 := cp 212627 2 [c0,c12,c370] rfl
def c2146 := cp 212869 2 [c0,c0,c1,c1,c1,c1,c1,c1,c20] rfl
def c2147 := cp 213461 3 [c0,c0,c2,c5,c141] rfl
def c2148 := cp 216071 7 [c0,c2,c6,c10,c12] rfl
def c2149 := cp 216647 5 [c0,c34,c128] rfl
def c2150 := cp 216803 2 [c0,c1924] rfl
def c2151 := cp 218417 3 [c0,c0,c0,c0,c4,c6,c20] rfl
def c2152 := cp 218963 2 [c0,c1929] rfl
def c2153 := cp 219517 2 [c0,c0,c1,c4,c258] rfl
def c2154 := cp 219917 2 [c0,c0,c1676] rfl
def c2155 := cp 221197 2 [c0,c0,c1,c1228] rfl
def c2156 := cp 223273 5 [c0,c0,c0,c1,c1,c3,c85] rfl
def c2157 := cp 223463 5 [c0,c1935] rfl
def c2158 := cp 223637 2 [c0,c0,c3,c3,c3,c37] rfl
def c2159 := cp 224591 11 [c0,c2,c11,c110] rfl
def c2160 := cp 225077 2 [c0,c0,c1683] rfl
def c2161 := cp 227531 2 [c0,c2,c17,c73] rfl
def c2162 := cp 228251 2 [c0,c2,c2,c2,c4,c22] rfl
def c2163 := cp 229753 11 [c0,c0,c0,c1,c1,c435] rfl
def c2164 := cp 229939 2 [c0,c1,c7,c303] rfl
def c2165 := cp 230353 10 [c0,c0,c0,c0,c1,c592] rfl
def c2166 := cp 230849 3 [c0,c0,c0,c0,c0,c0,c479] rfl
def c2167 := cp 231271 6 [c0,c1,c2,c5,c107] rfl
def c2168 := cp 234613 6 [c0,c0,c1,c1,c3,c3,c3,c7] rfl
def c2169 := cp 234733 5 [c0,c0,c1,c10,c114] rfl
def c2170 := cp 234803 2 [c0,c7,c11,c38] rfl
def c2171 := cp 234811 2 [c0,c1,c1,c2,c371] rfl
def c2172 := cp 234907 7 [c0,c1,c3,c3,c6,c14] rfl
def c2173 := cp 235607 5 [c0,c3,c1185] rfl
def c2174 := cp 236881 13 [c0,c0,c0,c0,c1,c1,c2,c3,c14] rfl
def c2175 := cp 237929 3 [c0,c0,c0,c1437] rfl
def c2176 := cp 237973 6 [c0,c0,c1,c3,c399] rfl
def c2177 := cp 239201 3 [c0,c0,c0,c0,c0,c2,c2,c5,c8] rfl
def c2178 := cp 241183 3 [c0,c1,c1,c1056] rfl
def c2179 := cp 241463 5 [c0,c5,c11,c53] rfl
def c2180 := cp 242519 7 [c0,c1964] rfl
def c2181 := cp 244603 3 [c0,c1,c1,c27,c30] rfl
def c2182 := cp 245299 2 [c0,c1,c1553] rfl
def c2183 := cp 245317 2 [c0,c0,c1,c1271] rfl
def c2184 := cp 245527 3 [c0,c1,c35,c57] rfl
def c2185 := cp 247309 2 [c0,c0,c1,c11,c101] rfl
def c2186 := cp 247391 7 [c0,c2,c4,c5,c39] rfl
def c2187 := cp 248257 5 [c0,c0,c0,c0,c0,c0,c1,c1,c82] rfl
def c2188 := cp 248621 2 [c0,c0,c2,c10,c78] rfl
def c2189 := cp 249419 2 [c0,c5,c15,c41] rfl
def c2190 := cp 250109 2 [c0,c0,c10,c303] rfl
def c2191 := cp 250123 2 [c0,c1,c1565] rfl
def c2192 := cp 250583 5 [c0,c69,c71] rfl
def c2193 := cp 251291 2 [c0,c2,c5,c292] rfl
def c2194 := cp 251359 3 [c0,c1,c1568] rfl
def c2195 := cp 251561 6 [c0,c0,c0,c2,c7,c66] rfl
def c2196 := cp 252163 2 [c0,c1,c1,c1077] rfl
def c2197 := cp 254461 2 [c0,c0,c1,c2,c542] rfl
def c2198 := cp 254987 2 [c0,c1985] rfl
def c2199 := cp 256301 2 [c0,c0,c2,c2,c4,c50] rfl
def c2200 := cp 257263 21 [c0,c1,c15,c139] rfl
def c2201 := cp 257717 2 [c0,c0,c7,c457] rfl
def c2202 := cp 257731 3 [c0,c1,c2,c4,c4,c19] rfl
def c2203 := cp 258119 7 [c0,c3,c26,c40] rfl
def c2204 := cp 258983 5 [c0,c1994] rfl
def c2205 := cp 260003 2 [c0,c19,c279] rfl
def c2206 := cp 260189 2 [c0,c0,c9,c329] rfl
def c2207 := cp 260441 3 [c0,c0,c0,c2,c6,c75] rfl
def c2208 := cp 262733 2 [c0,c0,c7,c462] rfl
def c2209 := cp 262853 2 [c0,c0,c1749] rfl
def c2210 := cp 266921 3 [c0,c0,c0,c2,c732] rfl
def c2211 := cp 267229 6 [c0,c0,c1,c1,c5,c104] rfl
def c2212 := cp 268973 2 [c0,c0,c4,c697] rfl
def c2213 := cp 271079 7 [c0,c8,c19,c22] rfl
def c2214 := cp 272771 2 [c0,c2,c1389] rfl
def c2215 := cp 274457 3 [c0,c0,c0,c3,c5,c5,c9] rfl
def c2216 := cp 276839 17 [c0,c24,c223] rfl
def c2217 := cp 278393 3 [c0,c0,c0,c6,c8,c23] rfl
def c2218 := cp 279109 2 [c0,c0,c1,c1,c802] rfl
def c2219 := cp 280409 3 [c0,c0,c0,c1503] rfl
def c2220 := cp 280769 3 [c0,c0,c0,c0,c0,c0,c12,c27] rfl
def c2221 := cp 281551 3 [c0,c1,c2,c2,c285] rfl
def c2222 := cp 281627 2 [c0,c2030] rfl
def c2223 := cp 281717 2 [c0,c0,c1779] rfl
def c2224 := cp 282089 3 [c0,c0,c0,c11,c161] rfl
def c2225 := cp 282563 2 [c0,c3,c1268] rfl
def c2226 := cp 282679 6 [c0,c1,c4,c546] rfl
def c2227 := cp 283489 7 [c0,c0,c0,c0,c0,c1,c410] rfl
def c2228 := cp 285049 11 [c0,c0,c0,c1,c1,c11,c27] rfl
def c2229 := cp 285673 5 [c0,c0,c0,c1,c996] rfl
def c2230 := cp 287047 3 [c0,c1,c1,c11,c82] rfl
def c2231 := cp 288349 2 [c0,c0,c1,c1336] rfl
def c2232 := cp 289763 2 [c0,c4,c1047] rfl
def c2233 := cp 290243 2 [c0,c2040] rfl
def c2234 := cp 290827 3 [c0,c1,c1,c27,c35] rfl
def c2235 := cp 291751 29 [c0,c1,c2,c2,c2,c76] rfl
def c2236 := cp 293701 2 [c0,c0,c1,c2,c2,c4,c23] rfl
def c2237 := cp 293941 6 [c0,c0,c1,c1,c2,c8,c19] rfl
def c2238 := cp 296441 3 [c0,c0,c0,c2,c780] rfl
def c2239 := cp 298687 5 [c0,c1,c18,c131] rfl
def c2240 := cp 299473 5 [c0,c0,c0,c0,c1,c6,c72] rfl
def c2241 := cp 299983 3 [c0,c1,c6,c6,c39] rfl
def c2242 := cp 300799 7 [c0,c1,c1,c6,c165] rfl
def c2243 := cp 301627 3 [c0,c1,c1,c5,c208] rfl
def c2244 := cp 301841 3 [c0,c0,c0,c0,c2,c3,c3,c3,c4] rfl
def c2245 := cp 302723 2 [c0,c3,c3,c426] rfl
def c2246 := cp 303491 11 [c0,c2,c4,c10,c23] rfl
def c2247 := cp 304489 7 [c0,c0,c0,c1,c1,c541] rfl
def c2248 := cp 305351 7 [c0,c2,c2,c10,c44] rfl
def c2249 := cp 305917 5 [c0,c0,c1,c5,c11,c15] rfl
def c2250 := cp 306643 2 [c0,c1,c3,c3,c3,c34] rfl
def c2251 := cp 308573 2 [c0,c0,c4,c755] rfl
def c2252 := cp 308701 6 [c0,c0,c1,c1,c2,c2,c3,c3,c3] rfl
def c2253 := cp 309289 26 [c0,c0,c0,c1,c3,c3,c55] rfl
def c2254 := cp 309623 5 [c0,c34,c174] rfl
def c2255 := cp 310291 2 [c0,c1,c2,c923] rfl
def c2256 := cp 312209 3 [c0,c0,c0,c0,c5,c7,c21] rfl
def c2257 := cp 313207 3 [c0,c1,c1653] rfl
def c2258 := cp 314441 6 [c0,c0,c0,c2,c3,c187] rfl
def c2259 := cp 314707 2 [c0,c1,c3,c16,c30] rfl
def c2260 := cp 315559 3 [c0,c1,c1,c14,c73] rfl
def c2261 := cp 316507 2 [c0,c1,c6,c9,c27] rfl
def c2262 := cp 317959 3 [c0,c1,c44,c56] rfl
def c2263 := cp 318431 7 [c0,c2,c3,c569] rfl
def c2264 := cp 318949 2 [c0,c0,c1,c3,c498] rfl
def c2265 := cp 319289 3 [c0,c0,c0,c27,c73] rfl
def c2266 := cp 322589 2 [c0,c0,c3,c12,c59] rfl
def c2267 := cp 323581 2 [c0,c0,c1,c2,c636] rfl
def c2268 := cp 324799 3 [c0,c1,c1667] rfl
def c2269 := cp 325999 3 [c0,c1,c1,c1,c688] rfl
def c2270 := cp 326497 5 [c0,c0,c0,c0,c0,c1,c7,c40] rfl
def c2271 := cp 327829 2 [c0,c0,c1,c6,c251] rfl
def c2272 := cp 329207 5 [c0,c52,c123] rfl
def c2273 := cp 331511 11 [c0,c2,c1484] rfl
def c2274 := cp 331519 3 [c0,c1,c4,c608] rfl
def c2275 := cp 331957 2 [c0,c0,c1,c1,c872] rfl
def c2276 := cp 332467 2 [c0,c1,c1679] rfl
def c2277 := cp 332573 2 [c0,c0,c9,c14,c17] rfl
def c2278 := cp 334379 2 [c0,c4,c1133] rfl
def c2279 := cp 334511 13 [c0,c2,c4,c421] rfl
def c2280 := cp 334771 2 [c0,c1,c2,c957] rfl
def c2281 := cp 335941 2 [c0,c0,c1,c2,c4,c96] rfl
def c2282 := cp 336029 3 [c0,c0,c3,c4,c181] rfl
def c2283 := cp 337013 2 [c0,c0,c5,c721] rfl
def c2284 := cp 337339 2 [c0,c1,c1,c1,c706] rfl
def c2285 := cp 338581 6 [c0,c0,c1,c1,c1,c1,c2,c4,c7] rfl
def c2286 := cp 339107 2 [c0,c2077] rfl
def c2287 := cp 339389 10 [c0,c0,c3,c6,c8,c10] rfl
def c2288 := cp 340979 2 [c0,c4,c4,c221] rfl
def c2289 := cp 342283 2 [c0,c1,c1689] rfl
def c2290 := cp 342547 2 [c0,c1,c11,c241] rfl
def c2291 := cp 343531 3 [c0,c1,c1,c2,c4,c68] rfl
def c2292 := cp 344207 5 [c0,c16,c407] rfl
def c2293 := cp 345143 5 [c0,c3,c23,c58] rfl
def c2294 := cp 345881 3 [c0,c0,c0,c2,c844] rfl
def c2295 := cp 347233 7 [c0,c0,c0,c0,c0,c1,c481] rfl
def c2296 := cp 347707 3 [c0,c1,c1,c1,c14,c32] rfl
def c2297 := cp 349133 2 [c0,c0,c3,c11,c67] rfl
def c2298 := cp 351863 5 [c0,c3,c12,c111] rfl
def c2299 := cp 355811 2 [c0,c2,c3,c5,c6,c8] rfl
def c2300 := cp 357131 6 [c0,c2,c19,c95] rfl
def c2301 := cp 358597 6 [c0,c0,c1,c1,c3,c222] rfl
def c2302 := cp 358681 13 [c0,c0,c0,c1,c2,c3,c3,c17] rfl
def c2303 := cp 359027 2 [c0,c23,c303] rfl
def c2304 := cp 359477 2 [c0,c0,c5,c10,c47] rfl
def c2305 := cp 359641 22 [c0,c0,c0,c1,c1,c1,c1,c1,c2,c11] rfl
def c2306 := cp 359657 3 [c0,c0,c0,c4,c17,c18] rfl
def c2307 := cp 359837 2 [c0,c0,c1864] rfl
def c2308 := cp 361727 5 [c0,c6,c938] rfl
def c2309 := cp 362221 6 [c0,c0,c1,c2,c688] rfl
def c2310 := cp 363431 17 [c0,c2,c1518] rfl
def c2311 := cp 363491 2 [c0,c2,c37,c47] rfl
def c2312 := cp 366727 3 [c0,c1,c1722] rfl
def c2313 := cp 367121 3 [c0,c0,c0,c0,c2,c5,c70] rfl
def c2314 := cp 368287 3 [c0,c1,c1724] rfl
def c2315 := cp 368551 7 [c0,c1,c1,c1,c1,c2,c2,c3,c5] rfl
def c2316 := cp 368857 5 [c0,c0,c0,c1,c1,c14,c28] rfl
def c2317 := cp 371639 7 [c0,c2098] rfl
def c2318 := cp 373861 2 [c0,c0,c1,c1,c2,c10,c18] rfl
def c2319 := cp 374603 2 [c0,c36,c195] rfl
def c2320 := cp 374887 3 [c0,c1,c1,c16,c70] rfl
def c2321 := cp 375527 5 [c0,c2102] rfl
def c2322 := cp 376577 3 [c0,c0,c0,c0,c0,c0,c0,c0,c231] rfl
def c2323 := cp 376837 2 [c0,c0,c1,c10,c169] rfl
def c2324 := cp 378533 2 [c0,c0,c3,c4,c200] rfl
def c2325 := cp 381169 7 [c0,c0,c0,c0,c1,c1,c375] rfl
def c2326 := cp 382163 6 [c0,c4,c9,c108] rfl
def c2327 := cp 383753 3 [c0,c0,c0,c1620] rfl
def c2328 := cp 384779 2 [c0,c6,c967] rfl
def c2329 := cp 385663 3 [c0,c1,c6,c7,c45] rfl
def c2330 := cp 390389 2 [c0,c0,c6,c664] rfl
def c2331 := cp 391631 7 [c0,c2,c1541] rfl
def c2332 := cp 392827 2 [c0,c1,c3,c14,c45] rfl
def c2333 := cp 397597 2 [c0,c0,c1,c6,c293] rfl
def c2334 := cp 397633 7 [c0,c0,c0,c0,c0,c0,c1,c7,c28] rfl
def c2335 := cp 398557 5 [c0,c0,c1,c1,c955] rfl
def c2336 := cp 398917 2 [c0,c0,c1,c1,c3,c248] rfl
def c2337 := cp 401087 7 [c0,c3,c1412] rfl
def c2338 := cp 403133 2 [c0,c0,c24,c174] rfl
def c2339 := cp 403591 3 [c0,c1,c2,c4,c199] rfl
def c2340 := cp 404423 5 [c0,c83,c90] rfl
def c2341 := cp 405269 2 [c0,c0,c19,c223] rfl
def c2342 := cp 405373 2 [c0,c0,c1,c4,c11,c22] rfl
def c2343 := cp 407311 3 [c0,c1,c2,c1060] rfl
def c2344 := cp 408691 2 [c0,c1,c1,c2,c7,c51] rfl
def c2345 := cp 409027 13 [c0,c1,c1765] rfl
def c2346 := cp 409579 2 [c0,c1,c5,c16,c23] rfl
def c2347 := cp 411739 2 [c0,c1,c37,c81] rfl
def c2348 := cp 414331 7 [c0,c1,c2,c3,c295] rfl
def c2349 := cp 416459 2 [c0,c3,c35,c44] rfl
def c2350 := cp 417217 5 [c0,c0,c0,c0,c0,c0,c1,c12,c15] rfl
def c2351 := cp 421103 5 [c0,c4,c1242] rfl
def c2352 := cp 429631 6 [c0,c1,c2,c1090] rfl
def c2353 := cp 431083 2 [c0,c1,c1,c1,c1,c1,c153] rfl
def c2354 := cp 432499 3 [c0,c1,c4,c723] rfl
def c2355 := cp 433033 5 [c0,c0,c0,c1,c1216] rfl
def c2356 := cp 435503 5 [c0,c12,c14,c29] rfl
def c2357 := cp 435569 6 [c0,c0,c0,c0,c3,c508] rfl
def c2358 := cp 436283 2 [c0,c3,c4,c399] rfl
def c2359 := cp 437263 3 [c0,c1,c3,c9,c71] rfl
def c2360 := cp 441713 3 [c0,c0,c0,c0,c7,c229] rfl
def c2361 := cp 444007 5 [c0,c1,c1,c6,c228] rfl
def c2362 := cp 444131 2 [c0,c2,c8,c291] rfl
def c2363 := cp 446197 2 [c0,c0,c1,c7,c7,c26] rfl
def c2364 := cp 447827 2 [c0,c10,c10,c50] rfl
def c2365 := cp 451057 5 [c0,c0,c0,c0,c1,c885] rfl
def c2366 := cp 452293 2 [c0,c0,c1,c1527] rfl
def c2367 := cp 454357 2 [c0,c0,c1,c1,c1,c3,c109] rfl
def c2368 := cp 456503 5 [c0,c2162] rfl
def c2369 := cp 460841 3 [c0,c0,c0,c2,c12,c59] rfl
def c2370 := cp 461479 3 [c0,c1,c1813] rfl
def c2371 := cp 461677 5 [c0,c0,c1,c21,c92] rfl
def c2372 := cp 463283 2 [c0,c13,c635] rfl
def c2373 := cp 464857 5 [c0,c0,c0,c1,c3,c392] rfl
def c2374 := cp 465163 5 [c0,c1,c1816] rfl
def c2375 := cp 465581 2 [c0,c0,c2,c1328] rfl
def c2376 := cp 467527 3 [c0,c1,c18,c191] rfl
def c2377 := cp 467737 10 [c0,c0,c0,c1,c1251] rfl
def c2378 := cp 468737 3 [c0,c0,c0,c0,c0,c0,c0,c0,c279] rfl
def c2379 := cp 468889 29 [c0,c0,c0,c1,c3,c395] rfl
def c2380 := cp 469561 38 [c0,c0,c0,c1,c2,c3,c5,c13] rfl
def c2381 := cp 469969 13 [c0,c0,c0,c0,c1,c900] rfl
def c2382 := cp 470413 2 [c0,c0,c1,c1,c20,c40] rfl
def c2383 := cp 473471 11 [c0,c2,c29,c80] rfl
def c2384 := cp 476467 2 [c0,c1,c1821] rfl
def c2385 := cp 480287 5 [c0,c8,c15,c44] rfl
def c2386 := cp 480979 3 [c0,c1,c1,c1,c1,c413] rfl
def c2387 := cp 484597 2 [c0,c0,c1,c1,c1,c3,c115] rfl
def c2388 := cp 486377 3 [c0,c0,c0,c4,c647] rfl
def c2389 := cp 486797 2 [c0,c0,c31,c157] rfl
def c2390 := cp 491297 5 [c0,c0,c0,c0,c0,c5,c193] rfl
def c2391 := cp 492227 5 [c0,c3,c1506] rfl
def c2392 := cp 494789 2 [c0,c0,c3,c12,c82] rfl
def c2393 := cp 499591 3 [c0,c1,c1,c2,c3,c5,c17] rfl
def c2394 := cp 502409 3 [c0,c0,c0,c1735] rfl
def c2395 := cp 503123 2 [c0,c2195] rfl
def c2396 := cp 504149 2 [c0,c0,c1982] rfl
def c2397 := cp 506773 6 [c0,c0,c1,c1,c3,c302] rfl
def c2398 := cp 512021 7 [c0,c0,c2,c1358] rfl
def c2399 := cp 513473 3 [c0,c0,c0,c0,c0,c0,c19,c29] rfl
def c2400 := cp 516349 6 [c0,c0,c1,c1,c1,c3,c123] rfl
def c2401 := cp 517267 2 [c0,c1,c1,c1,c1,c10,c26] rfl
def c2402 := cp 517967 5 [c0,c2204] rfl
def c2403 := cp 521567 7 [c0,c19,c487] rfl
def c2404 := cp 522763 5 [c0,c1,c35,c105] rfl
def c2405 := cp 523997 2 [c0,c0,c4,c997] rfl
def c2406 := cp 533993 3 [c0,c0,c0,c1756] rfl
def c2407 := cp 534341 2 [c0,c0,c2,c1381] rfl
def c2408 := cp 535391 17 [c0,c2,c11,c227] rfl
def c2409 := cp 536929 11 [c0,c0,c0,c0,c0,c1,c3,c6,c14] rfl
def c2410 := cp 538117 2 [c0,c0,c1,c1594] rfl
def c2411 := cp 538597 6 [c0,c0,c1,c1,c1,c603] rfl
def c2412 := cp 538777 5 [c0,c0,c0,c1,c1,c3,c179] rfl
def c2413 := cp 539267 2 [c0,c3,c5,c412] rfl
def c2414 := cp 542251 13 [c0,c1,c1,c2,c2,c2,c52] rfl
def c2415 := cp 547741 2 [c0,c0,c1,c1,c2,c6,c40] rfl
def c2416 := cp 549449 3 [c0,c0,c0,c39,c77] rfl
def c2417 := cp 550661 2 [c0,c0,c2,c4,c360] rfl
def c2418 := cp 551129 3 [c0,c0,c0,c1770] rfl
def c2419 := cp 552791 7 [c0,c2,c3,c15,c34] rfl
def c2420 := cp 554977 10 [c0,c0,c0,c0,c0,c1,c1,c12,c14] rfl
def c2421 := cp 555043 3 [c0,c1,c1877] rfl
def c2422 := cp 556613 2 [c0,c0,c3,c26,c43] rfl
def c2423 := cp 556639 13 [c0,c1,c29,c141] rfl
def c2424 := cp 558223 5 [c0,c1,c3,c1052] rfl
def c2425 := cp 559213 2 [c0,c0,c1,c1606] rfl
def c2426 := cp 561667 3 [c0,c1,c3,c13,c63] rfl
def c2427 := cp 562459 3 [c0,c1,c5,c769] rfl
def c2428 := cp 562589 2 [c0,c0,c5,c10,c69] rfl
def c2429 := cp 565241 19 [c0,c0,c0,c2,c5,c180] rfl
def c2430 := cp 567533 2 [c0,c0,c3,c1269] rfl
def c2431 := cp 568241 3 [c0,c0,c0,c0,c2,c761] rfl
def c2432 := cp 569071 3 [c0,c1,c1,c2,c712] rfl
def c2433 := cp 571717 2 [c0,c0,c1,c1,c1155] rfl
def c2434 := cp 573161 11 [c0,c0,c0,c2,c3,c8,c23] rfl
def c2435 := cp 576977 3 [c0,c0,c0,c0,c1514] rfl
def c2436 := cp 580627 2 [c0,c1,c1,c1470] rfl
def c2437 := cp 582511 3 [c0,c1,c2,c1248] rfl
def c2438 := cp 583291 2 [c0,c1,c1,c2,c721] rfl
def c2439 := cp 584429 2 [c0,c0,c5,c962] rfl
def c2440 := cp 585791 13 [c0,c2,c1705] rfl
def c2441 := cp 585853 2 [c0,c0,c1,c1628] rfl
def c2442 := cp 586871 17 [c0,c2,c1706] rfl
def c2443 := cp 587737 5 [c0,c0,c0,c1,c1,c1,c1,c154] rfl
def c2444 := cp 588151 3 [c0,c1,c1,c2,c2,c212] rfl
def c2445 := cp 588641 3 [c0,c0,c0,c0,c0,c2,c5,c60] rfl
def c2446 := cp 589481 3 [c0,c0,c0,c2,c1108] rfl
def c2447 := cp 594523 2 [c0,c1,c1,c1482] rfl
def c2448 := cp 595043 2 [c0,c3,c7,c327] rfl
def c2449 := cp 597353 3 [c0,c0,c0,c3,c941] rfl
def c2450 := cp 600469 2 [c0,c0,c1,c4,c569] rfl
def c2451 := cp 609241 14 [c0,c0,c0,c1,c2,c611] rfl
def c2452 := cp 611033 3 [c0,c0,c0,c1808] rfl
def c2453 := cp 614153 5 [c0,c0,c0,c3,c4,c167] rfl
def c2454 := cp 615151 6 [c0,c1,c1,c2,c2,c217] rfl
def c2455 := cp 616589 2 [c0,c0,c3,c7,c7,c17] rfl
def c2456 := cp 616789 6 [c0,c0,c1,c1,c1,c661] rfl
def c2457 := cp 625699 2 [c0,c1,c1,c1,c984] rfl
def c2458 := cp 626861 2 [c0,c0,c2,c5,c351] rfl
def c2459 := cp 630919 3 [c0,c1,c1,c1503] rfl
def c2460 := cp 631679 11 [c0,c9,c952] rfl
def c2461 := cp 631901 2 [c0,c0,c2,c2,c19,c23] rfl
def c2462 := cp 632273 3 [c0,c0,c0,c0,c13,c156] rfl
def c2463 := cp 637079 7 [c0,c5,c27,c49] rfl
def c2464 := cp 638179 3 [c0,c1,c1917] rfl
def c2465 := cp 642973 2 [c0,c0,c1,c4,c595] rfl
def c2466 := cp 643129 41 [c0,c0,c0,c1,c30,c46] rfl
def c2467 := cp 644327 5 [c0,c29,c401] rfl
def c2468 := cp 645179 2 [c0,c2266] rfl
def c2469 := cp 651191 7 [c0,c2,c1743] rfl
def c2470 := cp 651697 5 [c0,c0,c0,c0,c1,c1060] rfl
def c2471 := cp 656809 7 [c0,c0,c0,c1,c1391] rfl
def c2472 := cp 661091 2 [c0,c2,c1752] rfl
def c2473 := cp 663881 12 [c0,c0,c0,c2,c3,c344] rfl
def c2474 := cp 664091 2 [c0,c2,c3,c15,c40] rfl
def c2475 := cp 666353 3 [c0,c0,c0,c0,c1564] rfl
def c2476 := cp 670583 5 [c0,c4,c4,c6,c37] rfl
def c2477 := cp 675319 6 [c0,c1,c3,c3,c336] rfl
def c2478 := cp 675341 2 [c0,c0,c2,c1490] rfl
def c2479 := cp 682819 2 [c0,c1,c65,c71] rfl
def c2480 := cp 684217 5 [c0,c0,c0,c1,c1,c5,c6,c13] rfl
def c2481 := cp 685123 3 [c0,c1,c23,c207] rfl
def c2482 := cp 691193 3 [c0,c0,c0,c1851] rfl
def c2483 := cp 691267 2 [c0,c1,c1942] rfl
def c2484 := cp 691763 2 [c0,c2294] rfl
def c2485 := cp 695663 5 [c0,c4,c26,c62] rfl
def c2486 := cp 696569 3 [c0,c0,c0,c1854] rfl
def c2487 := cp 696851 6 [c0,c2,c2,c3,c4,c41] rfl
def c2488 := cp 697691 10 [c0,c2,c3,c907] rfl
def c2489 := cp 707111 13 [c0,c2,c10,c334] rfl
def c2490 := cp 713347 3 [c0,c1,c1956] rfl
def c2491 := cp 714551 13 [c0,c2,c2,c10,c88] rfl
def c2492 := cp 718807 3 [c0,c1,c4,c952] rfl
def c2493 := cp 723101 3 [c0,c0,c2,c2,c3,c173] rfl
def c2494 := cp 725159 7 [c0,c3,c1650] rfl
def c2495 := cp 727063 3 [c0,c1,c3,c3,c358] rfl
def c2496 := cp 728953 10 [c0,c0,c0,c1,c3,c551] rfl
def c2497 := cp 735953 3 [c0,c0,c0,c0,c3,c726] rfl
def c2498 := cp 738851 2 [c0,c2,c2,c3,c314] rfl
def c2499 := cp 743263 5 [c0,c1,c5,c5,c129] rfl
def c2500 := cp 743279 11 [c0,c2317] rfl
def c2501 := cp 744179 2 [c0,c22,c563] rfl
def c2502 := cp 744283 3 [c0,c1,c1,c1,c3,c4,c40] rfl
def c2503 := cp 744547 2 [c0,c1,c4,c9,c76] rfl
def c2504 := cp 744649 7 [c0,c0,c0,c1,c7,c8,c19] rfl
def c2505 := cp 745999 6 [c0,c1,c4,c23,c30] rfl
def c2506 := cp 746989 2 [c0,c0,c1,c4,c656] rfl
def c2507 := cp 749167 3 [c0,c1,c4,c970] rfl
def c2508 := cp 750713 3 [c0,c0,c0,c27,c150] rfl
def c2509 := cp 757067 2 [c0,c2324] rfl
def c2510 := cp 759173 2 [c0,c0,c15,c477] rfl
def c2511 := cp 759763 2 [c0,c1,c1,c1571] rfl
def c2512 := cp 764327 5 [c0,c2326] rfl
def c2513 := cp 765577 5 [c0,c0,c0,c1,c1,c3,c3,c3,c10] rfl
def c2514 := cp 768479 17 [c0,c17,c710] rfl
def c2515 := cp 769169 3 [c0,c0,c0,c0,c1622] rfl
def c2516 := cp 770597 2 [c0,c0,c75,c95] rfl
def c2517 := cp 771289 11 [c0,c0,c0,c1,c3,c572] rfl
def c2518 := cp 774107 2 [c0,c61,c214] rfl
def c2519 := cp 776117 2 [c0,c0,c4,c10,c103] rfl
def c2520 := cp 779869 2 [c0,c0,c1,c1,c1,c1,c9,c22] rfl
def c2521 := cp 781117 5 [c0,c0,c1,c3,c6,c100] rfl
def c2522 := cp 787469 2 [c0,c0,c4,c4,c255] rfl
def c2523 := cp 791117 2 [c0,c0,c2118] rfl
def c2524 := cp 799061 2 [c0,c0,c2,c1548] rfl
def c2525 := cp 804367 5 [c0,c1,c1,c1592] rfl
def c2526 := cp 805369 7 [c0,c0,c0,c1,c8,c230] rfl
def c2527 := cp 807607 3 [c0,c1,c1,c1596] rfl
def c2528 := cp 809929 11 [c0,c0,c0,c1,c1,c3,c251] rfl
def c2529 := cp 810539 2 [c0,c2341] rfl
def c2530 := cp 816743 5 [c0,c13,c890] rfl
def c2531 := cp 819977 3 [c0,c0,c0,c1912] rfl
def c2532 := cp 822223 3 [c0,c1,c1,c6,c380] rfl
def c2533 := cp 823777 7 [c0,c0,c0,c0,c0,c1,c839] rfl
def c2534 := cp 828967 5 [c0,c1,c8,c686] rfl
def c2535 := cp 832483 3 [c0,c1,c1,c3,c728] rfl
def c2536 := cp 844631 7 [c0,c2,c1841] rfl
def c2537 := cp 845183 5 [c0,c5,c1473] rfl
def c2538 := cp 850387 13 [c0,c1,c2032] rfl
def c2539 := cp 850933 7 [c0,c0,c1,c1,c1,c807] rfl
def c2540 := cp 851033 3 [c0,c0,c0,c3,c3,c5,c38] rfl
def c2541 := cp 853717 2 [c0,c0,c1,c1781] rfl
def c2542 := cp 857741 2 [c0,c0,c2,c5,c443] rfl
def c2543 := cp 858281 3 [c0,c0,c0,c2,c13,c94] rfl
def c2544 := cp 860071 6 [c0,c1,c2,c1413] rfl
def c2545 := cp 864007 3 [c0,c1,c4,c5,c7,c15] rfl
def c2546 := cp 865721 3 [c0,c0,c0,c2,c8,c159] rfl
def c2547 := cp 865807 6 [c0,c1,c29,c205] rfl
def c2548 := cp 868121 6 [c0,c0,c0,c2,c4,c295] rfl
def c2549 := cp 872023 3 [c0,c1,c8,c19,c23] rfl
def c2550 := cp 877367 5 [c0,c3,c9,c322] rfl
def c2551 := cp 879449 3 [c0,c0,c0,c46,c97] rfl
def c2552 := cp 879743 5 [c0,c17,c769] rfl
def c2553 := cp 880751 7 [c0,c2,c2,c2,c5,c57] rfl
def c2554 := cp 883343 5 [c0,c85,c167] rfl
def c2555 := cp 883739 2 [c0,c20,c691] rfl
def c2556 := cp 884227 2 [c0,c1,c3,c11,c103] rfl
def c2557 := cp 886469 2 [c0,c0,c4,c1266] rfl
def c2558 := cp 888263 5 [c0,c2362] rfl
def c2559 := cp 901739 2 [c0,c8,c1254] rfl
def c2560 := cp 904097 3 [c0,c0,c0,c0,c0,c7,c234] rfl
def c2561 := cp 904873 5 [c0,c0,c0,c1,c11,c170] rfl
def c2562 := cp 908821 2 [c0,c0,c1,c1,c1,c1,c1,c2,c4,c6] rfl
def c2563 := cp 915947 2 [c0,c15,c843] rfl
def c2564 := cp 919447 5 [c0,c1,c4,c1075] rfl
def c2565 := cp 921581 2 [c0,c0,c2,c4,c16,c19] rfl
def c2566 := cp 922067 2 [c0,c52,c290] rfl
def c2567 := cp 923203 2 [c0,c1,c1,c3,c6,c82] rfl
def c2568 := cp 926567 5 [c0,c2372] rfl
def c2569 := cp 926921 3 [c0,c0,c0,c2,c1325] rfl
def c2570 := cp 930481 11 [c0,c0,c0,c0,c1,c2,c506] rfl
def c2571 := cp 936329 3 [c0,c0,c0,c1951] rfl
def c2572 := cp 941513 3 [c0,c0,c0,c4,c5,c142] rfl
def c2573 := cp 944369 3 [c0,c0,c0,c0,c1710] rfl
def c2574 := cp 944963 2 [c0,c6,c1399] rfl
def c2575 := cp 945811 11 [c0,c1,c1,c1,c2,c10,c29] rfl
def c2576 := cp 960521 3 [c0,c0,c0,c2,c4,c11,c16] rfl
def c2577 := cp 965131 2 [c0,c1,c2,c15,c110] rfl
def c2578 := cp 971273 3 [c0,c0,c0,c38,c128] rfl
def c2579 := cp 978689 3 [c0,c0,c0,c0,c0,c0,c0,c0,c501] rfl
def c2580 := cp 980261 2 [c0,c0,c2,c8,c317] rfl
def c2581 := cp 985597 2 [c0,c0,c1,c8,c476] rfl
def c2582 := cp 988861 6 [c0,c0,c1,c2,c1172] rfl
def c2583 := cp 995587 2 [c0,c1,c2072] rfl
def c2584 := cp 995593 19 [c0,c0,c0,c1,c5,c435] rfl
def c2585 := cp 1013773 2 [c0,c0,c1,c1842] rfl
def c2586 := cp 1022507 2 [c0,c46,c353] rfl
def c2587 := cp 1022797 5 [c0,c0,c1,c1,c1408] rfl
def c2588 := cp 1025039 7 [c0,c3,c46,c68] rfl
def c2589 := cp 1025333 2 [c0,c0,c3,c4,c449] rfl
def c2590 := cp 1026947 2 [c0,c2399] rfl
def c2591 := cp 1030451 2 [c0,c2,c2,c11,c101] rfl
def c2592 := cp 1033517 2 [c0,c0,c4,c22,c60] rfl
def c2593 := cp 1040861 3 [c0,c0,c2,c19,c129] rfl
def c2594 := cp 1043047 3 [c0,c1,c1,c1696] rfl
def c2595 := cp 1045061 2 [c0,c0,c2,c1655] rfl
def c2596 := cp 1050281 3 [c0,c0,c0,c2,c3,c4,c4,c10] rfl
def c2597 := cp 1051051 12 [c0,c1,c2,c2,c3,c3,c4,c5] rfl
def c2598 := cp 1053989 2 [c0,c0,c5,c1269] rfl
def c2599 := cp 1057631 7 [c0,c2,c3,c9,c97] rfl
def c2600 := cp 1064411 6 [c0,c2,c1918] rfl
def c2601 := cp 1066867 22 [c0,c1,c2084] rfl
def c2602 := cp 1067987 2 [c0,c2406] rfl
def c2603 := cp 1069291 3 [c0,c1,c1,c2,c28,c28] rfl
def c2604 := cp 1074763 12 [c0,c1,c1,c1,c5,c240] rfl
def c2605 := cp 1085113 10 [c0,c0,c0,c1,c1,c3,c321] rfl
def c2606 := cp 1093943 5 [c0,c11,c1112] rfl
def c2607 := cp 1101323 2 [c0,c2417] rfl
def c2608 := cp 1102553 3 [c0,c0,c0,c4,c4,c6,c18] rfl
def c2609 := cp 1105583 5 [c0,c2419] rfl
def c2610 := cp 1106881 7 [c0,c0,c0,c0,c0,c0,c1,c2,c190] rfl
def c2611 := cp 1109821 2 [c0,c0,c1,c2,c15,c69] rfl
def c2612 := cp 1112653 2 [c0,c0,c1,c1,c10,c167] rfl
def c2613 := cp 1123511 7 [c0,c2,c60,c77] rfl
def c2614 := cp 1133827 2 [c0,c1,c25,c283] rfl
def c2615 := cp 1137167 5 [c0,c8,c16,c80] rfl
def c2616 := cp 1137341 2 [c0,c0,c2,c7,c12,c20] rfl
def c2617 := cp 1151861 2 [c0,c0,c2,c1692] rfl
def c2618 := cp 1153639 3 [c0,c1,c1,c1741] rfl
def c2619 := cp 1155613 2 [c0,c0,c1,c8,c15,c21] rfl
def c2620 := cp 1155937 5 [c0,c0,c0,c0,c0,c1,c1003] rfl
def c2621 := cp 1163993 3 [c0,c0,c0,c22,c270] rfl
def c2622 := cp 1166227 2 [c0,c1,c2113] rfl
def c2623 := cp 1166533 5 [c0,c0,c1,c12,c344] rfl
def c2624 := cp 1169171 2 [c0,c2,c13,c387] rfl
def c2625 := cp 1170599 11 [c0,c4,c5,c528] rfl
def c2626 := cp 1171267 2 [c0,c1,c6,c975] rfl
def c2627 := cp 1171927 3 [c0,c1,c1,c3,c19,c31] rfl
def c2628 := cp 1177739 2 [c0,c8,c1359] rfl
def c2629 := cp 1182487 3 [c0,c1,c6,c985] rfl
def c2630 := cp 1185721 21 [c0,c0,c0,c1,c2,c12,c52] rfl
def c2631 := cp 1208677 2 [c0,c0,c1,c3,c1093] rfl
def c2632 := cp 1209779 2 [c0,c15,c25,c29] rfl
def c2633 := cp 1211311 12 [c0,c1,c1,c2,c13,c64] rfl
def c2634 := cp 1212919 3 [c0,c1,c3,c1418] rfl
def c2635 := cp 1214113 7 [c0,c0,c0,c0,c0,c1,c1026] rfl
def c2636 := cp 1216087 3 [c0,c1,c9,c9,c52] rfl
def c2637 := cp 1224851 2 [c0,c2,c2,c4,c6,c31] rfl
def c2638 := cp 1241509 2 [c0,c0,c1,c62,c67] rfl
def c2639 := cp 1244687 5 [c0,c50,c377] rfl
def c2640 := cp 1253723 2 [c0,c2458] rfl
def c2641 := cp 1255829 2 [c0,c0,c3,c1595] rfl
def c2642 := cp 1263767 5 [c0,c3,c7,c587] rfl
def c2643 := cp 1263803 2 [c0,c2461] rfl
def c2644 := cp 1284541 2 [c0,c0,c1,c2,c21,c57] rfl
def c2645 := cp 1287173 2 [c0,c0,c6,c8,c142] rfl
def c2646 := cp 1287491 2 [c0,c2,c1990] rfl
def c2647 := cp 1287613 5 [c0,c0,c1,c1,c14,c134] rfl
def c2648 := cp 1307591 19 [c0,c2,c49,c104] rfl
def c2649 := cp 1318451 2 [c0,c2,c2,c3,c495] rfl
def c2650 := cp 1322621 3 [c0,c0,c2,c5,c613] rfl
def c2651 := cp 1326343 5 [c0,c1,c85,c94] rfl
def c2652 := cp 1337891 2 [c0,c2,c67,c77] rfl
def c2653 := cp 1342567 5 [c0,c1,c1,c1794] rfl
def c2654 := cp 1353029 2 [c0,c0,c7,c7,c158] rfl
def c2655 := cp 1358803 2 [c0,c1,c1,c1,c1354] rfl
def c2656 := cp 1358957 2 [c0,c0,c7,c1210] rfl
def c2657 := cp 1364483 2 [c0,c3,c1897] rfl
def c2658 := cp 1367059 2 [c0,c1,c3,c4,c4,c56] rfl
def c2659 := cp 1367153 3 [c0,c0,c0,c0,c1847] rfl
def c2660 := cp 1372271 31 [c0,c2,c12,c452] rfl
def c2661 := cp 1381451 2 [c0,c2,c2,c3,c516] rfl
def c2662 := cp 1385563 2 [c0,c1,c9,c811] rfl
def c2663 := cp 1392607 3 [c0,c1,c1,c1,c6,c11,c12] rfl
def c2664 := cp 1404899 11 [c0,c4,c7,c454] rfl
def c2665 := cp 1407293 2 [c0,c0,c7,c1230] rfl
def c2666 := cp 1415783 5 [c0,c41,c510] rfl
def c2667 := cp 1424257 5 [c0,c0,c0,c0,c0,c0,c0,c1,c491] rfl
def c2668 := cp 1427233 5 [c0,c0,c0,c0,c0,c1,c1116] rfl
def c2669 := cp 1429201 17 [c0,c0,c0,c0,c1,c1,c2,c2,c77] rfl
def c2670 := cp 1444007 5 [c0,c130,c164] rfl
def c2671 := cp 1447099 2 [c0,c1,c2178] rfl
def c2672 := cp 1450231 6 [c0,c1,c2,c1624] rfl
def c2673 := cp 1451143 5 [c0,c1,c1,c1,c3,c4,c69] rfl
def c2674 := cp 1455677 2 [c0,c0,c6,c1287] rfl
def c2675 := cp 1461419 2 [c0,c3,c14,c326] rfl
def c2676 := cp 1469623 3 [c0,c1,c3,c4,c433] rfl
def c2677 := cp 1471447 3 [c0,c1,c1,c1,c1,c10,c61] rfl
def c2678 := cp 1471907 2 [c0,c2497] rfl
def c2679 := cp 1491727 3 [c0,c1,c2188] rfl
def c2680 := cp 1502437 7 [c0,c0,c1,c5,c893] rfl
def c2681 := cp 1553471 17 [c0,c2,c16,c374] rfl
def c2682 := cp 1570447 3 [c0,c1,c1,c13,c305] rfl
def c2683 := cp 1573237 5 [c0,c0,c1,c1,c1,c3,c309] rfl
def c2684 := cp 1579553 3 [c0,c0,c0,c0,c0,c5,c498] rfl
def c2685 := cp 1579993 5 [c0,c0,c0,c1,c13,c240] rfl
def c2686 := cp 1584257 3 [c0,c0,c0,c0,c0,c0,c0,c1016] rfl
def c2687 := cp 1584613 6 [c0,c0,c1,c1,c1584] rfl
def c2688 := cp 1586257 10 [c0,c0,c0,c0,c1,c3,c585] rfl
def c2689 := cp 1587679 7 [c0,c1,c7,c7,c129] rfl
def c2690 := cp 1601527 6 [c0,c1,c2210] rfl
def c2691 := cp 1608109 2 [c0,c0,c1,c9,c575] rfl
def c2692 := cp 1608667 2 [c0,c1,c8,c988] rfl
def c2693 := cp 1610963 2 [c0,c50,c462] rfl
def c2694 := cp 1611451 7 [c0,c1,c1,c2,c2,c477] rfl
def c2695 := cp 1616161 17 [c0,c0,c0,c0,c0,c1,c2,c3,c5,c11] rfl
def c2696 := cp 1621259 2 [c0,c17,c24,c32] rfl
def c2697 := cp 1631939 2 [c0,c3,c4,c935] rfl
def c2698 := cp 1638061 6 [c0,c0,c1,c2,c8,c194] rfl
def c2699 := cp 1645439 11 [c0,c7,c7,c13,c15] rfl
def c2700 := cp 1648039 3 [c0,c1,c3,c1542] rfl
def c2701 := cp 1668869 2 [c0,c0,c2350] rfl
def c2702 := cp 1672051 2 [c0,c1,c2,c2,c19,c36] rfl
def c2703 := cp 1686029 2 [c0,c0,c10,c1061] rfl
def c2704 := cp 1706459 2 [c0,c5,c1748] rfl
def c2705 := cp 1706743 6 [c0,c1,c1,c1883] rfl
def c2706 := cp 1707353 3 [c0,c0,c0,c87,c90] rfl
def c2707 := cp 1716391 12 [c0,c1,c1,c1,c1,c2,c5,c37] rfl
def c2708 := cp 1717379 2 [c0,c5,c5,c612] rfl
def c2709 := cp 1732231 3 [c0,c1,c1,c2,c7,c169] rfl
def c2710 := cp 1733177 3 [c0,c0,c0,c2149] rfl
def c2711 := cp 1741459 2 [c0,c1,c2233] rfl
def c2712 := cp 1742297 5 [c0,c0,c0,c6,c8,c101] rfl
def c2713 := cp 1758899 2 [c0,c2551] rfl
def c2714 := cp 1761503 5 [c0,c2553] rfl
def c2715 := cp 1785457 13 [c0,c0,c0,c0,c1,c1,c1,c532] rfl
def c2716 := cp 1789391 13 [c0,c2,c2085] rfl
def c2717 := cp 1797469 2 [c0,c0,c1,c14,c434] rfl
def c2718 := cp 1800599 11 [c0,c17,c1110] rfl
def c2719 := cp 1801619 2 [c0,c3,c5,c7,c97] rfl
def c2720 := cp 1808557 5 [c0,c0,c1,c9,c624] rfl
def c2721 := cp 1808843 2 [c0,c3,c14,c390] rfl
def c2722 := cp 1822169 3 [c0,c0,c0,c13,c632] rfl
def c2723 := cp 1827197 3 [c0,c0,c3,c1745] rfl
def c2724 := cp 1847609 3 [c0,c0,c0,c3,c1480] rfl
def c2725 := cp 1854101 2 [c0,c0,c2,c2,c1231] rfl
def c2726 := cp 1858187 2 [c0,c4,c1841] rfl
def c2727 := cp 1866409 21 [c0,c0,c0,c1,c7,c528] rfl
def c2728 := cp 1875557 2 [c0,c0,c2379] rfl
def c2729 := cp 1876657 5 [c0,c0,c0,c0,c1,c1538] rfl
def c2730 := cp 1883027 2 [c0,c2572] rfl
def c2731 := cp 1912283 2 [c0,c116,c234] rfl
def c2732 := cp 1918799 7 [c0,c3,c8,c16,c25] rfl
def c2733 := cp 1921813 2 [c0,c0,c1,c7,c835] rfl
def c2734 := cp 1943239 6 [c0,c1,c4,c1431] rfl
def c2735 := cp 1949251 10 [c0,c1,c2,c2,c2,c8,c29] rfl
def c2736 := cp 1951867 3 [c0,c1,c1,c3,c3,c325] rfl
def c2737 := cp 1955957 2 [c0,c0,c52,c305] rfl
def c2738 := cp 1956109 6 [c0,c0,c1,c3,c4,c9,c20] rfl
def c2739 := cp 1969889 3 [c0,c0,c0,c0,c0,c1725] rfl
def c2740 := cp 1984337 3 [c0,c0,c0,c0,c1975] rfl
def c2741 := cp 1985017 5 [c0,c0,c0,c1,c4,c20,c26] rfl
def c2742 := cp 2009333 2 [c0,c0,c5,c6,c333] rfl
def c2743 := cp 2013001 19 [c0,c0,c0,c1,c2,c2,c2,c4,c17] rfl
def c2744 := cp 2020913 3 [c0,c0,c0,c0,c1983] rfl
def c2745 := cp 2036323 2 [c0,c1,c1,c9,c14,c22] rfl
def c2746 := cp 2051537 3 [c0,c0,c0,c0,c1987] rfl
def c2747 := cp 2051617 5 [c0,c0,c0,c0,c0,c1,c3,c13,c19] rfl
def c2748 := cp 2091877 2 [c0,c0,c1,c14,c491] rfl
def c2749 := cp 2095189 2 [c0,c0,c1,c2080] rfl
def c2750 := cp 2110289 3 [c0,c0,c0,c0,c2001] rfl
def c2751 := cp 2142557 2 [c0,c0,c5,c1556] rfl
def c2752 := cp 2143381 2 [c0,c0,c1,c2,c33,c54] rfl
def c2753 := cp 2143667 2 [c0,c3,c6,c863] rfl
def c2754 := cp 2156753 3 [c0,c0,c0,c0,c5,c925] rfl
def c2755 := cp 2156801 3 [c0,c0,c0,c0,c0,c0,c0,c0,c2,c2,c67] rfl
def c2756 := cp 2158183 5 [c0,c1,c1,c5,c8,c78] rfl
def c2757 := cp 2168827 3 [c0,c1,c4,c6,c292] rfl
def c2758 := cp 2192623 3 [c0,c1,c19,c618] rfl
def c2759 := cp 2206093 2 [c0,c0,c1,c3,c1372] rfl
def c2760 := cp 2206189 2 [c0,c0,c1,c1,c1723] rfl
def c2761 := cp 2213353 5 [c0,c0,c0,c1,c1,c1,c919] rfl
def c2762 := cp 2215487 5 [c0,c3,c3,c5,c11,c14] rfl
def c2763 := cp 2215691 6 [c0,c2,c18,c445] rfl
def c2764 := cp 2219323 7 [c0,c1,c3,c15,c167] rfl
def c2765 := cp 2220749 2 [c0,c0,c22,c734] rfl
def c2766 := cp 2227367 5 [c0,c8,c12,c193] rfl
def c2767 := cp 2261023 5 [c0,c1,c2323] rfl
def c2768 := cp 2262641 6 [c0,c0,c0,c0,c2,c1406] rfl
def c2769 := cp 2282089 7 [c0,c0,c0,c1,c1885] rfl
def c2770 := cp 2282737 5 [c0,c0,c0,c0,c1,c7,c360] rfl
def c2771 := cp 2289031 3 [c0,c1,c2,c12,c281] rfl
def c2772 := cp 2299391 19 [c0,c2,c2164] rfl
def c2773 := cp 2303723 2 [c0,c2617] rfl
def c2774 := cp 2315237 2 [c0,c0,c3,c4,c788] rfl
def c2775 := cp 2317349 2 [c0,c0,c4,c1661] rfl
def c2776 := cp 2349541 2 [c0,c0,c1,c1,c1,c2,c7,c49] rfl
def c2777 := cp 2350951 7 [c0,c1,c2,c2,c3,c328] rfl
def c2778 := cp 2376167 5 [c0,c5,c16,c242] rfl
def c2779 := cp 2379691 2 [c0,c1,c1,c2,c32,c43] rfl
def c2780 := cp 2384653 2 [c0,c0,c1,c7,c929] rfl
def c2781 := cp 2387419 10 [c0,c1,c4,c17,c107] rfl
def c2782 := cp 2389351 6 [c0,c1,c2,c2,c6,c158] rfl
def c2783 := cp 2399599 13 [c0,c1,c1,c1,c11,c196] rfl
def c2784 := cp 2415631 3 [c0,c1,c2,c3,c979] rfl
def c2785 := cp 2434583 5 [c0,c52,c609] rfl
def c2786 := cp 2451749 2 [c0,c0,c5,c1612] rfl
def c2787 := cp 2453543 5 [c0,c3,c5,c5,c6,c17] rfl
def c2788 := cp 2453629 7 [c0,c0,c1,c33,c231] rfl
def c2789 := cp 2456539 2 [c0,c1,c3,c8,c364] rfl
def c2790 := cp 2477623 3 [c0,c1,c3,c1709] rfl
def c2791 := cp 2478473 3 [c0,c0,c0,c16,c16,c23] rfl
def c2792 := cp 2497609 17 [c0,c0,c0,c1,c1,c1,c10,c73] rfl
def c2793 := cp 2511337 5 [c0,c0,c0,c1,c1915] rfl
def c2794 := cp 2512847 5 [c0,c3,c51,c132] rfl
def c2795 := cp 2527607 5 [c0,c2643] rfl
def c2796 := cp 2529689 3 [c0,c0,c0,c3,c45,c48] rfl
def c2797 := cp 2540849 3 [c0,c0,c0,c0,c2060] rfl
def c2798 := cp 2615653 2 [c0,c0,c1,c1,c1,c1,c1,c1,c1,c5,c8] rfl
def c2799 := cp 2626607 5 [c0,c25,c1041] rfl
def c2800 := cp 2634691 10 [c0,c1,c2,c10,c399] rfl
def c2801 := cp 2636929 19 [c0,c0,c0,c0,c0,c0,c0,c1,c1,c1,c3,c28] rfl
def c2802 := cp 2643479 11 [c0,c23,c1115] rfl
def c2803 := cp 2649481 11 [c0,c0,c0,c1,c2,c1304] rfl
def c2804 := cp 2650433 3 [c0,c0,c0,c0,c0,c0,c1561] rfl
def c2805 := cp 2661569 3 [c0,c0,c0,c0,c0,c0,c3,c5,c87] rfl
def c2806 := cp 2670439 6 [c0,c1,c8,c11,c98] rfl
def c2807 := cp 2685073 5 [c0,c0,c0,c0,c1,c5,c5,c66] rfl
def c2808 := cp 2690111 7 [c0,c2,c72,c129] rfl
def c2809 := cp 2696087 5 [c0,c109,c329] rfl
def c2810 := cp 2697437 2 [c0,c0,c3,c1889] rfl
def c2811 := cp 2700143 5 [c0,c13,c1458] rfl
def c2812 := cp 2704129 22 [c0,c0,c0,c0,c0,c0,c0,c0,c1,c3,c95] rfl
def c2813 := cp 2744543 5 [c0,c2660] rfl
def c2814 := cp 2744867 2 [c0,c8,c1714] rfl
def c2815 := cp 2745107 2 [c0,c3,c5,c1126] rfl
def c2816 := cp 2748817 5 [c0,c0,c0,c0,c1,c1,c1,c1,c1,c3,c25] rfl
def c2817 := cp 2771957 2 [c0,c0,c4,c20,c149] rfl
def c2818 := cp 2777233 10 [c0,c0,c0,c0,c1,c1694] rfl
def c2819 := cp 2803939 3 [c0,c1,c101,c145] rfl
def c2820 := cp 2803967 5 [c0,c4,c1984] rfl
def c2821 := cp 2805163 3 [c0,c1,c2376] rfl
def c2822 := cp 2815457 3 [c0,c0,c0,c0,c0,c3,c1022] rfl
def c2823 := cp 2819407 3 [c0,c1,c12,c20,c36] rfl
def c2824 := cp 2832787 5 [c0,c1,c1,c1,c4,c7,c53] rfl
def c2825 := cp 2857219 3 [c0,c1,c3,c5,c627] rfl
def c2826 := cp 2858803 3 [c0,c1,c2384] rfl
def c2827 := cp 2865209 3 [c0,c0,c0,c101,c116] rfl
def c2828 := cp 2890457 3 [c0,c0,c0,c8,c8,c123] rfl
def c2829 := cp 2907929 3 [c0,c0,c0,c2311] rfl
def c2830 := cp 2926633 5 [c0,c0,c0,c1,c44,c113] rfl
def c2831 := cp 2930999 7 [c0,c3,c2138] rfl
def c2832 := cp 2973053 2 [c0,c0,c2499] rfl
def c2833 := cp 2986871 17 [c0,c2,c2239] rfl
def c2834 := cp 3026873 3 [c0,c0,c0,c19,c20,c20] rfl
def c2835 := cp 3028021 10 [c0,c0,c1,c2,c28,c89] rfl
def c2836 := cp 3032971 7 [c0,c1,c2,c6,c7,c64] rfl
def c2837 := cp 3034739 6 [c0,c3,c6,c12,c63] rfl
def c2838 := cp 3041477 2 [c0,c0,c13,c1209] rfl
def c2839 := cp 3046331 2 [c0,c2,c3,c3,c704] rfl
def c2840 := cp 3060241 11 [c0,c0,c0,c0,c1,c2,c12,c63] rfl
def c2841 := cp 3081677 2 [c0,c0,c5,c1712] rfl
def c2842 := cp 3112471 13 [c0,c1,c1,c2,c1499] rfl
def c2843 := cp 3164981 10 [c0,c0,c2,c3,c5,c11,c14] rfl
def c2844 := cp 3178141 2 [c0,c0,c1,c2,c3,c3,c8,c14] rfl
def c2845 := cp 3183409 7 [c0,c0,c0,c0,c1,c1,c1,c779] rfl
def c2846 := cp 3192253 14 [c0,c0,c1,c3,c3,c17,c23] rfl
def c2847 := cp 3229927 5 [c0,c1,c3,c15,c228] rfl
def c2848 := cp 3283129 13 [c0,c0,c0,c1,c1,c1601] rfl
def c2849 := cp 3290879 7 [c0,c2699] rfl
def c2850 := cp 3321679 3 [c0,c1,c14,c991] rfl
def c2851 := cp 3329933 2 [c0,c0,c2535] rfl
def c2852 := cp 3338963 2 [c0,c4,c2053] rfl
def c2853 := cp 3341971 2 [c0,c1,c1,c2,c19,c98] rfl
def c2854 := cp 3361901 3 [c0,c0,c2,c2,c1489] rfl
def c2855 := cp 3363421 2 [c0,c0,c1,c2,c9,c292] rfl
def c2856 := cp 3376297 5 [c0,c0,c0,c1,c1,c1,c3,c3,c4,c9] rfl
def c2857 := cp 3389629 2 [c0,c0,c1,c4,c1361] rfl
def c2858 := cp 3396979 2 [c0,c1,c1,c1,c1,c5,c252] rfl
def c2859 := cp 3428651 2 [c0,c2,c2,c14,c230] rfl
def c2860 := cp 3436357 2 [c0,c0,c1,c3,c4,c492] rfl
def c2861 := cp 3454813 2 [c0,c0,c1,c1,c1,c1,c940] rfl
def c2862 := cp 3469201 22 [c0,c0,c0,c0,c1,c2,c2,c3,c3,c16] rfl
def c2863 := cp 3491867 2 [c0,c3,c2189] rfl
def c2864 := cp 3527791 3 [c0,c1,c2,c3,c27,c36] rfl
def c2865 := cp 3617687 5 [c0,c2721] rfl
def c2866 := cp 3643901 2 [c0,c0,c2,c2,c5,c398] rfl
def c2867 := cp 3690857 3 [c0,c0,c0,c5,c8,c241] rfl
def c2868 := cp 3701141 7 [c0,c0,c2,c2096] rfl
def c2869 := cp 3703927 3 [c0,c1,c6,c1516] rfl
def c2870 := cp 3708203 2 [c0,c2725] rfl
def c2871 := cp 3740981 7 [c0,c0,c2,c2100] rfl
def c2872 := cp 3748907 2 [c0,c3,c66,c139] rfl
def c2873 := cp 3758089 14 [c0,c0,c0,c1,c6,c17,c35] rfl
def c2874 := cp 3802541 3 [c0,c0,c2,c3,c36,c39] rfl
def c2875 := cp 3845381 2 [c0,c0,c2,c3,c4,c4,c48] rfl
def c2876 := cp 3853097 3 [c0,c0,c0,c5,c1522] rfl
def c2877 := cp 3870703 7 [c0,c1,c1,c4,c29,c39] rfl
def c2878 := cp 3906863 5 [c0,c16,c29,c61] rfl
def c2879 := cp 3912367 3 [c0,c1,c7,c1495] rfl
def c2880 := cp 3928157 2 [c0,c0,c6,c17,c160] rfl
def c2881 := cp 3939209 6 [c0,c0,c0,c3,c3,c5,c136] rfl
def c2882 := cp 3964463 5 [c0,c55,c789] rfl
def c2883 := cp 3970357 2 [c0,c0,c1,c5,c10,c141] rfl
def c2884 := cp 4019069 2 [c0,c0,c160,c177] rfl
def c2885 := cp 4041827 2 [c0,c2744] rfl
def c2886 := cp 4048211 10 [c0,c2,c6,c1332] rfl
def c2887 := cp 4112063 5 [c0,c6,c1960] rfl
def c2888 := cp 4134257 5 [c0,c0,c0,c0,c3,c1521] rfl
def c2889 := cp 4138609 13 [c0,c0,c0,c0,c1,c35,c104] rfl
def c2890 := cp 4142311 3 [c0,c1,c2,c2022] rfl
def c2891 := cp 4155791 19 [c0,c2,c36,c375] rfl
def c2892 := cp 4162783 3 [c0,c1,c5,c22,c116] rfl
def c2893 := cp 4166233 10 [c0,c0,c0,c1,c3,c1348] rfl
def c2894 := cp 4184897 3 [c0,c0,c0,c0,c0,c0,c8,c400] rfl
def c2895 := cp 4188971 6 [c0,c2,c6,c12,c109] rfl
def c2896 := cp 4198549 2 [c0,c0,c1,c24,c479] rfl
def c2897 := cp 4228883 2 [c0,c3,c74,c138] rfl
def c2898 := cp 4246199 11 [c0,c4,c2110] rfl
def c2899 := cp 4285643 2 [c0,c16,c1517] rfl
def c2900 := cp 4305167 5 [c0,c9,c45,c73] rfl
def c2901 := cp 4367609 3 [c0,c0,c0,c3,c8,c457] rfl
def c2902 := cp 4372631 7 [c0,c2,c2359] rfl
def c2903 := cp 4389401 3 [c0,c0,c0,c2,c2,c6,c209] rfl
def c2904 := cp 4454449 14 [c0,c0,c0,c0,c1,c1878] rfl
def c2905 := cp 4455667 2 [c0,c1,c1,c6,c1102] rfl
def c2906 := cp 4458533 2 [c0,c0,c5,c40,c91] rfl
def c2907 := cp 4482601 17 [c0,c0,c0,c1,c2,c2,c10,c52] rfl
def c2908 := cp 4491419 2 [c0,c26,c1296] rfl
def c2909 := cp 4493459 2 [c0,c35,c1117] rfl
def c2910 := cp 4496227 2 [c0,c1,c3,c1920] rfl
def c2911 := cp 4501963 2 [c0,c1,c1,c2190] rfl
def c2912 := cp 4537033 5 [c0,c0,c0,c1,c2103] rfl
def c2913 := cp 4539907 2 [c0,c1,c1,c3,c32,c55] rfl
def c2914 := cp 4615817 3 [c0,c0,c0,c2435] rfl
def c2915 := cp 4634699 2 [c0,c2775] rfl
def c2916 := cp 4644257 3 [c0,c0,c0,c0,c0,c2041] rfl
def c2917 := cp 4646711 11 [c0,c2,c80,c185] rfl
def c2918 := cp 4662299 2 [c0,c16,c1544] rfl
def c2919 := cp 4703057 3 [c0,c0,c0,c0,c2237] rfl
def c2920 := cp 4704407 5 [c0,c3,c2282] rfl
def c2921 := cp 4748699 2 [c0,c203,c288] rfl
def c2922 := cp 4803529 7 [c0,c0,c0,c1,c50,c148] rfl
def c2923 := cp 4907087 5 [c0,c2787] rfl
def c2924 := cp 4908793 10 [c0,c0,c0,c1,c3,c17,c91] rfl
def c2925 := cp 4911409 7 [c0,c0,c0,c0,c1,c1,c1,c972] rfl
def c2926 := cp 4956947 2 [c0,c2791] rfl
def c2927 := cp 5004803 2 [c0,c4,c4,c1274] rfl
def c2928 := cp 5007001 47 [c0,c0,c0,c1,c2,c2,c2,c260] rfl
def c2929 := cp 5023831 3 [c0,c1,c2,c3,c14,c96] rfl
def c2930 := cp 5049047 5 [c0,c77,c715] rfl
def c2931 := cp 5112871 7 [c0,c1,c2,c3,c24,c53] rfl
def c2932 := cp 5129489 3 [c0,c0,c0,c0,c3,c5,c5,c57] rfl
def c2933 := cp 5129809 7 [c0,c0,c0,c0,c1,c1919] rfl
def c2934 := cp 5132227 2 [c0,c1,c4,c1817] rfl
def c2935 := cp 5132599 3 [c0,c1,c85,c291] rfl
def c2936 := cp 5170351 3 [c0,c1,c2,c2,c1496] rfl
def c2937 := cp 5172521 3 [c0,c0,c0,c2,c1993] rfl
def c2938 := cp 5172793 5 [c0,c0,c0,c1,c8,c883] rfl
def c2939 := cp 5228953 13 [c0,c0,c0,c1,c7,c973] rfl
def c2940 := cp 5300381 2 [c0,c0,c2,c10,c22,c26] rfl
def c2941 := cp 5400287 5 [c0,c2811] rfl
def c2942 := cp 5403481 11 [c0,c0,c0,c1,c2,c11,c198] rfl
def c2943 := cp 5428721 3 [c0,c0,c0,c0,c2,c4,c10,c45] rfl
def c2944 := cp 5429869 2 [c0,c0,c1,c6,c13,c113] rfl
def c2945 := cp 5436667 2 [c0,c1,c1,c1,c22,c197] rfl
def c2946 := cp 5455897 7 [c0,c0,c0,c1,c59,c139] rfl
def c2947 := cp 5467541 10 [c0,c0,c2,c5,c6,c202] rfl
def c2948 := cp 5487919 3 [c0,c1,c13,c23,c51] rfl
def c2949 := cp 5570231 7 [c0,c2,c7,c7,c241] rfl
def c2950 := cp 5570729 3 [c0,c0,c0,c30,c643] rfl
def c2951 := cp 5627747 2 [c0,c24,c1421] rfl
def c2952 := cp 5632817 3 [c0,c0,c0,c0,c3,c7,c375] rfl
def c2953 := cp 5657027 2 [c0,c96,c649] rfl
def c2954 := cp 5683841 3 [c0,c0,c0,c0,c0,c0,c0,c2,c22,c27] rfl
def c2955 := cp 5716409 3 [c0,c0,c0,c2491] rfl
def c2956 := cp 5806841 3 [c0,c0,c0,c2,c5,c5,c148] rfl
def c2957 := cp 5844203 2 [c0,c3,c5,c37,c44] rfl
def c2958 := cp 5848489 7 [c0,c0,c0,c1,c1,c9,c397] rfl
def c2959 := cp 5933167 3 [c0,c1,c2582] rfl
def c2960 := cp 5945231 13 [c0,c2,c2447] rfl
def c2961 := cp 6008867 2 [c0,c17,c1632] rfl
def c2962 := cp 6021577 5 [c0,c0,c0,c1,c1,c4,c796] rfl
def c2963 := cp 6027691 2 [c0,c1,c2,c6,c15,c47] rfl
def c2964 := cp 6098327 5 [c0,c5,c21,c413] rfl
def c2965 := cp 6106351 3 [c0,c1,c2,c2,c1552] rfl
def c2966 := cp 6158501 2 [c0,c0,c2,c2,c2,c28,c29] rfl
def c2967 := cp 6168277 6 [c0,c0,c1,c1,c2078] rfl
def c2968 := cp 6170719 3 [c0,c1,c22,c1017] rfl
def c2969 := cp 6208331 6 [c0,c2,c109,c173] rfl
def c2970 := cp 6217721 3 [c0,c0,c0,c2,c2058] rfl
def c2971 := cp 6283447 7 [c0,c1,c5,c1826] rfl
def c2972 := cp 6365053 2 [c0,c0,c1,c1,c2083] rfl
def c2973 := cp 6404599 3 [c0,c1,c1,c2299] rfl
def c2974 := cp 6406109 2 [c0,c0,c2690] rfl
def c2975 := cp 6415291 2 [c0,c1,c1,c2,c3,c6,c108] rfl
def c2976 := cp 6509791 3 [c0,c1,c1,c2,c3,c922] rfl
def c2977 := cp 6516977 3 [c0,c0,c0,c0,c2343] rfl
def c2978 := cp 6553909 2 [c0,c0,c1,c1,c6,c944] rfl
def c2979 := cp 6572617 5 [c0,c0,c0,c1,c39,c248] rfl
def c2980 := cp 6600031 3 [c0,c1,c2,c7,c983] rfl
def c2981 := cp 6638519 23 [c0,c70,c886] rfl
def c2982 := cp 6660523 2 [c0,c1,c1,c1,c4,c961] rfl
def c2983 := cp 6674743 5 [c0,c1,c1,c17,c694] rfl
def c2984 := cp 6691801 22 [c0,c0,c0,c1,c2,c2,c7,c106] rfl
def c2985 := cp 6763769 3 [c0,c0,c0,c4,c25,c134] rfl
def c2986 := cp 6827321 11 [c0,c0,c0,c2,c8,c12,c41] rfl
def c2987 := cp 6838241 3 [c0,c0,c0,c0,c0,c2,c21,c99] rfl
def c2988 := cp 6949793 3 [c0,c0,c0,c0,c0,c9,c786] rfl
def c2989 := cp 7067689 7 [c0,c0,c0,c1,c41,c255] rfl
def c2990 := cp 7150817 3 [c0,c0,c0,c0,c0,c2157] rfl
def c2991 := cp 7345069 2 [c0,c0,c1,c12,c1119] rfl
def c2992 := cp 7357879 14 [c0,c1,c1,c1,c1,c4,c531] rfl
def c2993 := cp 7505149 2 [c0,c0,c1,c3,c14,c288] rfl
def c2994 := cp 7620871 6 [c0,c1,c2,c15,c591] rfl
def c2995 := cp 7639481 3 [c0,c0,c0,c2,c66,c105] rfl
def c2996 := cp 7668403 3 [c0,c1,c3,c3,c1367] rfl
def c2997 := cp 7798069 2 [c0,c0,c1,c1,c53,c149] rfl
def c2998 := cp 7814293 5 [c0,c0,c1,c2469] rfl
def c2999 := cp 7850407 3 [c0,c1,c8,c37,c69] rfl
def c3000 := cp 7875793 5 [c0,c0,c0,c0,c1,c1,c1,c1,c16,c26] rfl
def c3001 := cp 7911763 3 [c0,c1,c18,c1256] rfl
def c3002 := cp 7932157 6 [c0,c0,c1,c10,c1285] rfl
def c3003 := cp 7940069 2 [c0,c0,c2741] rfl
def c3004 := cp 7974233 3 [c0,c0,c0,c3,c31,c180] rfl
def c3005 := cp 7977799 6 [c0,c1,c1,c1,c36,c159] rfl
def c3006 := cp 7995937 5 [c0,c0,c0,c0,c0,c1,c5,c13,c34] rfl
def c3007 := cp 8019119 11 [c0,c172,c508] rfl
def c3008 := cp 8112413 2 [c0,c0,c3,c4,c1374] rfl
def c3009 := cp 8133929 3 [c0,c0,c0,c4,c1876] rfl
def c3010 := cp 8211919 3 [c0,c1,c4,c5,c6,c102] rfl
def c3011 := cp 8337229 2 [c0,c0,c1,c66,c313] rfl
def c3012 := cp 8349659 2 [c0,c266,c353] rfl
def c3013 := cp 8497843 2 [c0,c1,c37,c847] rfl
def c3014 := cp 8534521 11 [c0,c0,c0,c1,c1,c2,c35,c36] rfl
def c3015 := cp 8605403 2 [c0,c5,c9,c25,c29] rfl
def c3016 := cp 8606863 3 [c0,c1,c1,c4,c6,c367] rfl
def c3017 := cp 8675309 2 [c0,c0,c2757] rfl
def c3018 := cp 8696993 3 [c0,c0,c0,c0,c0,c89,c106] rfl
def c3019 := cp 8822171 6 [c0,c2,c3,c1981] rfl
def c3020 := cp 8951039 11 [c0,c12,c1926] rfl
def c3021 := cp 8986919 7 [c0,c2909] rfl
def c3022 := cp 9086411 2 [c0,c2,c10,c1427] rfl
def c3023 := cp 9315307 2 [c0,c1,c1,c3,c4,c4,c5,c14] rfl
def c3024 := cp 9432559 11 [c0,c1,c1,c1,c11,c585] rfl
def c3025 := cp 9456017 3 [c0,c0,c0,c0,c11,c1157] rfl
def c3026 := cp 9478487 5 [c0,c6,c34,c283] rfl
def c3027 := cp 9490207 11 [c0,c1,c4,c2036] rfl
def c3028 := cp 9520129 7 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c1,c1,c173] rfl
def c3029 := cp 9904847 5 [c0,c3,c6,c1563] rfl
def c3030 := cp 9970237 2 [c0,c0,c1,c1,c1,c1875] rfl
def c3031 := cp 10069993 5 [c0,c0,c0,c1,c1,c2026] rfl
def c3032 := cp 10142189 2 [c0,c0,c3,c2309] rfl
def c3033 := cp 10143817 10 [c0,c0,c0,c1,c37,c370] rfl
def c3034 := cp 10204391 7 [c0,c2,c3,c2043] rfl
def c3035 := cp 10240469 2 [c0,c0,c3,c7,c1247] rfl
def c3036 := cp 10322707 2 [c0,c1,c6,c1911] rfl
def c3037 := cp 10380367 3 [c0,c1,c1,c1,c2107] rfl
def c3038 := cp 10400129 3 [c0,c0,c0,c0,c0,c0,c0,c10,c373] rfl
def c3039 := cp 10453409 6 [c0,c0,c0,c0,c0,c3,c8,c305] rfl
def c3040 := cp 10709383 3 [c0,c1,c24,c1225] rfl
def c3041 := cp 10723121 3 [c0,c0,c0,c0,c2,c2009] rfl
def c3042 := cp 10780369 7 [c0,c0,c0,c0,c1,c2159] rfl
def c3043 := cp 10857443 2 [c0,c2943] rfl
def c3044 := cp 10904099 2 [c0,c38,c1475] rfl
def c3045 := cp 10995269 2 [c0,c0,c2816] rfl
def c3046 := cp 11009983 3 [c0,c1,c6,c1923] rfl
def c3047 := cp 11052697 11 [c0,c0,c0,c1,c8,c1265] rfl
def c3048 := cp 11077673 3 [c0,c0,c0,c161,c229] rfl
def c3049 := cp 11188913 3 [c0,c0,c0,c0,c3,c1906] rfl
def c3050 := cp 11298583 6 [c0,c1,c1,c1,c2137] rfl
def c3051 := cp 11367683 2 [c0,c2954] rfl
def c3052 := cp 11435213 2 [c0,c0,c2826] rfl
def c3053 := cp 11452757 2 [c0,c0,c3,c2345] rfl
def c3054 := cp 11486443 2 [c0,c1,c4,c21,c323] rfl
def c3055 := cp 11608111 3 [c0,c1,c1,c1,c1,c1,c2,c6,c59] rfl
def c3056 := cp 11908529 3 [c0,c0,c0,c0,c2502] rfl
def c3057 := cp 12044579 2 [c0,c3,c5,c1753] rfl
def c3058 := cp 12178909 6 [c0,c0,c1,c1,c3,c10,c244] rfl
def c3059 := cp 12260197 5 [c0,c0,c1,c1,c5,c6,c8,c18] rfl
def c3060 := cp 12304129 7 [c0,c0,c0,c0,c0,c0,c0,c0,c1,c11,c83] rfl
def c3061 := cp 12317003 2 [c0,c2966] rfl
def c3062 := cp 12365413 2 [c0,c0,c1,c2591] rfl
def c3063 := cp 12406127 5 [c0,c7,c7,c1194] rfl
def c3064 := cp 12490931 2 [c0,c2,c160,c213] rfl
def c3065 := cp 12512737 5 [c0,c0,c0,c0,c0,c1,c1,c8,c287] rfl
def c3066 := cp 12539311 6 [c0,c1,c2,c3,c9,c9,c19] rfl
def c3067 := cp 12551263 3 [c0,c1,c2748] rfl
def c3068 := cp 12692371 3 [c0,c1,c2,c6,c12,c110] rfl
def c3069 := cp 12724447 6 [c0,c1,c3,c9,c10,c67] rfl
def c3070 := cp 12788527 3 [c0,c1,c38,c1031] rfl
def c3071 := cp 12959503 3 [c0,c1,c128,c414] rfl
def c3072 := cp 13044209 3 [c0,c0,c0,c0,c125,c191] rfl
def c3073 := cp 13047101 2 [c0,c0,c2,c2,c4,c9,c79] rfl
def c3074 := cp 13275571 7 [c0,c1,c2,c3,c3,c4,c141] rfl
def c3075 := cp 13395257 3 [c0,c0,c0,c3,c2177] rfl
def c3076 := cp 13465783 3 [c0,c1,c1,c4,c14,c227] rfl
def c3077 := cp 13467413 2 [c0,c0,c3,c2386] rfl
def c3078 := cp 13545281 11 [c0,c0,c0,c0,c0,c0,c2,c3,c690] rfl
def c3079 := cp 13580023 3 [c0,c1,c7,c33,c147] rfl
def c3080 := cp 13654643 2 [c0,c2986] rfl
def c3081 := cp 13656521 3 [c0,c0,c0,c2,c47,c240] rfl
def c3082 := cp 13745429 2 [c0,c0,c2860] rfl
def c3083 := cp 13895909 2 [c0,c0,c5,c2211] rfl
def c3084 := cp 14076877 5 [c0,c0,c1,c4,c14,c332] rfl
def c3085 := cp 14354663 5 [c0,c3,c2589] rfl
def c3086 := cp 14429707 2 [c0,c1,c72,c723] rfl
def c3087 := cp 14549627 2 [c0,c3,c5,c1822] rfl
def c3088 := cp 14797753 5 [c0,c0,c0,c1,c6,c1515] rfl
def c3089 := cp 15038819 2 [c0,c17,c1971] rfl
def c3090 := cp 15112481 3 [c0,c0,c0,c0,c0,c2,c9,c440] rfl
def c3091 := cp 15354583 3 [c0,c1,c12,c1734] rfl
def c3092 := cp 15515117 3 [c0,c0,c9,c31,c171] rfl
def c3093 := cp 15515791 6 [c0,c1,c2,c63,c258] rfl
def c3094 := cp 16095589 2 [c0,c0,c1,c13,c1453] rfl
def c3095 := cp 16170227 2 [c0,c9,c22,c453] rfl
def c3096 := cp 16199083 2 [c0,c1,c1,c1,c2241] rfl
def c3097 := cp 16224827 2 [c0,c3008] rfl
def c3098 := cp 16325909 2 [c0,c0,c15,c15,c229] rfl
def c3099 := cp 16378951 3 [c0,c1,c2,c2,c3,c7,c141] rfl
def c3100 := cp 16750859 2 [c0,c37,c1648] rfl
def c3101 := cp 16840009 22 [c0,c0,c0,c1,c1,c1,c15,c231] rfl
def c3102 := cp 16849883 5 [c0,c3,c29,c939] rfl
def c3103 := cp 16950823 3 [c0,c1,c3,c2339] rfl
def c3104 := cp 17023099 2 [c0,c1,c13,c1750] rfl
def c3105 := cp 17278669 2 [c0,c0,c1,c1,c4,c1580] rfl
def c3106 := cp 17360267 2 [c0,c3,c4,c33,c140] rfl
def c3107 := cp 17882413 2 [c0,c0,c1,c10,c15,c154] rfl
def c3108 := cp 17905001 15 [c0,c0,c0,c2,c2,c2,c2,c477] rfl
def c3109 := cp 17940781 2 [c0,c0,c1,c1,c2,c4,c5,c6,c12] rfl
def c3110 := cp 18007853 2 [c0,c0,c2911] rfl
def c3111 := cp 18062251 2 [c0,c1,c2,c2,c2,c1337] rfl
def c3112 := cp 18521897 3 [c0,c0,c0,c2774] rfl
def c3113 := cp 18584633 3 [c0,c0,c0,c4,c4,c20,c55] rfl
def c3114 := cp 18603307 2 [c0,c1,c1,c2592] rfl
def c3115 := cp 19338833 3 [c0,c0,c0,c0,c2631] rfl
def c3116 := cp 19402433 3 [c0,c0,c0,c0,c0,c0,c3,c3,c8,c56] rfl
def c3117 := cp 19548637 2 [c0,c0,c1,c12,c1545] rfl
def c3118 := cp 19600103 5 [c0,c35,c1742] rfl
def c3119 := cp 19706231 19 [c0,c2,c6,c7,c696] rfl
def c3120 := cp 19989071 7 [c0,c2,c8,c50,c73] rfl
def c3121 := cp 20221147 2 [c0,c1,c1,c4,c20,c220] rfl
def c3122 := cp 20309243 2 [c0,c27,c1884] rfl
def c3123 := cp 20480939 2 [c0,c3035] rfl
def c3124 := cp 20530397 2 [c0,c0,c2935] rfl
def c3125 := cp 20699633 3 [c0,c0,c0,c0,c8,c1681] rfl
def c3126 := cp 20708911 6 [c0,c1,c1,c2,c28,c314] rfl
def c3127 := cp 20891239 3 [c0,c1,c74,c871] rfl
def c3128 := cp 21170761 23 [c0,c0,c0,c1,c2,c5,c12,c66] rfl
def c3129 := cp 21610093 5 [c0,c0,c1,c3,c2200] rfl
def c3130 := cp 21751391 7 [c0,c2,c7,c51,c91] rfl
def c3131 := cp 21815851 3 [c0,c1,c2,c2,c3,c21,c55] rfl
def c3132 := cp 21823589 2 [c0,c0,c2946] rfl
def c3133 := cp 21977843 2 [c0,c409,c493] rfl
def c3134 := cp 22265561 6 [c0,c0,c0,c2,c2423] rfl
def c3135 := cp 22445887 6 [c0,c1,c2871] rfl
def c3136 := cp 22470221 2 [c0,c0,c2,c2613] rfl
def c3137 := cp 22493221 2 [c0,c0,c1,c2,c2320] rfl
def c3138 := cp 22777423 3 [c0,c1,c11,c11,c14,c16] rfl
def c3139 := cp 23123657 3 [c0,c0,c0,c2828] rfl
def c3140 := cp 23509511 11 [c0,c2,c2777] rfl
def c3141 := cp 23622457 10 [c0,c0,c0,c1,c4,c5,c747] rfl
def c3142 := cp 23668387 3 [c0,c1,c3,c6,c1483] rfl
def c3143 := cp 23732669 2 [c0,c0,c2959] rfl
def c3144 := cp 23879389 2 [c0,c0,c1,c5,c2056] rfl
def c3145 := cp 24289267 2 [c0,c1,c2886] rfl
def c3146 := cp 24478939 2 [c0,c1,c1,c4,c1973] rfl
def c3147 := cp 24515333 2 [c0,c0,c8,c13,c702] rfl
def c3148 := cp 24575371 2 [c0,c1,c2,c6,c1623] rfl
def c3149 := cp 24843157 5 [c0,c0,c1,c5,c37,c164] rfl
def c3150 := cp 25269521 3 [c0,c0,c0,c0,c2,c11,c838] rfl
def c3151 := cp 25277141 2 [c0,c0,c2,c3,c3,c1363] rfl
def c3152 := cp 25375579 3 [c0,c1,c8,c2093] rfl
def c3153 := cp 25408679 7 [c0,c18,c2104] rfl
def c3154 := cp 25474481 3 [c0,c0,c0,c0,c2,c2263] rfl
def c3155 := cp 25558339 3 [c0,c1,c5,c9,c965] rfl
def c3156 := cp 25590589 2 [c0,c0,c1,c20,c31,c47] rfl
def c3157 := cp 26249521 19 [c0,c0,c0,c0,c1,c2,c4,c17,c37] rfl
def c3158 := cp 26290469 2 [c0,c0,c2979] rfl
def c3159 := cp 26409391 6 [c0,c1,c2,c3,c18,c285] rfl
def c3160 := cp 26795869 2 [c0,c0,c1,c4,c2128] rfl
def c3161 := cp 27090563 2 [c0,c3078] rfl
def c3162 := cp 27233057 3 [c0,c0,c0,c0,c0,c2540] rfl
def c3163 := cp 27422389 2 [c0,c0,c1,c1,c1,c1,c3,c27,c29] rfl
def c3164 := cp 27556019 2 [c0,c3,c12,c17,c137] rfl
def c3165 := cp 27650461 2 [c0,c0,c1,c2,c2369] rfl
def c3166 := cp 28296179 2 [c0,c132,c1236] rfl
def c3167 := cp 28594861 19 [c0,c0,c1,c2,c3,c26,c120] rfl
def c3168 := cp 28874063 5 [c0,c3,c8,c1863] rfl
def c3169 := cp 28897343 5 [c0,c20,c2119] rfl
def c3170 := cp 29110057 13 [c0,c0,c0,c1,c2634] rfl
def c3171 := cp 29354473 5 [c0,c0,c0,c1,c1,c3,c1699] rfl
def c3172 := cp 29462893 5 [c0,c0,c1,c21,c1451] rfl
def c3173 := cp 29532449 3 [c0,c0,c0,c0,c0,c4,c15,c248] rfl
def c3174 := cp 29856787 2 [c0,c1,c21,c1738] rfl
def c3175 := cp 30364319 13 [c0,c7,c2524] rfl
def c3176 := cp 30669983 5 [c0,c3,c3,c31,c348] rfl
def c3177 := cp 30793363 3 [c0,c1,c2934] rfl
def c3178 := cp 30848287 6 [c0,c1,c3,c7,c9,c10,c13] rfl
def c3179 := cp 31712143 7 [c0,c1,c3,c4,c22,c143] rfl
def c3180 := cp 31733159 17 [c0,c378,c682] rfl
def c3181 := cp 32152553 3 [c0,c0,c0,c2884] rfl
def c3182 := cp 32831291 2 [c0,c2,c2848] rfl
def c3183 := cp 33025799 7 [c0,c5,c6,c1795] rfl
def c3184 := cp 33369157 2 [c0,c0,c1,c1,c2569] rfl
def c3185 := cp 33410009 3 [c0,c0,c0,c168,c533] rfl
def c3186 := cp 33421387 2 [c0,c1,c2949] rfl
def c3187 := cp 33501719 11 [c0,c3100] rfl
def c3188 := cp 33853219 3 [c0,c1,c3,c3,c29,c170] rfl
def c3189 := cp 34015481 3 [c0,c0,c0,c2,c2538] rfl
def c3190 := cp 34107607 5 [c0,c1,c1,c5,c2042] rfl
def c3191 := cp 35580821 2 [c0,c0,c2,c4,c2067] rfl
def c3192 := cp 35956703 5 [c0,c7,c28,c846] rfl
def c3193 := cp 35975801 3 [c0,c0,c0,c2,c2,c3,c3,c486] rfl
def c3194 := cp 36177499 3 [c0,c1,c1,c3,c12,c14,c34] rfl
def c3195 := cp 36256859 2 [c0,c4,c2700] rfl
def c3196 := cp 36772499 2 [c0,c3,c2799] rfl
def c3197 := cp 36851071 15 [c0,c1,c2,c6,c7,c499] rfl
def c3198 := cp 37029799 6 [c0,c1,c1,c1,c1,c1,c5,c676] rfl
def c3199 := cp 37083017 3 [c0,c0,c0,c19,c1746] rfl
def c3200 := cp 37169267 2 [c0,c3113] rfl
def c3201 := cp 37369201 17 [c0,c0,c0,c0,c1,c2,c2,c4,c7,c34] rfl
def c3202 := cp 37984571 2 [c0,c2,c5,c11,c15,c34] rfl
def c3203 := cp 38043601 19 [c0,c0,c0,c0,c1,c2,c2,c3,c3,c117] rfl
def c3204 := cp 38319881 6 [c0,c0,c0,c2,c13,c1308] rfl
def c3205 := cp 38804867 2 [c0,c3116] rfl
def c3206 := cp 38859703 3 [c0,c1,c3,c13,c1290] rfl
def c3207 := cp 38910217 7 [c0,c0,c0,c1,c2696] rfl
def c3208 := cp 40566401 3 [c0,c0,c0,c0,c0,c0,c0,c2,c2,c3,c277] rfl
def c3209 := cp 40938013 2 [c0,c0,c1,c1,c2615] rfl
def c3210 := cp 41052497 3 [c0,c0,c0,c0,c23,c30,c48] rfl
def c3211 := cp 41481233 3 [c0,c0,c0,c0,c5,c2121] rfl
def c3212 := cp 41777059 3 [c0,c1,c6,c2346] rfl
def c3213 := cp 42108697 13 [c0,c0,c0,c1,c1,c3,c9,c13,c18] rfl
def c3214 := cp 42154751 7 [c0,c2,c2,c2,c4,c1138] rfl
def c3215 := cp 42513769 19 [c0,c0,c0,c1,c1,c1,c4,c9,c112] rfl
def c3216 := cp 43104143 5 [c0,c141,c1371] rfl
def c3217 := cp 43143479 7 [c0,c3,c2841] rfl
def c3218 := cp 43143941 2 [c0,c0,c2,c3,c10,c906] rfl
def c3219 := cp 43424723 2 [c0,c4,c4,c2086] rfl
def c3220 := cp 43502531 2 [c0,c2,c253,c380] rfl
def c3221 := cp 43507307 2 [c0,c8,c2575] rfl
def c3222 := cp 43702259 2 [c0,c127,c1445] rfl
def c3223 := cp 44878469 2 [c0,c0,c16,c77,c91] rfl
def c3224 := cp 44895551 7 [c0,c2,c2,c3,c1988] rfl
def c3225 := cp 45211627 2 [c0,c1,c1,c53,c908] rfl
def c3226 := cp 45439579 2 [c0,c1,c1,c9,c1853] rfl
def c3227 := cp 45677131 3 [c0,c1,c2,c6,c1862] rfl
def c3228 := cp 46179433 5 [c0,c0,c0,c1,c1,c5,c26,c91] rfl
def c3229 := cp 46218691 3 [c0,c1,c1,c2,c3,c1787] rfl
def c3230 := cp 47019023 5 [c0,c3140] rfl
def c3231 := cp 47612129 3 [c0,c0,c0,c0,c0,c14,c1463] rfl
def c3232 := cp 48108737 3 [c0,c0,c0,c0,c0,c0,c5,c15,c181] rfl
def c3233 := cp 48322819 2 [c0,c1,c1,c1,c1,c64,c161] rfl
def c3234 := cp 48381589 2 [c0,c0,c1,c1,c173,c211] rfl
def c3235 := cp 49174351 3 [c0,c1,c2,c2,c2271] rfl
def c3236 := cp 49646813 2 [c0,c0,c62,c1550] rfl
def c3237 := cp 50329387 5 [c0,c1,c1,c12,c14,c228] rfl
def c3238 := cp 50536033 10 [c0,c0,c0,c0,c0,c1,c34,c472] rfl
def c3239 := cp 51548401 19 [c0,c0,c0,c0,c1,c1,c1,c1,c2,c2,c11,c13] rfl
def c3240 := cp 51836527 3 [c0,c1,c1,c3,c8,c10,c105] rfl
def c3241 := cp 52029001 11 [c0,c0,c0,c1,c1,c1,c2,c2,c2,c12,c14] rfl
def c3242 := cp 52063273 5 [c0,c0,c0,c1,c1,c2493] rfl
def c3243 := cp 52135817 3 [c0,c0,c0,c2977] rfl
def c3244 := cp 52881173 2 [c0,c0,c374,c607] rfl
def c3245 := cp 54705929 3 [c0,c0,c0,c2987] rfl
def c3246 := cp 55132039 3 [c0,c1,c1,c5,c2173] rfl
def c3247 := cp 55234217 3 [c0,c0,c0,c7,c12,c858] rfl
def c3248 := cp 56432791 3 [c0,c1,c1,c2,c110,c173] rfl
def c3249 := cp 57666517 2 [c0,c0,c1,c6,c2226] rfl
def c3250 := cp 58484891 2 [c0,c2,c2958] rfl
def c3251 := cp 58888813 2 [c0,c0,c1,c21,c1730] rfl
def c3252 := cp 59045759 11 [c0,c20,c2340] rfl
def c3253 := cp 59064899 2 [c0,c3173] rfl
def c3254 := cp 59446787 2 [c0,c3,c2898] rfl
def c3255 := cp 59584363 3 [c0,c1,c58,c1511] rfl
def c3256 := cp 59986853 2 [c0,c0,c8,c14,c1072] rfl
def c3257 := cp 60034333 2 [c0,c0,c1,c12,c1968] rfl
def c3258 := cp 61785413 2 [c0,c0,c5,c6,c11,c287] rfl
def c3259 := cp 62471021 2 [c0,c0,c2,c250,c294] rfl
def c3260 := cp 62610571 2 [c0,c1,c1,c1,c1,c2,c4,c756] rfl
def c3261 := cp 62649929 3 [c0,c0,c0,c4,c4,c17,c177] rfl
def c3262 := cp 64152953 3 [c0,c0,c0,c3007] rfl
def c3263 := cp 64171069 2 [c0,c0,c1,c5,c12,c21,c30] rfl
def c3264 := cp 66316183 3 [c0,c1,c3047] rfl
def c3265 := cp 66335461 2 [c0,c0,c1,c2,c7,c1697] rfl
def c3266 := cp 67570969 13 [c0,c0,c0,c1,c2822] rfl
def c3267 := cp 67672687 3 [c0,c1,c134,c1113] rfl
def c3268 := cp 68600557 2 [c0,c0,c1,c1,c93,c507] rfl
def c3269 := cp 69234479 13 [c0,c14,c14,c1147] rfl
def c3270 := cp 69335971 11 [c0,c1,c2,c4,c2140] rfl
def c3271 := cp 69941419 3 [c0,c1,c74,c1447] rfl
def c3272 := cp 70449293 2 [c0,c0,c6,c87,c331] rfl
def c3273 := cp 71951603 2 [c0,c3193] rfl
def c3274 := cp 74119063 5 [c0,c1,c12,c95,c108] rfl
def c3275 := cp 75090731 6 [c0,c2,c4,c5,c1657] rfl
def c3276 := cp 75969143 5 [c0,c3202] rfl
def c3277 := cp 76731163 2 [c0,c1,c3070] rfl
def c3278 := cp 77574001 23 [c0,c0,c0,c0,c1,c2,c2,c2,c3,c280] rfl
def c3279 := cp 79419349 10 [c0,c0,c1,c1,c2759] rfl
def c3280 := cp 79680709 2 [c0,c0,c1,c1,c2761] rfl
def c3281 := cp 81635129 3 [c0,c0,c0,c3034] rfl
def c3282 := cp 81744031 3 [c0,c1,c1,c2,c155,c167] rfl
def c3283 := cp 83414659 2 [c0,c1,c55,c1663] rfl
def c3284 := cp 83930983 5 [c0,c1,c37,c1849] rfl
def c3285 := cp 85130351 13 [c0,c2,c2,c12,c31,c65] rfl
def c3286 := cp 85530911 7 [c0,c2,c6,c2395] rfl
def c3287 := cp 86291221 10 [c0,c0,c1,c2,c27,c1057] rfl
def c3288 := cp 87404519 11 [c0,c3222] rfl
def c3289 := cp 88031819 2 [c0,c3,c68,c1219] rfl
def c3290 := cp 89048083 3 [c0,c1,c30,c32,c146] rfl
def c3291 := cp 89148029 2 [c0,c0,c425,c771] rfl
def c3292 := cp 91450453 6 [c0,c0,c1,c2994] rfl
def c3293 := cp 91504099 2 [c0,c1,c1,c3,c6,c1577] rfl
def c3294 := cp 92416039 3 [c0,c1,c4,c5,c7,c657] rfl
def c3295 := cp 93207553 5 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c1,c1442] rfl
def c3296 := cp 93561799 3 [c0,c1,c4,c4,c1991] rfl
def c3297 := cp 94381879 3 [c0,c1,c56,c1702] rfl
def c3298 := cp 97616501 2 [c0,c0,c2,c2,c2,c25,c292] rfl
def c3299 := cp 98276153 3 [c0,c0,c0,c5,c2574] rfl
def c3300 := cp 98927887 3 [c0,c1,c144,c1261] rfl
def c3301 := cp 100929701 3 [c0,c0,c2,c2,c12,c26,c51] rfl
def c3302 := cp 101520233 3 [c0,c0,c0,c4,c2618] rfl
def c3303 := cp 101542027 3 [c0,c1,c29,c2050] rfl
def c3304 := cp 102859531 2 [c0,c1,c2,c2859] rfl
def c3305 := cp 102965557 2 [c0,c0,c1,c34,c1691] rfl
def c3306 := cp 104077297 5 [c0,c0,c0,c0,c1,c1,c52,c415] rfl
def c3307 := cp 104257669 7 [c0,c0,c1,c6,c9,c1205] rfl
def c3308 := cp 105615401 3 [c0,c0,c0,c2,c2,c4,c17,c137] rfl
def c3309 := cp 106641239 11 [c0,c4,c6,c76,c129] rfl
def c3310 := cp 106703879 7 [c0,c21,c2478] rfl
def c3311 := cp 108442661 2 [c0,c0,c2,c6,c2264] rfl
def c3312 := cp 108796771 12 [c0,c1,c1,c1,c1,c2,c6,c808] rfl
def c3313 := cp 108991957 5 [c0,c0,c1,c15,c79,c80] rfl
def c3314 := cp 109828639 6 [c0,c1,c1,c24,c1736] rfl
def c3315 := cp 114633763 2 [c0,c1,c17,c2257] rfl
def c3316 := cp 114827189 14 [c0,c0,c3,c3,c2441] rfl
def c3317 := cp 114917477 2 [c0,c0,c8,c19,c20,c52] rfl
def c3318 := cp 115474043 2 [c0,c1065,c538] rfl
def c3319 := cp 116895227 2 [c0,c3,c3012] rfl
def c3320 := cp 117065321 3 [c0,c0,c0,c2,c2830] rfl
def c3321 := cp 117770089 7 [c0,c0,c0,c1,c2923] rfl
def c3322 := cp 119427149 2 [c0,c0,c3174] rfl
def c3323 := cp 119884147 2 [c0,c1,c150,c1316] rfl
def c3324 := cp 121488281 3 [c0,c0,c0,c2,c7,c2063] rfl
def c3325 := cp 125299859 2 [c0,c3261] rfl
def c3326 := cp 125981413 2 [c0,c0,c1,c60,c1523] rfl
def c3327 := cp 126610667 2 [c0,c3,c5,c2485] rfl
def c3328 := cp 127000477 2 [c0,c0,c1,c1,c2864] rfl
def c3329 := cp 128454101 2 [c0,c0,c2,c2,c2644] rfl
def c3330 := cp 129462919 3 [c0,c1,c5,c82,c503] rfl
def c3331 := cp 130799453 2 [c0,c0,c3,c129,c717] rfl
def c3332 := cp 131603903 5 [c0,c6,c2877] rfl
def c3333 := cp 132564763 2 [c0,c1,c1,c1,c1,c1,c4,c32,c41] rfl
def c3334 := cp 133495003 3 [c0,c1,c1,c360,c412] rfl
def c3335 := cp 133685549 2 [c0,c0,c3186] rfl
def c3336 := cp 134156641 7 [c0,c0,c0,c0,c0,c1,c2,c58,c168] rfl
def c3337 := cp 135001663 3 [c0,c1,c17,c2316] rfl
def c3338 := cp 135414787 2 [c0,c1,c5,c7,c1872] rfl
def c3339 := cp 137641981 2 [c0,c0,c1,c2,c3,c3,c1609] rfl
def c3340 := cp 138563573 2 [c0,c0,c3,c3,c142,c148] rfl
def c3341 := cp 139401331 2 [c0,c1,c2,c2917] rfl
def c3342 := cp 140226011 2 [c0,c2,c13,c22,c513] rfl
def c3343 := cp 140898587 2 [c0,c3272] rfl
def c3344 := cp 144268183 5 [c0,c1,c1,c1,c13,c1731] rfl
def c3345 := cp 144902557 5 [c0,c0,c1,c1,c10,c1995] rfl
def c3346 := cp 147448537 7 [c0,c0,c0,c1,c24,c1740] rfl
def c3347 := cp 147576101 2 [c0,c0,c2,c2,c3,c2142] rfl
def c3348 := cp 148060043 2 [c0,c5,c68,c1168] rfl
def c3349 := cp 148240747 2 [c0,c1,c1,c1,c87,c686] rfl
def c3350 := cp 151806607 3 [c0,c1,c3,c3,c2400] rfl
def c3351 := cp 153287977 5 [c0,c0,c0,c1,c345,c380] rfl
def c3352 := cp 153861803 2 [c0,c392,c1400] rfl
def c3353 := cp 154617289 11 [c0,c0,c0,c1,c3,c7,c16,c141] rfl
def c3354 := cp 158392957 5 [c0,c0,c1,c27,c59,c84] rfl
def c3355 := cp 161513563 3 [c0,c1,c3,c16,c1744] rfl
def c3356 := cp 162247741 2 [c0,c0,c1,c2,c2812] rfl
def c3357 := cp 163270259 2 [c0,c3281] rfl
def c3358 := cp 163755901 2 [c0,c0,c1,c1,c2,c2,c3,c4,c6,c33] rfl
def c3359 := cp 167335019 2 [c0,c868,c869] rfl
def c3360 := cp 168472453 5 [c0,c0,c1,c13,c2270] rfl
def c3361 := cp 168476699 2 [c0,c5,c6,c2325] rfl
def c3362 := cp 169508231 7 [c0,c2,c3103] rfl
def c3363 := cp 174115321 17 [c0,c0,c0,c1,c2,c26,c1084] rfl
def c3364 := cp 177136199 7 [c0,c579,c1239] rfl
def c3365 := cp 177603721 17 [c0,c0,c0,c1,c2,c3,c2144] rfl
def c3366 := cp 187044511 3 [c0,c1,c2,c8,c2213] rfl
def c3367 := cp 188902811 2 [c0,c2,c6,c9,c1531] rfl
def c3368 := cp 192563783 5 [c0,c23,c50,c578] rfl
def c3369 := cp 196401581 2 [c0,c0,c2,c86,c1297] rfl
def c3370 := cp 197394403 3 [c0,c1,c51,c2020] rfl
def c3371 := cp 197543659 10 [c0,c1,c5,c12,c47,c58] rfl
def c3372 := cp 198897233 3 [c0,c0,c0,c0,c12,c14,c720] rfl
def c3373 := cp 199520047 5 [c0,c1,c1,c4,c4,c25,c154] rfl
def c3374 := cp 201891103 6 [c0,c1,c3,c8,c2136] rfl
def c3375 := cp 204092887 3 [c0,c1,c3189] rfl
def c3376 := cp 207346109 2 [c0,c0,c3240] rfl
def c3377 := cp 207516299 2 [c0,c4,c3024] rfl
def c3378 := cp 208253093 2 [c0,c0,c3242] rfl
def c3379 := cp 213157201 7 [c0,c0,c0,c0,c1,c2,c2,c7,c882] rfl
def c3380 := cp 213407759 11 [c0,c3310] rfl
def c3381 := cp 214929977 3 [c0,c0,c0,c7,c154,c244] rfl
def c3382 := cp 215740219 7 [c0,c1,c3192] rfl
def c3383 := cp 219150511 3 [c0,c1,c2,c78,c1221] rfl
def c3384 := cp 225345049 7 [c0,c0,c0,c1,c26,c1871] rfl
def c3385 := cp 225937321 17 [c0,c0,c0,c1,c2,c3,c2212] rfl
def c3386 := cp 234847819 3 [c0,c1,c1,c3073] rfl
def c3387 := cp 235201721 3 [c0,c0,c0,c2,c5,c24,c582] rfl
def c3388 := cp 235555253 2 [c0,c0,c3251] rfl
def c3389 := cp 239530157 2 [c0,c0,c11,c73,c551] rfl
def c3390 := cp 245709151 3 [c0,c1,c2,c2,c2698] rfl
def c3391 := cp 246629627 2 [c0,c21,c154,c265] rfl
def c3392 := cp 250670033 3 [c0,c0,c0,c0,c6,c2565] rfl
def c3393 := cp 254138947 3 [c0,c1,c7,c7,c1952] rfl
def c3394 := cp 254793589 2 [c0,c0,c1,c3,c10,c1898] rfl
def c3395 := cp 259274891 6 [c0,c2,c3,c2869] rfl
def c3396 := cp 261790213 5 [c0,c0,c1,c3131] rfl
def c3397 := cp 263960693 2 [c0,c0,c7,c70,c901] rfl
def c3398 := cp 267371099 2 [c0,c3335] rfl
def c3399 := cp 270521701 2 [c0,c0,c1,c2,c2,c2559] rfl
def c3400 := cp 271389491 2 [c0,c2,c21,c2291] rfl
def c3401 := cp 273698717 2 [c0,c0,c30,c2412] rfl
def c3402 := cp 274223891 6 [c0,c2,c3163] rfl
def c3403 := cp 275052581 13 [c0,c0,c2,c4,c19,c1204] rfl
def c3404 := cp 276236011 10 [c0,c1,c1,c2,c25,c1444] rfl
def c3405 := cp 286624931 2 [c0,c2,c6,c2703] rfl
def c3406 := cp 293056661 3 [c0,c0,c2,c5,c18,c1184] rfl
def c3407 := cp 294628931 6 [c0,c2,c3172] rfl
def c3408 := cp 305201791 11 [c0,c1,c1,c1,c2,c22,c1062] rfl
def c3409 := cp 307153409 3 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c8,c1367] rfl
def c3410 := cp 307723607 5 [c0,c3352] rfl
def c3411 := cp 313728031 3 [c0,c1,c1,c2,c3,c4,c6,c376] rfl
def c3412 := cp 314849189 2 [c0,c0,c29,c2486] rfl
def c3413 := cp 316912693 5 [c0,c0,c1,c3159] rfl
def c3414 := cp 317040799 3 [c0,c1,c26,c71,c224] rfl
def c3415 := cp 317572001 3 [c0,c0,c0,c0,c0,c2,c2,c2,c1820] rfl
def c3416 := cp 321890831 11 [c0,c2,c38,c2109] rfl
def c3417 := cp 328419977 3 [c0,c0,c0,c3210] rfl
def c3418 := cp 329990191 11 [c0,c1,c2,c15,c2134] rfl
def c3419 := cp 336542779 2 [c0,c1,c1,c4,c5,c6,c799] rfl
def c3420 := cp 336953399 17 [c0,c3361] rfl
def c3421 := cp 345999103 7 [c0,c1,c3249] rfl
def c3422 := cp 355703209 19 [c0,c0,c0,c1,c3,c12,c29,c87] rfl
def c3423 := cp 355938281 3 [c0,c0,c0,c2,c10,c2230] rfl
def c3424 := cp 357513389 2 [c0,c0,c11,c2784] rfl
def c3425 := cp 360273553 7 [c0,c0,c0,c0,c1,c36,c1618] rfl
def c3426 := cp 368931371 2 [c0,c2,c31,c2222] rfl
def c3427 := cp 373252007 5 [c0,c169,c2095] rfl
def c3428 := cp 375663427 2 [c0,c1,c3260] rfl
def c3429 := cp 379891703 5 [c0,c1215,c933] rfl
def c3430 := cp 385271167 5 [c0,c1,c3,c25,c1868] rfl
def c3431 := cp 386145931 3 [c0,c1,c2,c7,c53,c383] rfl
def c3432 := cp 407171099 2 [c0,c319,c1886] rfl
def c3433 := cp 413965081 7 [c0,c0,c0,c1,c1,c1,c1,c1,c2,c1575] rfl
def c3434 := cp 419992337 3 [c0,c0,c0,c0,c3157] rfl
def c3435 := cp 422793649 7 [c0,c0,c0,c0,c1,c1,c1,c2579] rfl
def c3436 := cp 436127603 2 [c0,c212,c2073] rfl
def c3437 := cp 443252731 2 [c0,c1,c2,c6,c67,c368] rfl
def c3438 := cp 459963967 6 [c0,c1,c3,c4,c2584] rfl
def c3439 := cp 460031113 5 [c0,c0,c0,c1,c1,c14,c18,c305] rfl
def c3440 := cp 465453511 15 [c0,c1,c2,c3092] rfl
def c3441 := cp 469956059 6 [c0,c4,c5,c6,c37,c107] rfl
def c3442 := cp 470403443 2 [c0,c3387] rfl
def c3443 := cp 488584973 2 [c0,c0,c47,c2415] rfl
def c3444 := cp 492308897 3 [c0,c0,c0,c0,c0,c30,c1962] rfl
def c3445 := cp 493572593 3 [c0,c0,c0,c0,c3178] rfl
def c3446 := cp 496665413 2 [c0,c0,c278,c1763] rfl
def c3447 := cp 501087049 13 [c0,c0,c0,c1,c3,c4,c77,c123] rfl
def c3448 := cp 505390421 2 [c0,c0,c2,c3150] rfl
def c3449 := cp 513185467 11 [c0,c1,c3286] rfl
def c3450 := cp 531973907 2 [c0,c35,c2714] rfl
def c3451 := cp 547299601 17 [c0,c0,c0,c0,c1,c2,c2,c9,c1149] rfl
def c3452 := cp 550105163 2 [c0,c3403] rfl
def c3453 := cp 557213099 6 [c0,c5,c436,c735] rfl
def c3454 := cp 561414043 3 [c0,c1,c1,c3,c2905] rfl
def c3455 := cp 564228277 2 [c0,c0,c1,c3230] rfl
def c3456 := cp 591254371 13 [c0,c1,c1,c1,c2,c3,c62,c170] rfl
def c3457 := cp 591379507 5 [c0,c1,c1,c17,c2411] rfl
def c3458 := cp 605905577 3 [c0,c0,c0,c14,c2694] rfl
def c3459 := cp 613151909 2 [c0,c0,c3351] rfl
def c3460 := cp 626142463 5 [c0,c1,c4,c20,c1996] rfl
def c3461 := cp 627110609 3 [c0,c0,c0,c0,c186,c1505] rfl
def c3462 := cp 627448873 5 [c0,c0,c0,c1,c9,c14,c1244] rfl
def c3463 := cp 639820043 2 [c0,c172,c2255] rfl
def c3464 := cp 649861637 2 [c0,c0,c7,c11,c16,c511] rfl
def c3465 := cp 666928721 3 [c0,c0,c0,c0,c2,c18,c1977] rfl
def c3466 := cp 668122487 5 [c0,c146,c2331] rfl
def c3467 := cp 697942657 15 [c0,c0,c0,c0,c0,c0,c0,c1,c1,c1,c1,c1,c7,c193] rfl
def c3468 := cp 718591931 10 [c0,c2,c3,c14,c2151] rfl
def c3469 := cp 743234813 2 [c0,c0,c28,c95,c456] rfl
def c3470 := cp 754650311 14 [c0,c2,c71,c2141] rfl
def c3471 := cp 757538489 3 [c0,c0,c0,c3,c8,c2444] rfl
def c3472 := cp 776006087 5 [c0,c32,c72,c800] rfl
def c3473 := cp 799169971 2 [c0,c1,c2,c18,c2333] rfl
def c3474 := cp 817078583 5 [c0,c6,c705,c505] rfl
def c3475 := cp 818704981 6 [c0,c0,c1,c1,c2,c233,c423] rfl
def c3476 := cp 845391523 2 [c0,c1,c3343] rfl
def c3477 := cp 858687229 2 [c0,c0,c1,c1,c3,c10,c1930] rfl
def c3478 := cp 877510819 3 [c0,c1,c1,c30,c56,c223] rfl
def c3479 := cp 896235763 2 [c0,c1,c14,c2844] rfl
def c3480 := cp 913005551 23 [c0,c2,c2,c9,c14,c1055] rfl
def c3481 := cp 918712321 26 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c0,c1,c2,c7,c137] rfl
def c3482 := cp 920620693 2 [c0,c0,c1,c1,c100,c1607] rfl
def c3483 := cp 921606853 7 [c0,c0,c1,c512,c1252] rfl
def c3484 := cp 930404311 6 [c0,c1,c2,c4,c2823] rfl
def c3485 := cp 939912119 11 [c0,c3441] rfl
def c3486 := cp 950634557 2 [c0,c0,c205,c2099] rfl
def c3487 := cp 956534627 5 [c0,c8,c8,c2560] rfl
def c3488 := cp 991793947 2 [c0,c1,c4,c5,c2620] rfl
def c3489 := cp 998173237 2 [c0,c0,c1,c18,c2638] rfl
def c3490 := cp 1002162803 2 [c0,c9,c3105] rfl
def c3491 := cp 1007171797 2 [c0,c0,c1,c3284] rfl
def c3492 := cp 1036363849 7 [c0,c0,c0,c1,c5,c2850] rfl
def c3493 := cp 1042114669 6 [c0,c0,c1,c3,c3063] rfl
def c3494 := cp 1075764037 2 [c0,c0,c1,c17,c2676] rfl
def c3495 := cp 1076649601 7 [c0,c0,c0,c0,c0,c0,c0,c1,c2,c2,c5,c842] rfl
def c3496 := cp 1106086483 2 [c0,c1,c1,c1,c7,c23,c1007] rfl
def c3497 := cp 1107826333 6 [c0,c0,c1,c9,c2845] rfl
def c3498 := cp 1116486887 5 [c0,c10,c3110] rfl
def c3499 := cp 1175634379 2 [c0,c1,c1,c1,c26,c2143] rfl
def c3500 := cp 1231781857 5 [c0,c0,c0,c0,c0,c1,c7,c2477] rfl
def c3501 := cp 1278943207 6 [c0,c1,c3379] rfl
def c3502 := cp 1315462721 6 [c0,c0,c0,c0,c0,c0,c2,c4,c5,c6,c7,c23] rfl
def c3503 := cp 1347682481 6 [c0,c0,c0,c0,c2,c6,c86,c324] rfl
def c3504 := cp 1364036761 22 [c0,c0,c0,c1,c1,c1,c1,c1,c2,c2027] rfl
def c3505 := cp 1365569717 3 [c0,c0,c3,c10,c2683] rfl
def c3506 := cp 1377459827 2 [c0,c186,c2455] rfl
def c3507 := cp 1427295601 19 [c0,c0,c0,c0,c1,c1,c1,c2,c2,c2002] rfl
def c3508 := cp 1430035601 19 [c0,c0,c0,c0,c2,c2,c3,c3,c3,c3,c235] rfl
def c3509 := cp 1437183863 5 [c0,c3468] rfl
def c3510 := cp 1439756051 2 [c0,c2,c2,c164,c1432] rfl
def c3511 := cp 1448603011 2 [c0,c1,c1,c2,c3094] rfl
def c3512 := cp 1453608439 15 [c0,c1,c24,c2792] rfl
def c3513 := cp 1457859373 2 [c0,c0,c1,c3324] rfl
def c3514 := cp 1469663171 7 [c0,c2,c66,c2361] rfl
def c3515 := cp 1486469627 2 [c0,c3469] rfl
def c3516 := cp 1531192997 2 [c0,c0,c72,c2594] rfl
def c3517 := cp 1540542559 3 [c0,c1,c27,c2783] rfl
def c3518 := cp 1550217077 2 [c0,c0,c52,c2691] rfl
def c3519 := cp 1600763009 3 [c0,c0,c0,c0,c0,c0,c0,c5,c76,c358] rfl
def c3520 := cp 1641195071 37 [c0,c2,c74,c2355] rfl
def c3521 := cp 1657078457 3 [c0,c0,c0,c4,c436,c679] rfl
def c3522 := cp 1671594019 7 [c0,c1,c16,c27,c1585] rfl
def c3523 := cp 1738245527 5 [c0,c39,c2929] rfl
def c3524 := cp 1765032649 23 [c0,c0,c0,c1,c461,c1285] rfl
def c3525 := cp 1768540051 2 [c0,c1,c1,c2,c2,c69,c964] rfl
def c3526 := cp 1782940121 3 [c0,c0,c0,c2,c5,c55,c1043] rfl
def c3527 := cp 1820142811 2 [c0,c1,c1,c2,c7,c2600] rfl
def c3528 := cp 1867728197 2 [c0,c0,c7,c3148] rfl
def c3529 := cp 1868310137 3 [c0,c0,c0,c3,c4,c2836] rfl
def c3530 := cp 1879824239 13 [c0,c3485] rfl
def c3531 := cp 2028042407 5 [c0,c5,c7,c7,c2148] rfl
def c3532 := cp 2066808067 2 [c0,c1,c22,c234,c395] rfl
def c3533 := cp 2076648953 3 [c0,c0,c0,c3,c3199] rfl
def c3534 := cp 2079353443 2 [c0,c1,c18,c2937] rfl
def c3535 := cp 2096801827 2 [c0,c1,c3,c3,c16,c28,c185] rfl
def c3536 := cp 2151154277 2 [c0,c0,c379,c2123] rfl
def c3537 := cp 2211468041 3 [c0,c0,c0,c2,c120,c1837] rfl
def c3538 := cp 2243034877 2 [c0,c0,c1,c6,c3045] rfl
def c3539 := cp 2264537203 3 [c0,c1,c159,c2337] rfl
def c3540 := cp 2269656607 7 [c0,c1,c3,c8,c2776] rfl
def c3541 := cp 2303258093 2 [c0,c0,c34,c176,c488] rfl
def c3542 := cp 2341551617 3 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c8,c2120] rfl
def c3543 := cp 2398640183 5 [c0,c47,c56,c1263] rfl
def c3544 := cp 2437703311 3 [c0,c1,c2,c3,c3055] rfl
def c3545 := cp 2468246819 2 [c0,c48,c2945] rfl
def c3546 := cp 2471118119 7 [c0,c3,c3,c3,c174,c465] rfl
def c3547 := cp 2502321839 17 [c0,c604,c2192] rfl
def c3548 := cp 2532358691 6 [c0,c2,c10,c32,c1713] rfl
def c3549 := cp 2540234441 3 [c0,c0,c0,c2,c23,c73,c290] rfl
def c3550 := cp 2599422949 2 [c0,c0,c1,c1,c1,c15,c26,c557] rfl
def c3551 := cp 2646496049 3 [c0,c0,c0,c0,c3,c67,c1776] rfl
def c3552 := cp 2648263721 3 [c0,c0,c0,c2,c15,c48,c644] rfl
def c3553 := cp 2693920417 7 [c0,c0,c0,c0,c0,c1,c4,c12,c13,c227] rfl
def c3554 := cp 2721213791 7 [c0,c2,c10,c196,c775] rfl
def c3555 := cp 2790981551 13 [c0,c2,c2,c3,c3004] rfl
def c3556 := cp 2902845527 7 [c0,c3,c3376] rfl
def c3557 := cp 2903118487 3 [c0,c1,c9,c115,c1366] rfl
def c3558 := cp 2934326651 2 [c0,c2,c2,c6,c16,c1703] rfl
def c3559 := cp 2960768141 2 [c0,c0,c2,c4,c223,c888] rfl
def c3560 := cp 3019117603 2 [c0,c1,c1140,c1477] rfl
def c3561 := cp 3022358891 2 [c0,c2,c152,c2289] rfl
def c3562 := cp 3023877443 2 [c0,c48,c2982] rfl
def c3563 := cp 3048362953 7 [c0,c0,c0,c1,c912,c1023] rfl
def c3564 := cp 3055735519 3 [c0,c1,c4,c8,c2743] rfl
def c3565 := cp 3113350283 2 [c0,c3,c20,c2839] rfl
def c3566 := cp 3290406773 2 [c0,c0,c8,c29,c2261] rfl
def c3567 := cp 3314086207 3 [c0,c1,c128,c2511] rfl
def c3568 := cp 3316327643 2 [c0,c36,c319,c598] rfl
def c3569 := cp 3368674951 6 [c0,c1,c2,c2,c6,c55,c608] rfl
def c3570 := cp 3434241523 3 [c0,c1,c50,c2789] rfl
def c3571 := cp 3467776649 3 [c0,c0,c0,c3,c3,c3,c2642] rfl
def c3572 := cp 3484034131 2 [c0,c1,c2,c631,c1300] rfl
def c3573 := cp 3525429053 2 [c0,c0,c8,c3204] rfl
def c3574 := cp 3529348127 7 [c0,c17,c315,c1063] rfl
def c3575 := cp 3537130643 2 [c0,c15,c3184] rfl
def c3576 := cp 3569450303 5 [c0,c4,c3356] rfl
def c3577 := cp 3581073883 2 [c0,c1,c1,c1,c3264] rfl
def c3578 := cp 3649191289 19 [c0,c0,c0,c1,c10,c17,c1824] rfl
def c3579 := cp 3769791491 2 [c0,c2,c9,c461,c496] rfl
def c3580 := cp 3801498761 3 [c0,c0,c0,c2,c93,c2111] rfl
def c3581 := cp 3851857447 3 [c0,c1,c10,c3126] rfl
def c3582 := cp 3874917043 2 [c0,c1,c1,c1,c1,c8,c32,c795] rfl
def c3583 := cp 3937593911 22 [c0,c2,c1468,c1013] rfl
def c3584 := cp 3981168881 11 [c0,c0,c0,c0,c2,c5,c12,c20,c206] rfl
def c3585 := cp 4153894103 5 [c0,c21,c3158] rfl
def c3586 := cp 4166254123 2 [c0,c1,c53,c83,c719] rfl
def c3587 := cp 4237240541 2 [c0,c0,c2,c5,c7,c2542] rfl
def c3588 := cp 4442018627 2 [c0,c7,c3319] rfl
def c3589 := cp 4477987859 2 [c0,c2404,c546] rfl
def c3590 := cp 4478169103 3 [c0,c1,c4,c4,c2967] rfl
def c3591 := cp 4523984183 5 [c0,c16,c16,c27,c693] rfl
def c3592 := cp 4607839669 2 [c0,c0,c1,c446,c1946] rfl
def c3593 := cp 4708244053 2 [c0,c0,c1,c1,c44,c2473] rfl
def c3594 := cp 4942236239 13 [c0,c3546] rfl
def c3595 := cp 4980623279 7 [c0,c59,c200,c769] rfl
def c3596 := cp 4997023849 7 [c0,c0,c0,c1,c1,c730,c928] rfl
def c3597 := cp 5004651467 2 [c0,c8,c3312] rfl
def c3598 := cp 5019310013 2 [c0,c0,c84,c240,c282] rfl
def c3599 := cp 5050155811 3 [c0,c1,c2,c3,c134,c1462] rfl
def c3600 := cp 5069539249 21 [c0,c0,c0,c0,c1,c3308] rfl
def c3601 := cp 5075838797 2 [c0,c0,c3,c9,c18,c21,c193] rfl
def c3602 := cp 5116245601 7 [c0,c0,c0,c0,c0,c1,c2,c2,c24,c1299] rfl
def c3603 := cp 5145147083 2 [c0,c105,c2906] rfl
def c3604 := cp 5184980819 2 [c0,c9,c29,c2523] rfl
def c3605 := cp 5363255143 5 [c0,c1,c1,c3,c414,c1091] rfl
def c3606 := cp 5426584343 5 [c0,c9,c3296] rfl
def c3607 := cp 5440726547 2 [c0,c6,c660,c1404] rfl
def c3608 := cp 5721449551 3 [c0,c1,c2,c2,c12,c23,c927] rfl
def c3609 := cp 5846886329 3 [c0,c0,c0,c23,c3010] rfl
def c3610 := cp 5879892719 7 [c0,c3,c3434] rfl
def c3611 := cp 6126236717 2 [c0,c0,c15,c3169] rfl
def c3612 := cp 6239119283 2 [c0,c4,c27,c2804] rfl
def c3613 := cp 6509370167 5 [c0,c5,c12,c2965] rfl
def c3614 := cp 7380018367 5 [c0,c1,c3,c20,c21,c1446] rfl
def c3615 := cp 7475206339 2 [c0,c1,c1,c1,c1,c1,c330,c743] rfl
def c3616 := cp 7524459079 7 [c0,c1,c7,c14,c15,c1377] rfl
def c3617 := cp 7537820387 2 [c0,c17,c3258] rfl
def c3618 := cp 7679895337 5 [c0,c0,c0,c1,c1,c1,c444,c948] rfl
def c3619 := cp 7964120881 11 [c0,c0,c0,c0,c1,c1,c1,c1,c1,c1,c2,c2018] rfl
def c3620 := cp 8192785801 11 [c0,c0,c0,c1,c2,c2,c3080] rfl
def c3621 := cp 8247539359 6 [c0,c1,c1,c6,c64,c1850] rfl
def c3622 := cp 8305225361 6 [c0,c0,c0,c0,c2,c24,c123,c245] rfl
def c3623 := cp 8356060117 5 [c0,c0,c1,c1,c1,c1,c6,c9,c1656] rfl
def c3624 := cp 8399080477 2 [c0,c0,c1,c1,c8,c3033] rfl
def c3625 := cp 8494369111 6 [c0,c1,c1,c2,c3297] rfl
def c3626 := cp 8520656143 3 [c0,c1,c13,c3183] rfl
def c3627 := cp 8543316149 2 [c0,c0,c14,c141,c1678] rfl
def c3628 := cp 8762244857 3 [c0,c0,c0,c6,c370,c1349] rfl
def c3629 := cp 8894967089 3 [c0,c0,c0,c0,c3,c3279] rfl
def c3630 := cp 9168681547 3 [c0,c1,c1,c1,c43,c2552] rfl
def c3631 := cp 9274781489 6 [c0,c0,c0,c0,c3,c24,c2541] rfl
def c3632 := cp 9451432433 3 [c0,c0,c0,c0,c5,c3226] rfl
def c3633 := cp 9478635037 6 [c0,c0,c1,c5,c9,c2749] rfl
def c3634 := cp 9611537917 5 [c0,c0,c1,c15,c3090] rfl
def c3635 := cp 9625811737 7 [c0,c0,c0,c1,c10,c12,c2260] rfl
def c3636 := cp 10038620027 2 [c0,c3598] rfl
def c3637 := cp 10331397023 5 [c0,c7,c825,c1479] rfl
def c3638 := cp 10421146691 6 [c0,c2,c3493] rfl
def c3639 := cp 10503322579 2 [c0,c1,c1,c3,c3,c3056] rfl
def c3640 := cp 10613837537 3 [c0,c0,c0,c0,c0,c10,c10,c2293] rfl
def c3641 := cp 11136424619 2 [c0,c4,c9,c17,c17,c584] rfl
def c3642 := cp 11817877453 2 [c0,c0,c1,c98,c2730] rfl
def c3643 := cp 11837387503 3 [c0,c1,c1,c15,c43,c51,c56] rfl
def c3644 := cp 11877733949 2 [c0,c0,c7,c10,c12,c1970] rfl
def c3645 := cp 12447413569 11 [c0,c0,c0,c0,c0,c0,c1,c1,c3129] rfl
def c3646 := cp 12467287303 5 [c0,c1,c13,c3233] rfl
def c3647 := cp 13243856453 2 [c0,c0,c15,c3259] rfl
def c3648 := cp 13249266629 2 [c0,c0,c5,c3394] rfl
def c3649 := cp 13277620283 2 [c0,c96,c421,c547] rfl
def c3650 := cp 13426045109 2 [c0,c0,c3,c11,c3071] rfl
def c3651 := cp 13772150071 3 [c0,c1,c2,c3,c20,c122,c215] rfl
def c3652 := cp 14297866477 2 [c0,c0,c1,c388,c2358] rfl
def c3653 := cp 14578920971 2 [c0,c2,c7,c3277] rfl
def c3654 := cp 14718395243 2 [c0,c11,c3372] rfl
def c3655 := cp 14841837191 11 [c0,c2,c14,c436,c902] rfl
def c3656 := cp 15030260417 3 [c0,c0,c0,c0,c0,c0,c3386] rfl
def c3657 := cp 16253835809 3 [c0,c0,c0,c0,c0,c3,c40,c2342] rfl
def c3658 := cp 16425031367 5 [c0,c565,c2722] rfl
def c3659 := cp 16607252539 13 [c0,c1,c1,c46,c2902] rfl
def c3660 := cp 16951413527 5 [c0,c37,c281,c1402] rfl
def c3661 := cp 17261469683 2 [c0,c720,c2652] rfl
def c3662 := cp 17581501919 7 [c0,c61,c128,c1559] rfl
def c3663 := cp 17655539963 2 [c0,c42,c3229] rfl
def c3664 := cp 18283618589 2 [c0,c0,c10,c3346] rfl
def c3665 := cp 19223372257 5 [c0,c0,c0,c0,c0,c1,c4,c306,c859] rfl
def c3666 := cp 19242760447 3 [c0,c1,c1,c3,c5,c43,c1721] rfl
def c3667 := cp 19988095397 2 [c0,c0,c3596] rfl
def c3668 := cp 20050582033 5 [c0,c0,c0,c0,c1,c1,c5,c82,c1350] rfl
def c3669 := cp 22077277591 3 [c0,c1,c2,c21,c3023] rfl
def c3670 := cp 22390289291 2 [c0,c2,c60,c3001] rfl
def c3671 := cp 22654139203 2 [c0,c1,c1,c8,c20,c80,c275] rfl
def c3672 := cp 23017612363 2 [c0,c1,c23,c3216] rfl
def c3673 := cp 23044756253 2 [c0,c0,c3,c3,c7,c8,c13,c707] rfl
def c3674 := cp 24701592919 6 [c0,c1,c10,c31,c2585] rfl
def c3675 := cp 25022395399 7 [c0,c1,c3,c4,c5,c2893] rfl
def c3676 := cp 25214120989 2 [c0,c0,c1,c3,c18,c173,c550] rfl
def c3677 := cp 25474593559 3 [c0,c1,c7,c557,c1643] rfl
def c3678 := cp 26103079999 3 [c0,c1,c1,c6,c74,c2160] rfl
def c3679 := cp 26782300499 2 [c0,c21,c3362] rfl
def c3680 := cp 27452769167 5 [c0,c1423,c2381] rfl
def c3681 := cp 28770118957 5 [c0,c0,c1,c1,c3473] rfl
def c3682 := cp 29473379317 2 [c0,c0,c1,c1,c3475] rfl
def c3683 := cp 29575195369 17 [c0,c0,c0,c1,c86,c2813] rfl
def c3684 := cp 29988395747 2 [c0,c16,c3393] rfl
def c3685 := cp 30027862087 3 [c0,c1,c7,c703,c1573] rfl
def c3686 := cp 30045485237 2 [c0,c0,c5,c41,c2846] rfl
def c3687 := cp 30635111099 2 [c0,c19,c3382] rfl
def c3688 := cp 32507671619 2 [c0,c3657] rfl
def c3689 := cp 33116550373 5 [c0,c0,c1,c1,c98,c2713] rfl
def c3690 := cp 33613718569 13 [c0,c0,c0,c1,c29,c80,c1434] rfl
def c3691 := cp 33709296013 5 [c0,c0,c1,c3,c445,c1965] rfl
def c3692 := cp 34195543649 3 [c0,c0,c0,c0,c0,c3,c273,c1848] rfl
def c3693 := cp 34691897131 2 [c0,c1,c2,c4,c25,c2593] rfl
def c3694 := cp 35675787239 7 [c0,c3,c5,c23,c61,c788] rfl
def c3695 := cp 35786219839 6 [c0,c1,c2442,c916] rfl
def c3696 := cp 36221944711 3 [c0,c1,c2,c3,c6,c43,c1660] rfl
def c3697 := cp 37000697933 2 [c0,c0,c4,c4,c4,c2988] rfl
def c3698 := cp 37183077839 13 [c0,c238,c3060] rfl
def c3699 := cp 38153912921 3 [c0,c0,c0,c2,c7,c35,c2276] rfl
def c3700 := cp 38417733241 7 [c0,c0,c0,c1,c2,c7,c3102] rfl
def c3701 := cp 40758957067 2 [c0,c1,c112,c3046] rfl
def c3702 := cp 41105312321 3 [c0,c0,c0,c0,c0,c0,c2,c3329] rfl
def c3703 := cp 43102726673 3 [c0,c0,c0,c0,c3553] rfl
def c3704 := cp 43346979409 11 [c0,c0,c0,c0,c1,c11,c15,c84,c175] rfl
def c3705 := cp 44018451959 22 [c0,c5,c283,c2561] rfl
def c3706 := cp 44577671689 7 [c0,c0,c0,c1,c1,c4,c40,c2258] rfl
def c3707 := cp 44853507229 2 [c0,c0,c1,c834,c2363] rfl
def c3708 := cp 44896538143 3 [c0,c1,c1,c1,c17,c73,c1519] rfl
def c3709 := cp 45107949241 7 [c0,c0,c0,c1,c1,c2,c3325] rfl
def c3710 := cp 46118418583 3 [c0,c1,c8,c10,c3042] rfl
def c3711 := cp 47135315393 3 [c0,c0,c0,c0,c0,c0,c4,c222,c1610] rfl
def c3712 := cp 49927692389 3 [c0,c0,c3,c25,c137,c1313] rfl
def c3713 := cp 52046963923 2 [c0,c1,c53,c152,c1540] rfl
def c3714 := cp 54187450217 3 [c0,c0,c0,c7,c17,c2957] rfl
def c3715 := cp 54402460039 3 [c0,c1,c1,c3561] rfl
def c3716 := cp 54729960101 2 [c0,c0,c2,c2,c3451] rfl
def c3717 := cp 54947864369 3 [c0,c0,c0,c0,c3570] rfl
def c3718 := cp 55012089283 3 [c0,c1,c3630] rfl
def c3719 := cp 57150626191 7 [c0,c1,c2,c3,c3,c13,c14,c1246] rfl
def c3720 := cp 59104651171 2 [c0,c1,c2,c44,c211,c798] rfl
def c3721 := cp 59455179391 3 [c0,c1,c2,c29,c115,c1390] rfl
def c3722 := cp 60055817623 3 [c0,c1,c11,c3399] rfl
def c3723 := cp 60079457657 3 [c0,c0,c0,c21,c689,c1150] rfl
def c3724 := cp 61712054861 2 [c0,c0,c2,c8,c3336] rfl
def c3725 := cp 63224987729 3 [c0,c0,c0,c0,c3,c3,c35,c44,c385] rfl
def c3726 := cp 65238761101 13 [c0,c0,c1,c2,c2,c124,c2259] rfl
def c3727 := cp 65639614679 7 [c0,c4,c7,c16,c2805] rfl
def c3728 := cp 66477511747 2 [c0,c1,c1,c179,c2861] rfl
def c3729 := cp 69582837353 3 [c0,c0,c0,c3,c264,c2495] rfl
def c3730 := cp 73243964309 2 [c0,c0,c90,c92,c1825] rfl
def c3731 := cp 74317988573 2 [c0,c0,c67,c3246] rfl
def c3732 := cp 74930442439 15 [c0,c1,c381,c2916] rfl
def c3733 := cp 76092151711 3 [c0,c1,c2,c7,c3334] rfl
def c3734 := cp 77285807161 7 [c0,c0,c0,c1,c2,c1388,c1330] rfl
def c3735 := cp 78983898209 3 [c0,c0,c0,c0,c0,c3545] rfl
def c3736 := cp 79729520131 17 [c0,c1,c1,c1,c2,c5,c33,c2069] rfl
def c3737 := cp 85206561431 17 [c0,c2,c3626] rfl
def c3738 := cp 85841267261 2 [c0,c0,c2,c3,c3459] rfl
def c3739 := cp 87473525827 2 [c0,c1,c3653] rfl
def c3740 := cp 93882185471 7 [c0,c2,c15,c3364] rfl
def c3741 := cp 94026272999 7 [c0,c3,c8,c25,c55,c953] rfl
def c3742 := cp 94425393989 2 [c0,c0,c60,c3283] rfl
def c3743 := cp 95569450573 2 [c0,c0,c1,c3619] rfl
def c3744 := cp 101708481163 2 [c0,c1,c3660] rfl
def c3745 := cp 103219967537 3 [c0,c0,c0,c0,c3,c3483] rfl
def c3746 := cp 104983592243 2 [c0,c6,c131,c2891] rfl
def c3747 := cp 105945316931 2 [c0,c2,c26,c3304] rfl
def c3748 := cp 106431873451 3 [c0,c1,c2,c2,c3,c3,c7,c120,c190] rfl
def c3749 := cp 108803020423 3 [c0,c1,c1902,c2091] rfl
def c3750 := cp 109530678923 5 [c0,c3,c3,c22,c3076] rfl
def c3751 := cp 113358756347 2 [c0,c4,c4,c6,c7,c2672] rfl
def c3752 := cp 120012206731 2 [c0,c1,c2,c5,c3410] rfl
def c3753 := cp 120418868389 2 [c0,c0,c1,c3,c5,c9,c2874] rfl
def c3754 := cp 129218570423 5 [c0,c8,c35,c3114] rfl
def c3755 := cp 133519180117 2 [c0,c0,c1,c3,c13,c21,c21,c681] rfl
def c3756 := cp 133962877427 2 [c0,c3,c3,c750,c2116] rfl
def c3757 := cp 138238116067 2 [c0,c1,c1,c3618] rfl
def c3758 := cp 141658751579 2 [c0,c1191,c2890] rfl
def c3759 := cp 148279187443 5 [c0,c1,c38,c158,c2059] rfl
def c3760 := cp 148679343157 2 [c0,c0,c1,c38,c343,c1459] rfl
def c3761 := cp 154698984103 3 [c0,c1,c5,c1424,c1762] rfl
def c3762 := cp 160080297803 2 [c0,c6,c3593] rfl
def c3763 := cp 162823737409 13 [c0,c0,c0,c0,c0,c0,c1,c22,c153,c980] rfl
def c3764 := cp 165538099739 2 [c0,c4,c3616] rfl
def c3765 := cp 175802651657 3 [c0,c0,c0,c630,c2892] rfl
def c3766 := cp 178095395089 7 [c0,c0,c0,c0,c1,c1,c1,c5,c3179] rfl
def c3767 := cp 188075490079 3 [c0,c1,c3,c3589] rfl
def c3768 := cp 192523975073 3 [c0,c0,c0,c0,c0,c4,c4,c4,c5,c2296] rfl
def c3769 := cp 194108622041 6 [c0,c0,c0,c2,c9,c3359] rfl
def c3770 := cp 202405071623 5 [c0,c5,c20,c3309] rfl
def c3771 := cp 209967184487 5 [c0,c3746] rfl
def c3772 := cp 212159251067 2 [c0,c3,c3,c771,c2240] rfl
def c3773 := cp 213652356623 5 [c0,c180,c3299] rfl
def c3774 := cp 230637691223 5 [c0,c12,c372,c2604] rfl
def c3775 := cp 243915316019 2 [c0,c4,c4,c17,c66,c1640] rfl
def c3776 := cp 252654056671 3 [c0,c1,c2,c7,c3437] rfl
def c3777 := cp 256612064057 3 [c0,c0,c0,c9,c3496] rfl
def c3778 := cp 260252331517 2 [c0,c0,c1,c1,c19,c1166,c707] rfl
def c3779 := cp 267133358467 2 [c0,c1,c1,c5,c14,c3145] rfl
def c3780 := cp 274140724883 2 [c0,c21,c29,c3091] rfl
def c3781 := cp 281695358629 2 [c0,c0,c1,c1,c57,c3168] rfl
def c3782 := cp 283317503159 11 [c0,c3758] rfl
def c3783 := cp 292741165973 2 [c0,c0,c7,c3581] rfl
def c3784 := cp 294746018993 3 [c0,c0,c0,c0,c7,c8,c3214] rfl
def c3785 := cp 305838492499 2 [c0,c1,c1,c1,c1,c3,c4,c424,c811] rfl
def c3786 := cp 312860482247 10 [c0,c5,c101,c212,c1175] rfl
def c3787 := cp 315242673643 2 [c0,c1,c1,c5,c125,c2733] rfl
def c3788 := cp 332305589579 2 [c0,c2034,c2623] rfl
def c3789 := cp 350112782489 3 [c0,c0,c0,c3,c7,c963,c1425] rfl
def c3790 := cp 352741917797 2 [c0,c0,c29,c59,c2818] rfl
def c3791 := cp 380234017039 3 [c0,c1,c25,c3462] rfl
def c3792 := cp 380433404587 11 [c0,c1,c19,c90,c2731] rfl
def c3793 := cp 388217244083 2 [c0,c3769] rfl
def c3794 := cp 405163008449 6 [c0,c0,c0,c0,c0,c0,c4,c6,c8,c2678] rfl
def c3795 := cp 413960871991 6 [c0,c1,c2,c359,c2950] rfl
def c3796 := cp 420875499547 5 [c0,c1,c1,c20,c40,c2716] rfl
def c3797 := cp 429434638069 2 [c0,c0,c1,c3695] rfl
def c3798 := cp 429847577891 2 [c0,c2,c1788,c2440] rfl
def c3799 := cp 450442625189 2 [c0,c0,c23,c24,c3072] rfl
def c3800 := cp 514923972383 5 [c0,c10,c3622] rfl
def c3801 := cp 522350862809 3 [c0,c0,c0,c329,c3170] rfl
def c3802 := cp 532630138487 5 [c0,c14,c61,c3115] rfl
def c3803 := cp 534049318531 2 [c0,c1,c1,c1,c2,c3,c5,c7,c73,c423] rfl
def c3804 := cp 536294728421 2 [c0,c0,c2,c4,c3544] rfl
def c3805 := cp 538092483883 2 [c0,c1,c143,c3311] rfl
def c3806 := cp 559805834363 2 [c0,c13,c3613] rfl
def c3807 := cp 566956642033 5 [c0,c0,c0,c0,c1,c1,c4,c8,c160,c1170] rfl
def c3808 := cp 583275577429 2 [c0,c0,c1,c1,c1,c6,c1060,c1329] rfl
def c3809 := cp 586466653859 2 [c0,c36,c3528] rfl
def c3810 := cp 615804408983 7 [c0,c3,c3,c200,c2931] rfl
def c3811 := cp 641508279623 7 [c0,c3,c19,c23,c85,c1167] rfl
def c3812 := cp 646207772993 3 [c0,c0,c0,c0,c0,c0,c10,c13,c47,c1493] rfl
def c3813 := cp 648554387203 2 [c0,c1,c1,c20,c3445] rfl
def c3814 := cp 670828228729 22 [c0,c0,c0,c1,c3,c22,c3232] rfl
def c3815 := cp 748208641183 3 [c0,c1,c21,c45,c3002] rfl
def c3816 := cp 763835977169 3 [c0,c0,c0,c0,c4,c13,c3301] rfl
def c3817 := cp 770624129117 2 [c0,c0,c1574,c2912] rfl
def c3818 := cp 809440066159 3 [c0,c1,c12,c3566] rfl
def c3819 := cp 869680839569 3 [c0,c0,c0,c0,c8,c1616,c1639] rfl
def c3820 := cp 876911192609 3 [c0,c0,c0,c0,c0,c4,c81,c255,c483] rfl
def c3821 := cp 879346488367 3 [c0,c1,c1,c1,c1,c12,c297,c1755] rfl
def c3822 := cp 898878465181 6 [c0,c0,c1,c1,c2,c21,c106,c1921] rfl
def c3823 := cp 918088078133 2 [c0,c0,c94,c3438] rfl
def c3824 := cp 959611475429 2 [c0,c0,c128,c3418] rfl
def c3825 := cp 1040451840023 5 [c0,c3,c3731] rfl
def c3826 := cp 1093474400827 2 [c0,c1,c6,c7,c3455] rfl
def c3827 := cp 1211053777543 6 [c0,c1,c1,c3,c3634] rfl
def c3828 := cp 1234746836321 3 [c0,c0,c0,c0,c0,c2,c16,c3331] rfl
def c3829 := cp 1297449141889 11 [c0,c0,c0,c0,c0,c0,c0,c1,c8,c11,c2883] rfl
def c3830 := cp 1311064754897 3 [c0,c0,c0,c0,c5,c103,c3048] rfl
def c3831 := cp 1435925104403 2 [c0,c12,c14,c215,c2220] rfl
def c3832 := cp 1622039920177 5 [c0,c0,c0,c0,c1,c5,c3550] rfl
def c3833 := cp 1694324163299 2 [c0,c5,c11,c1323,c1807] rfl
def c3834 := cp 1753822385219 2 [c0,c3820] rfl
def c3835 := cp 1777715801083 5 [c0,c1,c1,c1,c5,c3548] rfl
def c3836 := cp 1862899603883 2 [c0,c83,c3536] rfl
def c3837 := cp 1940022008143 3 [c0,c1,c466,c3295] rfl
def c3838 := cp 2032797578893 2 [c0,c0,c1,c44,c1134,c1686] rfl
def c3839 := cp 2080903680047 5 [c0,c3825] rfl
def c3840 := cp 2123292390937 5 [c0,c0,c0,c1,c6,c18,c208,c1718] rfl
def c3841 := cp 2169593374831 3 [c0,c1,c2,c3,c3637] rfl
def c3842 := cp 2279671724401 13 [c0,c0,c0,c0,c1,c2,c2,c3,c3400] rfl
def c3843 := cp 2304167012101 6 [c0,c0,c1,c1,c2,c2,c9,c28,c2528] rfl
def c3844 := cp 2379165207967 5 [c0,c1,c1,c1940,c2625] rfl
def c3845 := cp 2638639046441 3 [c0,c0,c0,c2,c247,c3212] rfl
def c3846 := cp 2757296524571 2 [c0,c2,c3,c6,c8,c13,c17,c43,c45] rfl
def c3847 := cp 2892281951003 2 [c0,c8,c22,c3471] rfl
def c3848 := cp 3000601796573 2 [c0,c0,c9,c128,c3191] rfl
def c3849 := cp 3008840735969 3 [c0,c0,c0,c0,c0,c3741] rfl
def c3850 := cp 3125647151089 19 [c0,c0,c0,c0,c1,c3,c4,c12,c206,c1162] rfl
def c3851 := cp 3251492705441 3 [c0,c0,c0,c0,c0,c2,c3,c3557] rfl
def c3852 := cp 3293284006559 7 [c0,c3,c5,c15,c35,c2767] rfl
def c3853 := cp 3343735922927 5 [c0,c3,c55,c188,c2525] rfl
def c3854 := cp 3358835006179 2 [c0,c1,c3806] rfl
def c3855 := cp 3507644770439 37 [c0,c3834] rfl
def c3856 := cp 3547806775273 5 [c0,c0,c0,c1,c1,c1,c3658] rfl
def c3857 := cp 3605378700307 5 [c0,c1,c6,c26,c220,c2182] rfl
def c3858 := cp 3829809222229 6 [c0,c0,c1,c4,c849,c2851] rfl
def c3859 := cp 3840530534821 2 [c0,c0,c1,c1,c1,c1,c2,c3,c3,c3234] rfl
def c3860 := cp 3870718361957 2 [c0,c0,c9,c13,c3472] rfl
def c3861 := cp 3966445044227 2 [c0,c3,c3782] rfl
def c3862 := cp 4198300204999 6 [c0,c1,c27,c121,c364,c500] rfl
def c3863 := cp 4416562091939 2 [c0,c6,c113,c362,c1835] rfl
def c3864 := cp 4459586761937 3 [c0,c0,c0,c0,c16,c53,c216,c1070] rfl
def c3865 := cp 4472778622519 3 [c0,c1,c1,c6,c62,c3231] rfl
def c3866 := cp 4651603695989 2 [c0,c0,c8,c14,c3494] rfl
def c3867 := cp 4954106844451 7 [c0,c1,c1,c2,c2,c40,c212,c1611] rfl
def c3868 := cp 5028412272017 3 [c0,c0,c0,c0,c3,c3708] rfl
def c3869 := cp 5508860028401 3 [c0,c0,c0,c0,c2,c2,c3651] rfl
def c3870 := cp 5623244013083 2 [c0,c8,c12,c319,c2663] rfl
def c3871 := cp 5647747211003 2 [c0,c5,c34,c3513] rfl
def c3872 := cp 5664701118383 5 [c0,c6,c358,c380,c1352] rfl
def c3873 := cp 5850077097331 2 [c0,c1,c1,c2,c10,c3535] rfl
def c3874 := cp 8226703817753 3 [c0,c0,c0,c3,c3,c16,c3422] rfl
def c3875 := cp 8833124183879 7 [c0,c3863] rfl
def c3876 := cp 9129790956277 2 [c0,c0,c1,c1,c1,c1,c1464,c2558] rfl
def c3877 := cp 9488264420279 7 [c0,c3,c335,c767,c1558] rfl
def c3878 := cp 10916054404243 3 [c0,c1,c5,c8,c14,c3330] rfl
def c3879 := cp 12663500114303 5 [c0,c11,c2135,c2531] rfl
def c3880 := cp 12786889583063 5 [c0,c3,c64,c178,c2815] rfl
def c3881 := cp 13225262418209 3 [c0,c0,c0,c0,c0,c173,c275,c2158] rfl
def c3882 := cp 14571994458739 2 [c0,c1,c11,c3727] rfl
def c3883 := cp 14889558940561 17 [c0,c0,c0,c0,c1,c1,c2,c12,c104,c2554] rfl
def c3884 := cp 15752796154409 3 [c0,c0,c0,c1391,c3273] rfl
def c3885 := cp 15760010374643 2 [c0,c15,c3760] rfl
def c3886 := cp 16125455832029 2 [c0,c0,c29,c3694] rfl
def c3887 := cp 16681976061451 2 [c0,c1,c2,c2,c3,c3,c3540] rfl
def c3888 := cp 24145222581421 2 [c0,c0,c1,c2,c1152,c3154] rfl
def c3889 := cp 24621701674277 2 [c0,c0,c3,c3821] rfl
def c3890 := cp 26851152023347 2 [c0,c1,c3,c3,c153,c3305] rfl
def c3891 := cp 32250152680297 5 [c0,c0,c0,c1,c10,c3704] rfl
def c3892 := cp 33039897310421 2 [c0,c0,c2,c3,c3,c4,c5,c1180,c1083] rfl
def c3893 := cp 35348170726831 3 [c0,c1,c2,c5,c11,c72,c2983] rfl
def c3894 := cp 36324666061753 7 [c0,c0,c0,c1,c6,c32,c3464] rfl
def c3895 := cp 36840647342579 2 [c0,c55,c92,c111,c2168] rfl
def c3896 := cp 46086366417853 2 [c0,c0,c1,c3859] rfl
def c3897 := cp 47645925521891 6 [c0,c2,c65,c3656] rfl
def c3898 := cp 48470914292231 13 [c0,c2,c31,c3697] rfl
def c3899 := cp 51959274341239 6 [c0,c1,c1,c1,c4,c3739] rfl
def c3900 := cp 58246220999287 3 [c0,c1,c1,c1,c775,c3347] rfl
def c3901 := cp 60063738342551 11 [c0,c2,c2,c7,c3725] rfl
def c3902 := cp 63503262065801 3 [c0,c0,c0,c2,c2,c1202,c3111] rfl
def c3903 := cp 66114517027619 2 [c0,c3006,c2888] rfl
def c3904 := cp 66134583664859 2 [c0,c16,c334,c3390] rfl
def c3905 := cp 77789679285349 2 [c0,c0,c1,c1,c351,c3479] rfl
def c3906 := cp 86502151416407 10 [c0,c4,c580,c3476] rfl
def c3907 := cp 88959296636593 7 [c0,c0,c0,c0,c1,c19,c3678] rfl
def c3908 := cp 93928287283559 7 [c0,c3,c5,c8,c23,c27,c65,c782] rfl
def c3909 := cp 94848137775253 2 [c0,c0,c1,c1,c1,c1,c3783] rfl
def c3910 := cp 98798520196771 3 [c0,c1,c2,c3852] rfl
def c3911 := cp 104173475455541 2 [c0,c0,c2,c7,c3780] rfl
def c3912 := cp 106464649765751 7 [c0,c2,c2,c2,c7,c16,c3429] rfl
def c3913 := cp 120418868391071 17 [c0,c2,c38,c40,c1754,c690] rfl
def c3914 := cp 127006524131603 2 [c0,c3902] rfl
def c3915 := cp 130738719072443 2 [c0,c5,c3868] rfl
def c3916 := cp 140178678861259 10 [c0,c1,c1,c1035,c3458] rfl
def c3917 := cp 141364477015129 17 [c0,c0,c0,c1,c1,c13,c24,c114,c2505] rfl
def c3918 := cp 150071722517599 3 [c0,c1,c3,c2518,c2914] rfl
def c3919 := cp 151903489807603 3 [c0,c1,c1,c5,c30,c41,c559,c715] rfl
def c3920 := cp 153868737539317 2 [c0,c0,c1,c2754,c2960] rfl
def c3921 := cp 155119776729649 11 [c0,c0,c0,c0,c1,c12,c2057,c2398] rfl
def c3922 := cp 168711214195483 2 [c0,c1,c3,c17,c297,c547,c801] rfl
def c3923 := cp 175139309523863 5 [c0,c8,c8,c3764] rfl
def c3924 := cp 187856574567119 17 [c0,c3908] rfl
def c3925 := cp 191982542122933 2 [c0,c0,c1,c4,c10,c1139,c2840] rfl
def c3926 := cp 194278710480229 2 [c0,c0,c1,c1,c1,c4,c2167,c2489] rfl
def c3927 := cp 217947996370519 7 [c0,c1,c3894] rfl
def c3928 := cp 220590298853153 3 [c0,c0,c0,c0,c0,c113,c3641] rfl
def c3929 := cp 242302130897999 7 [c0,c105,c3771] rfl
def c3930 := cp 268511520233471 7 [c0,c2,c3890] rfl
def c3931 := cp 300303957663053 2 [c0,c0,c3,c22,c3754] rfl
def c3932 := cp 310639030631179 3 [c0,c1,c1507,c3512] rfl
def c3933 := cp 313135607988061 6 [c0,c0,c1,c2,c4,c5,c37,c53,c67,c375] rfl
def c3934 := cp 356524023516827 2 [c0,c4,c15,c1925,c2819] rfl
def c3935 := cp 476954570877419 2 [c0,c19,c3854] rfl
def c3936 := cp 484604261795999 7 [c0,c3929] rfl
def c3937 := cp 615474950157269 2 [c0,c0,c3920] rfl
def c3938 := cp 865646170020143 5 [c0,c3,c3,c3875] rfl
def c3939 := cp 884175536221897 10 [c0,c0,c0,c1,c3895] rfl
def c3940 := cp 893930738039041 19 [c0,c0,c0,c0,c0,c0,c0,c0,c1,c2,c5,c6,c20,c3086] rfl
def c3941 := cp 947605552015513 11 [c0,c0,c0,c1,c5,c6,c33,c545,c2242] rfl
def c3942 := cp 954527580754567 19 [c0,c1,c3,c5,c5,c8,c3609] rfl
def c3943 := cp 955309061355223 3 [c0,c1,c3,c320,c3640] rfl
def c3944 := cp 1118287582994371 3 [c0,c1,c2,c7,c501,c3449] rfl
def c3945 := cp 1135065640829339 2 [c0,c254,c3789] rfl
def c3946 := cp 1166134843002739 3 [c0,c1,c3,c3,c3861] rfl
def c3947 := cp 1289005695014971 10 [c0,c1,c2,c125,c594,c3069] rfl
def c3948 := cp 1437002016170627 2 [c0,c6,c1938,c3428] rfl
def c3949 := cp 1664936735191621 7 [c0,c0,c1,c2,c4,c27,c228,c504,c539] rfl
def c3950 := cp 1895677982769829 2 [c0,c0,c1,c110,c3778] rfl
def c3951 := cp 2087234014965601 7 [c0,c0,c0,c0,c0,c1,c2,c2,c3819] rfl
def c3952 := cp 2183619540398941 10 [c0,c0,c1,c1,c2,c3,c79,c3587] rfl
def c3953 := cp 2221883716900151 13 [c0,c2,c2,c1589,c3489] rfl
def c3954 := cp 2565334270888391 7 [c0,c2,c2821,c3292] rfl
def c3955 := cp 2617140500144431 6 [c0,c1,c2,c5,c16,c67,c89,c2496] rfl
def c3956 := cp 2793713056916791 3 [c0,c1,c2,c7,c105,c3625] rfl
def c3957 := cp 2809570119446017 5 [c0,c0,c0,c0,c0,c0,c0,c0,c0,c1,c1,c6,c717,c2951] rfl
def c3958 := cp 3419145030861811 3 [c0,c1,c1,c1,c2,c3879] rfl
def c3959 := cp 3548648772568343 5 [c0,c41,c3000,c2639] rfl
def c3960 := cp 3603647491956637 2 [c0,c0,c1,c3931] rfl
def c3961 := cp 5705465552374433 3 [c0,c0,c0,c0,c0,c5,c16,c123,c590,c1780] rfl
def c3962 := cp 6494692467154267 3 [c0,c1,c1,c1,c1,c1,c12,c13,c136,c207,c797] rfl
def c3963 := cp 7207145216116589 2 [c0,c0,c8,c27,c491,c3370] rfl
def c3964 := cp 7414346231906039 17 [c0,c12,c2788,c3197] rfl
def c3965 := cp 7514808486897589 6 [c0,c0,c1,c8,c18,c140,c3447] rfl
def c3966 := cp 7519752203596447 10 [c0,c1,c4,c6,c7,c3790] rfl
def c3967 := cp 7597040462427593 3 [c0,c0,c0,c4,c6,c10,c2928,c1476] rfl
def c3968 := cp 8376666841646699 6 [c0,c3,c3,c10,c3846] rfl
def c3969 := cp 9209374757088691 3 [c0,c1,c2,c6,c1056,c3503] rfl
def c3970 := cp 9903679605892883 2 [c0,c22,c77,c875,c3096] rfl
def c3971 := cp 10288369406081707 2 [c0,c1,c85,c3860] rfl
def c3972 := cp 11175501446078309 2 [c0,c0,c8,c233,c1385,c2834] rfl
def c3973 := cp 12020786744473289 3 [c0,c0,c0,c10,c3898] rfl
def c3974 := cp 13957319946735821 2 [c0,c0,c2,c197,c507,c3349] rfl
def c3975 := cp 13981372638248341 2 [c0,c0,c1,c1,c1,c2,c5,c22,c23,c841,c1454] rfl
def c3976 := cp 15272441292073073 3 [c0,c0,c0,c0,c3942] rfl
def c3977 := cp 18972449353105823 5 [c0,c3,c7,c124,c3745] rfl
def c3978 := cp 25058454335071217 3 [c0,c0,c0,c0,c22,c2088,c3306] rfl
def c3979 := cp 28187940863921017 5 [c0,c0,c0,c1,c228,c3818] rfl
def c3980 := cp 52371593286218813 2 [c0,c0,c1567,c3786] rfl
def c3981 := cp 57735225794232989 2 [c0,c0,c29,c1566,c3564] rfl
def c3982 := cp 58079045483263969 13 [c0,c0,c0,c0,c0,c1,c13,c21,c3766] rfl
def c3983 := cp 72404906553866363 2 [c0,c3,c3,c3,c8,c1923,c3215] rfl
def c3984 := cp 99118527753109481 3 [c0,c0,c0,c2,c3,c4,c14,c18,c244,c316,c424] rfl
def c3985 := cp 114985879131997177 5 [c0,c0,c0,c1,c108,c1322,c3421] rfl
def c3986 := cp 139687028344684619 2 [c0,c3,c36,c77,c3762] rfl
def c3987 := cp 150946793886835697 3 [c0,c0,c0,c0,c78,c2312,c3262] rfl
def c3988 := cp 154243680063670969 11 [c0,c0,c0,c1,c27,c3901] rfl
def c3989 := cp 155274526266062531 2 [c0,c2,c9,c11,c1789,c3369] rfl
def c3990 := cp 210167993498149061 3 [c0,c0,c2,c4,c3943] rfl
def c3991 := cp 213814178089023023 5 [c0,c3,c3976] rfl
def c3992 := cp 223510028921566181 2 [c0,c0,c2,c3972] rfl
def c3993 := cp 242685341418354089 3 [c0,c0,c0,c37,c1621,c3582] rfl
def c3994 := cp 302190824053938877 2 [c0,c0,c1,c3,c7,c20,c203,c3533] rfl
def c3995 := cp 607547179525032707 2 [c0,c7,c2044,c3750] rfl
def c3996 := cp 674128949729413967 5 [c0,c22,c1791,c3716] rfl
def c3997 := cp 701706971080606553 3 [c0,c0,c0,c41,c3936] rfl
def c3998 := cp 784051281795391031 7 [c0,c2,c1071,c3872] rfl
def c3999 := cp 806150221101881891 2 [c0,c2,c5,c6,c10,c2659,c3016] rfl
def c4000 := cp 1013668691754129083 2 [c0,c3,c3983] rfl
def c4001 := cp 1612300442203763783 5 [c0,c3999] rfl
def c4002 := cp 1823289710982622321 11 [c0,c0,c0,c0,c1,c2,c3967] rfl
def c4003 := cp 2110920044094968149 19 [c0,c0,c1,c1,c3,c3968] rfl
def c4004 := cp 2141416101401161373 2 [c0,c0,c60,c1528,c3712] rfl
def c4005 := cp 2860443019653179069 2 [c0,c0,c3065,c3719] rfl
def c4006 := cp 3461354711771612881 23 [c0,c0,c0,c0,c1,c2,c3,c2693,c3501] rfl
def c4007 := cp 4183233787076704573 2 [c0,c0,c1,c9,c3973] rfl
def c4008 := cp 5720886039306358139 2 [c0,c4005] rfl
def c4009 := cp 8443680176379872597 2 [c0,c0,c4003] rfl
set_option maxRecDepth 4096 in
def c4010 := cp 37655954365411478813 2 [c0,c0,c282,c3026,c3450] rfl
set_option maxRecDepth 4096 in
def c4011 := cp 157122888577946643923 2 [c0,c8,c11,c122,c419,c3709] rfl
set_option maxRecDepth 4096 in
def c4012 := cp 229120569562559772241 17 [c0,c0,c0,c0,c1,c1,c1,c2,c4,c5,c311,c1123,c3142] rfl
set_option maxRecDepth 4096 in
def c4013 := cp 245453253400715651581 6 [c0,c0,c1,c2,c37,c1587,c3807] rfl
set_option maxRecDepth 4096 in
def c4014 := cp 396796127022125552791 3 [c0,c1,c1,c1,c1,c2,c3406,c3522] rfl
set_option maxRecDepth 4096 in
def c4015 := cp 570917265686677994363 2 [c0,c3415,c3822] rfl
set_option maxRecDepth 4096 in
def c4016 := cp 1281188865591039954301 2 [c0,c0,c1,c2,c2,c11,c1498,c3853] rfl
set_option maxRecDepth 4096 in
def c4017 := cp 1645367648503931935771 2 [c0,c1,c2,c4,c817,c3937] rfl
set_option maxRecDepth 4096 in
def c4018 := cp 2648286367847077389127 3 [c0,c1,c3654,c3684] rfl
set_option maxRecDepth 4096 in
def c4019 := cp 11122802744957725034341 6 [c0,c0,c1,c1,c2,c48,c2254,c2301,c2786] rfl
def wPath : List (List PN) := [[c0,c9],[c8,c19],[c1,c1,c3,c3,c18],[c1,c3,c1625],[c0,c5,c42,c597],[c1,c3375],[c3643],[c2,c5,c197,c2719],[c9,c3736],[c0,c2,c3,c68,c139,c2640],[c992,c2310,c2037],[c2925,c3491],[c1,c2,c2,c334,c3770],[c2,c344,c3900],[c0,c1,c4000],[c4,c453,c3032,c3416],[c4015],[c2,c159,c3993],[c0,c11,c91,c3989],[c8,c9,c339,c466,c3805],[c4012],[]]
theorem wChecked : walk true 19 wPath 18 58 = true := rfl

def Covers (p a b : ℕ) : Prop :=
  ∀ m, a ≤ m → m < b → ¬ p ∣ m → target false (p^17*m)

theorem joinCover {p a b c : ℕ} (l : Covers p a b) (r : Covers p b c) : Covers p a c := by
  intro m ha hc hn
  rcases lt_or_ge m b with h|h
  · exact l m ha h hn
  · exact r m h hc hn

section
variable (ws : ∀ {p : ℕ}, p.Prime → ∀ l k m, walk false p l k m = true → target false (p^k*m))

def b19x1 : List (List (List PN)) := [
[[],[c6],[c1,c24],[c2,c3,c40],[c1992],[c0,c2,c2,c1488],[c2,c4,c16,c1125],[c1,c1,c3293],[c1,c11,c863,c1233],[c2,c2,c9,c23,c42,c1334],[c0,c2,c11,c3648],[c10,c148,c1617,c1824]],
[[c0],[c15],[c1,c6,c6],[c0,c6,c109],[c16,c838],[c86,c1121]],
[[c1],[c0,c2,c3]],
[],
[[c2]],
[[c0,c1],[c44],[c1,c3,c35],[c0,c1532],[c1,c2450],[c358,c1083]],
[[c3],[c0,c1,c8],[c565]],
[],
[[c1,c1],[c1,c23]],
[[c0,c2],[c1,c25]],
[[c4],[c0,c26],[c4,c5,c11],[c0,c1636],[c43,c1004],[c1,c106,c1197],[c4,c176,c1626]],
[],
[[c5]],
[[c0,c3],[c79],[c724]],
[[c1,c2],[c4,c11]],
[]]
theorem b19x1ok : batch 19 1 b19x1 = true := rfl
include ws in
theorem b19x1cov : Covers 19 1 17 := batch_spec (ws c7.property) 1 b19x1 b19x1ok
def b19x17 : List (List (List PN)) := [
[[c6]],
[[c0,c1,c1],[c1,c2,c14],[c15,c70],[c2231]],
[],
[],
[[c1,c3],[c100],[c3,c3,c40],[c0,c2,c3,c10,c22],[c122,c822],[c6,c39,c1346],[c1,c2,c2,c247,c815],[c0,c2,c1629,c1630],[c3,c353,c3182]],
[[c0,c4]],
[[c8],[c0,c2,c12],[c1011]],
[],
[[c2,c2],[c1,c2,c12],[c4,c234],[c22,c443]],
[[c0,c5],[c128],[c17,c42],[c1,c4,c640],[c2,c2,c27,c232],[c1,c1,c2,c20,c1352],[c1,c41,c206,c458],[c11,c3498],[c0,c13,c3599],[c3874],[c2004,c3446],[c3,c39,c3792],[c4,c703,c2215,c2150],[c1,c3,c55,c3867]],
[],
[],
[[c9]],
[[c0,c1,c2],[c3,c36]],
[[c10],[c0,c1,c3,c5],[c1255],[c0,c10,c18,c19],[c8,c8,c1068]],
[]]
theorem b19x17ok : batch 19 17 b19x17 = true := rfl
include ws in
theorem b19x17cov : Covers 19 17 33 := batch_spec (ws c7.property) 17 b19x17 b19x17ok
def b19x33 : List (List (List PN)) := [
[[c1,c4],[c143],[c1,c3,c114],[c0,c18,c346],[c3,c36,c748],[c0,c5,c67,c1066],[c1,c230,c2462]],
[[c0,c6],[c1,c64]],
[[c2,c3],[c142],[c1049]],
[],
[[c11]],
[],
[[c1,c5],[c162],[c3,c325],[c1,c1,c2,c696],[c0,c1,c6,c1830],[c4,c3138],[c0,c1,c1253,c1426],[c10,c16,c20,c2483]],
[],
[[c12]],
[[c0,c1,c3],[c236],[c1,c5,c111],[c0,c8,c995],[c3074],[c0,c3287],[c1,c4,c8,c11,c11,c476],[c10,c11,c3267],[c3,c22,c3515]],
[[c13],[c0,c1,c2,c2,c2],[c2,c2,c210]],
[],
[[c1,c1,c2],[c0,c1,c53],[c2,c3,c218],[c0,c2401],[c487,c729],[c1,c296,c1665],[c30,c3227],[c4,c3610]],
[[c0,c8],[c1,c80],[c0,c2,c9,c24],[c8,c25,c70],[c3,c5,c2014]],
[[c14],[c0,c79],[c1277],[c0,c3,c1312],[c136,c937],[c2,c153,c1338],[c1,c423,c2094]],
[]]
theorem b19x33ok : batch 19 33 b19x33 = true := rfl
include ws in
theorem b19x33cov : Covers 19 33 49 := batch_spec (ws c7.property) 33 b19x33 b19x33ok
def b19x49 : List (List (List PN)) := [
[[c3,c3],[c3,c36]],
[[c0,c2,c2],[c2,c4,c10],[c1,c1024],[c2526],[c1,c2,c52,c428],[c3396],[c2,c2,c3,c4,c2697]],
[[c1,c6],[c9,c13]],
[],
[[c15]],
[],
[[c2,c4],[c1,c3,c16],[c6,c13,c13]],
[],
[],
[[c0,c9],[c1,c1,c2,c2,c3],[c1,c2,c528],[c0,c3,c8,c591],[c1,c1,c66,c1078],[c1,c74,c2573],[c10,c54,c2790]],
[[c16],[c0,c3,c20],[c1422],[c0,c3,c1452],[c11,c2253],[c1,c3239]],
[],
[[c17]],
[[c0,c10],[c12,c12],[c0,c12,c68],[c1,c5,c1222],[c3093],[c0,c61,c2292],[c1,c26,c3084]],
[[c1,c1,c3]],
[]]
theorem b19x49ok : batch 19 49 b19x49 = true := rfl
include ws in
theorem b19x49cov : Covers 19 49 65 := batch_spec (ws c7.property) 49 b19x49 b19x49ok
def b19x65 : List (List (List PN)) := [
[[c2,c5],[c227],[c6,c9,c14],[c0,c1,c2,c1051],[c6,c2522],[c80,c2365]],
[[c0,c1,c4],[c334],[c2,c18,c28],[c0,c8,c1137],[c3,c3,c30,c390],[c2,c2,c2,c2,c3,c1784],[c0,c2,c2,c2,c3203],[c2,c2,c832,c2673],[c0,c2,c3803],[c3,c30,c3756],[c1,c17,c494,c3530],[c14,c2332,c3487],[c3,c2940,c3563]],
[[c18],[c0,c1,c43],[c26,c71],[c1,c5,c1098],[c25,c1967],[c514,c1555]],
[],
[[c1,c8],[c259],[c1,c3,c10,c12],[c2476],[c4,c118,c212],[c0,c3270],[c1,c6,c11,c2685],[c18,c104,c111,c351]],
[[c0,c2,c3],[c338],[c2,c3,c3,c35],[c3,c5,c904],[c12,c12,c896]],
[[c19],[c0,c111],[c29,c58],[c1,c2,c2,c715],[c0,c2,c4,c1961],[c18,c28,c1644]],
[],
[[c20]],
[[c0,c11],[c300],[c1467]],
[[c1,c2,c2]],
[],
[[c3,c4],[c5,c30]],
[[c0,c1,c5],[c2,c2,c27],[c2,c1030],[c1,c36,c363],[c2,c2,c38,c676],[c1,c2,c181,c1449]],
[[c21],[c0,c1,c48],[c9,c237],[c43,c471]],
[]]
theorem b19x65ok : batch 19 65 b19x65 = true := rfl
include ws in
theorem b19x65cov : Covers 19 65 81 := batch_spec (ws c7.property) 65 b19x65 b19x65ok
def b19x81 : List (List (List PN)) := [
[],
[[c0,c12],[c1,c4,c18],[c2,c2,c321]],
[[c22],[c0,c2,c4,c5],[c3,c730],[c5,c1739]],
[],
[[c2,c6]],
[[c0,c13],[c3,c66],[c0,c1,c4,c119],[c2,c2227]],
[[c1,c9],[c311],[c1,c3,c11,c13],[c2,c2,c2,c12,c37],[c2,c2,c2548],[c0,c2,c3,c4,c2436],[c301,c2981]],
[],
[[c23]],
[[c0,c1,c1,c2],[c1,c208]],
[[c3,c5],[c12,c14]],
[],
[[c1,c10],[c6,c31]],
[[c0,c14],[c1,c1,c59],[c1,c1340],[c4,c2031]],
[],
[]]
theorem b19x81ok : batch 19 81 b19x81 = true := rfl
include ws in
theorem b19x81cov : Covers 19 81 97 := batch_spec (ws c7.property) 81 b19x81 b19x81ok
def b19x97 : List (List (List PN)) := [
[[c24]],
[[c0,c3,c3],[c1,c3,c34],[c11,c316]],
[[c1,c1,c4]],
[],
[[c25]],
[[c0,c1,c6],[c464],[c13,c208],[c1,c4,c5,c299],[c0,c29,c1859],[c1,c1,c6,c2833],[c0,c1,c326,c2556],[c17,c3604],[c0,c2,c3,c3,c41,c3196],[c1,c3,c80,c181,c3025],[c2,c3932],[c31,c406,c3705],[c1,c4,c30,c3889],[c9,c196,c1289,c3527]],
[[c26],[c0,c1,c2,c16],[c8,c392],[c1,c2,c2,c2,c380],[c2,c2,c16,c1294],[c1,c2,c329,c1261]],
[],
[[c1,c2,c3],[c0,c245],[c2,c1158],[c1,c4,c1600],[c9,c10,c11,c167],[c1,c5,c31,c42,c95],[c6,c9,c3120],[c0,c338,c3162],[c1,c16,c1685,c2184],[c146,c335,c3119],[c1,c1,c5,c3845],[c1,c2,c2,c2,c2,c493,c3484],[c2,c2,c2,c3948],[c2,c2,c2092,c3811]],
[[c0,c15],[c1,c5,c20],[c2,c1064],[c2647],[c1,c2961],[c101,c2457]],
[[c27],[c0,c156],[c3,c736],[c1,c11,c785],[c8,c123,c184]],
[],
[[c28]],
[[c0,c2,c4],[c5,c57]],
[[c1,c11],[c375],[c3,c691],[c1,c2,c1641],[c10,c2439],[c3391],[c3,c3435],[c878,c2901]],
[]]
theorem b19x97ok : batch 19 97 b19x97 = true := rfl
include ws in
theorem b19x97cov : Covers 19 97 113 := batch_spec (ws c7.property) 97 b19x97 b19x97ok
def b19x113 : List (List (List PN)) := [
[[c29]],
[],
[[c2,c8],[c1,c144]],
[],
[[c1,c1,c5],[c0,c1,c110],[c5,c21,c29],[c0,c3,c4,c1029],[c1,c2,c13,c23,c161]],
[[c0,c16],[c1,c2,c46],[c1836],[c0,c57,c336],[c3171]],
[[c3,c6],[c11,c18]],
[],
[[c4,c4],[c1,c1,c2,c2,c4],[c1,c2,c708],[c0,c107,c298],[c9,c2732],[c2,c20,c62,c741],[c0,c3611]],
[[c0,c17],[c442],[c2,c11,c60],[c0,c17,c830],[c1,c70,c1317]],
[[c1,c12],[c408],[c1,c3,c8,c24],[c2,c2172],[c0,c3039],[c3442],[c2,c3,c331,c1781],[c773,c3081],[c0,c3,c47,c3413],[c8,c1954,c2997],[c467,c1840,c2459]],
[],
[[c2,c2,c2],[c0,c2,c2,c19],[c1,c2,c15,c34],[c2837],[c2,c13,c20,c384],[c1,c316,c1948],[c2,c10,c3289]],
[[c0,c1,c1,c3],[c1,c271],[c0,c2,c5,c154],[c1,c28,c947],[c8,c13,c1785]],
[[c30],[c0,c1,c1,c4,c4],[c1,c4,c12,c18],[c2756],[c1,c12,c17,c524],[c153,c2481],[c0,c1,c1,c3,c3,c12,c2126],[c1,c3,c2300,c1529],[c0,c16,c119,c363,c1396],[c2,c8,c28,c714,c2645],[c414,c2944,c1828],[c0,c2,c4,c10,c2364,c2962],[c8,c59,c3059,c2793],[c3,c4,c2011,c3751]],
[]]
theorem b19x113ok : batch 19 113 b19x113 = true := rfl
include ws in
theorem b19x113cov : Covers 19 113 129 := batch_spec (ws c7.property) 113 b19x113 b19x113ok
def b19x129 : List (List (List PN)) := [
[[c1,c13],[c423],[c3,c755],[c1,c2,c8,c361],[c0,c3043],[c3443],[c2,c5,c35,c2449],[c1768,c2664],[c0,c3,c4,c3612],[c2,c13,c1888,c2603]],
[[c0,c2,c5],[c531],[c1751]],
[[c31],[c0,c187],[c47,c54],[c1,c2,c6,c458],[c0,c5,c62,c390],[c1,c182,c2065],[c2,c634,c2305]],
[],
[],
[[c0,c18],[c11,c24],[c0,c1,c2,c300],[c9,c19,c168],[c2,c2969],[c19,c2991]],
[],
[],
[[c32]],
[[c0,c1,c8],[c2,c157],[c0,c5,c474],[c12,c1700]],
[[c33],[c0,c1,c77],[c1804],[c0,c18,c837],[c4,c19,c1500],[c0,c1,c16,c82,c376],[c2,c1265,c1941],[c0,c5,c28,c77,c2052],[c2,c11,c11,c89,c2614]],
[],
[[c1,c14],[c452],[c1,c3,c366],[c0,c2467],[c1,c1,c3,c4,c23,c93],[c1,c2,c40,c40,c290],[c40,c3316],[c1,c3733]],
[[c0,c19],[c1,c3,c41],[c2,c1241],[c2717],[c1,c1,c2,c2425],[c1,c4,c3136],[c1720,c2183],[c2,c3,c4,c68,c2637],[c11,c54,c3412],[c0,c5,c26,c440,c2849],[c4,c4,c17,c69,c3380]],
[[c4,c5],[c404],[c4,c537],[c1,c2202]],
[]]
theorem b19x129ok : batch 19 129 b19x129 = true := rfl
include ws in
theorem b19x129cov : Covers 19 129 145 := batch_spec (ws c7.property) 129 b19x129 b19x129ok
def b19x145 : List (List (List PN)) := [
[[c2,c9],[c1,c6,c17],[c2,c2,c411]],
[[c0,c20],[c509],[c3,c861],[c1,c2,c2,c1111],[c0,c2,c13,c21,c155],[c1,c94,c2424],[c19,c142,c2208]],
[[c1,c3,c3]],
[],
[[c34]],
[[c0,c1,c2,c2],[c2,c197],[c0,c1715],[c1,c11,c12,c117],[c0,c2,c2971],[c1,c54,c2752],[c5,c6,c3339]],
[[c35],[c0,c1,c82],[c2,c1173],[c5,c6,c755],[c197,c1283],[c1,c1,c3200],[c1,c2,c3452]],
[],
[[c1,c1,c6],[c0,c1,c2,c36],[c9,c669],[c2801],[c1,c2,c2,c2391],[c2,c13,c67,c1067]],
[[c0,c3,c4],[c2,c161],[c0,c1613],[c1,c2517],[c0,c24,c2180],[c1,c3423]],
[[c2,c10],[c447],[c3,c794],[c1,c11,c17,c33],[c0,c85,c1315],[c1,c3,c4,c2737],[c0,c3603],[c1,c38,c361,c2075],[c0,c124,c840,c2235],[c1,c2,c2,c5,c11,c3526]],
[],
[[c36]],
[[c0,c21],[c2,c2,c5,c5]],
[[c1,c15],[c495]],
[]]
theorem b19x145ok : batch 19 145 b19x145 = true := rfl
include ws in
theorem b19x145cov : Covers 19 145 161 := batch_spec (ws c7.property) 145 b19x145 b19x145ok
def b19x161 : List (List (List PN)) := [
[[c3,c8],[c445],[c12,c209],[c1,c3,c5,c416],[c0,c4,c9,c1460]],
[],
[[c37],[c0,c1,c1,c2,c10],[c1,c3,c655]],
[],
[[c1,c2,c4],[c0,c346],[c1966],[c0,c5,c1775],[c2,c3,c188,c189],[c20,c3058],[c0,c3,c80,c2726],[c1,c1,c6,c3521],[c0,c1,c2,c5,c35,c559,c1320],[c1704,c3565],[c0,c736,c3749],[c1,c3,c4,c3911]],
[[c0,c22],[c1,c1,c6,c9]],
[[c38],[c0,c224],[c5,c19,c21]],
[],
[[c5,c5],[c3,c5,c11],[c1772],[c0,c4,c1614],[c10,c82,c295],[c0,c1,c113,c1893],[c3636]],
[[c0,c2,c6],[c3,c3,c28],[c3,c15,c63]],
[],
[],
[[c39]],
[[c0,c1,c9],[c672],[c1881]],
[[c2,c2,c3]],
[]]
theorem b19x161ok : batch 19 161 b19x161 = true := rfl
include ws in
theorem b19x161cov : Covers 19 161 177 := batch_spec (ws c7.property) 161 b19x161 b19x161ok
def b19x177 : List (List (List PN)) := [
[[c1,c16],[c15,c21]],
[[c0,c23],[c1,c2,c65],[c16,c314],[c2,c97,c129],[c3190],[c0,c2,c30,c2297],[c38,c3266],[c312,c3257]],
[[c40],[c0,c240],[c42,c79],[c1,c1,c2,c1373],[c0,c1,c3,c5,c26,c115],[c2,c3389],[c0,c5,c16,c36,c1819],[c1,c149,c3358],[c2,c126,c807,c2187],[c3907],[c1,c1208,c3650],[c0,c3,c3,c760,c2179,c1687],[c2,c2,c3,c3945]],
[],
[[c41]],
[[c0,c3,c5],[c1,c281]],
[[c1,c17],[c549],[c3,c5,c134],[c0,c33,c588]],
[],
[[c2,c11],[c515],[c4,c663],[c1,c1,c3,c1182],[c0,c1,c2936],[c5,c18,c2590],[c30,c33,c61,c345],[c24,c3510],[c0,c3,c3744],[c5,c179,c297,c2606]],
[[c0,c1,c10],[c705],[c1,c2,c730],[c0,c4,c6,c735],[c1,c3133],[c535,c2250]],
[[c4,c6],[c1,c202]],
[],
[],
[],
[[c42],[c0,c8,c19],[c2,c9,c108],[c0,c1,c2224],[c2,c3,c122,c317],[c458,c2232],[c0,c3,c8,c12,c32,c723],[c1,c65,c3409],[c372,c572,c2335]],
[]]
theorem b19x177ok : batch 19 177 b19x177 = true := rfl
include ws in
theorem b19x177cov : Covers 19 177 193 := batch_spec (ws c7.property) 177 b19x177 b19x177ok
def b19x193 : List (List (List PN)) := [
[[c43]],
[[c0,c24],[c622],[c1834]],
[[c1,c2,c5]],
[],
[[c44]],
[[c0,c1,c1,c4],[c1,c383],[c0,c2,c1218],[c1,c2704]],
[[c45]],
[],
[[c1,c18],[c14,c25]],
[[c0,c25],[c1,c1,c108],[c1,c5,c517]],
[[c3,c9],[c2,c143]],
[],
[[c2,c12],[c1,c229]],
[[c0,c26],[c8,c51],[c0,c2,c878],[c1,c12,c1286],[c3,c2998],[c1,c5,c5,c19,c1333],[c5,c16,c21,c2248],[c2,c70,c293,c1774]],
[[c1,c1,c8]],
[]]
theorem b19x193ok : batch 19 193 b19x193 = true := rfl
include ws in
theorem b19x193cov : Covers 19 193 209 := batch_spec (ws c7.property) 193 b19x193 b19x193ok
def b19x209 : List (List (List PN)) := [
[],
[[c0,c1,c2,c3],[c826],[c8,c665],[c1,c2488]],
[[c46],[c0,c1,c109],[c2,c3,c3,c3,c18],[c0,c1,c1,c3,c3,c475],[c1,c3,c26,c1716],[c16,c47,c2154],[c1502,c2588],[c2,c3735]],
[],
[[c1,c19],[c4,c87]],
[[c0,c27],[c1,c4,c39],[c6,c818],[c35,c1107]],
[[c2,c13],[c571],[c1786]],
[],
[[c3,c10],[c4,c78]],
[[c0,c28],[c2,c191]],
[[c1,c20],[c620],[c3,c993],[c1,c2,c30,c135],[c0,c5,c26,c1053],[c1,c3405],[c0,c54,c3176],[c5,c8,c32,c128,c952],[c4,c10,c830,c2667],[c279,c3675],[c0,c4,c3887],[c1,c3,c2817,c3317],[c0,c2,c176,c390,c3572],[c1,c3,c2015,c3812]],
[],
[[c5,c6],[c549],[c3,c5,c134],[c0,c33,c588]],
[[c0,c1,c11],[c4,c121]],
[[c47],[c0,c1,c2,c30],[c2016],[c0,c2586]],
[]]
theorem b19x209ok : batch 19 209 b19x209 = true := rfl
include ws in
theorem b19x209cov : Covers 19 209 225 := batch_spec (ws c7.property) 209 b19x209 b19x209ok
def b19x225 : List (List (List PN)) := [
[[c1,c1,c2,c2],[c1,c2,c5,c13]],
[[c0,c29],[c1,c3,c3,c12],[c0,c3,c9,c80],[c2921],[c2,c5,c2587],[c0,c63,c2736],[c2,c5,c33,c125,c532]],
[[c48],[c0,c3,c58],[c4,c5,c5,c16]],
[],
[[c49]],
[[c0,c2,c8],[c765],[c6,c8,c61],[c0,c1,c1,c26,c176],[c1,c3141],[c11,c3198]],
[[c1,c3,c4]],
[],
[[c50]],
[[c0,c1,c1,c5],[c1,c432]],
[[c2,c14],[c1,c4,c35],[c42,c114],[c1,c9,c1279],[c3,c2947],[c219,c2356]],
[],
[[c1,c21],[c11,c35]],
[[c0,c3,c6],[c770],[c1945]],
[[c51],[c0,c5,c36],[c3,c6,c157],[c0,c2,c2,c20,c104],[c2,c203,c930],[c0,c15,c3037],[c11,c358,c2209]],
[]]
theorem b19x225ok : batch 19 225 b19x225 = true := rfl
include ws in
theorem b19x225cov : Covers 19 225 241 := batch_spec (ws c7.property) 225 b19x225 b19x225ok
def b19x241 : List (List (List PN)) := [
[[c52]],
[[c0,c4,c4],[c4,c119],[c0,c33,c89],[c3,c8,c28,c41],[c0,c6,c6,c1900],[c4,c6,c77,c1237]],
[],
[],
[[c2,c3,c3]],
[[c0,c1,c12],[c821],[c2,c2,c3,c3,c27]],
[],
[],
[[c1,c22],[c677],[c1,c3,c6,c55],[c2,c2,c5,c8,c65],[c2,c354,c581],[c0,c113,c2516],[c3,c3558],[c3781],[c8,c2513,c2064],[c0,c2,c6,c3763],[c1,c1,c4,c4,c10,c16,c36,c2740],[c1,c2,c4,c396,c3688],[c3,c8,c3949],[c0,c1,c56,c376,c3802],[c2,c2,c4002]],
[[c0,c2,c2,c2],[c2,c2,c74],[c1,c2,c1120]],
[[c53],[c0,c320],[c1928]],
[],
[[c4,c8],[c1,c6,c24],[c1950],[c0,c2550],[c1,c3082],[c1659,c1130]],
[[c0,c30],[c3,c162],[c0,c1,c1,c2,c221],[c1,c2709]],
[[c1,c2,c6]],
[]]
theorem b19x241ok : batch 19 241 b19x241 = true := rfl
include ws in
theorem b19x241cov : Covers 19 241 257 := batch_spec (ws c7.property) 241 b19x241 b19x241ok
def b19x257 : List (List (List PN)) := [
[[c54]],
[[c0,c1,c13],[c2,c6,c25],[c2087],[c0,c2656],[c1,c3,c2838],[c0,c2,c2,c2,c2952],[c2,c2,c4,c3360]],
[[c3,c11],[c5,c5,c10],[c5,c806],[c192,c226]],
[],
[[c1,c1,c9],[c0,c1,c213],[c4,c4,c310],[c0,c4,c11,c662],[c1,c19,c2427]],
[[c0,c31],[c1,c5,c40],[c2074],[c0,c8,c1670],[c2,c15,c2163],[c0,c1,c3363],[c3,c3585],[c314,c3367]],
[[c55],[c0,c2,c86],[c3,c4,c9,c16],[c2808],[c124,c1671],[c2,c13,c2769],[c6,c25,c173,c564],[c1,c230,c3135],[c4,c2498,c2117]],
[],
[[c2,c15],[c1,c1,c3,c23],[c0,c1,c2,c2,c193],[c2,c3,c2114],[c10,c12,c1931]],
[],
[[c1,c23],[c709],[c1,c1,c3,c249],[c1,c2,c2130],[c17,c2632],[c8,c347,c1213],[c35,c498,c1300]],
[],
[[c56]],
[],
[[c57],[c0,c1,c1,c54],[c1,c1708],[c2,c3,c1922],[c1,c246,c1169]],
[]]
theorem b19x257ok : batch 19 257 b19x257 = true := rfl
include ws in
theorem b19x257cov : Covers 19 257 273 := batch_spec (ws c7.property) 257 b19x257 b19x257ok
def b19x273 : List (List (List PN)) := [
[[c1,c3,c5],[c0,c2,c132],[c1,c5,c652]],
[[c0,c32],[c1,c1,c140],[c1,c9,c9,c22],[c8,c9,c13,c38]],
[[c2,c2,c4]],
[],
[[c58]],
[[c0,c33],[c2,c232],[c0,c28,c121],[c44,c1224]],
[[c1,c1,c10]],
[],
[[c59]],
[[c0,c1,c14],[c3,c5,c26],[c2105],[c0,c4,c5,c909],[c37,c2378],[c3490],[c2,c50,c3036],[c0,c141,c3313],[c1,c1,c3793]],
[[c60],[c0,c1,c2,c3,c8],[c82,c84],[c1,c1,c2,c4,c20,c21]],
[],
[],
[[c0,c4,c5],[c3,c197]],
[[c3,c12],[c668],[c2,c2,c4,c67],[c2,c60,c249],[c1,c3077],[c4,c36,c2366],[c5,c8,c3194]],
[]]
theorem b19x273ok : batch 19 273 b19x273 = true := rfl
include ws in
theorem b19x273cov : Covers 19 273 289 := batch_spec (ws c7.property) 273 b19x273 b19x273ok
def b19x289 : List (List (List PN)) := [
[[c6,c6],[c1,c6,c28],[c17,c321],[c1,c30,c631],[c8,c70,c611]],
[[c0,c2,c9],[c14,c42],[c0,c1790],[c1,c11,c15,c112]],
[[c1,c24],[c12,c38]],
[],
[[c61]],
[[c0,c1,c3,c3],[c3,c251],[c0,c2,c2,c4,c75],[c2,c2668]],
[[c2,c16],[c1,c10,c18],[c2,c1420],[c4,c2186]],
[],
[],
[[c0,c34],[c1,c2,c8,c8],[c0,c8,c591],[c1,c3,c20,c484]],
[[c5,c8],[c20,c21]],
[],
[[c3,c13],[c692],[c21,c200],[c1,c31,c496],[c316,c1088],[c5,c3175]],
[[c0,c35],[c4,c6,c13],[c1,c2,c3,c3,c46],[c0,c3,c5,c1368],[c17,c2755],[c202,c2666]],
[[c1,c25],[c763],[c1,c3,c639],[c0,c179,c207],[c2,c10,c2349],[c0,c1,c1,c5,c2922],[c1,c14,c116,c2360],[c13,c51,c3269],[c1,c2,c2,c165,c3303],[c0,c2,c3,c53,c701,c2686],[c893,c3798],[c2,c1801,c3734],[c50,c115,c599,c3430],[c1,c1,c8,c10,c11,c90,c1319,c2432]],
[]]
theorem b19x289ok : batch 19 289 b19x289 = true := rfl
include ws in
theorem b19x289cov : Covers 19 289 305 := batch_spec (ws c7.property) 289 b19x289 b19x289ok
def b19x305 : List (List (List PN)) := [
[[c2,c17],[c14,c32]],
[[c0,c1,c1,c6],[c1,c3,c106],[c25,c422],[c1,c12,c41,c46],[c0,c8,c2753],[c2,c3439],[c0,c1,c5,c275,c2207],[c3,c4,c81,c3180]],
[[c62]],
[],
[[c1,c26],[c5,c5,c13],[c2,c2,c5,c83],[c1,c1,c2,c3,c4,c4,c23],[c1,c4,c191,c440],[c2,c243,c2287],[c1,c6,c3474]],
[[c0,c2,c10],[c3,c11,c11],[c11,c617],[c2,c25,c670],[c9,c14,c1535]],
[[c63],[c0,c3,c74],[c2051]],
[],
[[c64]],
[[c0,c36],[c5,c116]],
[[c1,c1,c2,c3],[c1,c9,c31],[c5,c6,c195]],
[],
[[c65]],
[[c0,c1,c15],[c2,c314]],
[[c4,c9]],
[]]
theorem b19x305ok : batch 19 305 b19x305 = true := rfl
include ws in
theorem b19x305cov : Covers 19 305 321 := batch_spec (ws c7.property) 305 b19x305 b19x305ok
def b19x321 : List (List (List PN)) := [
[[c1,c27],[c791]],
[[c0,c3,c8],[c6,c103],[c0,c4,c790],[c1,c2,c2,c6,c459],[c2,c12,c2456],[c0,c1,c1,c19,c81,c526],[c1,c2,c2,c6,c9,c107,c460],[c0,c2,c11,c3607],[c641,c3628],[c2,c351,c811,c2910],[c0,c3,c9,c14,c3779],[c1,c1,c52,c3897]],
[],
[],
[[c2,c2,c5],[c0,c2,c3,c4,c4],[c4,c10,c151]],
[[c0,c37],[c845],[c8,c688],[c1,c2,c2046],[c9,c22,c1301]],
[[c1,c28],[c798],[c3,c1201],[c1,c2,c31,c185],[c0,c5,c2745],[c43,c89,c1086],[c1,c2,c13,c3144],[c3788],[c1,c5,c3737],[c0,c233,c401,c2980],[c1044,c3732],[c3,c4,c160,c3740],[c0,c1143,c3843],[c1,c2,c94,c1341,c3608],[c3,c4,c4,c26,c3922]],
[],
[[c3,c14],[c729],[c20,c228],[c1,c2413]],
[[c0,c1,c2,c4],[c1027],[c1,c1,c19,c65],[c1,c153,c317],[c3318]],
[[c66],[c0,c1,c159],[c2,c1512],[c6,c26,c291],[c3,c92,c1131]],
[],
[[c1,c1,c11],[c0,c1,c2,c2,c18],[c2,c24,c142],[c0,c3,c2414],[c1,c3265],[c2,c3,c5,c338,c485],[c6,c3591],[c1,c114,c3444],[c61,c3713]],
[[c0,c38],[c1,c412],[c0,c1905],[c1,c16,c1394],[c2,c4,c2723]],
[[c2,c18],[c3,c168]],
[]]
theorem b19x321ok : batch 19 321 b19x321 = true := rfl
include ws in
theorem b19x321cov : Covers 19 321 337 := batch_spec (ws c7.property) 321 b19x321 b19x321ok
def b19x337 : List (List (List PN)) := [
[[c67]],
[[c0,c5,c5],[c1,c1,c2,c5,c6],[c1,c1947],[c2,c48,c722],[c3,c291,c901]],
[[c1,c29],[c10,c54]],
[],
[[c4,c10],[c2,c213]],
[],
[[c3,c3,c3]],
[],
[[c1,c2,c8],[c0,c3,c5,c15],[c59,c172],[c51,c1223]],
[[c0,c39]],
[[c68],[c0,c4,c56],[c20,c325],[c1,c2532]],
[],
[[c69]],
[[c0,c2,c2,c3],[c1,c2,c148],[c2283],[c0,c2795],[c1,c3,c2953]],
[],
[]]
theorem b19x337ok : batch 19 337 b19x337 = true := rfl
include ws in
theorem b19x337cov : Covers 19 337 353 := batch_spec (ws c7.property) 337 b19x337 b19x337ok
def b19x353 : List (List (List PN)) := [
[[c70]],
[[c0,c1,c16],[c4,c4,c24],[c1,c4,c9,c52],[c2948],[c1,c1,c2,c2706],[c1,c3470],[c0,c27,c29,c2707]],
[[c2,c19]],
[],
[[c1,c3,c6],[c0,c5,c73],[c52,c180],[c12,c1890]],
[[c0,c40],[c1,c2,c2,c30]],
[[c71],[c0,c422],[c3,c1310],[c1,c2566]],
[],
[],
[[c0,c41],[c893],[c2,c5,c344],[c0,c52,c721],[c1,c71,c1769]],
[[c1,c4,c4]],
[],
[[c2,c20],[c798],[c3,c1201],[c1,c2,c31,c185],[c0,c5,c2745],[c43,c89,c1086],[c1,c2,c13,c3144],[c3788],[c1,c5,c3737],[c0,c233,c401,c2980],[c1044,c3732],[c3,c4,c160,c3740],[c0,c1143,c3843],[c1,c2,c94,c1341,c3608],[c3,c4,c4,c26,c3922]],
[[c0,c1,c17],[c3,c267]],
[[c72],[c0,c1,c3,c34],[c4,c1258],[c5,c61,c161],[c3248],[c0,c64,c2627],[c14,c3419],[c3,c8,c30,c3019],[c0,c3828],[c2,c10,c3784],[c4,c9,c3835]],
[]]
theorem b19x353ok : batch 19 353 b19x353 = true := rfl
include ws in
theorem b19x353cov : Covers 19 353 369 := batch_spec (ws c7.property) 353 b19x353 b19x353ok
def b19x369 : List (List (List PN)) := [
[[c1,c1,c12],[c0,c1,c6,c28],[c2314]],
[[c0,c2,c11],[c5,c150],[c0,c1,c33,c51],[c9,c25,c315],[c5,c59,c1354]],
[[c3,c15],[c4,c122]],
[],
[[c73]],
[[c0,c4,c6],[c2,c2,c84],[c1,c2,c1197]],
[[c1,c2,c2,c2],[c2,c2,c97],[c2,c18,c156]],
[],
[[c5,c9],[c768],[c1943]],
[],
[[c74],[c0,c1,c1,c71],[c1,c2,c2,c11,c23]],
[],
[[c1,c30],[c8,c76]],
[[c0,c42],[c1,c1,c188],[c1,c1895],[c2970],[c113,c2029],[c4,c36,c2471],[c3,c5,c8,c2993],[c2,c2,c26,c3298]],
[[c75],[c0,c2,c118],[c2106]],
[]]
theorem b19x369ok : batch 19 369 b19x369 = true := rfl
include ws in
theorem b19x369cov : Covers 19 369 385 := batch_spec (ws c7.property) 369 b19x369 b19x369ok
def b19x385 : List (List (List PN)) := [
[[c2,c3,c4],[c0,c13,c29],[c1,c1,c4,c4,c50],[c0,c1,c3,c4,c1192],[c26,c2800],[c1,c1,c2,c94,c2062],[c1,c4,c5,c1036,c1229]],
[[c0,c43],[c921],[c2070]],
[[c1,c1,c13]],
[],
[[c76]],
[[c0,c1,c2,c5],[c22,c40],[c0,c2,c3,c465],[c18,c1937],[c0,c2,c2,c2,c8,c1234],[c2,c2,c63,c2385]],
[[c6,c8],[c1,c1,c142],[c1,c2,c10,c87],[c103,c893],[c0,c8,c2702],[c1,c1,c234,c2010]],
[],
[[c1,c31],[c873],[c1,c3,c21,c23],[c2865],[c19,c2490],[c116,c2595]],
[[c0,c44],[c1,c3,c94],[c5,c20,c58]],
[[c2,c21],[c829],[c2,c18,c77],[c0,c5,c1899],[c1,c3128],[c2,c3,c63,c1939],[c0,c1,c3580],[c2,c65,c3431],[c1,c3,c12,c17,c3355],[c0,c2,c2,c2,c11,c3661],[c2,c2,c3924],[c0,c2,c3101,c3432],[c168,c1000,c1554,c2806],[c25,c989,c3870],[c5,c4004],[c1,c16,c3997],[c67,c3381,c3655]],
[],
[[c77]],
[[c0,c45],[c2,c9,c20],[c1,c1786],[c5,c2307]],
[],
[]]
theorem b19x385ok : batch 19 385 b19x385 = true := rfl
include ws in
theorem b19x385cov : Covers 19 385 401 := batch_spec (ws c7.property) 385 b19x385 b19x385ok
def b19x401 : List (List (List PN)) := [
[[c78]],
[[c0,c1,c18],[c1054],[c1,c6,c536],[c0,c12,c1701],[c3315],[c0,c6,c22,c67,c245],[c11,c11,c87,c1672],[c1,c2,c5,c5,c11,c124,c715],[c5,c3815],[c2,c2856,c2963]],
[[c5,c10],[c798],[c3,c1201],[c1,c2,c31,c185],[c0,c5,c2745],[c43,c89,c1086],[c1,c2,c13,c3144],[c3788],[c1,c5,c3737],[c0,c233,c401,c2980],[c1044,c3732],[c3,c4,c160,c3740],[c0,c1143,c3843],[c1,c2,c94,c1341,c3608],[c3,c4,c4,c26,c3922]],
[],
[],
[[c0,c3,c9],[c18,c41]],
[[c4,c11],[c12,c42]],
[],
[[c79]],
[[c0,c2,c12],[c1025],[c2125]],
[[c1,c32],[c4,c150]],
[],
[[c3,c16],[c2,c2,c66],[c1,c2,c10,c81],[c2930],[c19,c2583],[c4,c945,c810],[c6,c47,c2858]],
[[c0,c1,c1,c8],[c1,c646],[c0,c2,c10,c195],[c8,c2374]],
[[c2,c22],[c1,c406]],
[]]
theorem b19x401ok : batch 19 401 b19x401 = true := rfl
include ws in
theorem b19x401cov : Covers 19 401 417 := batch_spec (ws c7.property) 401 b19x401 b19x401ok
def b19x417 : List (List (List PN)) := [
[[c1,c33],[c899],[c3,c5,c265],[c0,c2680],[c4,c8,c2218],[c0,c1,c68,c80,c204],[c11,c847,c1887],[c0,c2,c6,c3534],[c2438,c3088],[c5,c751,c3477],[c1,c10,c467,c3539],[c3206,c3397],[c0,c1,c1,c3958],[c1,c3,c3,c10,c94,c2621,c2460],[c2,c3,c3998]],
[],
[[c80],[c0,c476],[c2089]],
[],
[[c81]],
[[c0,c46],[c3,c3,c49],[c3,c1497],[c2,c2,c5,c16,c47],[c2,c11,c71,c238],[c3,c89,c2410]],
[[c1,c1,c14]],
[],
[[c2,c2,c6],[c0,c2,c182],[c1,c3,c1135],[c0,c2876],[c1,c1,c412,c742],[c1,c17,c3153],[c2,c2,c3571]],
[[c0,c1,c19],[c16,c51],[c0,c44,c106],[c1,c3,c3,c1535]],
[[c3,c17],[c6,c95]],
[],
[[c1,c4,c5],[c0,c659],[c17,c18,c19]],
[[c0,c2,c13],[c1050],[c5,c15,c62],[c0,c2715],[c9,c143,c468],[c0,c1,c61,c79,c249],[c6,c106,c113,c624],[c15,c3614],[c0,c2,c3794],[c1,c2519,c3205],[c2,c13,c1038,c3440],[c26,c3917],[c0,c2,c413,c2695,c2729],[c40,c3969],[c0,c12,c12,c63,c205,c3600],[c2,c2,c4,c12,c2772,c3573]],
[[c82],[c0,c487],[c2101],[c0,c4,c1986],[c18,c49,c575]],
[]]
theorem b19x417ok : batch 19 417 b19x417 = true := rfl
include ws in
theorem b19x417cov : Covers 19 417 433 := batch_spec (ws c7.property) 417 b19x417 b19x417ok
def b19x433 : List (List (List PN)) := [
[[c83]],
[[c0,c3,c10],[c1,c2,c149],[c2285],[c0,c18,c35,c53],[c3,c25,c2079]],
[[c1,c2,c9]],
[],
[],
[[c0,c1,c20],[c2,c5,c47],[c3,c1586],[c2,c67,c439],[c1,c3,c2918]],
[[c84],[c0,c1,c9,c13],[c2,c1634],[c4,c2351]],
[],
[[c1,c1,c3,c3],[c1,c3,c4,c18]],
[[c0,c5,c6],[c1035],[c3,c4,c377],[c0,c2,c2,c1823]],
[[c85],[c0,c2,c2,c35],[c2,c4,c570],[c0,c146,c418],[c1,c2,c3,c6,c9,c340],[c5,c5,c26,c2108],[c0,c2,c5,c10,c3067]],
[],
[[c2,c23],[c1,c1,c174],[c1,c3,c15,c52],[c4,c95,c194],[c41,c57,c315]],
[[c0,c47],[c19,c38],[c0,c1894],[c1,c2688],[c0,c11,c2648],[c1,c1,c4,c3137],[c0,c1,c62,c459,c882],[c43,c3620]],
[[c1,c34],[c931],[c1,c3,c17,c31],[c2887],[c5,c35,c1428],[c0,c3,c3256],[c110,c3187],[c3,c3,c3,c4,c169,c1707]],
[]]
theorem b19x433ok : batch 19 433 b19x433 = true := rfl
include ws in
theorem b19x433cov : Covers 19 433 449 := batch_spec (ws c7.property) 433 b19x433 b19x433ok
def b19x449 : List (List (List PN)) := [
[[c86]],
[[c0,c1,c1,c2,c2],[c1,c2,c8,c17]],
[[c4,c12],[c1,c2,c105],[c15,c545],[c1,c1,c5,c31,c48],[c1,c26,c2265],[c0,c2,c3368],[c1,c1,c3,c20,c38,c49,c58]],
[],
[[c1,c35],[c936],[c3,c6,c224],[c0,c2,c2,c27,c108],[c1,c2,c8,c2234],[c4,c11,c260,c473]],
[[c0,c48]],
[[c2,c3,c5]],
[],
[[c87]],
[[c0,c49],[c2,c2,c92],[c1,c2,c3,c389],[c4,c11,c1257],[c13,c2835],[c1,c2,c5,c5,c33,c601]],
[],
[],
[[c88]],
[[c0,c1,c3,c4],[c6,c169],[c0,c3,c27,c44],[c17,c19,c284],[c1,c1,c2,c5,c25,c301],[c1,c4,c34,c2507],[c0,c3698],[c1,c13,c3642],[c291,c3647],[c5,c8,c3817],[c2474,c3576],[c3,c3,c9,c16,c246,c3326]],
[[c89],[c0,c1,c2,c55],[c2223],[c0,c3,c2244],[c416,c1521],[c1,c1,c2,c8,c8,c1719]],
[]]
theorem b19x449ok : batch 19 449 b19x449 = true := rfl
include ws in
theorem b19x449cov : Covers 19 449 465 := batch_spec (ws c7.property) 449 b19x449 b19x449ok
def b19x465 : List (List (List PN)) := [
[[c1,c2,c10],[c0,c720],[c61,c187],[c1,c3,c18,c470],[c0,c5,c60,c1151],[c1,c1,c73,c2534],[c0,c1,c3,c4,c5,c3053],[c8,c12,c59,c3013],[c0,c3880],[c8,c2348,c3236],[c3,c2900,c3340]],
[[c0,c50],[c1,c531]],
[[c90],[c0,c8,c39],[c21,c376],[c1,c1,c27,c450],[c0,c1,c3085],[c3,c14,c146,c857]],
[],
[[c3,c18],[c22,c29]],
[[c0,c2,c14],[c1096],[c2,c1604],[c1,c2671]],
[[c1,c36],[c954],[c3,c1355],[c1,c1,c2,c5,c15,c25]],
[],
[[c4,c13],[c866],[c2039]],
[[c0,c1,c21],[c17,c54],[c0,c1989],[c1,c6,c1972],[c3337],[c0,c3478],[c1,c1,c2,c20,c3054]],
[],
[],
[[c1,c1,c15],[c0,c1,c3,c4,c10],[c5,c1551],[c3018],[c9,c2896],[c2,c8,c162,c1122],[c0,c4,c1738,c1262],[c1,c10,c12,c280,c1857],[c17,c33,c161,c2651],[c2,c12,c565,c3314]],
[[c0,c51],[c1,c2,c3,c4,c4],[c4,c1524],[c1,c1,c2,c73,c79],[c1,c3271],[c1631,c1832]],
[[c91],[c0,c3,c4,c15],[c2185],[c0,c5,c17,c339],[c3,c8,c2437]],
[]]
theorem b19x465ok : batch 19 465 b19x465 = true := rfl
include ws in
theorem b19x465cov : Covers 19 465 481 := batch_spec (ws c7.property) 465 b19x465 b19x465ok
def b19x481 : List (List (List PN)) := [
[[c5,c11],[c867],[c2045]],
[[c0,c52],[c8,c101]],
[[c1,c3,c8]],
[],
[[c2,c24],[c6,c108]],
[],
[[c92],[c0,c1,c1,c88],[c1,c1916],[c2985],[c2,c4,c4,c59,c101]],
[],
[[c1,c37],[c973],[c3,c4,c347],[c0,c90,c500],[c104,c2047]],
[[c0,c2,c3,c3],[c3,c12,c17],[c16,c667],[c2939],[c1,c1,c3009],[c0,c1,c2,c314,c1436],[c3721]],
[[c93],[c0,c14,c23],[c6,c1035],[c1,c2,c2170],[c9,c2831],[c2,c124,c2281],[c4,c409,c2431]],
[],
[[c6,c9],[c1,c2,c112],[c89,c98],[c3,c2403]],
[],
[[c1,c1,c2,c4],[c1,c669],[c0,c15,c486]],
[]]
theorem b19x481ok : batch 19 481 b19x481 = true := rfl
include ws in
theorem b19x481cov : Covers 19 481 497 := batch_spec (ws c7.property) 481 b19x481 b19x481ok
def b19x497 : List (List (List PN)) := [
[[c3,c19],[c905],[c2,c11,c148],[c0,c49,c737],[c1,c19,c23,c501],[c3,c378,c1810],[c1,c1,c2,c4,c6,c2794],[c1,c3773]],
[[c0,c1,c22],[c2,c11,c23],[c1,c1,c6,c14,c14],[c0,c1,c9,c14,c199],[c2,c2,c3062],[c0,c1,c2,c162,c2153],[c8,c534,c2750],[c0,c12,c20,c32,c2829],[c81,c286,c755,c852],[c1,c2,c5,c525,c3453],[c3156,c3420],[c8,c209,c3838],[c90,c3939],[c182,c789,c3776],[c16,c278,c3905]],
[[c94],[c0,c1,c5,c28],[c2,c1688],[c1,c3,c4,c1324],[c0,c5,c28,c1608],[c2,c3463]],
[],
[[c1,c38],[c6,c124]],
[[c0,c53],[c1,c560],[c0,c28,c217],[c2,c2677],[c0,c16,c2611],[c1,c1,c2,c6,c2878],[c1,c3682],[c4,c14,c867,c2268],[c0,c13,c2897,c1644],[c1,c2,c2,c8,c12,c3595]],
[[c95],[c0,c2,c147],[c2193]],
[],
[[c2,c25],[c1,c472]],
[[c0,c4,c8],[c17,c52],[c0,c1,c3,c663],[c6,c62,c242],[c1,c3209],[c11,c33,c2371],[c1,c1,c1361,c1997],[c1,c2,c2,c3633]],
[[c1,c5,c5]],
[],
[[c96]],
[[c0,c1,c2,c6],[c5,c232],[c0,c3,c3,c460],[c3,c6,c1844],[c4,c3098],[c5,c15,c32,c1403],[c0,c3,c4,c61,c85,c280],[c207,c809,c1869],[c2,c5,c349,c3255],[c1,c1397,c3519],[c3950],[c0,c10,c2974,c3185],[c3991],[c0,c23,c1407,c3772],[c2,c3,c10,c80,c3891]],
[[c3,c20],[c16,c39]],
[]]
theorem b19x497ok : batch 19 497 b19x497 = true := rfl
include ws in
theorem b19x497cov : Covers 19 497 513 := batch_spec (ws c7.property) 497 b19x497 b19x497ok
def b19x513 : List (List (List PN)) := [
[],
[[c0,c54],[c1,c9,c36],[c5,c1342],[c1,c12,c22,c96],[c0,c2,c131,c1107],[c1058,c2147]],
[[c2,c26],[c25,c27]],
[],
[[c4,c14],[c1,c1,c3,c36],[c0,c1,c4,c585],[c109,c1186],[c0,c26,c2482],[c1,c3495]],
[[c0,c3,c11],[c1,c1,c9,c16],[c0,c1,c1806],[c6,c16,c1079],[c2,c4,c60,c1076],[c96,c3003],[c0,c8,c75,c210,c316],[c3,c15,c23,c479,c850],[c1,c9,c22,c679,c2269]],
[[c1,c39],[c8,c8,c8],[c2,c2,c6,c8,c8],[c0,c2,c8,c1348],[c1,c3,c2995],[c0,c3525],[c1,c1,c10,c53,c118,c258],[c1,c66,c3529],[c215,c318,c3041]],
[],
[[c97]],
[[c0,c1,c1,c9],[c1,c5,c5,c12],[c0,c5,c1273],[c85,c1456],[c0,c2,c6,c25,c971],[c5,c3433],[c0,c3696],[c2319,c2882]],
[[c98]],
[],
[[c1,c2,c2,c3],[c2,c472],[c0,c2081],[c1,c2825]],
[[c0,c55],[c1,c1,c243],[c1,c2,c1382]],
[[c6,c10],[c903],[c2,c3,c566],[c0,c5,c1999],[c1,c2,c260,c456],[c15,c41,c2131],[c2,c30,c38,c2166],[c1,c1933,c2607],[c2,c56,c3590]],
[]]
theorem b19x513ok : batch 19 513 b19x513 = true := rfl
include ws in
theorem b19x513cov : Covers 19 513 529 := batch_spec (ws c7.property) 513 b19x513 b19x513ok
def b19x529 : List (List (List PN)) := [
[[c8,c8],[c1,c4,c5,c8],[c0,c13,c419],[c3,c2568]],
[[c0,c2,c15],[c1164],[c2205]],
[[c1,c1,c16]],
[],
[[c5,c12],[c3,c4,c31]],
[[c0,c1,c23],[c3,c361]],
[[c2,c27],[c1,c1,c9,c13],[c0,c1,c1680],[c4,c2571],[c0,c1,c9,c109,c242],[c11,c80,c2251],[c3723],[c0,c22,c3584],[c3,c10,c10,c2071,c989]],
[],
[[c1,c40],[c12,c62]],
[[c0,c56],[c1,c2,c161],[c2318],[c0,c2820]],
[[c3,c3,c4]],
[],
[[c99]],
[[c0,c57],[c1094],[c2,c6,c385],[c0,c1,c9,c1376],[c4,c12,c21,c513],[c107,c2866],[c0,c36,c461,c1334],[c3804],[c1,c1,c88,c1097,c1861]],
[[c1,c41],[c4,c5,c23],[c1,c1,c1392]],
[]]
theorem b19x529ok : batch 19 529 b19x529 = true := rfl
include ws in
theorem b19x529cov : Covers 19 529 545 := batch_spec (ws c7.property) 529 b19x529 b19x529ok
def b19x545 : List (List (List PN)) := [
[[c2,c28],[c3,c8,c19],[c1,c2,c2,c418],[c2,c15,c21,c64]],
[[c0,c1,c3,c5],[c4,c4,c38],[c4,c26,c69]],
[[c100],[c0,c1,c243],[c3,c1572],[c189,c571]],
[],
[[c1,c1,c17],[c0,c1,c5,c46],[c2416],[c0,c21,c1652],[c2,c3,c19,c19,c185],[c0,c19,c3165],[c16,c3511],[c3,c3757]],
[[c0,c2,c2,c4],[c2,c3,c102],[c1,c9,c616]],
[],
[],
[[c3,c21],[c2,c324]],
[[c0,c58],[c12,c71]],
[[c1,c2,c11]],
[],
[[c101]],
[[c0,c1,c1,c10],[c1,c3,c3,c35]],
[[c5,c13],[c934],[c5,c1042],[c1,c1,c2,c1728],[c0,c1,c5,c6,c38,c75],[c14,c34,c74,c168]],
[]]
theorem b19x545ok : batch 19 545 b19x545 = true := rfl
include ws in
theorem b19x545cov : Covers 19 545 561 := batch_spec (ws c7.property) 545 b19x545 b19x545ok
def b19x561 : List (List (List PN)) := [
[[c1,c4,c6],[c0,c3,c175],[c1,c1,c8,c301],[c1,c2881],[c0,c22,c146,c262],[c15,c487,c1405],[c2,c83,c533,c791],[c1,c2475,c2394],[c3,c17,c3700]],
[[c0,c59]],
[[c102],[c0,c2,c3,c32],[c5,c1331],[c3,c2494]],
[],
[[c2,c29],[c1,c4,c71],[c2229],[c0,c2751],[c1,c1,c3049],[c0,c1,c10,c3083],[c3,c3639],[c13,c1080,c2701],[c1,c1,c2913,c2201],[c1,c5,c3873],[c3960],[c0,c258,c548,c3524],[c1998,c3848],[c1,c3,c4,c65,c1896,c3402]],
[[c0,c60],[c4,c217],[c0,c2007],[c1,c22,c1370],[c24,c2662],[c1,c1419,c1270],[c100,c3254],[c2,c2,c3,c8,c3291],[c2,c11,c15,c911,c1811]],
[],
[],
[[c103]],
[],
[[c104],[c0,c1,c254],[c2,c2,c5,c161],[c2,c2679],[c0,c9,c2771],[c1,c1,c2,c3,c5,c2508]],
[],
[[c1,c42],[c9,c89]],
[[c0,c3,c12],[c2,c458]],
[[c2,c2,c8]],
[]]
theorem b19x561ok : batch 19 561 b19x561 = true := rfl
include ws in
theorem b19x561cov : Covers 19 561 577 := batch_spec (ws c7.property) 561 b19x561 b19x561ok
def b19x577 : List (List (List PN)) := [
[[c105]],
[[c0,c6,c6],[c6,c164],[c0,c2,c1409],[c1,c2807],[c0,c2,c3099],[c1,c1,c10,c12,c2322],[c1,c1978,c2238],[c0,c1287,c3224],[c9,c52,c3605]],
[[c1,c43],[c1059],[c3,c1450]],
[],
[[c3,c22],[c984],[c10,c684],[c1,c2577]],
[[c0,c1,c24],[c14,c79]],
[[c4,c15],[c1,c491]],
[],
[[c1,c1,c2,c5],[c1,c3,c3,c33]],
[[c0,c61],[c1,c623]],
[[c106],[c0,c605],[c2198]],
[],
[],
[[c0,c2,c16],[c3,c9,c23],[c1,c2,c26,c49],[c3021],[c2,c14,c2408],[c0,c15,c57,c1803],[c10,c3516],[c2578,c2430]],
[[c1,c44],[c17,c48]],
[]]
theorem b19x577ok : batch 19 577 b19x577 = true := rfl
include ws in
theorem b19x577cov : Covers 19 577 593 := batch_spec (ws c7.property) 577 b19x577 b19x577ok
def b19x593 : List (List (List PN)) := [
[[c107]],
[],
[[c2,c3,c6]],
[],
[[c1,c45],[c19,c44]],
[[c0,c5,c8],[c2,c4,c64],[c1,c1,c3,c6,c68],[c0,c1,c192,c260],[c86,c2520],[c2,c6,c10,c2710],[c0,c2035,c2219],[c45,c3621]],
[[c108],[c0,c615],[c2206],[c0,c28,c1211],[c2,c2,c15,c1773],[c1,c1,c2,c4,c2879],[c1,c33,c3342],[c0,c6,c3686],[c3,c3849],[c1,c4,c9,c62,c75,c2758]],
[],
[[c109]],
[[c0,c3,c13],[c1,c4,c99],[c58,c243],[c1,c2,c2354],[c37,c2576],[c2,c273,c2165],[c270,c3112],[c3,c1798,c2479],[c2,c66,c174,c2802],[c1,c1668,c3425],[c5,c46,c3785]],
[[c1,c1,c18]],
[],
[[c2,c4,c4],[c0,c4,c8,c9],[c1,c2028],[c9,c13,c768]],
[[c0,c1,c25],[c1264],[c2,c6,c495],[c0,c1,c1,c35,c341],[c1,c22,c26,c864],[c431,c2670],[c0,c3680],[c1,c2,c11,c3531],[c0,c4,c2862,c2247],[c1,c2,c2,c34,c540,c3030],[c0,c2,c4,c9,c3851],[c1758,c3855],[c0,c2,c6,c17,c65,c3797],[c1,c1,c4,c30,c3953],[c1,c2,c691,c3961],[c2302,c3977],[c0,c13,c74,c3127,c3667],[c2,c3,c43,c355,c3079,c3466]],
[[c110],[c0,c1,c266],[c2272]],
[]]
theorem b19x593ok : batch 19 593 b19x593 = true := rfl
include ws in
theorem b19x593cov : Covers 19 593 609 := batch_spec (ws c7.property) 593 b19x593 b19x593ok
def b19x609 : List (List (List PN)) := [
[[c1,c3,c9],[c0,c14,c39],[c83,c164]],
[[c0,c2,c17],[c19,c55],[c0,c73,c79],[c12,c37,c187],[c1,c8,c2689]],
[[c5,c14],[c981],[c18,c391],[c1,c2,c4,c1190],[c0,c31,c2217],[c322,c2512]],
[],
[[c111]],
[[c0,c62],[c14,c68],[c0,c2,c6,c247],[c15,c2049]],
[[c1,c2,c12]],
[],
[[c112]],
[[c0,c1,c26],[c2,c3,c4,c15]],
[[c113],[c0,c1,c3,c53],[c75,c161],[c3,c33,c654],[c2,c2,c2870]],
[],
[],
[[c0,c63],[c1,c645],[c0,c3,c13,c111],[c2,c2,c2344],[c2,c30,c72,c160],[c29,c110,c1673],[c4,c3586],[c3808],[c19,c31,c3461],[c0,c1,c51,c638,c2989],[c4,c2464,c3366],[c0,c27,c650,c3635],[c1,c1,c2,c4,c20,c221,c3574],[c0,c1,c521,c3923],[c2,c2,c37,c478,c2405,c3044],[c2,c41,c2452,c3832],[c0,c4018],[c2,c4019],[c0,c1,c3,c130,c3118,c3664],[c30,c30,c3996],[c4,c30,c3307,c3499],[c0,c12,c3020,c3673],[c2,c2,c362,c3916]],
[[c3,c23],[c2,c5,c42],[c1,c28,c140]],
[]]
theorem b19x609ok : batch 19 609 b19x609 = true := rfl
include ws in
theorem b19x609cov : Covers 19 609 625 := batch_spec (ws c7.property) 609 b19x609 b19x609ok
def b19x625 : List (List (List PN)) := [
[[c2,c2,c2,c2],[c2,c2,c2,c3,c8],[c2,c2,c1351],[c0,c2,c2665],[c127,c2407],[c3597],[c3722]],
[[c0,c64],[c5,c206]],
[],
[],
[[c6,c11],[c990],[c3,c3,c13,c23],[c3,c4,c1647],[c151,c1833],[c2,c2,c2,c3,c2605],[c2,c2,c3488],[c0,c2,c3710],[c1,c20,c2124,c2181],[c2,c167,c3690],[c1,c1,c455,c3726],[c1,c2,c2,c3,c6,c321,c614,c2334]],
[[c0,c1,c1,c2,c3],[c1,c15,c41],[c131,c152]],
[[c114]],
[],
[[c1,c46],[c1114],[c3,c1491],[c1,c1,c2,c16,c248],[c1,c11,c2622],[c0,c2,c9,c124,c1034],[c1,c3,c532,c2515],[c2,c78,c208,c2402]],
[[c0,c65],[c1,c1,c283],[c1,c4,c1105]],
[[c2,c30],[c15,c53]],
[],
[[c3,c3,c5],[c0,c3,c180],[c2352]],
[[c0,c4,c9],[c1227],[c13,c745],[c1,c1,c2,c1910],[c0,c1,c3139],[c2,c2,c823,c1250],[c0,c2,c402,c2814],[c1,c591,c3333],[c3,c12,c12,c3551],[c2,c2,c6,c12,c698,c2867],[c0,c2,c44,c1429,c3320],[c311,c3903]],
[[c1,c1,c19]],
[]]
theorem b19x625ok : batch 19 625 b19x625 = true := rfl
include ws in
theorem b19x625cov : Covers 19 625 641 := batch_spec (ws c7.property) 625 b19x625 b19x625ok
def b19x641 : List (List (List PN)) := [
[[c115]],
[[c0,c1,c27],[c1284],[c2286]],
[[c116],[c0,c1,c2,c2,c20],[c2,c1852],[c1,c137,c463],[c502,c1578],[c2,c1256,c1300],[c3692],[c0,c3767],[c3,c11,c1846,c2275],[c208,c3729],[c0,c1,c5,c273,c558,c2624],[c13,c34,c321,c1904,c1033],[c3985]],
[],
[[c1,c2,c13],[c0,c860],[c79,c185],[c1,c1,c2510],[c1,c3,c19,c1969],[c22,c817,c690],[c69,c776,c1250]],
[],
[[c117],[c0,c3,c137],[c52,c209],[c13,c1927]],
[],
[[c4,c16],[c1,c5,c65],[c3,c1570],[c1,c2711]],
[[c0,c2,c2,c5],[c1,c2,c8,c18],[c0,c40,c271],[c83,c1509]],
[[c1,c3,c10]],
[],
[[c118]],
[[c0,c1,c28],[c1292]],
[[c2,c31],[c1,c6,c56],[c3,c1602],[c2955],[c2,c12,c2330],[c0,c9,c179,c1309],[c3687]],
[]]
theorem b19x641ok : batch 19 641 b19x641 = true := rfl
include ws in
theorem b19x641cov : Covers 19 641 657 := batch_spec (ws c7.property) 641 b19x641 b19x641ok
def b19x657 : List (List (List PN)) := [
[[c1,c1,c20],[c0,c1,c9,c29],[c2,c15,c353],[c0,c1,c5,c6,c876],[c36,c2797],[c3,c3,c4,c5,c2506]],
[[c0,c3,c14],[c1251],[c3,c1590],[c1,c1,c8,c1380],[c0,c1,c2,c2,c5,c19,c183],[c2,c59,c117,c718]],
[[c119],[c0,c10,c41],[c3,c4,c500]],
[],
[[c120]],
[[c0,c66],[c1203],[c2,c1682],[c1,c9,c10,c11,c15],[c287,c1737],[c4,c23,c2684],[c1,c2,c3509]],
[[c1,c5,c6]],
[],
[],
[[c0,c1,c1,c11],[c1,c8,c75],[c2,c52,c96]],
[[c8,c9],[c1,c3,c106],[c25,c422],[c1,c12,c41,c46],[c0,c8,c2753],[c2,c3439],[c0,c1,c5,c275,c2207],[c3,c4,c81,c3180]],
[],
[[c1,c47],[c1146],[c3,c16,c110],[c0,c2,c8,c14,c80],[c1,c3217],[c3547],[c3685]],
[[c0,c2,c18],[c10,c120]],
[[c4,c17],[c2,c2,c3,c20],[c0,c2,c6,c299],[c5,c2514],[c0,c315,c1520],[c1,c1,c407,c2003],[c0,c1,c3652],[c5,c17,c3556],[c4,c6,c1136,c3027],[c1,c3,c5,c18,c1259,c2555],[c0,c27,c1288,c3502],[c96,c3456,c2278],[c3995],[c0,c47,c2055,c3706],[c1,c1,c89,c3970],[c1,c2,c2393,c3906]],
[]]
theorem b19x657ok : batch 19 657 b19x657 = true := rfl
include ws in
theorem b19x657cov : Covers 19 657 673 := batch_spec (ws c7.property) 657 b19x657 b19x657ok
def b19x673 : List (List (List PN)) := [
[[c121]],
[[c0,c67],[c3,c367]],
[],
[],
[[c122]],
[[c0,c1,c29],[c2,c2,c2,c40],[c0,c1,c2,c2,c4,c73],[c2,c85,c960],[c80,c2598],[c2,c13,c3160],[c33,c281,c2308]],
[[c3,c24],[c4,c200]],
[],
[[c1,c48],[c11,c82]],
[[c0,c4,c10],[c5,c6,c23],[c1,c4,c8,c92],[c5,c20,c880],[c727,c1281],[c9,c11,c18,c1353],[c0,c2,c21,c3177],[c6,c793,c2915],[c2,c139,c3520]],
[[c123],[c0,c2,c191],[c3,c15,c156]],
[],
[[c2,c32],[c1,c3,c123],[c2306],[c0,c2810],[c1,c43,c2152],[c0,c3500],[c1,c3663],[c3823],[c1,c19,c3703],[c0,c5,c3869],[c36,c2196,c3268],[c0,c12,c75,c3810],[c8,c13,c3933],[c0,c1,c2,c10,c3951],[c3290,c690,c3288],[c0,c8,c10,c3984],[c1,c2,c2,c5,c148,c3952],[c2,c4,c24,c100,c3971],[c1439,c3994],[c0,c6,c27,c2246,c3401],[c8,c260,c3865],[c2,c135,c2446,c2852],[c0,c3,c12,c30,c966,c2724],[c1,c2,c25,c25,c864,c2503],[c0,c7,c25,c3759]],
[[c0,c3,c3,c3],[c2,c3,c3,c24]],
[[c1,c49],[c1160],[c3,c4,c451],[c0,c28,c1318],[c1,c1,c2,c9,c44,c88],[c1,c165,c2636],[c2,c3,c10,c543,c1087],[c0,c4,c106,c3294],[c11,c113,c3497]],
[]]
theorem b19x673ok : batch 19 673 b19x673 = true := rfl
include ws in
theorem b19x673cov : Covers 19 673 689 := batch_spec (ws c7.property) 673 b19x673 b19x673ok
def b19x689 : List (List (List PN)) := [
[[c5,c15],[c1040],[c2133]],
[[c0,c1,c2,c8],[c1364],[c1,c10,c560],[c0,c16,c27,c127],[c2,c5,c5,c2203],[c5,c15,c225,c552]],
[[c124],[c0,c1,c11,c15],[c3,c1675],[c2,c133,c276]],
[],
[[c1,c1,c3,c4],[c1,c807],[c0,c2,c2,c933],[c2,c2857]],
[[c0,c68],[c1,c700],[c0,c6,c1006],[c1,c3,c4,c19,c116],[c2,c3244],[c3588],[c1809,c2487],[c1,c4,c805,c2768],[c0,c2853,c2687],[c25,c3837]],
[[c2,c33],[c1100],[c2,c1605],[c1,c1,c2388],[c1,c3207],[c3,c12,c32,c1690],[c0,c1,c9,c33,c2669],[c729,c3344]],
[],
[[c6,c12],[c1,c1,c226],[c1,c6,c774]],
[[c0,c69],[c2,c4,c67],[c1,c2006],[c3014],[c1,c21,c2396],[c0,c5,c18,c2653],[c4,c3594],[c1,c3774]],
[[c1,c50],[c5,c204]],
[],
[[c125]],
[],
[],
[]]
theorem b19x689ok : batch 19 689 b19x689 = true := rfl
include ws in
theorem b19x689cov : Covers 19 689 705 := batch_spec (ws c7.property) 689 b19x689 b19x689ok
def b19x705 : List (List (List PN)) := [
[[c1,c2,c14],[c0,c6,c104]],
[[c0,c70],[c1,c1,c310],[c1,c2,c1510]],
[[c3,c25],[c1081],[c2,c3,c3,c156],[c3,c4,c6,c13,c24],[c1,c10,c2630],[c0,c9,c732,c658],[c1,c1,c6,c10,c10,c2274],[c1,c10,c13,c3414],[c0,c1005,c3480],[c11,c47,c269,c3166],[c0,c92,c3857],[c3982],[c14,c3964],[c1,c1,c9,c15,c360,c2389,c1936],[c1,c28,c540,c3888],[c3,c2243,c3918],[c3225,c3892],[c3541,c3813]],
[],
[[c126]],
[[c0,c2,c19],[c4,c295]],
[[c1,c1,c21]],
[],
[[c8,c10],[c1046],[c3,c12,c129],[c0,c5,c2048],[c1,c2,c3,c75,c345],[c0,c8,c24,c2420],[c1,c5,c3508],[c0,c13,c313,c2956],[c2,c4,c3791],[c0,c3919],[c19,c62,c3775],[c0,c1,c3962],[c68,c3124,c3322]],
[[c0,c1,c3,c6],[c14,c101]],
[[c2,c4,c5]],
[],
[[c1,c51],[c1183],[c1,c3,c1032],[c0,c2847],[c3350],[c0,c2,c4,c3109],[c783,c2990],[c1375,c3134]],
[[c0,c71],[c1,c2,c10,c12]],
[[c127],[c0,c698],[c2256],[c0,c3,c2279],[c25,c26,c992]],
[]]
theorem b19x705ok : batch 19 705 b19x705 = true := rfl
include ws in
theorem b19x705cov : Covers 19 705 721 := batch_spec (ws c7.property) 705 b19x705 b19x705ok
def b19x721 : List (List (List PN)) := [
[[c3,c26],[c1092],[c39,c215]],
[],
[[c1,c52],[c1188],[c3,c1534],[c1,c2,c21,c525],[c0,c3250],[c6,c42,c2529],[c1,c3,c46,c2999],[c9,c10,c18,c20,c2061],[c116,c252,c3005],[c0,c5,c11,c915,c2996],[c3,c17,c54,c3649],[c6,c3938],[c0,c3980],[c1,c2,c5,c5,c5,c3896]],
[],
[[c2,c2,c9],[c0,c2,c279],[c1,c6,c6,c113],[c6,c94,c236],[c2,c4,c12,c1845],[c1,c184,c2608],[c83,c3353],[c2,c2,c3683],[c1,c1,c2,c3,c3,c19,c165,c1843],[c1,c3,c149,c3670]],
[[c0,c1,c4,c4],[c2,c4,c91],[c48,c360],[c1,c2,c98,c182],[c0,c289,c1669],[c3,c3465]],
[[c128],[c0,c1,c307],[c5,c1441],[c116,c911]],
[],
[],
[[c0,c2,c20],[c3,c434],[c0,c1,c2,c1074],[c5,c2612]],
[[c6,c13],[c1059],[c3,c1450]],
[],
[[c129]],
[[c0,c72],[c1251],[c3,c1590],[c1,c1,c8,c1380],[c0,c1,c2,c2,c5,c19,c183],[c2,c59,c117,c718]],
[[c1,c2,c3,c3],[c3,c5,c55],[c2387],[c0,c22,c1582],[c2,c2,c12,c2076]],
[]]
theorem b19x721ok : batch 19 721 b19x721 = true := rfl
include ws in
theorem b19x721cov : Covers 19 721 737 := batch_spec (ws c7.property) 721 b19x721 b19x721ok
def b19x737 : List (List (List PN)) := [
[[c4,c18],[c1078],[c2,c1593],[c1,c1,c56,c268],[c0,c1,c2,c2873],[c1178,c2155],[c0,c3669],[c21,c275,c2973],[c4,c9,c1858,c2273],[c3097,c2976],[c0,c4,c111,c1469,c2735],[c6,c53,c181,c3567]],
[[c0,c1,c1,c12],[c1,c897]],
[[c130]],
[],
[],
[[c0,c3,c15],[c1298],[c91,c129],[c1,c1,c2443],[c1,c38,c2221]],
[[c131],[c0,c2,c2,c4,c8],[c2,c1867],[c3,c2633]],
[],
[[c2,c34],[c1,c624]],
[[c0,c73],[c9,c123]],
[[c1,c1,c22]],
[],
[[c3,c27],[c14,c65]],
[[c0,c1,c2,c2,c2],[c2,c2,c215]],
[[c132],[c0,c1,c317],[c2,c27,c134],[c0,c1,c1,c6,c31,c43],[c1,c11,c2798]],
[]]
theorem b19x737ok : batch 19 737 b19x737 = true := rfl
include ws in
theorem b19x737cov : Covers 19 737 753 := batch_spec (ws c7.property) 737 b19x737 b19x737ok
def b19x753 : List (List (List PN)) := [
[[c1,c53],[c1206],[c1,c1,c3,c4,c4,c11],[c1,c4,c39,c262],[c0,c778,c1104],[c2,c754,c2023],[c1,c3677],[c2,c2,c2,c3,c4,c447,c1562],[c1,c1,c2,c2,c5,c24,c196,c1907],[c1,c2,c130,c3743]],
[[c0,c5,c9],[c1291],[c18,c619],[c1,c2,c2298],[c10,c35,c1387]],
[[c2,c35],[c3,c11,c17],[c2252],[c0,c14,c1633],[c25,c172,c178],[c0,c1,c275,c2017],[c3701]],
[],
[[c133]],
[[c0,c74],[c2,c2,c2,c3,c8],[c2,c2,c1351],[c0,c2,c2665],[c127,c2407],[c3597],[c3722]],
[[c1,c4,c8]],
[],
[[c134]],
[[c0,c1,c30],[c12,c111],[c0,c3,c1435],[c15,c2146]],
[[c3,c28],[c2,c2,c110],[c1,c1,c2,c5,c111],[c0,c1,c2739],[c2,c5,c63,c1198],[c6,c29,c2855],[c3738],[c0,c2,c3742],[c3,c118,c163,c2926],[c2,c10,c2567,c2720]],
[],
[[c1,c1,c2,c6],[c1,c855],[c0,c2,c1711],[c1,c4,c2397],[c3426],[c0,c1,c453,c2176],[c3755],[c0,c1,c1,c286,c3219],[c1,c3884],[c9,c166,c3676],[c1,c1,c3,c3,c262,c3624],[c1,c3,c3965],[c6,c3986],[c1,c3,c3,c2171,c3796],[c3,c9,c82,c3955],[c1,c5,c4010],[c3644,c3827],[c2,c104,c145,c209,c3866],[c4,c2708,c3921],[c239,c1838,c3839]],
[[c0,c75],[c1,c740],[c0,c2,c2,c2,c8,c21],[c2,c2,c23,c791]],
[[c5,c16],[c1095],[c3,c1478],[c1,c2,c2,c6,c436],[c2,c3143],[c24,c104,c1513],[c109,c3208],[c2008,c2742]],
[]]
theorem b19x753ok : batch 19 753 b19x753 = true := rfl
include ws in
theorem b19x753cov : Covers 19 753 769 := batch_spec (ws c7.property) 753 b19x753 b19x753ok
def b19x769 : List (List (List PN)) := [
[[c135]],
[[c0,c2,c3,c4],[c1,c11,c52],[c2,c39,c126]],
[[c1,c54],[c1217],[c1,c3,c1068],[c0,c16,c49,c54],[c1,c2,c9,c12,c881],[c0,c1184,c1957],[c1,c33,c3378]],
[],
[[c136]],
[[c0,c1,c1,c13],[c1,c4,c157],[c9,c1357],[c3,c8,c1783],[c2,c5,c10,c1908],[c55,c3087],[c0,c12,c268,c2267],[c2,c2,c1645,c2509]],
[[c2,c2,c10]],
[],
[[c1,c3,c11],[c0,c6,c110],[c1,c1,c15,c190],[c1,c65,c1163],[c5,c15,c2368]],
[[c0,c76]],
[],
[],
[[c4,c19],[c1,c2,c8,c13],[c0,c2129],[c27,c1880],[c0,c1,c3,c2854],[c19,c59,c2156],[c3717],[c0,c9,c3638],[c1865,c3338],[c1,c3,c23,c107,c3300],[c6,c1963,c3482],[c0,c1,c3954],[c2,c1651,c3829]],
[[c0,c6,c8],[c5,c9,c16],[c1,c2019],[c9,c20,c532],[c4,c305,c674]],
[],
[]]
theorem b19x769ok : batch 19 769 b19x769 = true := rfl
include ws in
theorem b19x769cov : Covers 19 769 785 := batch_spec (ws c7.property) 769 b19x769 b19x769ok
def b19x785 : List (List (List PN)) := [
[[c2,c36],[c4,c236]],
[[c0,c1,c31],[c3,c3,c8,c8]],
[[c137],[c0,c1,c3,c4,c9],[c2392],[c0,c4,c9,c987],[c5,c131,c1261]],
[],
[[c1,c55],[c16,c64]],
[[c0,c2,c21],[c8,c175]],
[[c3,c29],[c1149],[c6,c29,c31]],
[],
[[c5,c17],[c1118],[c8,c924],[c1,c2,c2194],[c12,c2764],[c2,c2,c27,c36,c407],[c2,c12,c25,c2628],[c196,c3411]],
[[c0,c77],[c27,c44]],
[[c1,c2,c15]],
[],
[[c138]],
[],
[[c6,c14],[c1,c598]],
[]]
theorem b19x785ok : batch 19 785 b19x785 = true := rfl
include ws in
theorem b19x785cov : Covers 19 785 801 := batch_spec (ws c7.property) 785 b19x785 b19x785ok
def b19x801 : List (List (List PN)) := [
[[c1,c1,c23],[c0,c1,c518],[c3,c8,c586]],
[[c0,c78],[c1,c14,c35],[c2,c5,c786]],
[[c4,c20],[c21,c43]],
[],
[[c2,c3,c8],[c0,c24,c25],[c1,c3,c1339],[c0,c2964],[c1,c1,c44,c2066],[c1,c24,c3152],[c17,c3538],[c3,c851,c3151]],
[[c0,c5,c10]],
[[c1,c56],[c4,c6,c25],[c2304],[c0,c2809],[c1,c10,c51,c660],[c2,c2,c3302],[c1,c2,c3568]],
[],
[[c139]],
[],
[[c140],[c0,c1,c1,c5,c16],[c1,c29,c255]],
[],
[[c1,c57],[c15,c71]],
[[c0,c4,c11],[c2,c583]],
[[c2,c37],[c1189],[c2214]],
[]]
theorem b19x801ok : batch 19 801 b19x801 = true := rfl
include ws in
theorem b19x801cov : Covers 19 801 817 := batch_spec (ws c7.property) 801 b19x801 b19x801ok
def b19x817 : List (List (List PN)) := [
[],
[[c0,c79],[c2,c13,c25]],
[[c1,c1,c3,c5],[c1,c874],[c0,c2,c10,c299],[c3108],[c3392]],
[],
[[c141]],
[[c0,c1,c32],[c1386],[c5,c1485],[c1,c2779]],
[[c142],[c0,c1,c2,c90],[c3,c1782],[c1,c21,c1525],[c2,c5,c88,c694],[c16,c813,c755],[c3702],[c0,c2,c2,c529,c2760]],
[],
[[c1,c2,c2,c4],[c2,c6,c65],[c2429],[c0,c17,c1771],[c3374],[c0,c4,c38,c63,c336],[c34,c40,c2773]],
[[c0,c3,c16],[c10,c137],[c0,c1,c17,c185],[c2,c2796]],
[[c143],[c0,c757],[c2303]],
[],
[[c144]],
[[c0,c2,c22],[c1356],[c65,c206],[c1,c33,c1106],[c2,c2,c2927]],
[[c1,c58],[c1249],[c3,c1588],[c1,c2,c40,c306],[c0,c3,c3,c3,c57,c127],[c1,c3,c3,c4,c8,c1932],[c0,c3,c17,c3327],[c187,c259,c2655],[c215,c3665],[c6,c50,c2012,c2353],[c0,c1,c3,c191,c502,c3050],[c9,c92,c3858],[c2,c4,c10,c3017,c3146],[c0,c3,c3,c9,c240,c370,c3424],[c3,c4,c5,c98,c3201,c2885],[c366,c3492,c3398],[c1,c951,c2021,c3787],[c26,c1410,c3959],[c4,c8,c8,c22,c295,c3748]],
[]]
theorem b19x817ok : batch 19 817 b19x817 = true := rfl
include ws in
theorem b19x817cov : Covers 19 817 833 := batch_spec (ws c7.property) 817 b19x817 b19x817ok
def b19x833 : List (List (List PN)) := [
[[c3,c3,c6],[c0,c1,c3,c90],[c2,c52,c102],[c0,c2975],[c2,c6,c12,c52,c71],[c0,c3555],[c3752]],
[[c0,c1,c33],[c10,c153],[c0,c3,c11,c152],[c3068],[c1,c258,c1507],[c0,c14,c65,c1944],[c2434,c2000],[c30,c2038,c1598]],
[[c2,c38],[c1,c671]],
[],
[],
[[c0,c80],[c1,c2,c233],[c6,c1494],[c1,c2,c8,c9,c158],[c17,c194,c447],[c0,c2,c4,c6,c122,c362],[c1,c50,c1440,c546],[c97,c3560],[c0,c12,c3768],[c1,c3,c4,c38,c1082,c2418],[c0,c138,c3856],[c1,c881,c2675,c2770],[c0,c8,c3978],[c26,c41,c3941],[c14,c4001],[c264,c3987]],
[[c145],[c0,c11,c43],[c5,c1414],[c2,c4,c1934],[c3323],[c0,c2,c3,c9,c40,c547],[c3707]],
[],
[[c9,c9],[c1,c1,c9,c16],[c0,c1,c1806],[c6,c16,c1079],[c2,c4,c60,c1076],[c96,c3003],[c0,c8,c75,c210,c316],[c3,c15,c23,c479,c850],[c1,c9,c22,c679,c2269]],
[[c0,c81],[c3,c10,c26],[c2,c1855],[c3,c2626]],
[[c1,c59],[c1258],[c1,c3,c1124],[c0,c45,c1240],[c2,c573,c803],[c0,c1,c1,c3,c10,c67,c335],[c1,c2,c3617]],
[],
[[c2,c5,c5],[c0,c1,c5,c54],[c88,c228],[c3031],[c1,c186,c1569],[c0,c3504]],
[[c0,c1,c1,c14],[c1,c957],[c0,c2,c1797],[c1,c10,c2161],[c2,c240,c1695]],
[[c3,c4,c4]],
[]]
theorem b19x833ok : batch 19 833 b19x833 = true := rfl
include ws in
theorem b19x833cov : Covers 19 833 849 := batch_spec (ws c7.property) 833 b19x833 b19x833ok
def b19x849 : List (List (List PN)) := [
[[c1,c60],[c1260],[c3,c1599],[c1,c1,c2,c1979],[c0,c1,c3167],[c3,c314,c2280],[c527,c3107],[c566,c3365]],
[[c0,c2,c2,c6],[c2,c685]],
[[c8,c11],[c1144],[c12,c695],[c1,c2646]],
[],
[[c146]],
[[c0,c3,c17],[c1,c2,c12,c12],[c0,c12,c15,c36],[c3106],[c4,c75,c1693],[c0,c8,c102,c2024],[c11,c14,c3228],[c0,c1,c1,c4,c26,c32,c2290],[c1,c3878],[c2,c4,c3876],[c82,c3885],[c3,c5,c5,c6,c3844],[c1,c5,c16,c65,c653,c3348],[c3,c79,c3957],[c5,c4007],[c148,c1666,c1321,c3385],[c0,c4013],[c6,c15,c4008]],
[],
[],
[[c147]],
[[c0,c1,c4,c5],[c10,c167]],
[[c148],[c0,c1,c354],[c2375],[c0,c2863],[c1,c3245],[c4,c46,c2658],[c11,c13,c3164]],
[],
[[c1,c3,c12],[c0,c25,c29],[c2,c12,c403],[c0,c1,c1,c58,c334],[c1,c4,c3064]],
[[c0,c82],[c1,c9,c55],[c3,c13,c270]],
[[c149],[c0,c2,c5,c29],[c2367],[c0,c18,c41,c59],[c3357],[c0,c1,c3,c3238],[c23,c628,c2025]],
[]]
theorem b19x849ok : batch 19 849 b19x849 = true := rfl
include ws in
theorem b19x849cov : Covers 19 849 865 := batch_spec (ws c7.property) 849 b19x849 b19x849ok
def b19x865 : List (List (List PN)) := [
[[c2,c39],[c1,c687]],
[[c0,c83],[c30,c41]],
[[c1,c6,c6]],
[],
[[c4,c21],[c15,c63]],
[[c0,c1,c2,c9],[c1472]],
[[c5,c18],[c9,c102]],
[],
[[c1,c1,c24],[c0,c1,c2,c4,c21],[c2580],[c0,c3,c2596],[c5,c6,c23,c1253],[c1128,c2338],[c0,c11,c38,c271,c454],[c1,c3800]],
[],
[[c2,c2,c2,c3],[c1,c1,c2,c2,c4,c4],[c0,c1,c2,c4,c9,c29],[c13,c19,c1047],[c1,c2,c2,c5,c9,c1278],[c2,c31,c136,c1492],[c0,c28,c35,c3011],[c4,c191,c268,c2199],[c0,c2,c76,c1526,c2370],[c1,c10,c3886],[c1486,c3814],[c18,c184,c3840],[c190,c2422,c3517]],
[],
[[c150]],
[[c0,c84],[c2,c16,c21],[c1,c65,c94]],
[[c1,c61],[c31,c36]],
[]]
theorem b19x865ok : batch 19 865 b19x865 = true := rfl
include ws in
theorem b19x865cov : Covers 19 865 881 := batch_spec (ws c7.property) 865 b19x865 b19x865ok
def b19x881 : List (List (List PN)) := [
[[c151]],
[[c0,c1,c1,c3,c3],[c1,c3,c284],[c2581],[c0,c177,c753],[c54,c2654],[c8,c22,c24,c1345],[c0,c3,c3,c137,c2521],[c3,c25,c3537],[c1,c2,c34,c1880,c1892],[c0,c3926],[c342,c3847],[c88,c2778,c3220],[c1,c228,c3904]],
[[c152],[c0,c1,c1,c2,c38],[c1,c2142],[c22,c2068]],
[],
[[c1,c2,c16],[c0,c1008],[c27,c668],[c1,c4,c2228],[c3377],[c0,c1,c8,c3117],[c61,c329,c1955]],
[[c0,c85]],
[[c153],[c0,c792],[c22,c577],[c1,c1,c2470],[c1,c3243],[c3562],[c2,c3,c3,c426,c1619]],
[],
[[c3,c30],[c1207],[c2225]],
[[c0,c2,c23],[c5,c312],[c0,c1,c2,c2,c430],[c2,c21,c1603],[c1,c913,c949]],
[],
[],
[],
[[c0,c1,c34],[c21,c73]],
[[c2,c40]],
[]]
theorem b19x881ok : batch 19 881 b19x881 = true := rfl
include ws in
theorem b19x881cov : Covers 19 881 897 := batch_spec (ws c7.property) 881 b19x881 b19x881ok
def b19x897 : List (List (List PN)) := [
[[c1,c5,c8],[c0,c977],[c5,c1597],[c1,c1,c3,c11,c533],[c1,c2,c4,c12,c1576]],
[[c0,c86],[c1,c2,c3,c48],[c0,c39,c298],[c11,c11,c1018],[c1,c6,c11,c2013],[c830,c2466],[c0,c2,c59,c88,c1638],[c1,c3801],[c0,c9,c31,c3569],[c2,c3910]],
[[c9,c10],[c4,c236]],
[],
[[c6,c15],[c1,c10,c40],[c2327],[c0,c127,c520],[c2,c3161],[c45,c3052]],
[[c0,c4,c12],[c3,c489]],
[[c1,c3,c13]],
[],
[[c2,c41],[c1238],[c2245]],
[[c0,c1,c35],[c5,c336],[c0,c24,c381],[c2,c3,c15,c750],[c0,c1,c1,c43,c46,c72],[c1,c2,c2,c3328],[c0,c2,c3674],[c8,c8,c55,c3218]],
[[c154],[c0,c1,c10,c22],[c5,c1536],[c19,c1949]],
[],
[[c1,c1,c25],[c0,c1,c568],[c2545]],
[[c0,c2,c3,c5],[c32,c49],[c0,c2197]],
[[c155],[c0,c802],[c20,c638],[c1,c2,c2,c3,c978],[c2,c8,c2692],[c0,c1,c4,c4,c2908],[c4,c3631],[c1,c1,c22,c3523],[c0,c1,c4,c3799],[c6,c13,c13,c24,c81,c2454]],
[]]
theorem b19x897ok : batch 19 897 b19x897 = true := rfl
include ws in
theorem b19x897cov : Covers 19 897 913 := batch_spec (ws c7.property) 897 b19x897 b19x897ok
def b19x913 : List (List (List PN)) := [
[[c4,c22]],
[[c0,c87],[c6,c223]],
[[c1,c2,c17]],
[],
[[c3,c31],[c1220],[c2,c5,c563],[c0,c54,c976],[c5,c3040],[c1,c1,c58,c2527],[c0,c1,c10,c65,c2536],[c13,c24,c3417],[c3882],[c0,c2,c891,c3506],[c3956]],
[],
[[c156],[c0,c1,c1,c4,c21],[c1,c5,c1161],[c0,c6,c68,c197],[c1,c3321],[c3,c3,c3341],[c1,c2,c3,c281,c2451],[c0,c22,c483,c2920],[c28,c58,c63,c93,c1009]],
[],
[[c1,c62],[c9,c131]],
[[c0,c88],[c1,c1,c387],[c1,c3,c1486]],
[[c5,c19],[c16,c61]],
[],
[[c2,c2,c11],[c0,c2,c8,c25],[c1,c2169],[c5,c2619]],
[[c0,c89],[c3,c469],[c0,c1,c1812],[c19,c2122]],
[[c1,c1,c26]],
[]]
theorem b19x913ok : batch 19 913 b19x913 = true := rfl
include ws in
theorem b19x913cov : Covers 19 913 929 := batch_spec (ws c7.property) 913 b19x913 b19x913ok
def b19x929 : List (List (List PN)) := [
[[c157]],
[[c0,c1,c2,c10],[c4,c14,c18],[c1,c2145],[c2,c17,c1591],[c1,c1,c4,c4,c23,c364],[c1,c4,c3383],[c3,c3,c3559]],
[],
[],
[[c1,c63],[c5,c8,c20],[c2,c3,c13,c56],[c1,c26,c1417],[c229,c1980],[c179,c2766]],
[[c0,c90],[c1,c826],[c0,c2216],[c5,c33,c787],[c2,c4,c20,c1662],[c21,c3237],[c0,c2,c5,c57,c2661],[c25,c3645]],
[[c2,c4,c6]],
[],
[[c158]],
[[c0,c3,c18],[c1,c8,c78],[c5,c1635],[c10,c2288]],
[[c1,c64],[c4,c299]],
[],
[[c159]],
[[c0,c1,c36],[c11,c145]],
[[c8,c12],[c1,c665]],
[]]
theorem b19x929ok : batch 19 929 b19x929 = true := rfl
include ws in
theorem b19x929cov : Covers 19 929 945 := batch_spec (ws c7.property) 929 b19x929 b19x929ok
def b19x945 : List (List (List PN)) := [
[],
[[c0,c4,c13],[c11,c129],[c0,c1,c1796],[c12,c2284],[c0,c36,c2463]],
[[c160],[c0,c813],[c3,c5,c567],[c0,c8,c72,c90],[c1,c3263],[c54,c72,c1543],[c2,c5,c139,c2543],[c1,c2336,c2453],[c9,c3795],[c1,c2782,c3095],[c14,c3893],[c4,c3944]],
[],
[[c5,c20],[c28,c37]],
[],
[[c1,c65],[c1306],[c1,c3,c4,c8,c18]],
[],
[[c161]],
[[c0,c1,c1,c15],[c1,c1022]],
[[c2,c42],[c1,c731]],
[],
[[c1,c4,c9],[c0,c2,c8,c27],[c1,c3,c6,c312],[c13,c20,c684],[c1,c27,c2544]],
[[c0,c91],[c1,c1,c2,c2,c29],[c1,c2,c1726],[c0,c10,c2321],[c3454],[c0,c3578],[c1,c2,c454,c2842],[c11,c17,c3514],[c2,c65,c3671]],
[[c3,c32],[c21,c52]],
[]]
theorem b19x945ok : batch 19 945 b19x945 = true := rfl
include ws in
theorem b19x945cov : Covers 19 945 961 := batch_spec (ws c7.property) 945 b19x945 b19x945ok
def b19x961 : List (List (List PN)) := [
[[c10,c10],[c2,c10,c29]],
[[c0,c5,c11],[c1,c8,c77],[c10,c1272],[c1,c6,c12,c14,c25],[c4,c3122],[c2,c2,c3332],[c1,c2,c12,c19,c156,c251],[c1232,c3276]],
[[c1,c1,c27]],
[],
[[c2,c43],[c3,c13,c18],[c5,c15,c103]],
[[c0,c1,c3,c8],[c12,c147],[c0,c5,c1308],[c3089],[c2,c3213],[c3575],[c2,c122,c3066],[c0,c6,c50,c55,c61,c172],[c28,c3753],[c3913],[c151,c3826],[c11,c3188,c2941],[c67,c3915],[c2,c2,c96,c1792,c3388],[c2,c3,c6,c339,c3836]],
[[c162],[c0,c1,c5,c46],[c2416],[c0,c21,c1652],[c2,c3,c19,c19,c185],[c0,c19,c3165],[c16,c3511],[c3,c3757]],
[],
[],
[[c0,c2,c24],[c1434],[c2,c41,c98],[c0,c2907],[c2,c4,c28,c29,c63]],
[[c163],[c0,c826],[c78,c176],[c1,c88,c572],[c2,c2,c9,c65,c102],[c0,c2,c3404],[c35,c56,c127,c349],[c1,c2,c3,c3615]],
[],
[[c3,c33],[c2,c505]],
[[c0,c92],[c1365],[c32,c418],[c1,c1,c44,c472],[c0,c1,c2,c3,c10,c13,c108],[c6,c101,c2468],[c1,c3679],[c2,c61,c3486],[c3,c8,c10,c2277,c987],[c0,c3914],[c1,c37,c406,c1127,c2132]],
[[c1,c2,c2,c5],[c2,c711],[c0,c3,c13,c174],[c10,c12,c1062],[c363,c1913],[c1,c504,c2236],[c15,c49,c2932]],
[]]
theorem b19x961ok : batch 19 961 b19x961 = true := rfl
include ws in
theorem b19x961cov : Covers 19 961 977 := batch_spec (ws c7.property) 961 b19x961 b19x961ok
def b19x977 : List (List (List PN)) := [
[[c164]],
[[c0,c1,c37],[c2,c2,c208],[c2,c2054],[c1,c20,c1747],[c3407],[c0,c1,c15,c3057],[c28,c64,c2843]],
[[c4,c23],[c1,c3,c152],[c2373],[c0,c274,c294],[c216,c1958],[c2,c21,c2942],[c3,c3,c61,c2780],[c3,c1766,c2629],[c2,c3831],[c4,c2564,c3022],[c3940],[c0,c5,c17,c654,c3467],[c1,c2,c3963]],
[],
[[c1,c1,c28],[c0,c1,c3,c6,c12],[c2599]],
[[c0,c93],[c1,c3,c6,c20]],
[[c165],[c0,c2,c3,c51],[c2409],[c0,c6,c2174],[c104,c2295]],
[],
[[c2,c44],[c1,c1,c335],[c1,c2115],[c19,c28,c255],[c1,c1,c3121]],
[[c0,c6,c9],[c17,c87],[c0,c1,c1805],[c4,c6,c1802],[c258,c2033],[c1,c1,c2,c2,c3,c2738]],
[[c1,c3,c14]],
[],
[[c8,c13],[c3,c9,c23],[c1,c2,c26,c49],[c3021],[c2,c14,c2408],[c0,c15,c57,c1803],[c10,c3516],[c2578,c2430]],
[[c0,c1,c1,c2,c4],[c1,c3,c3,c3,c13],[c3,c3,c1401],[c0,c1,c2,c2,c3,c13,c113],[c2,c8,c100,c1217],[c3668],[c2,c3,c120,c3038],[c4,c59,c3505],[c2,c41,c3718]],
[[c166],[c0,c1,c1,c158],[c1,c4,c9,c121],[c28,c62,c87],[c22,c176,c360]],
[]]
theorem b19x977ok : batch 19 977 b19x977 = true := rfl
include ws in
theorem b19x977cov : Covers 19 977 993 := batch_spec (ws c7.property) 977 b19x977 b19x977ok
def b19x993 : List (List (List PN)) := [
[[c1,c66],[c1326],[c3,c1664],[c1,c2,c4,c1547],[c0,c3285],[c6,c3384],[c0,c1,c2,c2,c2,c2,c4,c103,c319],[c2,c2,c2,c5,c6,c3280]],
[[c0,c3,c19],[c2,c676],[c0,c21,c487],[c3,c2746],[c0,c10,c223,c386],[c3,c12,c112,c1457],[c0,c1,c21,c38,c2601],[c2924,c2377]],
[[c2,c45],[c6,c199]],
[],
[[c167]],
[[c0,c94],[c2,c632],[c0,c5,c1267],[c9,c2380]],
[],
[],
[[c3,c4,c5],[c0,c1,c500],[c2,c2,c3,c13,c24],[c0,c2,c8,c1831],[c26,c2938],[c1,c3542]],
[[c0,c1,c38],[c1481],[c3,c16,c206],[c0,c112,c801],[c2,c3223],[c3579],[c49,c3371],[c15,c87,c3125],[c1,c1,c14,c2082,c1777],[c0,c1,c1015,c3518],[c4,c1039,c3666],[c0,c1,c3,c1974,c3592],[c2,c42,c84,c328,c3460]],
[[c6,c16]],
[],
[[c1,c2,c18],[c0,c8,c108],[c76,c282]],
[[c0,c95],[c1,c4,c139],[c2465],[c0,c3,c20,c889],[c8,c76,c1411]],
[],
[]]
theorem b19x993ok : batch 19 993 b19x993 = true := rfl
include ws in
theorem b19x993cov : Covers 19 993 1009 := batch_spec (ws c7.property) 993 b19x993 b19x993ok
def b19x1009 : List (List (List PN)) := [
[[c168]],
[[c0,c2,c25],[c3,c15,c22],[c1,c18,c411]],
[[c1,c67],[c5,c6,c27],[c1,c3,c1280]],
[],
[[c169]],
[[c0,c1,c5,c5],[c5,c394],[c0,c2,c2,c15,c51],[c2,c17,c1760],[c1,c1,c139,c1646],[c1,c1729,c1649],[c3765],[c0,c3130,c1588],[c4,c4,c6,c10,c3457]],
[[c2,c3,c9]],
[],
[[c1,c1,c29],[c0,c1,c5,c76],[c2,c2127],[c3,c51,c972],[c6,c8,c60,c404],[c4,c3436],[c0,c3,c711,c2504],[c8,c3728]],
[[c0,c96],[c1,c2,c276],[c4,c4,c5,c86],[c3,c4,c2090],[c1,c1,c8,c2641],[c1,c98,c2903],[c4,c6,c10,c3132],[c1,c1,c20,c30,c77,c1677],[c0,c1,c2,c125,c186,c2718],[c13,c25,c739,c3211],[c0,c17,c40,c110,c306,c2328],[c2,c3,c8,c3928],[c0,c34,c2570,c3627],[c1,c6,c2347,c2421,c2832],[c4014]],
[[c170],[c0,c5,c8,c9],[c2,c3,c6,c144],[c1,c8,c19,c334]],
[],
[[c171]],
[[c0,c3,c20],[c1,c1,c452],[c1,c18,c548]],
[[c1,c4,c10]],
[]]
theorem b19x1009ok : batch 19 1009 b19x1009 = true := rfl
include ws in
theorem b19x1009cov : Covers 19 1009 1025 := batch_spec (ws c7.property) 1009 b19x1009 b19x1009ok
def b19x1025 : List (List (List PN)) := [
[[c2,c2,c12],[c0,c2,c3,c72],[c2533],[c0,c4,c2426],[c3,c3,c3,c2562],[c3,c3,c32,c38,c679],[c3,c61,c128,c1818],[c2,c5,c1642,c2390]],
[],
[[c5,c21],[c1245],[c16,c625],[c1,c4,c15,c382],[c0,c17,c2547],[c3,c3,c3235],[c1,c2,c3,c322,c2097],[c0,c15,c3632],[c14,c1462,c3075]],
[],
[[c1,c3,c3,c3],[c3,c3,c120],[c3,c25,c165]],
[[c0,c2,c26],[c6,c280]],
[[c172],[c0,c10,c60],[c2,c5,c11,c42],[c1,c43,c1176],[c14,c18,c1733]],
[],
[[c173]],
[[c0,c4,c14],[c2,c10,c42],[c1,c5,c8,c122],[c3,c2747],[c0,c9,c2889],[c1,c134,c2785],[c36,c1959,c635]],
[[c1,c1,c2,c8],[c1,c994],[c0,c30,c429],[c3,c10,c1866],[c1,c404,c1539]],
[],
[[c6,c17],[c9,c119]],
[[c0,c1,c39],[c2,c3,c164],[c1,c80,c111]],
[[c174],[c0,c1,c3,c81],[c29,c637],[c1,c4,c9,c895],[c0,c8,c10,c37,c154],[c3601],[c8,c3552],[c1,c106,c294,c2139],[c0,c2,c12,c3681],[c3930],[c6,c2549,c3345],[c0,c22,c33,c69,c154,c2781],[c2933,c3714],[c70,c3481,c2899],[c1,c10,c14,c3947],[c4,c6,c22,c597,c3816],[c1,c3,c3583,c3577],[c20,c2537,c2992,c2978]],
[]]
theorem b19x1025ok : batch 19 1025 b19x1025 = true := rfl
include ws in
theorem b19x1025cov : Covers 19 1025 1041 := batch_spec (ws c7.property) 1025 b19x1025 b19x1025ok
def b19x1041 : List (List (List PN)) := [
[[c1,c68],[c24,c53]],
[[c0,c97],[c1,c5,c126],[c3,c1882],[c6,c63,c324],[c3,c11,c2480]],
[[c3,c34],[c2,c533]],
[],
[],
[[c0,c98],[c12,c122],[c0,c4,c1276],[c1,c3,c2433],[c191,c2175],[c17,c3252]],
[[c1,c69],[c14,c97]],
[],
[[c175]],
[[c0,c1,c2,c2,c3],[c2,c5,c6,c12]],
[[c176],[c0,c1,c4,c57],[c8,c1369],[c3028],[c1,c2,c2,c9,c50,c55],[c2,c8,c3181],[c1,c3,c15,c3247],[c88,c3554],[c0,c3373,c1461],[c2,c4,c52,c3662]],
[],
[],
[[c0,c6,c10],[c2,c4,c99],[c1,c5,c1171]],
[[c2,c46],[c1302],[c13,c16,c33],[c0,c2,c18,c833]],
[]]
theorem b19x1041ok : batch 19 1041 b19x1041 = true := rfl
include ws in
theorem b19x1041cov : Covers 19 1041 1057 := batch_spec (ws c7.property) 1041 b19x1041 b19x1041ok
def b19x1057 : List (List (List PN)) := [
[[c3,c35],[c18,c64]],
[[c0,c8,c8],[c2,c3,c8,c11]],
[[c1,c70],[c1347],[c1,c3,c29,c38],[c2,c2,c2329],[c2,c16,c32,c619],[c1,c4,c4,c3029]],
[],
[[c177]],
[[c0,c1,c1,c16],[c1,c3,c299],[c6,c1727],[c1,c2,c4,c8,c562],[c10,c10,c2382],[c0,c10,c30,c2530],[c1,c6,c29,c3149],[c3,c3,c3715],[c2,c3,c175,c199,c2563],[c0,c1,c4,c36,c3724],[c22,c206,c3761],[c0,c10,c1384,c1466,c2765],[c2,c299,c3925],[c0,c4009],[c13,c646,c1398,c3693],[c2,c4011],[c0,c1,c4,c870,c3966],[c3,c2546,c3974],[c2,c22,c1829,c3934],[c0,c4016],[c1,c1,c9,c2315,c1839,c3354]],
[[c178]],
[],
[[c1,c2,c19],[c0,c1103],[c2501]],
[[c0,c5,c12],[c36,c43],[c0,c1,c25,c140],[c17,c2191],[c0,c12,c12,c27,c110],[c6,c6,c12,c2357]],
[[c4,c24],[c17,c66]],
[],
[[c179]],
[[c0,c2,c27],[c1474],[c2,c21,c214],[c0,c4,c12,c20,c35],[c3395],[c0,c1,c1,c4,c3104],[c1,c2,c3,c14,c3147]],
[[c1,c1,c3,c6],[c1,c999],[c0,c2,c48,c70],[c8,c52,c530],[c1,c2,c5,c2712],[c3623],[c3,c191,c3061],[c0,c57,c3549],[c1,c2,c3,c3777],[c86,c3830],[c0,c1,c5,c2262,c589,c1546],[c2,c6,c83,c3850],[c0,c1,c3990],[c286,c3975]],
[]]
theorem b19x1057ok : batch 19 1057 b19x1057 = true := rfl
include ws in
theorem b19x1057cov : Covers 19 1057 1073 := batch_spec (ws c7.property) 1057 b19x1057 b19x1057ok
def b19x1073 : List (List (List PN)) := [
[[c9,c11],[c2,c3,c101],[c1,c2046],[c2,c2728]],
[[c0,c1,c40],[c6,c309],[c0,c93,c112],[c1,c29,c1583],[c3408],[c0,c6,c36,c2500],[c191,c3278],[c3,c1873,c2681],[c1,c1,c17,c3672],[c1,c3,c3881],[c94,c3877],[c1141,c3841]],
[[c2,c2,c13]],
[],
[[c1,c71],[c23,c60]],
[[c0,c3,c3,c4],[c3,c19,c20],[c2,c2,c2,c2,c186],[c0,c1,c2,c2,c2,c4,c367],[c2,c2,c3195]],
[[c5,c22],[c3,c13,c18],[c5,c15,c103]],
[],
[[c8,c14],[c1,c725]],
[[c0,c99],[c1415],[c2,c33,c120],[c0,c5,c5,c34,c39],[c5,c6,c2597]],
[],
[],
[[c2,c3,c10],[c0,c1,c553],[c55,c432],[c1,c2895]],
[[c0,c1,c41],[c1508],[c1,c1,c2,c3,c8,c21],[c1,c165,c744],[c3,c15,c2610]],
[[c180],[c0,c1,c425],[c73,c247],[c9,c2249]],
[]]
theorem b19x1073ok : batch 19 1073 b19x1073 = true := rfl
include ws in
theorem b19x1073cov : Covers 19 1073 1089 := batch_spec (ws c7.property) 1073 b19x1073 b19x1073ok
def b19x1089 : List (List (List PN)) := [
[[c1,c1,c4,c4],[c1,c4,c182],[c3,c1976],[c1,c186,c572],[c5,c16,c29,c480],[c8,c19,c104,c608]],
[[c0,c2,c28],[c16,c102],[c0,c2,c4,c4,c86],[c4,c2682]],
[[c181],[c0,c877],[c2383]],
[],
[[c182]],
[[c0,c100],[c3,c4,c5,c9]],
[[c1,c2,c20]],
[],
[[c183]],
[[c0,c1,c1,c17],[c1,c1099]],
[[c3,c36],[c1295],[c3,c5,c502],[c0,c151,c498],[c1212,c853],[c2,c14,c148,c914],[c0,c3659],[c3,c4,c5,c62,c2763],[c2,c12,c1235,c2824],[c19,c640,c3427],[c22,c466,c752,c2448],[c3,c5,c3909],[c1,c1,c76,c2872,c2984],[c0,c1,c4,c666,c2472,c2968],[c5,c1764,c1800,c3448],[c17,c2894,c3809],[c2005,c1814,c3691]],
[],
[[c1,c72],[c1362],[c3,c49,c54],[c0,c2,c4,c1757],[c1,c348,c1438],[c0,c3532],[c1,c4,c2428,c589],[c3833],[c1,c3871],[c2,c3899]]]
theorem b19x1089ok : batch 19 1089 b19x1089 = true := rfl
include ws in
theorem b19x1089cov : Covers 19 1089 1102 := batch_spec (ws c7.property) 1089 b19x1089 b19x1089ok
include ws in
theorem range19 : Covers 19 1 1102 := (joinCover (joinCover (joinCover (joinCover (joinCover (joinCover (b19x1cov ws) (b19x17cov ws)) (joinCover (b19x33cov ws) (b19x49cov ws))) (joinCover (joinCover (b19x65cov ws) (b19x81cov ws)) (joinCover (b19x97cov ws) (b19x113cov ws)))) (joinCover (joinCover (joinCover (b19x129cov ws) (b19x145cov ws)) (joinCover (b19x161cov ws) (b19x177cov ws))) (joinCover (joinCover (b19x193cov ws) (b19x209cov ws)) (joinCover (b19x225cov ws) (joinCover (b19x241cov ws) (b19x257cov ws)))))) (joinCover (joinCover (joinCover (joinCover (b19x273cov ws) (b19x289cov ws)) (joinCover (b19x305cov ws) (b19x321cov ws))) (joinCover (joinCover (b19x337cov ws) (b19x353cov ws)) (joinCover (b19x369cov ws) (b19x385cov ws)))) (joinCover (joinCover (joinCover (b19x401cov ws) (b19x417cov ws)) (joinCover (b19x433cov ws) (b19x449cov ws))) (joinCover (joinCover (b19x465cov ws) (b19x481cov ws)) (joinCover (b19x497cov ws) (joinCover (b19x513cov ws) (b19x529cov ws))))))) (joinCover (joinCover (joinCover (joinCover (joinCover (b19x545cov ws) (b19x561cov ws)) (joinCover (b19x577cov ws) (b19x593cov ws))) (joinCover (joinCover (b19x609cov ws) (b19x625cov ws)) (joinCover (b19x641cov ws) (b19x657cov ws)))) (joinCover (joinCover (joinCover (b19x673cov ws) (b19x689cov ws)) (joinCover (b19x705cov ws) (b19x721cov ws))) (joinCover (joinCover (b19x737cov ws) (b19x753cov ws)) (joinCover (b19x769cov ws) (joinCover (b19x785cov ws) (b19x801cov ws)))))) (joinCover (joinCover (joinCover (joinCover (b19x817cov ws) (b19x833cov ws)) (joinCover (b19x849cov ws) (b19x865cov ws))) (joinCover (joinCover (b19x881cov ws) (b19x897cov ws)) (joinCover (b19x913cov ws) (joinCover (b19x929cov ws) (b19x945cov ws))))) (joinCover (joinCover (joinCover (b19x961cov ws) (b19x977cov ws)) (joinCover (b19x993cov ws) (b19x1009cov ws))) (joinCover (joinCover (b19x1025cov ws) (b19x1041cov ws)) (joinCover (b19x1057cov ws) (joinCover (b19x1073cov ws) (b19x1089cov ws))))))))
def b23x1 : List (List (List PN)) := [
[[],[c6],[c2,c16],[c680],[c1,c1395],[c2705],[c3123]],
[[c0],[c1,c7],[c0,c126],[c1,c1021],[c0,c3,c1698],[c1,c1,c51,c932]],
[[c1],[c0,c11],[c309],[c0,c1145],[c2,c27,c235]],
[],
[[c2]],
[[c0,c1],[c3,c10],[c0,c12,c15],[c1,c1,c4,c6,c19],[c1,c2649],[c3282],[c2,c16,c16,c1684],[c16,c97,c127,c128]],
[[c3],[c0,c19],[c1,c1,c84],[c0,c1,c4,c6,c27],[c2,c13,c1273],[c0,c1,c1,c2904],[c1,c2,c179,c2112],[c1537,c2727],[c0,c2,c4,c19,c38,c111,c154],[c1,c1,c3,c3,c7,c3543],[c0,c1,c3,c3883],[c39,c3912],[c0,c2,c61,c124,c131,c3275],[c1,c1,c5,c13,c3935],[c1,c2,c4006],[c0,c3,c5,c41,c2919,c3602],[c1,c1,c4017]],
[],
[[c1,c1],[c1,c24]],
[[c0,c2],[c66]],
[[c4],[c0,c1,c2,c3],[c865],[c0,c1761],[c2,c2484],[c1,c7,c2602],[c1914,c1011],[c3,c6,c453,c1501],[c0,c1815,c2650],[c3862],[c2,c3,c3824],[c0,c54,c2313,c2803],[c2,c4,c11,c16,c3730]],
[],
[[c5]],
[[c0,c3],[c2,c23],[c0,c1,c3,c5,c6],[c32,c390]],
[[c1,c2],[c84]],
[]]
theorem b23x1ok : batch 23 1 b23x1 = true := rfl
include ws in
theorem b23x1cov : Covers 23 1 17 := batch_spec (ws c8.property) 1 b23x1 b23x1ok
def b23x17 : List (List (List PN)) := [
[[c6]],
[[c0,c1,c1],[c1,c55],[c0,c883],[c23,c651]],
[[c7],[c0,c39],[c1,c434],[c2,c42,c48],[c5,c9,c21,c32],[c6,c2875],[c0,c44,c2762],[c129,c358,c952],[c2,c6,c153,c174,c362],[c0,c1,c5,c3699],[c6,c2445,c3015],[c0,c2,c198,c3720],[c20,c3927],[c1,c3979]],
[],
[[c1,c3],[c106],[c2,c3,c56],[c0,c6,c716]],
[[c0,c4],[c121],[c1,c1,c4,c28],[c1,c1953],[c0,c67,c968],[c4,c4,c88,c454]],
[],
[],
[[c2,c2],[c2,c31]],
[[c0,c5],[c137],[c1,c2,c9,c9],[c3,c4,c9,c37]],
[],
[],
[[c9]],
[[c0,c1,c2],[c199],[c4,c5,c32],[c0,c3,c1378],[c1,c53,c1088]],
[[c10],[c0,c2,c2,c4],[c2,c6,c53],[c0,c1,c1799],[c6,c34,c679]],
[]]
theorem b23x17ok : batch 23 17 b23x17 = true := rfl
include ws in
theorem b23x17cov : Covers 23 17 33 := batch_spec (ws c8.property) 17 b23x17 b23x17ok
def b23x33 : List (List (List PN)) := [
[[c1,c4],[c152],[c1,c15,c23],[c0,c3,c3,c455],[c1,c1,c3,c4,c4,c5,c27],[c0,c1,c2,c4,c2635],[c347,c2972],[c1,c1,c5,c3507],[c0,c1,c2557,c2539],[c3,c4,c2616,c2674]],
[[c0,c6],[c2,c3,c9],[c11,c122],[c1,c1,c1579],[c1,c5,c32,c321],[c2,c3241],[c0,c1,c1,c3,c10,c2609],[c1,c2,c58,c3221],[c0,c17,c3689],[c11,c3842],[c0,c1,c2,c158,c1054,c2734],[c24,c1230,c3646],[c1,c1,c2,c2,c5,c5,c122,c3606],[c1,c2,c5,c9,c22,c471,c1455,c1860]],
[[c2,c3],[c5,c18]],
[],
[[c11]],
[[c0,c7],[c188],[c1,c687],[c12,c20,c32],[c1,c1,c16,c986],[c1,c3253],[c0,c2,c3,c234,c1487],[c3747],[c5,c33,c957,c1658],[c1,c20,c27,c64,c87,c462],[c0,c2868,c3155],[c118,c2880,c2657],[c1,c1,c6,c397,c1195,c2827],[c1,c31,c3946],[c2,c7,c10,c1538,c3711],[c0,c86,c3981],[c2,c155,c3988]],
[[c1,c5],[c172],[c1174]],
[],
[[c12]],
[[c0,c1,c3],[c257],[c1,c2,c9,c17],[c10,c25,c52],[c3051],[c0,c166,c1793],[c3,c3,c6,c108,c753],[c0,c3,c9,c14,c44,c1200],[c1,c2,c4,c1101,c2492],[c0,c331,c3629],[c4,c5,c17,c198,c3274],[c0,c1,c66,c3864],[c3992]]]
theorem b23x33ok : batch 23 33 b23x33 = true := rfl
include ws in
theorem b23x33cov : Covers 23 33 43 := batch_spec (ws c8.property) 33 b23x33 b23x33ok
include ws in
theorem range23 : Covers 23 1 43 := (joinCover (b23x1cov ws) (joinCover (b23x17cov ws) (b23x33cov ws)))
end
end A394885

namespace A394885

open OMA.S_oeis_a394885

theorem walks {p : ℕ} (hp : p.Prime) (l : List (List PN)) (k m : ℕ)
    (h : walk false p l k m = true) : target false (p^k*m) :=
  walk_spec dMul (@dPrime) (@dPowMul) (@trap) hp l k m h

theorem witness_mem : 58*19^18 ∈ startsAtExponent 18 := by
  refine ⟨by positivity, maxWitness, ?_⟩
  have h := walk_spec dMul (@dPrime) (@dPowMul) (@trap) (by decide : Nat.Prime 19)
    wPath 18 58 wChecked
  change ∃ k : ℕ, (arithmeticDerivative^[k]) (19^18*58) = 0 at h
  rwa [Nat.mul_comm 58]

end A394885

open OMA.S_oeis_a394885 A394885 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a394885.main) := by
  rintro ⟨a, hmono, hmin⟩
  have hw := lt_of_lt_of_le (hmono (by decide : 17 < 18)) ((hmin 18).2 witness_mem)
  obtain ⟨hx, he, k, hk⟩ := (hmin 17).1
  rcases smallCases hx hw he with ⟨q, hq, hd⟩ | ⟨m, hl, hh, hn, hm⟩ | ⟨m, hl, hh, hn, hm⟩
  · exact trap hq hx hd k hk
  · rw [hm] at hk
    exact range19 (@walks) m hl (by omega) hn k hk
  · rw [hm] at hk
    exact range23 (@walks) m hl (by omega) hn k hk
