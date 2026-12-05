import OMAStatements.S_oeis_a066023


namespace OMA.R_oeis_a066023_R1

open OMA.S_oeis_a066023 Polynomial
open scoped Polynomial

/-- Candidates that are already minus one on the linear factor of the modulus. -/
def H1 : Prop :=
  let phi := fun x : ℤ => x^6-x^5+x^4-x^3+x^2-x+1
  ∀ n t : ℕ, 1 < n → (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*(n:ℤ)^4) → 1 < t →
    (n+1)*t < n^3+1 → ¬ phi (n : ℤ) ∣ (t : ℤ)*phi ((n+1:ℤ)*t-1)

/-- An interior root on the remaining residue classes of the linear factor. -/
def H2 : Prop :=
  let phi := fun x : ℤ => x^6-x^5+x^4-x^3+x^2-x+1
  ∀ n m : ℕ, 1 < n → (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ phi n → (p:ℤ)^e < 2*(n:ℤ)^4) → n < m → m < n^3 →
    7 ∣ (n+1).totient → ¬ n+1 ∣ m+1 → ¬ n^7+1 ∣ m^7+1

section

private lemma split7 {R : Type*} [CommRing R] (x : R) :
    (x+1)*(x^6 - x^5 + x^4 - x^3 + x^2 - x + 1) = x^7+1 := by ring

/-- The seven affine factors of X⁷+1 modulo Φ₁₄(n), scaled to stay small
throughout the interval. For the fifth power of n, multiply the root
relation by n−1 and reduce n⁶−n⁵ using the cyclotomic polynomial. -/
private lemma certificate {b m : ℤ} (hn : 2 ≤ b) (hlo : b < m) (hhi : m < b^3) :
    ∃ (L : List ℤ[X]) (Q : ℤ[X]), L.prod = C ((b^6 - b^5 + b^4 - b^3 + b^2 - b + 1))*Q - C (b*(b-1))*(X^7+1) ∧
      ∀ f ∈ L, 0 < f.eval m ∧ f.eval m < 2*b^4 := by
  let L : List ℤ[X] := [X-C b, C b^3-X, (C b-1)*X+C b^4-C b^3+C b^2-C b+1,
    X+1, X+C b^2, X+C b^4, C b*X-1]
  let n : ℤ[X] := C b
  let x : ℤ[X] := X
  refine ⟨L, -x^6 +
    (n^6 + n^4 - n^3 + n^2 + 1) * x^4 +
    (n^8 - n^7 + n^6 - 2*n^5 + 2*n^4 - n^3 + n^2 - n) * x^3 +
    (- n^9 + n^8 - 2*n^7 + n^6 - 2*n^5 + n^4 - n^3) * x^2 +
    (- n^9 + n^8 - n^7 + n^6) * x +
    (n^8 + n^3 - n), ?_, ?_⟩
  · simp only [L, List.prod_cons, List.prod_nil, mul_one,
      map_add, map_sub, map_mul, map_pow, map_one, n, x]
    ring
  · intro f hf
    have h0 : 0 < b := by omega
    have hm : 0 < m := by omega
    have h2 : b ≤ b^2 := by nlinarith [mul_nonneg h0.le (show 0 ≤ b-1 by omega)]
    have h3 : b^2 ≤ b^3 := by nlinarith [mul_le_mul_of_nonneg_right h2 h0.le]
    have h4 : b^3 ≤ b^4 := by nlinarith [mul_le_mul_of_nonneg_right h3 h0.le]
    have hnm : b*m < b^4 := by nlinarith [mul_lt_mul_of_pos_left hhi h0]
    have hdiff := mul_pos (show 0 < b-1 by omega) (sub_pos.mpr hhi)
    simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [eval_sub, eval_X, eval_C, eval_add, eval_mul, eval_pow, eval_one] <;>
      constructor <;> nlinarith

private lemma catches {p : ℤ} (hp : Prime p) (e : ℕ) (m : ℤ)
    (L : List ℤ[X]) (h : p^(e+1) ∣ L.prod.eval m)
    (hs : ¬ p ∣ L.prod.derivative.eval m) :
    ∃ f ∈ L, p^(e+1) ∣ f.eval m := by
  induction L with
  | nil => simp at hs
  | cons f L ih =>
    simp only [List.prod_cons, eval_mul] at h
    simp only [List.prod_cons, derivative_mul, eval_add, eval_mul] at hs
    by_cases hf : p ∣ f.eval m
    · have hL : ¬ p ∣ L.prod.eval m := fun hL => hs
          (dvd_add (dvd_mul_of_dvd_right hL _) (dvd_mul_of_dvd_left hf _))
      exact ⟨f, by simp, hp.pow_dvd_of_dvd_mul_right _ hL h⟩
    · have hL := hp.pow_dvd_of_dvd_mul_left _ hf h
      have h1 : p ∣ L.prod.eval m := (dvd_pow_self _ (by omega : e+1 ≠ 0)).trans hL
      obtain ⟨g,hg,hd⟩ := ih hL (fun hh => hs
        (dvd_add (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right hh _)))
      exact ⟨g, by simp [hg], hd⟩

private lemma large_power {n m : ℕ} (hn : 1 < n) (hl : n < m) (hu : m < n^3)
    (hv : n^7+1 ∣ m^7+1) : ∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ ((n:ℤ)^6 - (n:ℤ)^5 + (n:ℤ)^4 - (n:ℤ)^3 + (n:ℤ)^2 - (n:ℤ) + 1) → (p:ℤ)^e < 2*(n:ℤ)^4 := by
  intro p e hp hd
  have hn' : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have hl' : (n : ℤ) < m := by exact_mod_cast hl
  have hu' : (m : ℤ) < (n:ℤ)^3 := by exact_mod_cast hu
  have hp' := Nat.prime_iff_prime_int.mp hp
  have v : (n:ℤ)^7+1 ∣ (m:ℤ)^7+1 := by exact_mod_cast hv
  have vm := hd.trans ((show ((n:ℤ)^6 - (n:ℤ)^5 + (n:ℤ)^4 - (n:ℤ)^3 + (n:ℤ)^2 - (n:ℤ) + 1) ∣ (n:ℤ)^7+1 by
    rw [← split7]; exact dvd_mul_left _ _).trans v)
  have h16 : (16:ℤ) ≤ (n:ℤ)^4 := by
    calc (16:ℤ) = 2^4 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) hn' _
  cases e with
  | zero => simp only [pow_zero]; omega
  | succ e =>
    have pdiv : (p:ℤ) ∣ (p:ℤ)^(e+1) := dvd_pow_self _ (by omega)
    by_cases h7 : p = 7
    · subst p
      have h49 : ¬ (49:ℤ) ∣ ((n:ℤ)^6 - (n:ℤ)^5 + (n:ℤ)^4 - (n:ℤ)^3 + (n:ℤ)^2 - (n:ℤ) + 1) := by
        intro h
        have hx := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h
        have hall : ∀ x : ZMod 49, (x^6 - x^5 + x^4 - x^3 + x^2 - x + 1) ≠ 0 := by decide
        apply hall (n : ZMod 49)
        simpa using hx
      have he : e = 0 := by
        by_contra! hh
        apply h49
        exact (show (7:ℤ)^2 ∣ 7^(e+1) from pow_dvd_pow _ (by omega)).trans hd
      subst e
      simp only [zero_add, pow_one]
      norm_num
      omega
    · have hunit := hp'.not_dvd_one
      have hcoef : ¬ (p:ℤ) ∣ (n:ℤ)*((n:ℤ)-1) := by
        intro h
        apply hunit
        convert dvd_sub (pdiv.trans hd) (dvd_mul_of_dvd_left h ((n:ℤ)^4+n^2+1)) using 1
        ring
      have hm : ¬ (p:ℤ) ∣ (m:ℤ) := by
        intro h
        apply hunit
        simpa using dvd_sub (pdiv.trans vm) (h.pow (by decide : 7 ≠ 0))
      have hseven : ¬ (p:ℤ) ∣ 7 := by
        exact_mod_cast (show ¬ p ∣ 7 from fun d => h7
          ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp d))
      obtain ⟨L,Q,hQ,hbounds⟩ := certificate hn' hl' hu'
      have hprod : (p:ℤ)^(e+1) ∣ L.prod.eval m := by
        rw [hQ]
        simp only [eval_sub, eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_one]
        exact dvd_sub (dvd_mul_of_dvd_left hd _) (dvd_mul_of_dvd_right vm _)
      have hs : ¬ (p:ℤ) ∣ L.prod.derivative.eval m := by
        rw [hQ]
        simp only [derivative_sub, derivative_mul, derivative_C, zero_mul, zero_add,
          derivative_add, derivative_one, add_zero, derivative_X_pow, eval_sub,
          eval_mul, eval_C, eval_pow, eval_X]
        intro h
        have hbad := (dvd_sub_right (dvd_mul_of_dvd_left (pdiv.trans hd) _)).mp h
        rcases hp'.dvd_or_dvd hbad with h | h
        · exact hcoef h
        rcases hp'.dvd_or_dvd h with h | h
        · exact hseven h
        · exact hm (hp'.dvd_of_dvd_pow h)
      obtain ⟨f,hf,hdvd⟩ := catches hp' e m _ hprod hs
      obtain ⟨hpos,hlt⟩ := hbounds f hf
      exact lt_of_le_of_lt (Int.le_of_dvd hpos hdvd) hlt

private lemma cube_mem {n : ℕ} (hn : 1 < n) :
    ∃ k : ℕ, 1 < k ∧ (n^3)^7+1 = k*(n^7+1) := by
  have h : 1 < n^7 := one_lt_pow₀ hn (by decide)
  refine ⟨n^7*(n^7-1)+1, by have := Nat.mul_pos (by omega : 0 < n^7)
                                 (by omega : 0 < n^7-1); omega, ?_⟩
  zify [show 1 ≤ n^7 by omega]
  ring

private lemma between {n m k : ℕ} (hk : 1 < k) (h : m^7+1 = k*(n^7+1)) : n < m := by
  by_contra! hm
  have h1 := Nat.pow_le_pow_left hm 7
  have h2 := Nat.mul_lt_mul_of_pos_right hk (show 0 < n^7+1 by omega)
  omega

private lemma torsion {n m : ℕ} (hv : n^7+1 ∣ m^7+1) (ha : ¬ n+1 ∣ m+1) :
    7 ∣ (n+1).totient := by
  let x : ZMod (n+1) := -(m : ZMod (n+1))
  have hn : n+1 ∣ n^7+1 := by
    exact_mod_cast (show (n:ℤ)+1 ∣ (n:ℤ)^7+1 by rw [← split7]; exact dvd_mul_right _ _)
  have h0 := (ZMod.natCast_eq_zero_iff _ _).mpr (hn.trans hv)
  push_cast at h0
  have hpow : x^7 = 1 := by dsimp [x]; linear_combination -h0
  let u : (ZMod (n+1))ˣ := ⟨x, x^6, by convert hpow using 1; ring,
                                       by convert hpow using 1; ring⟩
  have h7 : u^7 = 1 := Units.ext (by simpa [u] using hpow)
  have hne : u ≠ 1 := by
    intro h
    apply ha
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have e := congrArg Units.val h
    change -(m : ZMod (n+1)) = 1 at e
    push_cast
    linear_combination -e
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← ZMod.card_units_eq_totient, ← orderOf_eq_prime h7 hne]
  exact orderOf_dvd_card

private lemma cube_of_no_interior {n : ℕ} (hn : 1 < n)
    (h : ∀ m : ℕ, n < m → m < n^3 → ¬ n^7+1 ∣ m^7+1) : a n = n^3 := by
  change sInf {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)} = n^3
  have hc := cube_mem hn
  apply le_antisymm (Nat.sInf_le (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) hc)
  refine le_csInf (s := {m : ℕ | ∃ k : ℕ, 1 < k ∧ m^7+1 = k*(n^7+1)}) ⟨n^3,hc⟩ ?_
  intro m hm
  obtain ⟨k,hk,he⟩ := hm
  have hl := between hk he
  by_contra! hu
  have hv : n^7+1 ∣ m^7+1 := ⟨k, by simpa [mul_comm] using he⟩
  exact h m hl hu hv

/-- A large prime-power divisor of Φ₁₄(n) settles the exact minimum at n. -/
theorem cube_of_large_prime_power {n p e : ℕ} (hn : 1 < n) (hp : p.Prime)
    (hd : (p : ℤ)^e ∣ ((n : ℤ)^6 - (n : ℤ)^5 + (n : ℤ)^4 - (n : ℤ)^3 + (n : ℤ)^2 - (n : ℤ) + 1)) (hsize : 2*(n : ℤ)^4 ≤ (p : ℤ)^e) :
    a n = n^3 := by
  apply cube_of_no_interior hn
  intro m hl hu hv
  exact (not_lt_of_ge hsize) (large_power hn hl hu hv p e hp hd)

/-- In particular the conjecture holds whenever Φ₁₄(n) is itself a prime power. -/
theorem cube_of_cycl_prime_power {n p e : ℕ} (hn : 1 < n) (hp : p.Prime)
    (he : ((n : ℤ)^6 - (n : ℤ)^5 + (n : ℤ)^4 - (n : ℤ)^3 + (n : ℤ)^2 - (n : ℤ) + 1) = (p : ℤ)^e) : a n = n^3 := by
  apply cube_of_large_prime_power (e := e) hn hp (he.symm ▸ dvd_refl _)
  rw [← he]
  have h : (2 : ℤ) ≤ n := by exact_mod_cast hn
  have h0 : 0 ≤ (n : ℤ)-2 := by omega
  have h1 : 0 ≤ (n : ℤ)-1 := by omega
  nlinarith [mul_nonneg (mul_nonneg h0 (show 0 ≤ (n:ℤ)+1 by omega))
                             (show 0 ≤ (n:ℤ)^4 by positivity),
             mul_nonneg h1 (show 0 ≤ (n:ℤ)^3 by positivity),
             mul_nonneg h1 (show 0 ≤ (n:ℤ) by positivity)]

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066023.main := by
  intro h1 h2 n hn
  apply cube_of_no_interior hn
  intro m hl hu hv
  have hs := large_power hn hl hu hv
  by_cases ha : n+1 ∣ m+1
  · obtain ⟨t,ht⟩ := ha
    have ht1 : 1 < t := by
      by_contra! h
      have := Nat.mul_le_mul_left (n+1) h
      omega
    apply h1 n t hn hs ht1 (by omega)
    have ht' : (m:ℤ)+1 = ((n:ℤ)+1)*t := by exact_mod_cast ht
    obtain ⟨k,hk⟩ := hv
    have he' : (m:ℤ)^7+1 = (k:ℤ)*((n:ℤ)^7+1) := by
      exact_mod_cast (show m^7+1 = k*(n^7+1) by simpa [mul_comm] using hk)
    rw [← split7, ← split7 (n:ℤ), ht'] at he'
    have hcancel : (t:ℤ)*((m:ℤ)^6 - (m:ℤ)^5 + (m:ℤ)^4 - (m:ℤ)^3 + (m:ℤ)^2 - (m:ℤ) + 1) = (k:ℤ)*((n:ℤ)^6 - (n:ℤ)^5 + (n:ℤ)^4 - (n:ℤ)^3 + (n:ℤ)^2 - (n:ℤ) + 1) := by
      apply mul_left_cancel₀ (show (n:ℤ)+1 ≠ 0 by omega)
      linear_combination he'
    rw [show ((n:ℤ)+1)*t-1 = m by omega, hcancel]
    exact dvd_mul_left _ _
  · exact h2 n m hn hs hl hu (torsion hv ha) ha hv

end
end OMA.R_oeis_a066023_R1
