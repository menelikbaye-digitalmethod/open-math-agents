import OMAStatements.S_oeis_a066023

/-!
Separate balanced prime powers from the only possible large cyclotomic label.
For a reduced shifted ratio v/u, that exceptional label leads to an explicit
integer system with a bounded prime power and two small positive quotients.
The raw cyclotomic certificate and minimum argument are from merged R1.
-/
namespace OMA.R_oeis_a066023_R3
open OMA.S_oeis_a066023 Polynomial
open scoped Polynomial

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


private theorem projectiveInverseData {n u v q : ℤ} (hn : 2 ≤ n)
    (hu : 0 < u) (hv : u < v) (ht : v < u * (n^2-n+1)) (hq : 0 < q)
    (hF : q ∣ (n^6-n^5+n^4-n^3+n^2-n+1)) (hW : q ∣ n^2*v-u*(n-1)) (hbig : u*n^2 < q) :
    ∃ a ell : ℤ, 0 < ell ∧ ell ≤ a ∧ q*a = u*(n^4-n^3+n^2-n+1)-v ∧
      q*ell = n^2*v-u*(n-1) ∧ n < u*a^2 ∧ q*a < u*n^4 ∧
      (a*n^2+ell)*(a^2*v-a*ell*u*(n^2-n+1)+ell^2*u) =
        u*(a*(a^2-a*ell+ell^2)*(n-1)+ell^3) := by
  let five := fun n : ℤ => n^4-n^3+n^2-n+1
  let phi14 := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  have hn0 : 0 < n := by omega
  have hn1 : 0 ≤ n-1 := by omega
  have hu1 : 1 ≤ u := by omega
  have hsn : n ≤ n^2 := by nlinarith only [mul_nonneg hn0.le hn1]
  have hs : phi14 n = n^2*five n-n+1 := by unfold phi14 five; ring
  obtain ⟨b,hb⟩ := hF
  obtain ⟨ell,hell⟩ := hW
  have hcop : IsCoprime q n := ⟨b, 1-n*five n, by linear_combination hs-hb⟩
  have hdiv : q ∣ n^2*(u*five n-v) := by
    rw [show n^2*(u*five n-v) = u*phi14 n-(n^2*v-u*(n-1)) by rw [hs]; ring]
    exact dvd_sub ((show q ∣ phi14 n from ⟨b,hb⟩).mul_left u) ⟨ell,hell⟩
  obtain ⟨a,ha⟩ := (hcop.pow_right (n:=2)).dvd_of_dvd_mul_left hdiv
  have hwpos : 0 < n^2*v-u*(n-1) := by
    nlinarith only [mul_le_mul_of_nonneg_right hsn hu.le,
      mul_lt_mul_of_pos_left hv (sq_pos_of_pos hn0),hu]
  have hl0 : 0 < ell := (mul_pos_iff_of_pos_left hq).mp (hell ▸ hwpos)
  have hla : ell ≤ a := by
    by_contra! hh
    have hgap := mul_le_mul_of_nonneg_left (show a+1 ≤ ell by omega) hq.le
    have hh2 := mul_lt_mul_of_pos_left ht (show 0<n^2+1 by positivity)
    unfold five at ha
    nlinarith only [ha,hell,hgap,hh2,hbig,mul_nonneg hu.le hn1]
  have ha0 : 0 < a := hl0.trans_le hla
  let d := a*n^2+ell
  have hE : d*v = u*(ell*five n+a*(n-1)) := by
    unfold d
    linear_combination a*hell-ell*ha
  let z := a^2-a*ell+ell^2
  let R := a*z*(n-1)+ell^3
  have hidentity : d*(a^2*v-a*ell*u*(n^2-n+1)+ell^2*u)=u*R := by
    dsimp [d,R,z,five] at hE ⊢
    linear_combination a^2*hE
  have hz0 : 0 ≤ z := by
    dsimp [z]
    nlinarith only [mul_nonneg ha0.le (sub_nonneg.mpr hla),sq_nonneg ell]
  have hzle : z ≤ a^2 := by
    dsimp [z]
    nlinarith only [mul_nonneg hl0.le (sub_nonneg.mpr hla)]
  have hR0 : 0 < R := add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg ha0.le hz0) hn1) (pow_pos hl0 3)
  have hR : R ≤ a^3*n := by
    have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hzle ha0.le) hn1
    have h2 := pow_le_pow_left₀ hl0.le hla 3
    dsimp [R]
    nlinarith only [h1,h2]
  have hsize : n < u*a^2 := by
    by_contra! hsmall
    have hle := Int.le_of_dvd (mul_pos hu hR0) (show d ∣ u*R from ⟨_,hidentity.symm⟩)
    have hh := mul_le_mul_of_nonneg_right hsmall (mul_nonneg ha0.le hn0.le)
    dsimp only [d] at hle
    nlinarith only [hle,hh,mul_le_mul_of_nonneg_left hR hu.le,hl0]
  have hqa : q*a < u*n^4 := by
    rw [← ha]
    unfold five
    have h3 := mul_le_mul_of_nonneg_right hsn hn0.le
    nlinarith only [mul_le_mul_of_nonneg_left h3 hu.le,mul_nonneg hn0.le hu.le,hv]
  exact ⟨a,ell,hl0,hla,ha.symm,hell.symm,hsize,hqa,hidentity⟩

private theorem projectiveInverseSquare {n u v q : ℤ} (hn : 2 ≤ n)
    (hu : 0 < u) (hv : u < v) (ht : v < u * (n^2-n+1)) (hq : 0 < q)
    (hF : q ∣ (n^6-n^5+n^4-n^3+n^2-n+1)) (hW : q ∣ n^2*v-u*(n-1)) : q^2 < u^3*n^7 := by
  have hn0 : 0 < n := by omega
  have hu1 : 1 ≤ u := by omega
  by_contra! hbad
  have hbig : u*n^2 < q := by
    by_contra! hsmall
    have h1 := pow_le_pow_left₀ hq.le hsmall 2
    have h2 : u^2 ≤ u^3 := by nlinarith only [mul_nonneg (sq_nonneg u) (sub_nonneg.mpr hu1)]
    have h3 : n^4 < n^7 := pow_lt_pow_right₀ (by omega) (by decide)
    nlinarith only [hbad,h1,mul_lt_mul_of_pos_left h3 (sq_pos_of_pos hu),
      mul_le_mul_of_nonneg_right h2 (pow_nonneg hn0.le 7)]
  obtain ⟨a,ell,hl0,hla,_,_,hsize,hqa,_⟩ :=
    projectiveInverseData hn hu hv ht hq hF hW hbig
  have ha0 : 0 < a := hl0.trans_le hla
  have h1 := pow_lt_pow_left₀ hqa (mul_nonneg hq.le ha0.le) (by decide : 2 ≠ 0)
  have h2 := mul_le_mul_of_nonneg_right hbad (sq_nonneg a)
  have h3 := mul_lt_mul_of_pos_left hsize (mul_pos (sq_pos_of_pos hu) (pow_pos hn0 7))
  nlinarith only [h1,h2,h3]


private theorem cast_cyclotomicValue {q n : ℕ} (h : (q : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1)) :
    (n : ZMod q)^6 - (n : ZMod q)^5 + (n : ZMod q)^4 - (n : ZMod q)^3 +
      (n : ZMod q)^2 - n + 1 = 0 := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  simpa [cyclotomicValue] using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h

private theorem dvd_pow_seven_add_one {q n : ℕ} (h : (q : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1)) :
    (q : ℤ) ∣ (n : ℤ)^7 + 1 := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  have hid : (n : ℤ)^7 + 1 = ((n : ℤ) + 1) * cyclotomicValue n := by
    unfold cyclotomicValue
    ring
  rw [hid]
  exact Dvd.dvd.mul_left h _

private theorem neg_natCast_seventh_eq_one {q n : ℕ} (h : (q : ℤ) ∣ (n : ℤ)^7 + 1) :
    (-(n : ZMod q))^7 = 1 := by
  have hzero := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
  push_cast at hzero
  linear_combination -hzero

private theorem lift_seventh_root {p e : ℕ} (hp : p.Prime) (hp7 : p ≠ 7) {x y : ℤ}
    (hx : (x : ZMod (p^e))^7 = 1) (hy : (y : ZMod (p^e))^7 = 1)
    (hx' : (x : ZMod p)^7 = 1) (hxy : (x : ZMod p) = (y : ZMod p)) :
    (x : ZMod (p^e)) = (y : ZMod (p^e)) := by
  let geometricSeven := fun x y : ℤ => x^6+x^5*y+x^4*y^2+x^3*y^3+x^2*y^4+x*y^5+y^6
  let : Fact p.Prime := ⟨hp⟩
  have hseven : (7 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 7 p).1 (by simpa using h)
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 hd).elim hp.ne_one hp7
  have hx0 : (x : ZMod p) ≠ 0 := by
    intro h
    simp [h] at hx'
  have hgeom : ¬ (p : ℤ) ∣ geometricSeven x y := by
    intro h
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 h
    have hmul : (7 : ZMod p) * (x : ZMod p)^6 = 0 := by
      unfold geometricSeven at hz
      push_cast at hz
      rw [← hxy] at hz
      linear_combination hz
    exact (mul_ne_zero hseven (pow_ne_zero _ hx0)) hmul
  have hpow : (p : ℤ)^e ∣ (x - y) * geometricSeven x y := by
    rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hid : (x - y) * geometricSeven x y = x^7-y^7 := by
      unfold geometricSeven
      ring
    rw [hid]
    push_cast
    rw [hx, hy, sub_self]
  have hd := (Nat.prime_iff_prime_int.1 hp).pow_dvd_of_dvd_mul_right e hgeom hpow
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd] at hd
  exact sub_eq_zero.1 (by simpa using hd)

private theorem root_index_of_prime_power {n m p e : ℕ}
    (hp : p.Prime) (hp7 : p ≠ 7) (he : 0 < e)
    (hcyclo : ((p^e : ℕ) : ℤ) ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1))
    (hdiv : n^7 + 1 ∣ m^7 + 1) :
    ∃ i < 7, (-(n : ZMod (p^e)))^i = -(m : ZMod (p^e)) := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  let : Fact p.Prime := ⟨hp⟩
  have hprime_dvd : (p : ℤ) ∣ ((p^e : ℕ) : ℤ) := by
    exact_mod_cast (show p ∣ p^e from dvd_pow_self _ he.ne')
  have hcyclo' := hprime_dvd.trans hcyclo
  have hnQ := neg_natCast_seventh_eq_one (dvd_pow_seven_add_one hcyclo)
  have hmQ := neg_natCast_seventh_eq_one
    ((dvd_pow_seven_add_one hcyclo).trans (by exact_mod_cast hdiv))
  have hnP := neg_natCast_seventh_eq_one (dvd_pow_seven_add_one hcyclo')
  have hmP := neg_natCast_seventh_eq_one
    ((dvd_pow_seven_add_one hcyclo').trans (by exact_mod_cast hdiv))
  have hn_not_one : (-(n : ZMod p)) ≠ 1 := by
    intro h
    have hn_eq : (n : ZMod p) = -1 := by linear_combination -h
    have hz := cast_cyclotomicValue hcyclo'
    rw [hn_eq] at hz
    norm_num at hz
    have hd := (ZMod.natCast_eq_zero_iff 7 p).1 (by simpa using hz)
    exact ((Nat.dvd_prime (by decide : Nat.Prime 7)).1 hd).elim hp.ne_one hp7
  have hord : orderOf (-(n : ZMod p)) = 7 :=
    ((Nat.dvd_prime (by decide : Nat.Prime 7)).1
      (orderOf_dvd_of_pow_eq_one hnP)).resolve_left
      (fun h => hn_not_one (orderOf_eq_one_iff.1 h))
  have hprim : IsPrimitiveRoot (-(n : ZMod p)) 7 := by
    rw [← hord]
    exact IsPrimitiveRoot.orderOf _
  obtain ⟨i, hi, hei⟩ := hprim.eq_pow_of_pow_eq_one hmP
  have hiQ : (-(n : ZMod (p^e)))^i = -(m : ZMod (p^e)) := by
    have hQ : ((-(n : ZMod (p^e)))^i)^7 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hnQ, one_pow]
    have hP : ((-(n : ZMod p))^i)^7 = 1 := by rw [hei, hmP]
    simpa using lift_seventh_root hp hp7 (x := (-(n : ℤ))^i) (y := -(m : ℤ))
      (by push_cast; exact hQ) (by push_cast; exact hmQ)
      (by push_cast; exact hP) (by push_cast; exact hei)
  exact ⟨i, hi, hiQ⟩

private theorem projective_large_label {n m g u v p e : ℕ}
    (hn : 1 < n) (hl : n < m) (ht : m < n^3)
    (hnu : n+1 = g*u) (hmv : m+1 = g*v) (_hc : u.Coprime v)
    (hd : n^7+1 ∣ m^7+1) (hp : p.Prime) (hF : (p:ℤ)^e ∣ ((n:ℤ)^6-(n:ℤ)^5+(n:ℤ)^4-(n:ℤ)^3+(n:ℤ)^2-(n:ℤ)+1))
    (hlarge : (u:ℤ)*(n:ℤ)^3 < (p:ℤ)^e) :
    (p:ℤ)^e ∣ (n:ℤ)^2*v-u*((n:ℤ)-1) := by
  let cyclotomicValue := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  have hnz : (2:ℤ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 < (n:ℤ) := by omega
  have huN : u ≠ 0 := by rintro rfl; simp at hnu
  have hgN : g ≠ 0 := by rintro rfl; simp at hnu
  have hu0 : 0 < (u:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero huN
  have hg0 : 0 < (g:ℤ) := by exact_mod_cast Nat.pos_of_ne_zero hgN
  have hU : (g:ℤ)*u = (n:ℤ)+1 := by exact_mod_cast hnu.symm
  have hV : (g:ℤ)*v = (m:ℤ)+1 := by exact_mod_cast hmv.symm
  have hmlo : (n:ℤ) < m := by exact_mod_cast hl
  have hmhi : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast ht
  have hgt : (u:ℤ) < v := by
    apply lt_of_mul_lt_mul_left (a:=(g:ℤ)) _ hg0.le
    rw [hU,hV]; omega
  have hvh : (v:ℤ) < u*((n:ℤ)^2-n+1) := by
    apply lt_of_mul_lt_mul_left (a:=(g:ℤ)) _ hg0.le
    rw [← mul_assoc,hU,hV]
    nlinarith only [hmhi]
  have h8 : (8:ℤ) ≤ (u:ℤ)*(n:ℤ)^3 := by
    exact (by decide : (8:ℤ) ≤ 1*2^3).trans
      (mul_le_mul (by omega) (pow_le_pow_left₀ (by norm_num) hnz 3) (by norm_num) hu0.le)
  have he : 0 < e := by
    by_contra! h
    rw [show e=0 by omega,pow_zero] at hlarge
    omega
  have h7 : p ≠ 7 := by
    rintro rfl
    have h2 : 2 ≤ e := by
      by_contra! h
      rw [show e=1 by omega,pow_one] at hlarge
      omega
    have h49 : (49:ℤ) ∣ cyclotomicValue n := (pow_dvd_pow (7:ℤ) h2).trans hF
    have hnon : ∀ x : ZMod 49, x^6-x^5+x^4-x^3+x^2-x+1 ≠ 0 := by decide +kernel
    exact hnon (n:ZMod 49) (by
      have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 49).2 h49
      simpa [cyclotomicValue] using h)
  have hprime : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp hp
  have hpm : (p:ℤ) ∣ cyclotomicValue n :=
    (dvd_pow_self (p:ℤ) he.ne').trans hF
  have hpg : ¬ (p:ℤ) ∣ g := by
    intro h
    have hlin : (p:ℤ) ∣ (n:ℤ)+1 := hU ▸ (dvd_mul_of_dvd_left h (u:ℤ))
    have hfac : cyclotomicValue n - 7 =
        ((n:ℤ)+1)*((n:ℤ)^5-2*n^4+3*n^3-4*n^2+5*n-6) := by unfold cyclotomicValue; ring
    have hdif : (p:ℤ) ∣ cyclotomicValue n-7 := hfac ▸ dvd_mul_of_dvd_left hlin _
    have hh : (p:ℤ) ∣ 7 := by simpa using dvd_sub hpm hdif
    exact h7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (by exact_mod_cast hh : p ∣ 7))
  have hcop : IsCoprime ((p:ℤ)^e) (g:ℤ) := (hprime.coprime_iff_not_dvd.mpr hpg).pow_left
  have hQ : ((p^e : ℕ):ℤ) ∣ cyclotomicValue n := by simpa only [Nat.cast_pow, cyclotomicValue] using hF
  obtain ⟨i,hi,hlabel⟩ := root_index_of_prime_power hp h7 he hQ hd
  have hzero : ((n:ZMod (p^e))^7+1) = 0 := by
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p^e)).mpr (dvd_pow_seven_add_one hQ)
    simpa using hz
  have castD (w : ℤ) (hz : (w : ZMod (p^e)) = 0) : (p:ℤ)^e ∣ w := by
    simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
  have cancel (w z : ℤ) (heq : (g:ℤ)*w = z) (hz : (z:ZMod (p^e))=0) : (p:ℤ)^e ∣ w :=
    hcop.dvd_of_dvd_mul_left (heq ▸ castD z hz)
  have exclude (w : ℤ) (hw : (p:ℤ)^e ∣ w) (h0 : 0<w) (hle : w≤u*(n:ℤ)^3) : False :=
    (not_lt_of_ge ((Int.le_of_dvd h0 hw).trans hle)) hlarge
  have n2 : (n:ℤ) ≤ (n:ℤ)^2 := by
    nlinarith only [mul_nonneg hn0.le (show 0≤(n:ℤ)-1 by omega)]
  have n3 : (n:ℤ)^2 ≤ (n:ℤ)^3 := by nlinarith only [mul_le_mul_of_nonneg_left n2 hn0.le]
  have p2 := mul_le_mul_of_nonneg_left n2 hu0.le
  have p3 := mul_le_mul_of_nonneg_left n3 hu0.le
  have p1 := mul_le_mul_of_nonneg_left (show (1:ℤ)≤n by omega) hu0.le
  interval_cases i
  · have hh := cancel v ((m:ℤ)+1) hV (by push_cast; linear_combination hlabel)
    exact (exclude _ hh (by omega) (by nlinarith only [hvh,p3,p1])).elim
  · have hh := cancel ((v:ℤ)-u) ((m:ℤ)-n) (by linear_combination hV-hU)
      (by push_cast; linear_combination hlabel)
    exact (exclude _ hh (by omega) (by nlinarith only [hvh,p3,p1,hu0])).elim
  · have hh := cancel ((v:ℤ)+u*((n:ℤ)-1)) ((m:ℤ)+(n:ℤ)^2)
      (by linear_combination hV+((n:ℤ)-1)*hU) (by push_cast; linear_combination hlabel)
    exact (exclude _ hh (by nlinarith only [hgt,p1,hu0]) (by nlinarith only [hvh,p3])).elim
  · have hh := cancel ((u:ℤ)*((n:ℤ)^2-n+1)-v) ((n:ℤ)^3-m)
      (by linear_combination ((n:ℤ)^2-n+1)*hU-hV) (by push_cast; linear_combination -hlabel)
    exact (exclude _ hh (by omega) (by nlinarith only [p3,p1,hgt,hu0])).elim
  · have hh := cancel ((v:ℤ)+u*((n:ℤ)^3-n^2+n-1)) ((m:ℤ)+(n:ℤ)^4)
      (by linear_combination hV+((n:ℤ)^3-n^2+n-1)*hU) (by push_cast; linear_combination hlabel)
    exact (exclude _ hh (by nlinarith only [p3,p1,hgt,hu0]) (by nlinarith only [hvh])).elim
  · exact cancel _ ((n:ℤ)^2*m+1) (by linear_combination (n:ℤ)^2*hV-((n:ℤ)-1)*hU)
      (by push_cast; linear_combination (n:ZMod (p^e))^2*hlabel+hzero)
  · have hh := cancel ((n:ℤ)*v-u) ((n:ℤ)*m-1)
      (by linear_combination (n:ℤ)*hV-hU) (by push_cast; linear_combination (n:ZMod (p^e))*hlabel-hzero)
    exact (exclude _ hh (by nlinarith only [mul_lt_mul_of_pos_left hgt hn0,p1])
      (by nlinarith only [mul_lt_mul_of_pos_left hvh hn0,p2,hu0])).elim

/-- Every prime power in the cyclotomic factor lies below the projective cubic threshold. -/
def H1 : Prop :=
  let F := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  ∀ n m : ℕ, 1 < n → n < m → m < n^3 →
    let u : ℤ := ((n+1)/Nat.gcd (n+1) (m+1) : ℕ)
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ F n → (p:ℤ)^e < 2*(n:ℤ)^4) →
    (∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ F n → (p:ℤ)^e ≤ u*(n:ℤ)^3) →
    ¬ (n^7+1 ∣ m^7+1)

/-- The isolated inverse-square label. Its two integer quotients satisfy
a cubic identity, and the prime power has square below u³n⁷. -/
def H2 : Prop :=
  let F := fun n : ℤ => n^6-n^5+n^4-n^3+n^2-n+1
  let G := fun n : ℤ => n^4-n^3+n^2-n+1
  ∀ n m p e : ℕ, 1 < n → n < m → m < n^3 → p.Prime →
    let u : ℤ := ((n+1)/Nat.gcd (n+1) (m+1) : ℕ)
    let v : ℤ := ((m+1)/Nat.gcd (n+1) (m+1) : ℕ)
    let q := (p:ℤ)^e
    (∀ r j : ℕ, r.Prime → (r:ℤ)^j ∣ F n → (r:ℤ)^j < 2*(n:ℤ)^4) →
    q ∣ F n → u*(n:ℤ)^3 < q → q^2 < u^3*(n:ℤ)^7 →
    ∀ a ell : ℤ, 0 < ell → ell ≤ a → q*a = u*G n-v →
      q*ell = (n:ℤ)^2*v-u*((n:ℤ)-1) → (n:ℤ) < u*a^2 →
      q*a < u*(n:ℤ)^4 →
      (a*(n:ℤ)^2+ell)*(a^2*v-a*ell*u*((n:ℤ)^2-n+1)+ell^2*u) =
        u*(a*(a^2-a*ell+ell^2)*((n:ℤ)-1)+ell^3) →
      ¬ (n^7+1 ∣ m^7+1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a066023.main := by
  intro small large n hn
  apply cube_of_no_interior hn
  intro m hl ht hd
  let g := Nat.gcd (n+1) (m+1)
  let u := (n+1)/g
  let v := (m+1)/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hnu : n+1 = g*u := (Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)).symm
  have hmv : m+1 = g*v := (Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)).symm
  have hc : u.Coprime v := Nat.coprime_div_gcd_div_gcd hg
  have hu : 0 < u := Nat.div_pos
    (Nat.le_of_dvd (Nat.succ_pos n) (Nat.gcd_dvd_left (n+1) (m+1))) hg
  have hv : u < v := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    omega
  have hzN : (n:ℤ)+1 = (g:ℤ)*u := by exact_mod_cast hnu
  have hzM : (m:ℤ)+1 = (g:ℤ)*v := by exact_mod_cast hmv
  have hpos : 0 < (g:ℤ) := by exact_mod_cast hg
  have hlt : (m:ℤ) < (n:ℤ)^3 := by exact_mod_cast ht
  have hvmax : (v:ℤ) < (u:ℤ)*((n:ℤ)^2-n+1) := by
    apply lt_of_mul_lt_mul_left (a := (g:ℤ)) _ hpos.le
    rw [← mul_assoc,← hzN,← hzM]
    nlinarith only [hlt]
  have raw := large_power hn hl ht hd
  by_cases h : ∀ p e : ℕ, p.Prime → (p:ℤ)^e ∣ ((n:ℤ)^6-n^5+n^4-n^3+n^2-n+1) →
      (p:ℤ)^e ≤ (u:ℤ)*(n:ℤ)^3
  · exact small n m hn hl ht raw h hd
  push Not at h
  obtain ⟨p,e,hp,hF,hq⟩ := h
  let q := (p:ℤ)^e
  have hnz : (2:ℤ) ≤ n := by exact_mod_cast hn
  have huz : 0 < (u:ℤ) := by exact_mod_cast hu
  have hvz : (u:ℤ) < v := by exact_mod_cast hv
  have hpz : 0 < (p:ℤ) := by exact_mod_cast hp.pos
  have hqz : 0 < q := pow_pos hpz _
  have hW := projective_large_label hn hl ht hnu hmv hc hd hp (e:=e) hF hq
  have h2 : (u:ℤ)*(n:ℤ)^2 < q := by
    have hc2 : (n:ℤ)^2 ≤ (n:ℤ)^3 := pow_le_pow_right₀ (by omega) (by decide)
    exact (mul_le_mul_of_nonneg_left hc2 huz.le).trans_lt hq
  have hsq := projectiveInverseSquare hnz huz hvz hvmax hqz hF hW
  obtain ⟨a,ell,he,ha,haq,heq,hs,hqa,hform⟩ :=
    projectiveInverseData hnz huz hvz hvmax hqz hF hW h2
  exact large n m p e hn hl ht hp raw hF hq hsq a ell he ha haq heq hs hqa hform hd

end OMA.R_oeis_a066023_R3
