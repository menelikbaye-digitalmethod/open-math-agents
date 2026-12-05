import OMAReductions.R_mo_268590_R1_H1_R1
import Mathlib

namespace OMA.Mo268590

-- The digit-prefix formulas are from @PanoramicaSystems (mo-268590.R2).
private lemma palindrome_ends {q N p : ℕ} (hq : 2 ≤ q) (hp : 0 < p)
    (hlen : (q.digits N).length = p + 1) (hpal : (q.digits N).reverse = q.digits N) :
    0 < N % q ∧ N / q^p = N % q ∧
      N / q^(p - 1) = q * (N % q) + N / q % q ∧
      N % q^2 = N % q + q * (N / q % q) := by
  cases hd : q.digits N with
  | nil => simp [hd] at hlen
  | cons u tail =>
    cases ht : tail with
    | nil => simp [hd, ht] at hlen; omega
    | cons v rest =>
      have h : q.digits N = u :: v :: rest := by simpa [ht] using hd
      have hl : rest.length + 1 = p := by simp [h] at hlen; omega
      have hr : q.digits N = rest.reverse ++ [v, u] := by
        calc
          q.digits N = (q.digits N).reverse := hpal.symm
          _ = rest.reverse ++ [v, u] := by simp [h, List.reverse_cons, List.append_assoc]
      have hu : u = N % q := by simpa [h] using Nat.getD_digits N 0 hq
      have hv : v = N / q % q := by simpa [h] using Nat.getD_digits N 1 hq
      have hn : N ≠ 0 := by rintro rfl; simp at h
      have huPos : 0 < u := by
        have hx := Nat.getLast_digit_ne_zero q hn
        have hlast : (q.digits N).getLast! = u := by simp [hr]
        rw [List.getLast!_of_getLast? (List.getLast?_eq_some_getLast
          (Nat.digits_ne_nil_iff_ne_zero.mpr hn))] at hlast
        omega
      refine ⟨hu ▸ huPos, ?_, ?_, ?_⟩
      · rw [Nat.self_div_pow_eq_ofDigits_drop p N hq, hr, ← hl, List.drop_append]
        have hdrop : rest.reverse.drop (rest.length + 1) = [] :=
          List.drop_eq_nil_of_le (by simp)
        simp [hdrop, hu]
      · rw [Nat.self_div_pow_eq_ofDigits_drop (p - 1) N hq, hr, ← hl]
        simp [Nat.ofDigits_cons, hu, hv, add_comm]
      · rw [Nat.self_mod_pow_eq_ofDigits_take 2 N hq, h]
        simp [Nat.ofDigits_cons, hu, hv]

private lemma ofDigits_concat {R : Type*} [Semiring R] (z : R) (ds : List ℕ) (d : ℕ) :
    Nat.ofDigits z (ds ++ [d]) = Nat.ofDigits z ds + z^ds.length * (d : R) := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons a ds ih =>
    simp only [List.cons_append, List.length_cons, Nat.ofDigits, ih, mul_add, pow_succ',
      mul_assoc, add_assoc]

private lemma ofDigits_cons_concat {R : Type*} [Semiring R] (z : R) (ds : List ℕ) (d : ℕ) :
    Nat.ofDigits z (d :: (ds ++ [d])) =
      (d : R) + z * Nat.ofDigits z ds + z^(ds.length + 1) * (d : R) := by
  change (d : R) + z * Nat.ofDigits z (ds ++ [d]) = _
  rw [ofDigits_concat, mul_add, pow_succ', mul_assoc, add_assoc]

private lemma even_pow_first_order {R : Type*} [CommRing R] {a u : R}
    (ha : a^2 = 1) (hu : u^2 = 0) (k : ℕ) :
    (a + u)^(2*k) = 1 + 2 * (k : R) * a * u := by
  have hsq : (a + u)^2 = 1 + 2*a*u := by linear_combination ha + hu
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k + 1) = 2*k + 2 by omega, pow_add, ih, hsq, Nat.cast_succ]
    linear_combination (4 * (k : R) * a^2) * hu

/-- First-order evaluation of a reciprocal digit polynomial of degree `2*k`. -/
private lemma palindrome_first_order {R : Type*} [CommRing R] {a u : R}
    (ha : a^2 = 1) (hu : u^2 = 0) {ds : List ℕ} (hpal : ds.Palindrome)
    {k : ℕ} (hlen : ds.length = 2*k + 1) :
    Nat.ofDigits (a + u) ds = (1 + (k : R)*a*u) * Nat.ofDigits a ds := by
  induction hpal generalizing k with
  | nil => simp at hlen
  | singleton d =>
    have hk : k = 0 := by simp at hlen; omega
    subst k
    simp [Nat.ofDigits]
  | @cons_concat d ds _ ih =>
    simp only [List.length_cons, List.length_append, List.length_nil, Nat.zero_add] at hlen
    cases k with
    | zero => omega
    | succ m =>
      have hlen' : ds.length = 2*m + 1 := by omega
      have hexp : ds.length + 1 = 2*(m + 1) := by omega
      have hpow : a^(2*(m + 1)) = 1 := by rw [pow_mul, ha, one_pow]
      rw [ofDigits_cons_concat, ofDigits_cons_concat, hexp, ih hlen',
        even_pow_first_order ha hu, hpow, Nat.cast_succ]
      linear_combination (m : R)*a*Nat.ofDigits a ds * hu - u*Nat.ofDigits a ds * ha

private lemma ofDigits_intCast {R : Type*} [Ring R] (a : ℤ) (ds : List ℕ) :
    (↑(Nat.ofDigits a ds) : R) = Nat.ofDigits (a : R) ds := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih => simp [Nat.ofDigits, ih]

private lemma palindrome_expansion {q r k N : ℕ} {a : ℤ}
    (hr : (r : ℤ) = a + q) (ha : a^2 = 1)
    (hlen : (r.digits N).length = 2*k + 1)
    (hpal : (r.digits N).reverse = r.digits N) :
    (q : ℤ)^2 ∣ (N : ℤ) - (1 + (k : ℤ)*a*q) * Nat.ofDigits a (r.digits N) := by
  let R := ZMod (q^2)
  have hu : (q : R)^2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  have ha' : (a : R)^2 = 1 := by
    simpa only [Int.cast_pow, Int.cast_one] using congrArg (fun i : ℤ => (i : R)) ha
  have hr' : (r : R) = (a : R) + (q : R) := by
    simpa only [Int.cast_add, Int.cast_natCast] using congrArg (fun i : ℤ => (i : R)) hr
  have h := palindrome_first_order ha' hu (List.Palindrome.of_reverse_eq hpal) hlen
  rw [← hr', ← Nat.coe_ofDigits, Nat.ofDigits_digits] at h
  rw [← Nat.cast_pow, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  let f : ℤ →+* R := Int.castRingHom R
  change f ((N : ℤ) - (1 + (k : ℤ)*a*q) * Nat.ofDigits a (r.digits N)) = 0
  rw [map_sub, map_mul, map_add, map_one, map_mul, map_mul]
  simp only [f, Int.coe_castRingHom, Int.cast_natCast, ofDigits_intCast]
  exact sub_eq_zero.mpr h

private lemma digit_eval_one_bounds {ds : List ℕ} {M : ℕ} (h : ∀ d ∈ ds, d ≤ M) :
    0 ≤ Nat.ofDigits (1 : ℤ) ds ∧ Nat.ofDigits (1 : ℤ) ds ≤ (ds.length : ℤ)*M := by
  induction ds with
  | nil => simp [Nat.ofDigits]
  | cons d ds ih =>
    have hd : (d : ℤ) ≤ M := by exact_mod_cast h d (by simp)
    have hd0 : (0 : ℤ) ≤ d := by positivity
    obtain ⟨hl, hh⟩ := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    simp only [Nat.ofDigits_one_cons, List.length_cons, Nat.cast_succ, add_mul, one_mul]
    omega

private lemma digit_eval_neg_one_bounds {ds : List ℕ} {M k : ℕ}
    (hlen : ds.length = 2*k + 1) (h : ∀ d ∈ ds, d ≤ M) :
    -(k : ℤ)*M ≤ Nat.ofDigits (-1 : ℤ) ds ∧
      Nat.ofDigits (-1 : ℤ) ds ≤ ((k : ℤ)+1)*M := by
  induction k generalizing ds with
  | zero =>
    obtain ⟨d, rfl⟩ := List.length_eq_one_iff.mp (by simpa using hlen)
    have hd : (d : ℤ) ≤ M := by exact_mod_cast h d (by simp)
    simp [Nat.ofDigits, hd]
  | succ k ih =>
    match ds with
    | [] => simp at hlen
    | [a] => simp at hlen
    | a :: d :: ds =>
      have hlen' : ds.length = 2*k + 1 := by simp at hlen; omega
      have ha : (a : ℤ) ≤ M := by exact_mod_cast h a (by simp)
      have hd : (d : ℤ) ≤ M := by exact_mod_cast h d (by simp)
      have ha0 : (0 : ℤ) ≤ a := by positivity
      have hd0 : (0 : ℤ) ≤ d := by positivity
      obtain ⟨hl, hh⟩ := ih hlen' (fun c hc => h c
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc)))
      simp only [Nat.ofDigits, neg_one_mul, Nat.cast_succ, neg_add, add_mul, one_mul] at *
      omega

private lemma digit_carry {q N x y k r : ℕ} {a S : ℤ} (hq : 0 < q)
    (hxy : (N : ℤ) = (x : ℤ) + (q : ℤ)*y + (q : ℤ)^2*r)
    (h : (q : ℤ)^2 ∣ (N : ℤ) - (1 + (k : ℤ)*a*q) * S) :
    ∃ t : ℤ, S = (x : ℤ) + (q : ℤ)*t ∧
      (q : ℤ) ∣ (y : ℤ) - ((k : ℤ)*a*x + t) := by
  obtain ⟨s, hs⟩ := h
  let t : ℤ := (y : ℤ) - (k : ℤ)*a*S + (q : ℤ)*(r - s)
  have ht : S = (x : ℤ) + (q : ℤ)*t := by
    dsimp [t]
    linear_combination hxy - hs
  refine ⟨t, ht, (k : ℤ)*a*t + s - r, ?_⟩
  apply mul_left_cancel₀ (a := (q : ℤ)) (by exact_mod_cast hq.ne')
  rw [ht] at hs
  linear_combination hs - hxy

private lemma carry_bounds {S x q t lo hi : ℤ} (hq : 0 < q) (hx0 : 0 < x) (hx : x < q)
    (hS : S = x + q*t) (hlo : q*lo ≤ S) (hhi : S ≤ q*(hi + 1)) :
    lo ≤ t ∧ t ≤ hi := by
  constructor
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show t ≤ lo - 1 by omega) hq.le
    rw [mul_sub, mul_one] at hm
    omega
  · by_contra! h
    have hm := mul_le_mul_of_nonneg_left (show hi+1 ≤ t by omega) hq.le
    omega

/-- Subtracting the two carry congruences gives the index of the interior leading digit. -/
private lemma interior_index {N b k : ℕ} (hb : 2 ≤ b) (hk : 2 ≤ k)
    (len_minus : (b.digits N).length = 2*k + 1)
    (pal_minus : (b.digits N).reverse = b.digits N)
    (len_plus : ((b+2).digits N).length = 2*k + 1)
    (pal_plus : ((b+2).digits N).reverse = (b+2).digits N)
    (hx0 : 0 < N % (b+1))
    (hlow : N % (b+1)^2 = N % (b+1) + (b+1)*(N / (b+1) % (b+1))) :
    let q := b+1
    let x := N % q
    let y := N / q % q
    ∃ j t : ℕ, 0 < j ∧ t ≤ 2*k ∧ y = (k*x+t) % q ∧
      2*k*x ≤ q*j + k ∧ q*j ≤ 2*k*x + 3*k := by
  intro q x y
  have hq : 0 < q := by dsimp [q]; omega
  have hqi : (0 : ℤ) < q := by exact_mod_cast hq
  have hx0i : (0 : ℤ) < x := by exact_mod_cast hx0
  have hxi : (x : ℤ) < q := by exact_mod_cast Nat.mod_lt N hq
  have hxy : (N : ℤ) = (x : ℤ) + (q : ℤ)*y + (q : ℤ)^2*(N / q^2 : ℕ) := by
    have h := Nat.mod_add_div N (q^2)
    change N % q^2 = x + q*y at hlow
    rw [hlow] at h
    exact_mod_cast h.symm
  have hbminus : (b : ℤ) = -1 + (q : ℤ) := by dsimp [q]; omega
  have hbplus : ((b+2 : ℕ) : ℤ) = 1 + (q : ℤ) := by dsimp [q]; omega
  obtain ⟨t, hSt, hdt⟩ := digit_carry hq hxy
    (palindrome_expansion hbplus (by norm_num) len_plus pal_plus)
  obtain ⟨u, hSu, hdu⟩ := digit_carry hq hxy
    (palindrome_expansion hbminus (by norm_num) len_minus pal_minus)
  have hdplus : ∀ d ∈ (b+2).digits N, d ≤ q := by
    intro d hd
    have := Nat.digits_lt_base (by omega : 1 < b+2) hd
    dsimp [q]
    omega
  have hdminus : ∀ d ∈ b.digits N, d ≤ q := by
    intro d hd
    have := Nat.digits_lt_base (by omega : 1 < b) hd
    dsimp [q]
    omega
  have hsplus := digit_eval_one_bounds hdplus
  rw [len_plus] at hsplus
  push_cast at hsplus
  have ht := carry_bounds (lo := 0) (hi := 2*(k : ℤ)) hqi hx0i hxi hSt
    (by simpa using hsplus.1) (by simpa only [mul_comm] using hsplus.2)
  have hsminus := digit_eval_neg_one_bounds len_minus hdminus
  have hu := carry_bounds (lo := -(k : ℤ)) (hi := (k : ℤ)) hqi hx0i hxi hSu
    (by simpa only [mul_comm] using hsminus.1) (by simpa only [mul_comm] using hsminus.2)
  have hd : (q : ℤ) ∣ 2*(k : ℤ)*x + t - u := by
    have he : ((y : ℤ) - ((k : ℤ)*(-1)*x + u)) - ((y : ℤ) - ((k : ℤ)*1*x + t)) =
        2*(k : ℤ)*x + t - u := by ring
    rw [← he]
    exact dvd_sub hdu hdt
  obtain ⟨j, hj⟩ := hd
  have hki : (0 : ℤ) < k := by exact_mod_cast (show 0 < k by omega)
  have hm := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ x by omega) hki.le
  have hji : 0 < (q : ℤ)*j := by nlinarith only [hj, ht.1, hu.2, hm, hki]
  have hj0 := pos_of_mul_pos_right hji hqi.le
  lift t to ℕ using ht.1
  lift j to ℕ using hj0.le
  refine ⟨j, t, by exact_mod_cast hj0, by exact_mod_cast ht.2, ?_, ?_, ?_⟩
  · have hmod : (k : ℤ)*(x : ℤ) + t ≡ (y : ℤ) [ZMOD (q : ℤ)] :=
      Int.modEq_iff_dvd.mpr (by simpa only [mul_one] using hdt)
    have hmodN : k*x+t ≡ y [MOD q] :=
      Int.natCast_modEq_iff.mp (by simpa only [Nat.cast_add, Nat.cast_mul] using hmod)
    have hy : y < q := Nat.mod_lt _ hq
    simpa only [Nat.ModEq, Nat.mod_eq_of_lt hy] using hmodN.symm
  · exact_mod_cast (show 2*(k : ℤ)*x ≤ (q : ℤ)*j + k by
      linarith only [hj, ht.1, hu.2])
  · exact_mod_cast (show (q : ℤ)*j ≤ 2*(k : ℤ)*x + 3*(k : ℤ) by
      linarith only [hj, ht.2, hu.1])

private lemma leading_choices {q k x j : ℕ} (hk : 0 < k) (hx : x < q)
    (hlo : 2*k*x ≤ q*j+k) (hhi : q*j ≤ 2*k*x+3*k) :
    q*j ≤ 2*k*q+k ∧ ∃ e ≤ 2, x = (q*j+k)/(2*k)-e := by
  have hmul := Nat.mul_le_mul_left (2*k) (show x+1 ≤ q by omega)
  rw [Nat.mul_add, Nat.mul_one] at hmul
  have hp : 0 < 2*k := by omega
  have hl := (Nat.le_div_iff_mul_le hp).mpr (show x*(2*k) ≤ q*j+k by
    rwa [Nat.mul_comm x])
  have hh : (q*j+k)/(2*k) < x+3 := (Nat.div_lt_iff_lt_mul hp).mpr (by
    calc
      q*j+k ≤ 2*k*x+4*k := by omega
      _ < (x+3)*(2*k) := by nlinarith only [hk])
  refine ⟨by omega, (q*j+k)/(2*k)-x, by omega, by omega⟩

-- The adjacent-power estimates are from @PanoramicaSystems (mo-268590.R2).
private lemma adjacent_power_upper (q n : ℕ) :
    (q+1)^(n+1) ≤ q^(n+1) + (n+1)*(q+1)^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := Nat.mul_le_mul_left q ih
    simp only [Nat.pow_succ] at *
    grind

private lemma adjacent_power_ratio (q p : ℕ) (hq : 3*p ≤ q) :
    2*(q+1)^p ≤ 3*q^p := by
  cases p with
  | zero => simp
  | succ n =>
    have hd := adjacent_power_upper q n
    have hm := Nat.mul_le_mul_left (3*(q+1)) hd
    have ht := Nat.mul_le_mul_right ((q+1)^(n+1)) (show 3*(n+1) ≤ q+1 by omega)
    apply Nat.le_of_mul_le_mul_left (c := q+1) _ (by omega)
    simp only [Nat.pow_succ] at *
    grind

private lemma adjacent_power_gap (q p : ℕ) (hp : 0 < p) (hq : 3*p ≤ q) :
    2*(q+1)^p ≤ 2*q^p + 3*p*q^(p-1) := by
  cases p with
  | zero => omega
  | succ n =>
    have hd := adjacent_power_upper q n
    have hr := adjacent_power_ratio q n (by omega)
    have hm := Nat.mul_le_mul_left (n+1) hr
    simp
    grind

private lemma leading_step {N q k : ℕ} (hk : 0 < k) (hq : 3*(2*k) ≤ q)
    (hN : N < q^(2*k+1)) :
    N/(q+1)^(2*k) ≤ N/q^(2*k) ∧ N/q^(2*k) ≤ N/(q+1)^(2*k) + 3*k := by
  let p := 2*k
  let A := q^p
  let D := (q+1)^p
  let x := N/A
  let X := N/D
  change X ≤ x ∧ x ≤ X + 3*k
  have hq0 : 0 < q := by omega
  have hp : 0 < p := by dsimp [p]; omega
  have hA : 0 < A := Nat.pow_pos hq0
  have hD : 0 < D := Nat.pow_pos (by omega)
  have hAD : A ≤ D := Nat.pow_le_pow_left (by omega) _
  have hXx : X ≤ x := Nat.div_le_div_left hAD hA
  have hxl : x < q := (Nat.div_lt_iff_lt_mul hA).mpr (by
    change N < q*q^p
    rw [← pow_succ']
    exact hN)
  have hY : X+1 ≤ q := by omega
  have hHi : N < (X+1)*D := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
  have hpow : q*q^(p-1) = A := by
    dsimp only [A]
    rw [← pow_succ', show p-1+1 = p by omega]
  have hYA : (X+1)*q^(p-1) ≤ A :=
    (Nat.mul_le_mul_right (q^(p-1)) hY).trans_eq hpow
  have hgap : 2*D ≤ 2*A + 3*p*q^(p-1) := adjacent_power_gap q p hp hq
  have hright : 2*N < (2*(X+1) + 3*p)*A := calc
    2*N < 2*((X+1)*D) := Nat.mul_lt_mul_of_pos_left hHi (by decide)
    _ = (X+1)*(2*D) := by ring
    _ ≤ (X+1)*(2*A + 3*p*q^(p-1)) := Nat.mul_le_mul_left _ hgap
    _ = 2*(X+1)*A + 3*p*((X+1)*q^(p-1)) := by ring
    _ ≤ 2*(X+1)*A + 3*p*A := Nat.add_le_add_left (Nat.mul_le_mul_left _ hYA) _
    _ = (2*(X+1) + 3*p)*A := by ring
  have hleft : (2*x)*A ≤ 2*N := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_left 2 (Nat.div_mul_le_self N A)
  have hdiv := Nat.lt_of_mul_lt_mul_right (hleft.trans_lt hright)
  dsimp only [p] at hdiv
  omega

private lemma same_index {q k x X j J : ℕ} (hlarge : 6*k*(k+1) < q)
    (hX : X ≤ x) (hx : x ≤ X + 3*k)
    (hjlo : 2*k*x ≤ q*j+k) (hjhi : q*j ≤ 2*k*x+3*k)
    (hJlo : 2*k*X ≤ (q+1)*J+k) (hJhi : (q+1)*J ≤ 2*k*X+3*k)
    (hJb : (q+1)*J ≤ 2*k*(q+1)+k) : j = J := by
  have hbase := Nat.mul_le_mul_left (6*k) (show 1 ≤ k+1 by omega)
  rw [Nat.mul_one] at hbase
  have hJ : J ≤ 2*k := by
    by_contra! h
    have hm := Nat.mul_le_mul_left (q+1) (show 2*k+1 ≤ J by omega)
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (q+1) (2*k)] at hm
    omega
  have hl := Nat.mul_le_mul_left (2*k) hX
  have hu := Nat.mul_le_mul_left (2*k) hx
  rw [Nat.mul_add] at hu
  rw [Nat.add_mul, Nat.one_mul] at hJlo hJhi
  have hLower : q*J ≤ q*j + 4*k := by omega
  have hUpper : q*j ≤ q*J + 6*k*(k+1) := by
    rw [show 6*k*(k+1) = (2*k)*(3*k) + 6*k by ring]
    omega
  apply le_antisymm
  · by_contra! h
    have hm := Nat.mul_le_mul_left q (show J+1 ≤ j by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega
  · by_contra! h
    have hm := Nat.mul_le_mul_left q (show j+1 ≤ J by omega)
    rw [Nat.mul_add, Nat.mul_one] at hm
    omega

end OMA.Mo268590

open OMA.Mo268590 in
theorem OMA.solution : OMA.R_mo_268590_R1_H1_R1.H1 := by
  intro N b k hb hk lengths pals B C x y low top co num
  have hB : 2 ≤ B := by dsimp [B]; omega
  have hC : 2 ≤ C := by dsimp [B, C]; omega
  have hBpos : 0 < B := by omega
  have hCpos : 0 < C := by omega
  have hkpos : 0 < k := by omega
  have hp : 0 < 2*k := by omega
  have lenB : (B.digits N).length = 2*k+1 := lengths 1 (by decide)
  have lenC : (C.digits N).length = 2*k+1 := lengths 2 (by decide)
  obtain ⟨posB, leadB, topB, lowB⟩ := palindrome_ends hB hp lenB (pals 1 (by decide)).2
  obtain ⟨posC, leadC, topC, lowC⟩ := palindrome_ends hC hp lenC (pals 2 (by decide)).2
  obtain ⟨j, t, j0, ht, yt, jlo, jhi⟩ :=
    interior_index hb hk (by simpa using lengths 0 (by decide))
      (by simpa using (pals 0 (by decide)).2) lenC (pals 2 (by decide)).2 posB lowB
  obtain ⟨J, T, J0, hT, yT, Jlo, Jhi⟩ :=
    interior_index hB hk lenB (pals 1 (by decide)).2
      (lengths 3 (by decide)) (pals 3 (by decide)).2 posC lowC
  obtain ⟨jc, e, he, xe⟩ := leading_choices hkpos (Nat.mod_lt N hBpos) jlo jhi
  obtain ⟨Jc, E, hE, xE⟩ := leading_choices hkpos (Nat.mod_lt N hCpos) Jlo Jhi
  have hxB : x B j e = N % B := xe.symm
  have hxC : x C J E = N % C := xE.symm
  have hyB : y B j e t = N / B % B := by
    change (k*x B j e + t) % B = _
    rw [hxB, ← yt]
  have hyC : y C J E T = N / C % C := by
    change (k*x C J E + T) % C = _
    rw [hxC, ← yT]
  have hmodB : N ≡ low B j e t [MOD B^2] := by
    change N ≡ x B j e + B*y B j e t [MOD B^2]
    rw [hxB, hyB, ← lowB]
    exact (Nat.mod_modEq _ _).symm
  have hmodC : N ≡ low C J E T [MOD C^2] := by
    change N ≡ x C J E + C*y C J E T [MOD C^2]
    rw [hxC, hyC, ← lowC]
    exact (Nat.mod_modEq _ _).symm
  let m := B^2*C^2
  let r := (Nat.chineseRemainder co (low B j e t) (low C J E T)).val
  have hrlt : r < m := Nat.chineseRemainder_lt_mul co _ _
    (pow_ne_zero _ hBpos.ne') (pow_ne_zero _ hCpos.ne')
  have hr : N ≡ r [MOD m] := Nat.chineseRemainder_modEq_unique co hmodB hmodC
  have hrmod : N % m = r := calc
    N % m = r % m := hr
    _ = r := Nat.mod_eq_of_lt hrlt
  refine ⟨j, J, e, E, t, T, N/m, j0, jc, J0, Jc, he, hE, ht, hT, ?_, ?_, ?_, ?_⟩
  · rcases le_or_gt B (6*k*(k+1)) with h | h
    · exact Or.inl h
    · right
      have hbase := Nat.mul_le_mul_left (6*k) (show 1 ≤ k+1 by omega)
      rw [Nat.mul_one] at hbase
      have hN := (Nat.digits_length_le_iff (by omega : 1 < B) N).mp lenB.le
      obtain ⟨hle, hge⟩ := leading_step hkpos (by omega : 3*(2*k) ≤ B) hN
      rw [← show C = B+1 from rfl, leadB, leadC] at hle hge
      exact same_index h hle hge jlo jhi Jlo Jhi Jc
  · change N = r + m*(N/m)
    rw [← hrmod, Nat.mod_add_div]
  · change N/B^(2*k-1) = B*x B j e + y B j e t
    rw [topB, hxB, hyB]
  · change N/C^(2*k-1) = C*x C J E + y C J E T
    rw [topC, hxC, hyC]
