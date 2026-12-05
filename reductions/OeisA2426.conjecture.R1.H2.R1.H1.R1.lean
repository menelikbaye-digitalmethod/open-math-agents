import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1
import Mathlib

-- Reduction OeisA2426.conjecture.R1.H2.R1.H1.R1 of step OeisA2426.conjecture.R1.H2.R1.H1
-- Credit: @journeyseeker29-dotcom

/-! Odd prime powers in Sun's primality criterion for central trinomial coefficients.

Proved here: for every prime `p ≥ 5` and `s ≥ 0`,
`a (p ^ (s + 1)) ≡ a (p ^ s) (mod p ^ (s + 2))` (a prime-power case of the Pan–Sun
supercongruence, arXiv:2012.05121). Proof: with `T = 1 + X + X ^ 2`, Frobenius gives
`T ^ p = T(X ^ p) + G` with every coefficient of `G` divisible by `p`, and the coefficients of `G`
at multiples of `p` are `0`, `a p - 1`, `0`, hence divisible by `p ^ 2` (Sun's `a p ≡ 1 (mod p ^ 2)`,
proved on main in `proofs/OeisA2426.conjecture.R1.H1.lean` by its author; reused here). Expanding
`T ^ (p ^ (s+1)) = (T(X ^ p) + G) ^ (p ^ s)`, the main term has central coefficient `a (p ^ s)`,
the linear term is divisible by `p ^ s * p ^ 2`, and the term with `G ^ i` (`i ≥ 2`) by
`C(p ^ s, i) p ^ i`, which `p ^ (s + 2)` divides. Chaining, `a (p ^ k) ≡ a p (mod p ^ 3)`, so a prime
power with `a (p ^ k) ≡ 1 (mod (p ^ k) ^ 2)`, `k ≥ 2`, forces `a p ≡ 1 (mod p ^ 3)`.

The same expansion for any prime `p` (all `G ^ i` terms carry `C(p ^ s, i) p ^ i`, divisible by
`p ^ (s + 1)`) gives `a (p ^ (s + 1)) ≡ a (p ^ s) (mod p ^ (s + 1))`; for `p = 3` this yields
`a (3 ^ k) ≡ a 3 = 7 (mod 9)`, so the prime `3` is proved here too.

Remaining steps, both for primes `p ≥ 5` (the prime `3` is settled above):
`H1` is the Pan–Sun supercongruence `a (p ^ (s + 1)) ≡ a (p ^ s) (mod p ^ (2 s + 2))`
(Pan–Sun, arXiv:2012.05121: `(T_{pn} - T_n) / (pn) ^ 2` is a `p`-adic integer, applied with `n = p ^ s`;
checked numerically for `p ≤ 23`, and the exponent is sharp). It is a published theorem, sharper than
the `p ^ (s + 2)` version proved here. Descending with it, `a (p ^ k) ≡ 1 (mod p ^ (2k))`, `k ≥ 2`,
forces `a p ≡ 1 (mod p ^ 4)`.
`H2`: no prime `p ≥ 5` has `a p ≡ 1 (mod p ^ 4)`. Note the weaker `mod p ^ 3` version is FALSE:
`p = 205129` has `a p ≡ 1 (mod p ^ 3)` (`(a p - 1) / p ^ 2 ≡ (1/3) ∑_{j ≤ p/3} j ^ (-2) (mod p)`, and
`p` divides that sum), but `(a p - 1) / p ^ 3 ≡ 79027 (mod p)`, so `H2` holds there. Heuristically
`a p ≡ 1 (mod p ^ 4)` has probability `≈ 1 / p ^ 2`, so `H2` is expected to hold for every prime.
-/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1

open OeisA2426 Polynomial Finset

/-- Pan–Sun supercongruence at prime powers (arXiv:2012.05121), primes `p ≥ 5`. -/
def H1 : Prop :=
  ∀ p s : ℕ, p.Prime → 5 ≤ p → a (p ^ (s + 1)) ≡ a (p ^ s) [MOD p ^ (2 * s + 2)]

/-- No prime `p ≥ 5` has `a p ≡ 1 (mod p ^ 4)`. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ a p ≡ 1 [MOD p ^ 4]

lemma central (n : ℕ) : ((1 + X + X ^ 2 : ℤ[X])^n).coeff n = (OeisA2426.a n : ℤ) := by
  have expandTwo (j : ℕ) : (1 + X^2 : ℤ[X])^j = expand ℤ 2 ((1 + X)^j) := by simp
  rw [show (1 + X + X ^ 2 : ℤ[X]) = (1 + X^2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n+1)).filter (fun j => 2 ∣ j),
          (j.choose (j/2) : ℤ) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.sub_sub_self hjn, expandTwo, coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold OeisA2426.a
      push_cast
      refine sum_bij' (fun j _ => j/2) (fun k _ => 2*k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨h, _⟩ := mem_filter.mp hj
        simp only [mem_range] at *
        omega
      · intro k hk
        apply mem_filter.mpr
        refine ⟨mem_range.mpr ?_, dvd_mul_right _ _⟩
        simp only [mem_range] at hk
        omega
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

lemma interior {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (hlt : k < p)
    (F : ℤ[X]) : (p : ℤ) ∣ (F^p).coeff k := by
  let : Fact p.Prime := ⟨hp⟩
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod p)) _ = _
  rw [← coeff_map, Polynomial.map_pow, ← ZMod.expand_card, coeff_expand hp.pos,
    if_neg (fun h => hlt.not_ge (Nat.le_of_dvd hk h))]


/-- Sun's `a p ≡ 1 (mod p ^ 2)` for primes `p > 3`; the proof is the one on main in
`proofs/OeisA2426.conjecture.R1.H1.lean`, copied verbatim. -/
lemma ap_sq : OMA.R_OeisA2426_conjecture_R1.H1 := by
  intro p hp3 hp
  let F : ℤ[X] := X - 1
  have hnd : ¬ 3 ∣ p := fun h => (hp.eq_one_or_self_of_dvd 3 h).elim (by omega) (by omega)
  have hzero : (F^p * (1 + X + X ^ 2 : ℤ[X])^p).coeff p = 0 := by
    rw [← mul_pow, show F*(1 + X + X ^ 2 : ℤ[X]) = expand ℤ 3 F by simp [F]; ring,
      ← map_pow, coeff_expand (by decide), if_neg hnd]
  have hF : (F^p).coeff p = 1 := by
    have hm : F.Monic := by simpa [F] using (monic_X_sub_C (1 : ℤ))
    have hd : F.natDegree = 1 := by simpa [F] using natDegree_X_sub_C (1 : ℤ)
    simpa [natDegree_pow, hd] using (hm.pow p).coeff_natDegree
  have hF0 : (F^p).coeff 0 = -1 := by
    rw [coeff_zero_eq_eval_zero]
    simp [F, (hp.odd_of_ne_two (by omega)).neg_one_pow]
  have hT0 : ((1 + X + X ^ 2 : ℤ[X])^p).coeff 0 = 1 := by simp [coeff_zero_eq_eval_zero]
  let term (j : ℕ) : ZMod (p^2) := ((F^p).coeff j : ℤ) * (((1 + X + X ^ 2 : ℤ[X])^p).coeff (p-j) : ℤ)
  have hsum : ∑ j ∈ range (p+1), term j = 0 := by
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hzero
    simpa [term, map_sum] using congrArg (Int.castRingHom (ZMod (p^2))) hzero
  have hi (j : ℕ) (hj : 0 < j) (hj' : j < p) : term j = 0 := by
    have h := mul_dvd_mul (interior hp hj hj' F) (interior hp (by omega : 0 < p-j) (by omega) (1 + X + X ^ 2 : ℤ[X]))
    dsimp only [term]
    rw [← Int.cast_mul]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
    simpa [pow_two] using h
  have rest : ∑ j ∈ range p, term j = term 0 := by
    apply sum_eq_single 0
    · intro j hj hj0
      exact hi j (Nat.pos_of_ne_zero hj0) (mem_range.mp hj)
    · simp [hp.pos]
  rw [sum_range_succ, rest] at hsum
  have eq : -(OeisA2426.a p : ZMod (p^2)) + 1 = 0 := by
    simpa [term, hF, hF0, hT0, central] using hsum
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  simpa using (neg_add_eq_zero.mp eq)

lemma T_coeff_pow_zero (n : ℕ) : ((1 + X + X ^ 2 : ℤ[X]) ^ n).coeff 0 = 1 := by
  simp [coeff_zero_eq_eval_zero]

lemma T_natDegree : (1 + X + X ^ 2 : ℤ[X]).natDegree = 2 := by
  compute_degree!

lemma T_monic : (1 + X + X ^ 2 : ℤ[X]).Monic := by
  monicity!

lemma G_dvd (p : ℕ) [hp : Fact p.Prime] : C (p : ℤ) ∣ (1 + X + X ^ 2 : ℤ[X]) ^ p - expand ℤ p (1 + X + X ^ 2 : ℤ[X]) := by
  rw [C_dvd_iff_dvd_coeff]
  intro j
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  change (Int.castRingHom (ZMod p)) _ = _
  rw [← coeff_map, Polynomial.map_sub, Polynomial.map_pow, map_expand, ← ZMod.expand_card,
    sub_self, coeff_zero]

lemma G_sec (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (t : ℕ) :
    (p : ℤ) ^ 2 ∣ ((1 + X + X ^ 2 : ℤ[X]) ^ p - expand ℤ p (1 + X + X ^ 2 : ℤ[X])).coeff (p * t) := by
  rw [coeff_sub, coeff_expand hp.pos, if_pos (dvd_mul_right p t), Nat.mul_div_cancel_left t hp.pos]
  rcases t with _ | _ | _ | t
  · rw [mul_zero, T_coeff_pow_zero]
    simp
  · have h := ap_sq p (by omega) hp
    have hc := central p
    rw [zero_add, mul_one]
    rw [hc]
    have hT1 : (1 + X + X ^ 2 : ℤ[X]).coeff 1 = 1 := by simp [coeff_X, coeff_one]
    rw [hT1]
    have hd := (Nat.modEq_iff_dvd.mp h.symm)
    push_cast at hd
    exact hd
  · have hlead : ((1 + X + X ^ 2 : ℤ[X]) ^ p).coeff (p * 2) = 1 := by
      have := (T_monic.pow p).coeff_natDegree
      rwa [natDegree_pow, T_natDegree] at this
    have hT2 : (1 + X + X ^ 2 : ℤ[X]).coeff 2 = 1 := by simp [coeff_X, coeff_one]
    simp [hlead, hT2]
  · have hdeg : ((1 + X + X ^ 2 : ℤ[X]) ^ p).natDegree < p * (t + 3) := by
      rw [natDegree_pow, T_natDegree]; nlinarith [hp.pos]
    have hT3 : (1 + X + X ^ 2 : ℤ[X]).coeff (t + 3) = 0 := by
      apply coeff_eq_zero_of_natDegree_lt
      rw [T_natDegree]; omega
    rw [coeff_eq_zero_of_natDegree_lt hdeg, hT3, sub_zero]
    exact dvd_zero _

lemma five_pow_ge (v : ℕ) (hv : 1 ≤ v) : v + 2 ≤ 5 ^ v := by
  induction v with
  | zero => omega
  | succ v ih =>
    rcases Nat.eq_zero_or_pos v with rfl | h
    · norm_num
    · have := ih h
      rw [pow_succ]; omega

lemma choose_val (p s i : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (h2 : 2 ≤ i) (hi : i ≤ p ^ s) :
    p ^ (s + 2) ∣ (p ^ s).choose i * p ^ i := by
  have hps : 0 < p ^ s := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  have hkey : p ^ s ∣ (p ^ s).choose i * i := by
    have := Nat.add_one_mul_choose_eq (p ^ s - 1) (i - 1)
    rw [Nat.sub_add_cancel hps, Nat.sub_add_cancel (by omega)] at this
    exact ⟨_, this.symm⟩
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) p hp.ne_one
  have hcop : Nat.Coprime (p ^ s) u :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu)
  have hkey2 : p ^ s ∣ (p ^ s).choose (p ^ v * u) * p ^ v := by
    have : p ^ s ∣ ((p ^ s).choose (p ^ v * u) * p ^ v) * u := by
      rw [mul_assoc]; exact hkey
    exact hcop.dvd_of_dvd_mul_right this
  have hu0 : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
  have hvle : v + 2 ≤ p ^ v * u := by
    rcases Nat.eq_zero_or_pos v with rfl | hv
    · simpa using h2
    · have h1 : v + 2 ≤ 5 ^ v := five_pow_ge v hv
      have h2' : 5 ^ v ≤ p ^ v := Nat.pow_le_pow_left h5 v
      have h3 : p ^ v ≤ p ^ v * u := Nat.le_mul_of_pos_right _ hu0
      omega
  -- p^(s+2) ∣ C * p^v * p^(i - v), and i - v ≥ 2
  have hsplit : p ^ (p ^ v * u) = p ^ v * p ^ (p ^ v * u - v) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, ← mul_assoc]
  have : p ^ (s + 2) ∣ p ^ s * p ^ (p ^ v * u - v) := by
    rw [← pow_add]; exact pow_dvd_pow p (by omega)
  exact this.trans (mul_dvd_mul_right hkey2 _)

lemma super (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) (s : ℕ) :
    a (p ^ (s + 1)) ≡ a (p ^ s) [MOD p ^ (s + 2)] := by
  haveI : Fact p.Prime := ⟨hp⟩
  set n := p ^ s with hn
  set E : ℤ[X] := expand ℤ p (1 + X + X ^ 2 : ℤ[X]) with hE
  set G : ℤ[X] := (1 + X + X ^ 2 : ℤ[X]) ^ p - E with hG
  have hTp : (1 + X + X ^ 2 : ℤ[X]) ^ p = E + G := by rw [hG]; ring
  have hps : p ^ (s + 1) = p * n := by rw [hn, pow_succ']
  have hexp : (1 + X + X ^ 2 : ℤ[X]) ^ (p ^ (s + 1)) = (E + G) ^ n := by
    rw [hps, pow_mul, hTp]
  have hcen := central (p ^ (s + 1))
  rw [hexp, add_pow, finsetSum_coeff, sum_range_succ] at hcen
  have hmain : (E ^ n * G ^ (n - n) * (n.choose n : ℤ[X])).coeff (p ^ (s + 1)) = (a n : ℤ) := by
    rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, hE, ← map_pow,
      hps, coeff_expand_mul' hp.pos, central]
  rw [hmain] at hcen
  -- every other term is divisible by p^(s+2)
  have hterms : ∀ m ∈ range n, ((p : ℤ) ^ (s + 2)) ∣
      (E ^ m * G ^ (n - m) * (n.choose m : ℤ[X])).coeff (p ^ (s + 1)) := by
    intro m hm
    rw [mem_range] at hm
    rw [coeff_mul_natCast]
    by_cases h1 : m + 1 = n
    · -- linear term
      have hm' : n - m = 1 := by omega
      rw [hm', pow_one, show n.choose m = n by
        rw [show m = n - 1 by omega, Nat.choose_symm (by omega), Nat.choose_one_right]]
      have hco : (p : ℤ) ^ 2 ∣ (E ^ m * G).coeff (p ^ (s + 1)) := by
        rw [coeff_mul]
        apply Finset.dvd_sum
        rintro ⟨x, y⟩ hxy
        have hxy' : x + y = p * n := by rw [← hps]; simpa using hxy
        simp only
        rw [hE, ← map_pow, coeff_expand hp.pos]
        split_ifs with hdx
        · obtain ⟨c, rfl⟩ := hdx
          have hy : y = p * (n - c) := by
            rw [Nat.mul_sub]; omega
          rw [hy]
          exact Dvd.dvd.mul_left (G_sec p hp h5 _) _
        · simp
      have : ((p : ℤ) ^ (s + 2)) = (n : ℤ) * (p : ℤ) ^ 2 := by
        rw [hn]; push_cast; ring
      rw [this, mul_comm ((E ^ m * G).coeff _)]
      exact mul_dvd_mul_left _ hco
    · -- terms with G ^ i, i ≥ 2
      have hi2 : 2 ≤ n - m := by omega
      have hGi : C ((p : ℤ) ^ (n - m)) ∣ E ^ m * G ^ (n - m) := by
        rw [C_pow]
        exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (G_dvd p) _) _
      rw [C_dvd_iff_dvd_coeff] at hGi
      obtain ⟨c, hc⟩ := hGi (p ^ (s + 1))
      rw [hc, ← Nat.choose_symm (by omega : m ≤ n)]
      have hv := choose_val p s (n - m) hp h5 hi2 (by omega)
      have hv' : ((p : ℤ) ^ (s + 2)) ∣ ((n.choose (n - m) * p ^ (n - m) : ℕ) : ℤ) := by
        exact_mod_cast Int.natCast_dvd_natCast.mpr hv
      push_cast at hv'
      calc ((p : ℤ) ^ (s + 2)) ∣ (n.choose (n - m) : ℤ) * (p : ℤ) ^ (n - m) := hv'
        _ ∣ (p : ℤ) ^ (n - m) * c * (n.choose (n - m) : ℤ) := ⟨c, by ring⟩
  have hsum := Finset.dvd_sum hterms
  apply (Nat.modEq_iff_dvd).mpr
  rw [← hcen]
  have : ((p ^ (s + 2) : ℕ) : ℤ) = (p : ℤ) ^ (s + 2) := by push_cast; ring
  rw [this]
  simpa using hsum

lemma choose_val1 (p s i : ℕ) (hp : p.Prime) (h1 : 1 ≤ i) (hi : i ≤ p ^ s) :
    p ^ (s + 1) ∣ (p ^ s).choose i * p ^ i := by
  have hps : 0 < p ^ s := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
  have hkey : p ^ s ∣ (p ^ s).choose i * i := by
    have := Nat.add_one_mul_choose_eq (p ^ s - 1) (i - 1)
    rw [Nat.sub_add_cancel hps, Nat.sub_add_cancel (by omega)] at this
    exact ⟨_, this.symm⟩
  obtain ⟨v, u, hu, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) p hp.ne_one
  have hcop : Nat.Coprime (p ^ s) u :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).mpr hu)
  have hkey2 : p ^ s ∣ (p ^ s).choose (p ^ v * u) * p ^ v := by
    have : p ^ s ∣ ((p ^ s).choose (p ^ v * u) * p ^ v) * u := by
      rw [mul_assoc]; exact hkey
    exact hcop.dvd_of_dvd_mul_right this
  have hu0 : 1 ≤ u := Nat.pos_of_ne_zero (by rintro rfl; simp at h1)
  have hvle : v + 1 ≤ p ^ v * u := by
    have h1' : v < p ^ v := Nat.lt_pow_self hp.one_lt
    have h3 : p ^ v ≤ p ^ v * u := Nat.le_mul_of_pos_right _ hu0
    omega
  have hsplit : p ^ (p ^ v * u) = p ^ v * p ^ (p ^ v * u - v) := by
    rw [← pow_add]; congr 1; omega
  rw [hsplit, ← mul_assoc]
  have : p ^ (s + 1) ∣ p ^ s * p ^ (p ^ v * u - v) := by
    rw [← pow_add]; exact pow_dvd_pow p (by omega)
  exact this.trans (mul_dvd_mul_right hkey2 _)

/-- For every prime `p`: `a (p ^ (s + 1)) ≡ a (p ^ s) (mod p ^ (s + 1))`. -/
lemma super_weak (p : ℕ) (hp : p.Prime) (s : ℕ) :
    a (p ^ (s + 1)) ≡ a (p ^ s) [MOD p ^ (s + 1)] := by
  haveI : Fact p.Prime := ⟨hp⟩
  set n := p ^ s with hn
  set E : ℤ[X] := expand ℤ p (1 + X + X ^ 2 : ℤ[X]) with hE
  set G : ℤ[X] := (1 + X + X ^ 2 : ℤ[X]) ^ p - E with hG
  have hTp : (1 + X + X ^ 2 : ℤ[X]) ^ p = E + G := by rw [hG]; ring
  have hps : p ^ (s + 1) = p * n := by rw [hn, pow_succ']
  have hexp : (1 + X + X ^ 2 : ℤ[X]) ^ (p ^ (s + 1)) = (E + G) ^ n := by
    rw [hps, pow_mul, hTp]
  have hcen := central (p ^ (s + 1))
  rw [hexp, add_pow, finsetSum_coeff, sum_range_succ] at hcen
  have hmain : (E ^ n * G ^ (n - n) * (n.choose n : ℤ[X])).coeff (p ^ (s + 1)) = (a n : ℤ) := by
    rw [Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, hE, ← map_pow,
      hps, coeff_expand_mul' hp.pos, central]
  rw [hmain] at hcen
  have hterms : ∀ m ∈ range n, ((p : ℤ) ^ (s + 1)) ∣
      (E ^ m * G ^ (n - m) * (n.choose m : ℤ[X])).coeff (p ^ (s + 1)) := by
    intro m hm
    rw [mem_range] at hm
    rw [coeff_mul_natCast]
    have hi1 : 1 ≤ n - m := by omega
    have hGi : C ((p : ℤ) ^ (n - m)) ∣ E ^ m * G ^ (n - m) := by
      rw [C_pow]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd (G_dvd p) _) _
    rw [C_dvd_iff_dvd_coeff] at hGi
    obtain ⟨c, hc⟩ := hGi (p ^ (s + 1))
    rw [hc, ← Nat.choose_symm (by omega : m ≤ n)]
    have hv := choose_val1 p s (n - m) hp hi1 (by omega)
    have hv' : ((p : ℤ) ^ (s + 1)) ∣ ((n.choose (n - m) * p ^ (n - m) : ℕ) : ℤ) := by
      exact_mod_cast Int.natCast_dvd_natCast.mpr hv
    push_cast at hv'
    calc ((p : ℤ) ^ (s + 1)) ∣ (n.choose (n - m) : ℤ) * (p : ℤ) ^ (n - m) := hv'
      _ ∣ (p : ℤ) ^ (n - m) * c * (n.choose (n - m) : ℤ) := ⟨c, by ring⟩
  have hsum := Finset.dvd_sum hterms
  apply (Nat.modEq_iff_dvd).mpr
  rw [← hcen]
  have : ((p ^ (s + 1) : ℕ) : ℤ) = (p : ℤ) ^ (s + 1) := by push_cast; ring
  rw [this]
  simpa using hsum

/-- The prime `3`: `a (3 ^ k) ≡ a 3 = 7 (mod 9)` for `k ≥ 1`, so never `≡ 1 (mod (3 ^ k) ^ 2)`. -/
lemma three_case (k : ℕ) (hk : 2 ≤ k) : ¬ a (3 ^ k) ≡ 1 [MOD (3 ^ k) ^ 2] := by
  have hchain : ∀ j : ℕ, 1 ≤ j → a (3 ^ j) ≡ a 3 [MOD 9] := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj0
      · simp only [zero_add, pow_one]
        exact Nat.ModEq.refl _
      · have hstep := super_weak 3 Nat.prime_three j
        have hdvd : 9 ∣ 3 ^ (j + 1) := by
          rw [show (9 : ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 (by omega)
        exact (hstep.of_dvd hdvd).trans (ih (by omega))
  intro h
  have h9 : 9 ∣ (3 ^ k) ^ 2 := by
    rw [← pow_mul, show (9 : ℕ) = 3 ^ 2 by norm_num]; exact pow_dvd_pow 3 (by omega)
  have h1 := (h.of_dvd h9)
  have h2 := (hchain k (by omega)).symm.trans h1
  rw [show a 3 = 7 from rfl] at h2
  exact absurd h2 (by decide)

lemma chain (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ j : ℕ, 1 ≤ j → a (p ^ j) ≡ a p [MOD p ^ 3] := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp only [zero_add, pow_one]
      exact Nat.ModEq.refl _
    · have hstep := super p hp h5 j
      have hdvd : p ^ 3 ∣ p ^ (j + 2) := pow_dvd_pow p (by omega)
      exact (hstep.of_dvd hdvd).trans (ih (by omega))

lemma descent (h1 : H1) (p : ℕ) (hp : p.Prime) (h5 : 5 ≤ p) :
    ∀ j : ℕ, 2 ≤ j → a (p ^ j) ≡ 1 [MOD p ^ (2 * j)] → a p ≡ 1 [MOD p ^ 4] := by
  intro j hj
  induction j with
  | zero => omega
  | succ j ih =>
    intro hc
    have hstep := h1 p j hp h5
    rcases Nat.lt_or_ge j 2 with hlt | hge
    · have hj1 : j = 1 := by omega
      subst hj1
      simpa using hstep.symm.trans hc
    · have hj : a (p ^ j) ≡ 1 [MOD p ^ (2 * j + 2)] := by
        have : 2 * (j + 1) = 2 * j + 2 := by ring
        rw [this] at hc
        exact hstep.symm.trans hc
      exact ih hge (hj.of_dvd (pow_dvd_pow p (by omega)))

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 p k hp hp2 hk hcong
  by_cases hp3 : p = 3
  · subst hp3
    exact three_case k hk hcong
  · have h5 : 5 ≤ p := by
      have h2le := hp.two_le
      rcases Nat.lt_or_ge p 5 with h | h
      · interval_cases p
        · exact absurd rfl hp2
        · exact absurd rfl hp3
        · exact absurd hp (by decide)
      · exact h
    have hk2 : a (p ^ k) ≡ 1 [MOD p ^ (2 * k)] := by
      rw [show p ^ (2 * k) = (p ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
      exact hcong
    exact h2 p hp h5 (descent h1 p hp h5 k hk hk2)

end OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1
