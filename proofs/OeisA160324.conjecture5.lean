import FormalConjectures.OEIS.«160324»

/-!
Disproof of `OeisA160324.conjecture5` (Zhi-Wei Sun).
For `m = 33`, the unbounded sequence `witness k = (1019^(160k+2) - 392089) / 35904`
cannot be written as `p_34(x) + p_35(y) + p_36(z)`: clearing denominators produces
`A * B = 17 * (v^2 + 2u^2)` with `A + 2B = 1019^(80k+1)` and `A ≡ 5 (mod 8)`,
forcing a prime `q ≡ 5, 7 (mod 8)` dividing `A` to an odd power, whereas `q` is
inert in `ℤ[√-2]` and therefore divides `v^2 + 2u^2` to an even power.
-/

open scoped BigOperators
open Filter

namespace A160324Disproof

lemma norm_even_factor {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 5 ∨ q % 8 = 7)
    {u v : ℕ} (hn : 0 < v ^ 2 + 2 * u ^ 2) : Even ((v ^ 2 + 2 * u ^ 2).factorization q) := by
  generalize hN : v ^ 2 + 2 * u ^ 2 = N at hn ⊢
  induction N using Nat.strong_induction_on generalizing u v with | h N ih =>
    by_cases hd : q ∣ N
    · have : Fact q.Prime := ⟨hq⟩
      have hz := (ZMod.natCast_eq_zero_iff (v ^ 2 + 2 * u ^ 2) q).2 (hN.symm ▸ hd)
      push_cast at hz
      have hu : (u : ZMod q) = 0 := by_contra fun h =>
        (by rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]; omega : ¬ IsSquare (-2 : ZMod q))
          ⟨(v : ZMod q) / u, by rw [← pow_two, div_pow]; symm; rw [div_eq_iff (pow_ne_zero 2 h)]; linear_combination hz⟩
      obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff u q).1 hu
      obtain ⟨b, hb⟩ := (ZMod.natCast_eq_zero_iff v q).1 (show (v : ZMod q) = 0 by grind)
      have hEq : N = q ^ 2 * (b ^ 2 + 2 * a ^ 2) := by grind
      have hpos : 0 < b ^ 2 + 2 * a ^ 2 := by aesop
      have hLt : b ^ 2 + 2 * a ^ 2 < N := by
        rw [hEq]; exact lt_mul_of_one_lt_left hpos (by have := hq.two_le; nlinarith)
      rw [hEq, Nat.factorization_mul (pow_ne_zero 2 hq.ne_zero) hpos.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hq]
      exact (by decide : Even (2 : ℕ)).add (ih _ hLt rfl hpos)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; decide

lemma no_norm_product {a b u v e : ℕ} (ha : a % 8 = 5) (hb : 0 < b)
    (hn : 0 < v ^ 2 + 2 * u ^ 2) (hs : a + 2 * b = 1019 ^ e) :
    a * b ≠ 17 * (v ^ 2 + 2 * u ^ 2) := by
  intro hprod
  have hex : ∃ q, q.Prime ∧ q ∣ a ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ ¬ Even (a.factorization q) := by
    by_contra! h
    have ha₀ : a ≠ 0 := by omega
    have hc : ZMod.χ₈' a = (-1 : ℤ) := by rw [ZMod.χ₈'_nat_eq_if_mod_eight, ha, show a % 2 = 1 by omega]; decide
    have hprod' : ZMod.χ₈' a = ∏ q ∈ a.primeFactors, ZMod.χ₈' (q : ZMod 8) ^ a.factorization q := by
      nth_rw 1 [Nat.prod_primeFactors_pow_factorization ha₀]; simp only [Nat.cast_prod, Nat.cast_pow, map_prod, map_pow]
    have hOne : (∏ q ∈ a.primeFactors, ZMod.χ₈' (q : ZMod 8) ^ a.factorization q) = 1 :=
      Finset.prod_eq_one fun q hq => by
        obtain ⟨hqp, hd, _⟩ := Nat.mem_primeFactors.1 hq
        have hq₁ : q % 2 = 1 := by_contra fun he => by have := (show 2 ∣ q by omega).trans hd; omega
        rw [ZMod.χ₈'_nat_eq_if_mod_eight, hq₁, if_neg (by decide)]
        split_ifs with hg
        · simp
        · obtain ⟨t, ht⟩ := h q hqp hd (by omega)
          rw [ht, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hprod', hOne] at hc; omega
  obtain ⟨q, hq, hqa, hq8, ho⟩ := hex
  have h17 : ¬ q ∣ 17 := fun h => by have := ((by decide : Nat.Prime 17).dvd_iff_eq hq.ne_one).1 h; omega
  have hqb : ¬ q ∣ b := fun h => by
    have := ((by norm_num : Nat.Prime 1019).dvd_iff_eq hq.ne_one).1 (hq.dvd_of_dvd_pow (hs ▸ dvd_add hqa (h.trans (dvd_mul_left _ _))))
    omega
  have hfact := congrArg (fun x : ℕ => x.factorization q) hprod
  rw [Nat.factorization_mul (by omega) hb.ne', Nat.factorization_mul (by decide) hn.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqb,
    Nat.factorization_eq_zero_of_not_dvd h17, add_zero, zero_add] at hfact
  exact ho (hfact.symm ▸ norm_even_factor hq hq8 hn)

def rootVal (k : ℕ) := 1019 ^ (80 * k + 1)
def witness (k : ℕ) := (rootVal k ^ 2 - 392089) / 35904

lemma root_cong (k : ℕ) : rootVal k ≡ 1019 [MOD 35904] := by
  rw [rootVal, pow_succ, pow_mul]
  simpa only [one_pow, one_mul] using ((by decide : 1019 ^ 80 ≡ 1 [MOD 35904]).pow k).mul (Nat.ModEq.refl 1019)

lemma root_ge (k : ℕ) : 1019 ≤ rootVal k := by
  rw [rootVal, pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))

lemma witness_eq (k : ℕ) : rootVal k ^ 2 = 392089 + 35904 * witness k := by
  have hb : 392089 ≤ rootVal k ^ 2 := by have := root_ge k; nlinarith
  have hd := (Nat.modEq_iff_dvd' hb).1 <| (by decide : 392089 ≡ 1019 ^ 2 [MOD 35904]).trans ((root_cong k).pow 2).symm
  have := Nat.mul_div_cancel' hd
  unfold witness; omega

lemma twice_poly (k x : ℕ) (hk : 2 ≤ k) :
    2 * (OeisA160324.polygonalNumber k x : ℤ) = ((k : ℤ) - 2) * x * (x - 1) + 2 * x := by
  cases x with
  | zero => simp [OeisA160324.polygonalNumber]
  | succ x =>
    have hf : (2 * ((x + 1) * x / 2) : ℤ) = (x + 1 : ℤ) * x := by
      exact_mod_cast Nat.mul_div_cancel' (x + 1).even_mul_pred_self.two_dvd
    unfold OeisA160324.polygonalNumber; push_cast [Nat.cast_sub hk]; linear_combination ((k : ℤ) - 2) * hf

lemma witness_no_rep (k x y z : ℕ) :
    witness k ≠ OeisA160324.polygonalNumber 34 x + OeisA160324.polygonalNumber 35 y + OeisA160324.polygonalNumber 36 z := by
  intro hr
  let s : ℤ := rootVal k
  let t : ℤ := 544 * ((x : ℤ) + z) - 511
  let u : ℤ := 32 * (x : ℤ) - 34 * z + 1
  let v : ℤ := 66 * (y : ℤ) - 31
  have hsum : 2 * (witness k : ℤ) = 32 * x * (x - 1) + 2 * x + (33 * y * (y - 1) + 2 * y) + (34 * z * (z - 1) + 2 * z) := by
    have hn : (witness k : ℤ) = OeisA160324.polygonalNumber 34 x + OeisA160324.polygonalNumber 35 y + OeisA160324.polygonalNumber 36 z := by exact_mod_cast hr
    have hx := twice_poly 34 x (by decide); have hy := twice_poly 35 y (by decide); have hz := twice_poly 36 z (by decide)
    norm_num at hx hy hz; linear_combination 2 * hn + hx + hy + hz
  have hsq : s ^ 2 = 392089 + 35904 * (witness k : ℤ) := by dsimp [s]; exact_mod_cast witness_eq k
  have hnorm : (s - t) * (s + t) = 136 * (v ^ 2 + 2 * u ^ 2) := by dsimp [t, u, v]; linear_combination hsq + 17952 * hsum
  have hNpos : 0 < v ^ 2 + 2 * u ^ 2 := by nlinarith [sq_pos_of_ne_zero (show v ≠ 0 by dsimp [v]; omega), sq_nonneg u]
  have hs : 0 < s := by dsimp [s]; exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1019) (root_ge k)
  have hpos : 0 < s - t ∧ 0 < s + t := (mul_pos_iff.1 (by rw [hnorm]; positivity)).resolve_right (by omega)
  have hsm : s % 16 = 11 := by dsimp [s]; exact_mod_cast ((root_cong k).of_dvd (by decide : 16 ∣ 35904) : rootVal k % 16 = 11)
  have htm : t % 16 = 1 := by dsimp [t]; omega
  let A := (s - t) / 2; let B := (s + t) / 4
  have hA : 2 * A = s - t := by dsimp [A]; omega
  have hB : 4 * B = s + t := by dsimp [B]; omega
  have hAz : 0 < A := by omega
  have hBz : 0 < B := by omega
  have hAB : A * B = 17 * (v ^ 2 + 2 * u ^ 2) := by grind
  have hNatA := Int.toNat_of_nonneg hAz.le; have hNatB := Int.toNat_of_nonneg hBz.le
  have hn_cast : ((v.natAbs ^ 2 + 2 * u.natAbs ^ 2 : ℕ) : ℤ) = v ^ 2 + 2 * u ^ 2 := by push_cast; rw [sq_abs, sq_abs]
  refine no_norm_product (a := A.toNat) (b := B.toNat) (u := u.natAbs) (v := v.natAbs) (e := 80 * k + 1)
    (by dsimp [A] at *; omega) (by omega) (by omega) ?_ ?_
  · exact_mod_cast (show (A.toNat : ℤ) + 2 * B.toNat = (1019 ^ (80 * k + 1) : ℕ) by rw [hNatA, hNatB]; change A + 2 * B = s; omega)
  · exact_mod_cast (show ((A.toNat : ℤ) * B.toNat) = 17 * ((v.natAbs ^ 2 + 2 * u.natAbs ^ 2 : ℕ) : ℤ) by rw [hNatA, hNatB, hn_cast]; exact hAB)

end A160324Disproof

open A160324Disproof in
theorem OMA.disproof : ¬ (type_of% @OeisA160324.conjecture5) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h 33 (by decide))
  let k := 392089 + 35904 * N + 1
  have hwk : N ≤ witness k := by
    have hpow : 80 * k + 1 < rootVal k := Nat.lt_pow_self (by decide)
    have hsq : rootVal k ≤ rootVal k ^ 2 := by nlinarith
    have := witness_eq k; omega
  obtain ⟨x, y, z, hr⟩ := hN (witness k) hwk
  exact witness_no_rep k x y z hr
