import OMAReductions.R_OeisA2426_conjecture_R1
import Mathlib

/-! Credit: @pRizz

Mod-9 recurrences for central trinomial coefficients with binary ternary digits.

The central coefficient identity adapts @marcusbuffett's merged proof.
Related mod-9 generating-function results appear in Krattenthaler and Müller,
arXiv:1308.2856, Section 10.
-/

namespace OMA.R_OeisA2426_conjecture_R1_H2_R4

open Polynomial Finset OeisA2426

private lemma central_coeff (R : Type*) [CommSemiring R] (n : ℕ) :
    ((1 + X + X^2 : R[X])^n).coeff n = (a n : R) := by
  have expandTwo (j : ℕ) : (1 + X^2 : R[X])^j = expand R 2 ((1 + X)^j) := by simp
  rw [show (1 + X + X^2 : R[X]) = (1 + X^2) + X by ring, add_pow, finsetSum_coeff]
  simp only [coeff_mul_natCast, coeff_mul_X_pow', Nat.sub_le, if_true]
  calc
    _ = ∑ j ∈ (range (n+1)).filter (fun j => 2 ∣ j),
          (j.choose (j/2) : R) * n.choose j := by
      rw [sum_filter]
      apply sum_congr rfl
      intro j hj
      have hjn := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.sub_sub_self hjn, expandTwo, coeff_expand (by decide), coeff_one_add_X_pow]
      split_ifs <;> simp
    _ = _ := by
      unfold a
      push_cast
      refine sum_bij' (fun j _ => j/2) (fun k _ => 2*k) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        have h := mem_range.mp (mem_filter.mp hj).1
        exact mem_range.mpr (by omega)
      · intro k hk
        have h := mem_range.mp hk
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), dvd_mul_right _ _⟩
      · intro j hj
        exact Nat.mul_div_cancel' (mem_filter.mp hj).2
      · intro k _
        omega
      · intro j hj
        rw [Nat.mul_div_cancel' (mem_filter.mp hj).2, mul_comm]

private lemma p_cube (R : Type*) [CommSemiring R] :
    (1 + X + X^2 : R[X]) ^ 3 = expand R 3 ((1 + X + X^2 : R[X])) + 3 * (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X]) := by
  simp
  ring

private lemma coeff_expand_mul_unique {R : Type*} [CommSemiring R]
    {p m r : ℕ} (hp : 0<p) (f g : R[X])
    (hz : ∀ j : ℕ, j ≠ r → j % p = r % p → g.coeff j = 0) :
    (expand R p f * g).coeff (p*m+r) = f.coeff m * g.coeff r := by
  rw [Polynomial.coeff_mul, Finset.sum_eq_single (p*m,r)]
  · rw [coeff_expand_mul' hp]
  · rintro ⟨i,j⟩ hmem hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hmem
    by_cases hi : p ∣ i
    · have hi0 := Nat.modEq_zero_iff_dvd.mpr hi
      have hr : i+j ≡ r [MOD p] := by
        rw [hsum]
        exact Nat.ModEq.modulus_mul_add
      have hj : j%p = r%p := by
        simpa only [Nat.zero_add, Nat.ModEq] using (hi0.add_right j).symm.trans hr
      have hjne : j ≠ r := by
        intro he
        exact hne (Prod.ext (by change i+j = p*m+r at hsum; omega) he)
      rw [hz j hjne hj, mul_zero]
    · rw [coeff_expand hp, if_neg hi, zero_mul]
  · exact fun h => (h (HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

private lemma pow_succ_sq_zero {R : Type*} [CommSemiring R]
    (A B : R) (hB : B*B=0) (m : ℕ) :
    (A+B)^(m+1) = A^(m+1)+(m+1:R)*A^m*B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ (A+B) (m+1), ih, pow_succ A (m+1)]
    simp only [Nat.cast_add, Nat.cast_one]
    change (A^(m+1)+(m+1:R)*A^m*B)*(A+B) =
      A^(m+1)*A + (m+1+1:R)*A^(m+1)*B
    calc
      _ = A^(m+1)*A + (m+1+1:R)*A^(m+1)*B + ((m+1:R)*A^m)*(B*B) := by
        rw [pow_succ A m]
        ring
      _ = _ := by rw [hB, mul_zero, add_zero]

private lemma expand_nine (m : ℕ) :
    (1 + X + X^2 : (ZMod 9)[X]) ^ (3*(m+1)) =
      expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^(m+1)) +
      (3*(m+1): (ZMod 9)[X]) * (expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^m) * (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])) := by
  have h9 : (9 : (ZMod 9)[X]) = 0 := by exact CharP.cast_eq_zero _ 9
  have hsq : (3*(X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]))*(3*(X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])) = 0 := by
    calc
      _ = 9*((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])*(X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])) := by ring
      _ = _ := by rw [h9, zero_mul]
  rw [pow_mul, p_cube, pow_succ_sq_zero _ _ hsq]
  simp only [map_pow]
  ring

private lemma qdeg (R : Type*) [CommSemiring R] : ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X])).natDegree ≤ 5 := by
  compute_degree

private lemma qcoeff_zero (R : Type*) [CommSemiring R] : ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X])).coeff 0 = 0 := by
  simp [ coeff_X_pow, mul_comm]

private lemma qcoeff_three (R : Type*) [CommSemiring R] : ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : R[X])).coeff 3 = 2 := by
  simp [ coeff_X, coeff_X_pow, mul_comm]

/-- The transition obtained by appending a ternary zero. -/
theorem append_zero (m : ℕ) :
    a (3*(m+1)) ≡ a (m+1) + 6*(m+1)*a m [MOD 9] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  push_cast
  rw [← central_coeff (ZMod 9) (3*(m+1)), expand_nine, coeff_add,
    coeff_expand_mul' (by decide : 0 < 3), central_coeff (ZMod 9) (m+1)]
  have hc : (expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^m) * (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])).coeff (3*(m+1)) =
      (a m : ZMod 9) * 2 := by
    rw [show 3*(m+1) = 3*m+3 by omega]
    rw [coeff_expand_mul_unique (by decide : 0<3), central_coeff (ZMod 9) m, qcoeff_three]
    intro j hj hmod
    by_cases hle : j≤5
    · have hj0 : j=0 := by omega
      rw [hj0, qcoeff_zero]
    · exact coeff_eq_zero_of_natDegree_lt ((qdeg _).trans_lt (by omega))
  have hscale : (3*(m+1) : (ZMod 9)[X]) = ((3*(m+1) : ℕ) : (ZMod 9)[X]) := by simp
  rw [hscale, mul_comm ((3*(m+1) : ℕ) : (ZMod 9)[X]), coeff_mul_natCast, hc]
  push_cast
  ring

private lemma three_mul_zero {z : ZMod 9} (h : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) z = 0) : 3*z = 0 := by
  rw [← ZMod.natCast_zmod_val z, map_natCast] at h
  obtain ⟨k,hk⟩ := (ZMod.natCast_eq_zero_iff z.val 3).mp h
  rw [← ZMod.natCast_zmod_val z, hk, Nat.cast_mul]
  calc
    _ = (9 : ZMod 9) * k := by ring
    _ = 0 := by rw [show (9 : ZMod 9) = 0 by decide, zero_mul]

private lemma q_mul_p_four : ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) * (1 + X + X^2 : (ZMod 3)[X])).coeff 4 = 0 := by
  have h : (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X])*(1 + X + X^2 : (ZMod 3)[X]) = X+3*X^2+5*X^3+6*X^4+5*X^5+3*X^6+X^7 := by
    ring
  rw [h]
  simp [coeff_X, coeff_X_pow, mul_comm]
  decide

private lemma higher_expand_vanishes (s : ℕ) :
    (expand (ZMod 3) 9 ((1 + X + X^2 : (ZMod 3)[X])^s) * ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X])*(1 + X + X^2 : (ZMod 3)[X]))).coeff (9*s+4) = 0 := by
  rw [coeff_expand_mul_unique (by decide : 0 < 9), q_mul_p_four, mul_zero]
  intro j hj hr
  have hdeg : ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X])*(1 + X + X^2 : (ZMod 3)[X])).natDegree ≤ 7 := by
    compute_degree
  exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

private lemma projected_correction (s : ℕ) :
    (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) ((expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^(3*s)) * (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) * (1 + X + X^2 : (ZMod 9)[X])).coeff
      (3*(3*s+1)+1)) = 0 := by
  rw [← coeff_map, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_expand, Polynomial.map_pow]
  have hp : Polynomial.map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) ((1 + X + X^2 : (ZMod 9)[X])) = (1 + X + X^2 : (ZMod 3)[X]) := by simp
  have hq : Polynomial.map (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) ((X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X])) = (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 3)[X]) := by simp
  rw [hp, hq]
  have he : expand (ZMod 3) 3 ((1 + X + X^2 : (ZMod 3)[X])^(3*s)) =
      expand (ZMod 3) 9 ((1 + X + X^2 : (ZMod 3)[X])^s) := by
    have hh := ZMod.expand_card ((1 + X + X^2 : (ZMod 3)[X])^s)
    rw [← pow_mul, mul_comm s 3] at hh
    rw [← hh, ← expand_mul]
  rw [he, mul_assoc, show 3*(3*s+1)+1 = 9*s+4 by omega]
  exact higher_expand_vanishes s

private lemma lead_one (m : ℕ) :
    (expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^m) * (1 + X + X^2 : (ZMod 9)[X])).coeff (3*m+1) =
      (a m : ZMod 9) := by
  rw [coeff_expand_mul_unique (by decide : 0<3), central_coeff (ZMod 9) m]
  · have hp : ((1 + X + X^2 : (ZMod 9)[X])).coeff 1 = 1 := by simp [ coeff_one, coeff_X_pow]
    rw [hp, mul_one]
  · intro j hj hr
    have hdeg : ((1 + X + X^2 : (ZMod 9)[X])).natDegree ≤ 2 := by compute_degree
    exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_lt (by omega))

/-- Appending a ternary one leaves the mod-9 residue unchanged when the
previous digit is zero or one. -/
theorem append_one (m : ℕ) (hm : (m+1)%3 ≤ 1) :
    a (3*(m+1)+1) ≡ a (m+1) [MOD 9] := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [← central_coeff (ZMod 9) (3*(m+1)+1), pow_succ, expand_nine, add_mul, coeff_add, lead_one]
  let G := expand (ZMod 9) 3 ((1 + X + X^2 : (ZMod 9)[X])^m) * (X + 2*X^2 + 2*X^3 + 2*X^4 + X^5 : (ZMod 9)[X]) * (1 + X + X^2 : (ZMod 9)[X])
  have hscale : (3*(m+1) : (ZMod 9)[X]) = ((3*(m+1) : ℕ) : (ZMod 9)[X]) := by simp
  rw [hscale, mul_assoc, mul_comm ((3*(m+1) : ℕ) : (ZMod 9)[X]), coeff_mul_natCast]
  change (a (m+1):ZMod 9) + G.coeff (3*(m+1)+1) * (↑(3*(m+1)):ZMod 9) = _
  rw [mul_comm (G.coeff (3*(m+1)+1))]
  suffices hs : (↑(3*(m+1)):ZMod 9) * G.coeff (3*(m+1)+1) = 0 by rw [hs, add_zero]
  by_cases h0 : (m+1)%3 = 0
  · have hπ : (ZMod.castHom (by decide : 3 ∣ 9) (ZMod 3)) ((m+1 : ℕ) : ZMod 9) = 0 := by
      rw [map_natCast, ZMod.natCast_eq_zero_iff]
      exact Nat.dvd_iff_mod_eq_zero.mpr h0
    rw [Nat.cast_mul, Nat.cast_ofNat, three_mul_zero hπ, zero_mul]
  · have h1 : (m+1)%3 = 1 := by omega
    have he : m = 3*(m/3) := by omega
    obtain ⟨s, rfl⟩ : ∃ s : ℕ, m = 3*s := ⟨m/3, he⟩
    have hz : 3 * G.coeff (3*(3*s+1)+1) = 0 :=
      three_mul_zero (projected_correction s)
    rw [Nat.cast_mul, Nat.cast_ofNat, mul_comm (3 : ZMod 9), mul_assoc, hz, mul_zero]

/-- A Lucas congruence for one base-p digit of a central trinomial coefficient. -/
theorem central_digit_mod {p m r : ℕ} (hp : p.Prime) (hr : r < p) :
    a (p*m+r) ≡ a m * a r [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  let F : (ZMod p)[X] := 1 + X + X^2
  have hdF : F.natDegree ≤ 2 := by
    dsimp [F]
    compute_degree
  have hd : (F ^ r).natDegree ≤ 2*r := by
    exact (natDegree_pow_le_of_le r hdF).trans_eq (mul_comm r 2)
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_mul, ← central_coeff (ZMod p), ← central_coeff (ZMod p),
    ← central_coeff (ZMod p)]
  change (F^(p*m+r)).coeff (p*m+r) = (F^m).coeff m * (F^r).coeff r
  rw [pow_add, pow_mul, ← ZMod.expand_card F, ← map_pow, Polynomial.coeff_mul]
  rw [Finset.sum_eq_single (p*m, r)]
  · rw [coeff_expand_mul' hp.pos]
  · rintro ⟨j,k⟩ hs hne
    have hsum := HasAntidiagonal.mem_antidiagonal.mp hs
    by_cases hj : p ∣ j
    · by_cases hk : k ≤ 2*r
      · have hj0 := Nat.modEq_zero_iff_dvd.mpr hj
        have hright : j+k ≡ r [MOD p] := by
          rw [hsum]
          exact Nat.ModEq.modulus_mul_add
        have hkr : k % p = r := by
          have h := (hj0.add_right k).symm.trans hright
          simpa only [Nat.zero_add, Nat.ModEq, Nat.mod_eq_of_lt hr] using h
        have hkeq : k = r := by
          by_cases hl : k < p
          · simpa only [Nat.mod_eq_of_lt hl] using hkr
          · have hh : k-p < p := by omega
            rw [Nat.mod_eq_sub_mod (by omega : p ≤ k), Nat.mod_eq_of_lt hh] at hkr
            omega
        exact (hne (Prod.ext (by omega) hkeq)).elim
      · rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt (lt_of_not_ge hk)), mul_zero]
    · rw [coeff_expand hp.pos, if_neg hj, zero_mul]
  · exact fun h => (h (HasAntidiagonal.mem_antidiagonal.mpr rfl)).elim

/-- The residues multiply over all base-p digits. -/
theorem digit_product_mod {p n : ℕ} (hp : p.Prime) :
    a n ≡ ((Nat.digits p n).map a).prod [MOD p] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [a_0]
      exact Nat.ModEq.refl _
    have hq : n/p < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
    have hre : p*(n/p)+n%p = n := by
      simpa only [add_comm] using Nat.mod_add_div n p
    have hnmod := central_digit_mod (m := n/p) hp (Nat.mod_lt n hp.pos)
    rw [hre] at hnmod
    rw [Nat.digits_eq_cons_digits_div hp.one_lt hn, List.map_cons, List.prod_cons, mul_comm]
    exact hnmod.trans ((ih _ hq).mul_right _)

/-- The residue is zero if a ternary digit is two, and one otherwise. -/
theorem ternary_residue (n : ℕ) :
    a n % 3 = if 2 ∈ Nat.digits 3 n then 0 else 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [a_0]
    have hl : n/3 < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide)
    let r := n % 3
    have hr : r < 3 := Nat.mod_lt _ (by decide)
    have heq : 3*(n/3)+r = n := by dsimp only [r]; omega
    have h := central_digit_mod (m := n/3) Nat.prime_three hr
    rw [heq] at h
    change a n % 3 = (a (n/3) * a r) % 3 at h
    rw [Nat.digits_eq_cons_digits_div (by decide) hn]
    change a n % 3 = if 2 ∈ r :: Nat.digits 3 (n/3) then 0 else 1
    rw [h]
    by_cases h2 : r = 2
    · rw [h2, a_2]
      simp
    · have hor : r = 0 ∨ r = 1 := by omega
      have h1 : a r = 1 := by
        rcases hor with h0 | h1
        · rw [h0, a_0]
        · rw [h1, a_1]
      rw [h1, mul_one, ih _ hl]
      simp [Ne.symm h2]


/-- The digits are little-endian; adjacent pairs (0,1) count written 10s. -/
private lemma ten_cons (r s : ℕ) (ds : List ℕ) :
    (((r :: s :: ds).zip (r :: s :: ds).tail).count (0,1)) = (((s :: ds).zip (s :: ds).tail).count (0,1)) + (if r=0 ∧ s=1 then 1 else 0) := by
  simp only [List.tail_cons, List.zip_cons_cons, List.count_cons,
    beq_iff_eq, Prod.mk.injEq, Nat.add_comm]

private lemma lift_correction {q m e : ℕ} (h : q*a m ≡ e [MOD 3]) :
    6*q*a m ≡ 6*e [MOD 9] := by
  convert (h.mul_left' 3).mul_left 2 using 1 <;> ring

/-- Binary ternary digits determine the mod-9 residue by the number of 10s. -/
theorem ternary_mod_nine {n : ℕ} (hbin : 2 ∉ Nat.digits 3 n) :
    a n ≡ 1+6*(((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1)) [MOD 9] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n < 3
    · interval_cases n
      · decide +kernel
      · decide +kernel
      · exact (hbin (by decide)).elim
    let q := n/3
    let r := n%3
    have hqpos : 0<q := by dsimp only [q]; omega
    have hqlt : q<n := Nat.div_lt_self (by omega) (by decide)
    have hrepr : 3*q+r = n := by dsimp only [q, r]; omega
    have hdigs : Nat.digits 3 n = r :: Nat.digits 3 q :=
      Nat.digits_eq_cons_digits_div (by decide) (by omega)
    have hqbin : 2 ∉ Nat.digits 3 q := by
      rw [hdigs] at hbin
      exact fun h => hbin (List.mem_cons_of_mem _ h)
    have hrlt : r<3 := Nat.mod_lt _ (by decide)
    have hr2 : r≠2 := by
      intro he
      apply hbin
      rw [hdigs, he]
      simp
    have hqdig : Nat.digits 3 q = q%3 :: Nat.digits 3 (q/3) :=
      Nat.digits_eq_cons_digits_div (by decide) hqpos.ne'
    have hqres : q%3≤1 := by
      have hlt := Nat.mod_lt q (by decide : 0<3)
      have hne : q%3≠2 := by
        intro he
        apply hqbin
        rw [hqdig, he]
        simp
      omega
    have hcount : (((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1)) = (((Nat.digits 3 q).zip (Nat.digits 3 q).tail).count (0,1)) +
        (if r=0 ∧ q%3=1 then 1 else 0) := by
      rw [hdigs, hqdig, ten_cons]
    let m := q-1
    have hmq : m+1=q := by dsimp only [m]; omega
    have hib := ih q hqlt hqbin
    by_cases h0 : r=0
    · let e : ℕ := if q%3=1 then 1 else 0
      have hc : q*a m ≡ e [MOD 3] := by
        by_cases hq0 : q%3=0
        · have hz : q ≡ 0 [MOD 3] := by exact hq0
          simpa [e, hq0] using hz.mul (Nat.ModEq.refl (a m))
        · have hq1 : q%3=1 := by omega
          have hqRep : q=3*(q/3)+1 := by omega
          have hmRep : m=3*(q/3) := by dsimp only [m]; omega
          have hTq : a q ≡ a (q/3) [MOD 3] := by
            have hh := central_digit_mod (m := q/3) (r := 1) Nat.prime_three (by decide)
            rw [← hqRep, a_1, mul_one] at hh
            exact hh
          have hTm : a m ≡ a (q/3) [MOD 3] := by
            have hh := central_digit_mod (m := q/3) (r := 0) Nat.prime_three (by decide)
            rw [add_zero, ← hmRep, a_0, mul_one] at hh
            exact hh
          have hqg : a q ≡ 1 [MOD 3] := by
            change a q % 3 = 1
            rw [ternary_residue q, if_neg hqbin]
          have hmg := hTm.trans (hTq.symm.trans hqg)
          have hqm : q ≡ 1 [MOD 3] := hq1
          simpa [e, hq1] using hqm.mul hmg
      have hstep := append_zero m
      rw [hmq, show 3*q=n by omega] at hstep
      simp only [hcount, h0, true_and]
      change a n ≡ 1+6*((((Nat.digits 3 q).zip (Nat.digits 3 q).tail).count (0,1))+e) [MOD 9]
      simpa only [Nat.mul_add, add_assoc] using
        (hstep.trans ((lift_correction hc).add_left (a q))).trans (hib.add_right (6*e))
    · have h1 : r=1 := by omega
      have hstep := append_one m (by rw [hmq]; exact hqres)
      rw [hmq, show 3*q+1=n by omega] at hstep
      rw [hcount, h1]
      simpa using hstep.trans hib

/-- A multiple of three passing the full congruence has a multiple of
three ternary run endings. -/
theorem ternary_run_sieve {n : ℕ} (hd : 3∣n) (hbin : 2 ∉ Nat.digits 3 n)
    (h : a n ≡ 1 [MOD n^2]) : 3 ∣ (((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1)) := by
  have hmod : 9∣n^2 := by
    simpa using pow_dvd_pow_of_dvd hd 2
  have hh := (ternary_mod_nine hbin).symm.trans (h.of_dvd hmod)
  change (1+6*(((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1)))%9 = 1 at hh
  exact Nat.dvd_iff_mod_eq_zero.mpr (by omega)

private theorem necessary_digits {n : ℕ} (h : a n ≡ 1 [MOD n^2])
    (p : ℕ) (hp : p.Prime) (hd : p ∣ n) :
    ((Nat.digits p n).map a).prod ≡ 1 [MOD p] :=
  (digit_product_mod hp).symm.trans (h.of_dvd (hd.trans (dvd_pow_self n (by decide))))

/-- Multiples of three passing the prime-digit test and the mod-9 run test. -/
def H1 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ n.Prime → 3 ∣ n → 2 ∉ Nat.digits 3 n →
    3 ∣ ((Nat.digits 3 n).zip (Nat.digits 3 n).tail).count (0,1) →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) →
    ¬ a n ≡ 1 [MOD n^2]

/-- Other composites passing the prime-digit tests. -/
def H2 : Prop :=
  ∀ n : ℕ, 3 < n → ¬ n.Prime → ¬ 3 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → ((Nat.digits p n).map a).prod ≡ 1 [MOD p]) →
    ¬ a n ≡ 1 [MOD n^2]

theorem main : H1 → H2 → OMA.R_OeisA2426_conjecture_R1.H2 := by
  intro h1 h2 n hn hc h
  have hdigits := necessary_digits h
  by_cases h3 : 3 ∣ n
  · have hbin : 2 ∉ Nat.digits 3 n := by
      intro htwo
      have hx := h.of_dvd (h3.trans (dvd_pow_self n (by decide : (2:ℕ) ≠ 0)))
      change a n%3=1 at hx
      rw [ternary_residue n, if_pos htwo] at hx
      omega
    exact h1 n hn hc h3 hbin (ternary_run_sieve h3 hbin h) hdigits h
  · exact h2 n hn hc h3 hdigits h

end OMA.R_OeisA2426_conjecture_R1_H2_R4
