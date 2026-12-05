import OMAStatements.S_oeis_a186420

open Finset
open scoped Nat
namespace OMA.S_oeis_a186420

-- The part of n! obtained by omitting the multiples of p.
private def free (p n : ℕ) : ℕ := ∏ i ∈ range n, if p ∣ i+1 then 1 else i+1

private theorem split_factorial (p n : ℕ) :
    n ! = p ^ (n / p) * (n / p)! * free p n := by
  induction n with
  | zero => simp [free]
  | succ n ih =>
    rw [Nat.factorial_succ, ih, show free p (n+1) = free p n * (if p ∣ n+1 then 1 else n+1) from prod_range_succ _ _]
    by_cases h : p ∣ n+1
    · rw [if_pos h]
      have hd : (n+1)/p = n/p+1 := Nat.succ_div_of_dvd h
      have he : p * (n/p+1) = n+1 := by
        rw [← hd, Nat.mul_div_cancel' h]
      rw [hd, pow_succ, Nat.factorial_succ, ← he]
      ring
    · rw [if_neg h, Nat.succ_div_of_not_dvd h]
      ring

private def halfBinom (n : ℕ) := Nat.centralBinom n / 2

private theorem twice_half (n : ℕ) (hn : 0 < n) :
    2 * halfBinom n = Nat.centralBinom n :=
  Nat.mul_div_cancel' (Nat.two_dvd_centralBinom_of_one_le hn)

-- After the multiples of p are removed, shifting the remaining factors by n
-- preserves their residues modulo p^r. The common product is a unit modulo p^r.
private theorem half_congr {p r n : ℕ} (hp : p.Prime) (hn : 0 < n)
    (hpn : p ∣ n) (hr : p^r ∣ n) :
    halfBinom n ≡ halfBinom (n/p) [MOD p^r] := by
  let m := n/p
  have hm : p*m = n := Nat.mul_div_cancel' hpn
  have hmpos : 0 < m := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hm
    omega
  have hm2 : (2*n)/p = 2*m := by
    rw [← hm, show 2*(p*m) = (2*m)*p by ring, Nat.mul_div_cancel _ hp.pos]
  let g (i : ℕ) := if p ∣ i+1 then 1 else i+1
  let B := ∏ i ∈ range n, g (n+i)
  have hsplit : free p (2*n) = free p n * B := by
    unfold free B
    rw [two_mul, prod_range_add]
  have hcross : halfBinom n * free p n = halfBinom m * B := by
    have hchoose (k : ℕ) (hk : 0 < k) :
        2 * halfBinom k * k ! * k ! = (2*k)! := by
      rw [twice_half _ hk, Nat.centralBinom_eq_two_mul_choose]
      simpa [show 2*k-k = k by omega] using Nat.choose_mul_factorial_mul_factorial (n := 2*k) (k := k) (by omega)
    have H := hchoose n hn
    rw [split_factorial p (2*n), hm2, hsplit, pow_mul, pow_two,
      ← hchoose m hmpos, split_factorial p n] at H
    have hf : 0 < free p n := by
      unfold free
      exact prod_pos (fun i _ => by split <;> omega)
    have hc : 0 < 2 * (p^m * m !)^2 * free p n := by have := hp.pos; have := Nat.factorial_pos m; positivity
    apply Nat.eq_of_mul_eq_mul_left hc
    linear_combination H
  have hprod : B ≡ free p n [MOD p^r] := by
    unfold B free
    apply Nat.ModEq.prod
    intro i hi
    change g (n+i) ≡ g i [MOD p^r]
    have hd : p ∣ n+i+1 ↔ p ∣ i+1 := by
      rw [add_assoc, Nat.dvd_add_right hpn]
    unfold g
    rw [if_congr hd rfl rfl]
    split
    · rfl
    · rw [add_assoc]
      exact by simpa using (Nat.modEq_zero_iff_dvd.mpr hr).add_right (i+1)
  have hc : Nat.Coprime (p^r) (free p n) := by
    apply Nat.Coprime.prod_right
    intro i hi
    split
    · simp
    · exact (hp.coprime_pow_of_not_dvd ‹_›).symm
  exact Nat.ModEq.cancel_right_of_coprime hc (hcross ▸ hprod.mul_left (halfBinom m))

private def ghost (n : ℕ) : ℤ := ↑(halfBinom n ^ 4)

private noncomputable def exponent (n : ℕ) : ℤ :=
  Nat.strongRecOn n fun m prev =>
    (ghost m - ∑ d : m.properDivisors, (d.val : ℤ) *
      prev d.val (Nat.mem_properDivisors.mp d.property).2) / (m : ℤ)

private theorem exponent_def (n : ℕ) :
    exponent n = (ghost n - ∑ d ∈ n.properDivisors, (d : ℤ) * exponent d) / (n : ℤ) := by
  unfold exponent
  rw [Nat.strongRecOn_eq]
  congr 2
  exact Finset.sum_attach n.properDivisors (fun d => (d : ℤ) * exponent d)

-- In the recursion for the exponents, compare the proper-divisor sum at n
-- with the full divisor sum at n/p. Every extra divisor contains the full
-- power of p in n, so the residual is divisible by each prime power in n.
private theorem ghost_sum (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (d : ℤ) * exponent d = ghost n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    let g (d : ℕ) : ℤ := (d : ℤ) * exponent d
    let residual := ghost n - ∑ d ∈ n.properDivisors, g d
    have hdiv : (n : ℤ) ∣ residual := by
      rw [Int.natCast_dvd, Nat.dvd_iff_prime_pow_dvd_dvd]
      intro p k hp hk
      rw [← Int.natCast_dvd]
      cases k with
      | zero => simp
      | succ k =>
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        let m := n/p
        have hpn : p ∣ n := (dvd_pow_self p (by omega)).trans hk
        have hpm : p*m = n := Nat.mul_div_cancel' hpn
        have hm : m ≠ 0 := by intro h; exact hn (by simpa [h] using hpm.symm)
        have hlt : m < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp.one_lt
        have hs := ih m hlt hm
        have hgh : (ghost n : ZMod (p^(k+1))) = (ghost m : ZMod (p^(k+1))) := by
          simpa only [ghost, Int.cast_natCast] using
            (ZMod.natCast_eq_natCast_iff _ _ _).2 ((half_congr hp (Nat.pos_of_ne_zero hn) hpn hk).pow 4)
        dsimp only [residual]
        rw [Int.cast_sub, sub_eq_zero, hgh, ← hs, Int.cast_sum, Int.cast_sum]
        apply sum_subset (Nat.divisors_subset_properDivisors hn ⟨p, by simpa [mul_comm] using hpm.symm⟩ hlt.ne)
        intro d hd hdm
        have hdn := (Nat.mem_properDivisors.mp hd).1
        have hndm : ¬ d ∣ m := fun h => hdm (Nat.mem_divisors.mpr ⟨h, hm⟩)
        have hd0 : d ≠ 0 := (Nat.pos_of_mem_properDivisors hd).ne'
        have hdvd : p^(k+1) ∣ d := by
          obtain ⟨q, hq⟩ := hdn
          have hpq : ¬ p ∣ q := by
            rintro ⟨s, rfl⟩
            apply hndm
            use s
            apply Nat.eq_of_mul_eq_mul_left hp.pos
            rw [hpm, hq]
            ring
          have hcop := hp.coprime_pow_of_not_dvd (m := k+1) hpq
          exact hcop.symm.dvd_of_dvd_mul_right (hq ▸ hk)
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2
        exact dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.2 hdvd) _
    have he : g n = residual := by
      change (n : ℤ) * exponent n = _
      rw [exponent_def]
      exact Int.mul_ediv_cancel' hdiv
    rw [← Nat.cons_self_properDivisors hn, sum_cons]
    change g n + _ = _
    rw [he]
    dsimp only [residual]
    abel

open PowerSeries
open scoped PowerSeries

private def geom (d : ℕ) : ℤ⟦X⟧ := mk fun j => if d ∣ j then 1 else 0

private theorem geom_mul (d : ℕ) (hd : d ≠ 0) :
    geom d * (1 - X ^ d) = 1 := by
  ext j
  rcases eq_or_ne j 0 with rfl | hj
  · simp [geom, hd, coeff_zero_eq_constantCoeff]
  rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', coeff_one, if_neg hj, sub_eq_zero]
  by_cases h : d ≤ j
  · rw [if_pos h]
    simp only [geom, coeff_mk]
    simp only [Nat.dvd_sub_iff_left h (dvd_refl d)]
  · rw [if_neg h]
    simp [geom, show ¬ d ∣ j from fun H => h (Nat.le_of_dvd (Nat.pos_of_ne_zero hj) H)]

private noncomputable def base (d : ℕ) : ℤ⟦X⟧ˣ :=
  Units.mkOfMulEqOne (1 - X ^ (d+1)) (geom (d+1)) (by rw [mul_comm, geom_mul _ (by omega)])

private noncomputable def logDeriv : ℤ⟦X⟧ˣ →* Multiplicative ℤ⟦X⟧ where
  toFun u := Multiplicative.ofAdd (derivative ℤ (u : ℤ⟦X⟧) * (↑u⁻¹ : ℤ⟦X⟧))
  map_one' := by simp
  map_mul' u v := by
    change derivative ℤ (↑(u*v) : ℤ⟦X⟧) * (↑(u*v)⁻¹ : ℤ⟦X⟧) =
      derivative ℤ (u : ℤ⟦X⟧) * (↑u⁻¹ : ℤ⟦X⟧) +
        derivative ℤ (v : ℤ⟦X⟧) * (↑v⁻¹ : ℤ⟦X⟧)
    simp only [Units.val_mul, mul_inv_rev, Derivation.leibniz, smul_eq_mul, add_mul]
    -- Cancel the unit against its inverse in each summand.
    calc
      _ = ((u : ℤ⟦X⟧) * ↑u⁻¹) * (derivative ℤ (v : ℤ⟦X⟧) * ↑v⁻¹) +
          ((v : ℤ⟦X⟧) * ↑v⁻¹) * (derivative ℤ (u : ℤ⟦X⟧) * ↑u⁻¹) := by ring
      _ = _ := by simp [add_comm, mul_comm]

private theorem logDeriv_base (d j : ℕ) :
    coeff j (Multiplicative.toAdd (logDeriv (base d))) =
      if d+1 ∣ j+1 then -(d+1 : ℤ) else 0 := by
  change coeff j (derivative ℤ (1-X^(d+1)) * geom (d+1)) = _
  rw [map_sub, derivative_one, zero_sub, derivative_pow, derivative_X]
  simp only [mul_one, Nat.add_sub_cancel, Nat.cast_succ, neg_mul, map_neg]
  rw [show ((d : ℤ⟦X⟧) + 1) = C (d+1 : ℤ) by simp, mul_assoc, coeff_C_mul, coeff_X_pow_mul']
  by_cases h : d ≤ j
  · rw [if_pos h]
    simp only [geom, coeff_mk]
    have he : d+1 ∣ j-d ↔ d+1 ∣ j+1 := by
      rw [show j+1 = j-d+(d+1) by omega, Nat.dvd_add_left (dvd_refl (d+1))]
    simp only [he]
    split <;> simp
  · rw [if_neg h, if_neg (show ¬ d+1 ∣ j+1 from fun H => h (by have := Nat.le_of_dvd (by omega : 0 < j+1) H; omega))]
    simp

-- Only finitely many Euler factors are needed for a given coefficient.
private noncomputable def eulerProduct (N : ℕ) : ℤ⟦X⟧ˣ :=
  ∏ d ∈ Icc 1 N, base (d-1) ^ (-exponent d)

private theorem partial_const (N : ℕ) : coeff 0 (eulerProduct N : ℤ⟦X⟧) = 1 := by
  rw [coeff_zero_eq_constantCoeff]
  let F := Units.map (constantCoeff (R := ℤ)).toMonoidHom
  change ((F (eulerProduct N)) : ℤ) = 1
  have h : F (eulerProduct N) = 1 := by
    rw [eulerProduct, map_prod]
    apply prod_eq_one
    intro d hd
    rw [map_zpow]
    have hbase : F (base (d-1)) = 1 := by
      apply Units.ext
      change constantCoeff (1 - (X : ℤ⟦X⟧)^((d-1)+1)) = 1
      simp
    simp [hbase]
  rw [h]
  rfl

private theorem partial_ghost (N j : ℕ) (hj : j < N) :
    coeff j (Multiplicative.toAdd (logDeriv (eulerProduct N))) = ghost (j+1) := by
  rw [eulerProduct, map_prod, toAdd_prod, map_sum, ← ghost_sum _ (by omega)]
  simp only [map_zpow, toAdd_zpow, map_zsmul, Int.zsmul_eq_mul]
  have hterm (d : ℕ) (hd : d ∈ Icc 1 N) :
      -exponent d * coeff j (Multiplicative.toAdd (logDeriv (base (d-1)))) =
        if d ∣ j+1 then (d : ℤ) * exponent d else 0 := by
    rw [logDeriv_base]
    have h : (d-1).succ = d := by have := (mem_Icc.mp hd).1; omega
    simp only [← Int.natCast_succ, h, show d-1+1 = d from h]
    split <;> ring
  rw [sum_congr rfl hterm, ← sum_filter]
  apply sum_congr _ (fun _ _ => rfl)
  ext d
  simp only [mem_filter, mem_Icc, Nat.mem_divisors]
  constructor
  · rintro ⟨_, h⟩
    exact ⟨h, by omega⟩
  · rintro ⟨h, _⟩
    have hle := Nat.le_of_dvd (by omega : 0 < j+1) h
    have hd : d ≠ 0 := by intro hh; simp [hh] at h
    exact ⟨⟨by omega, by omega⟩, h⟩

-- The logarithmic derivative of the finite product gives the desired
-- convolution through degree N - 1.
private theorem partial_rec (N j : ℕ) (hj : j < N) :
    coeff (j+1) (eulerProduct N : ℤ⟦X⟧) * (j+1 : ℤ) =
      ∑ i : Fin (j+1), ghost (i.val+1) * coeff (j-i.val) (eulerProduct N : ℤ⟦X⟧) := by
  let u := eulerProduct N
  have H : derivative ℤ (u : ℤ⟦X⟧) =
      Multiplicative.toAdd (logDeriv u) * (u : ℤ⟦X⟧) := by
    change _ = (derivative ℤ (u : ℤ⟦X⟧) * (↑u⁻¹ : ℤ⟦X⟧)) * (u : ℤ⟦X⟧)
    simp [mul_assoc]
  rw [← coeff_derivative, H, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [partial_ghost N _ (lt_of_le_of_lt (Nat.le_of_lt_succ i.isLt) hj)]

private theorem e_rec (n : ℕ) (hn : n ≠ 0) :
    e n = (∑ j : Fin n, (a (j.val+1) : ℚ) * e (n-(j.val+1))) / (16 * (n : ℚ)) := by
  unfold e
  rw [Nat.strongRecOn_eq, dif_neg hn]

private theorem ghost_eq_a (n : ℕ) (hn : 0 < n) :
    (a n : ℚ) = 16 * (ghost n : ℚ) := by
  unfold a ghost
  rw [← Nat.centralBinom_eq_two_mul_choose, ← twice_half n hn]
  push_cast
  ring

private theorem e_eq_partial (N n : ℕ) (hn : n ≤ N) :
    e n = ((coeff n (eulerProduct N : ℤ⟦X⟧) : ℤ) : ℚ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [partial_const]
      unfold e
      rw [Nat.strongRecOn_eq, dif_pos rfl]
      norm_cast
    | succ j =>
      rw [e_rec _ (by omega)]
      have H := congrArg (fun z : ℤ => (z : ℚ)) (partial_rec N j (by omega))
      push_cast at H
      rw [div_eq_iff (by positivity)]
      simp_rw [ghost_eq_a _ (Nat.succ_pos _), mul_assoc, ← mul_sum]
      have hsum :
          (∑ i : Fin (j+1), (ghost (i.val+1) : ℚ) * e (j+1-(i.val+1))) =
          ∑ i : Fin (j+1), (ghost (i.val+1) : ℚ) *
            ((coeff (j-i.val) (eulerProduct N : ℤ⟦X⟧) : ℤ) : ℚ) := by
        apply sum_congr rfl
        intro i _
        have hi : j-i.val < j+1 := by omega
        rw [show j+1-(i.val+1) = j-i.val by omega, ih _ hi (by omega)]
      change 16 * (∑ i : Fin (j+1), (ghost (i.val+1) : ℚ) * e (j+1-(i.val+1))) = _
      rw [hsum, ← H]
      push_cast
      ring

end OMA.S_oeis_a186420

theorem OMA.solution : type_of% @OMA.S_oeis_a186420.main := by
  intro n
  exact ⟨_, OMA.S_oeis_a186420.e_eq_partial n n le_rfl⟩
