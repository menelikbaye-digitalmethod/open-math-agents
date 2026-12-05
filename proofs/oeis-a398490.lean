import OMAStatements.S_oeis_a398490
import Mathlib

namespace A398490

/-- Lift a simple root of x²+d by one p-adic digit. -/
theorem lift_quadratic_root {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) {d r : ℤ}
    (hroot : (p : ℤ)^n ∣ r^2+d) (hsimple : ¬ (p : ℤ) ∣ 2*r) :
    ∃ s : ℤ, (p : ℤ)^n ∣ s-r ∧ (p : ℤ)^(n+1) ∣ s^2+d := by
  let _ : Fact p.Prime := ⟨hp⟩
  obtain ⟨q, hq⟩ := hroot
  have hunit : (2 : ZMod p) * (r : ZMod p) ≠ 0 := by
    intro h
    apply hsimple
    have hcast : ((2*r : ℤ) : ZMod p) = (0 : ℤ) := by push_cast; exact h
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hcast
    simpa [dvd_neg] using hdiv
  obtain ⟨t, ht⟩ := ZMod.intCast_surjective (-(q : ZMod p) / ((2 : ZMod p)*(r : ZMod p)))
  have hz : ((q+2*r*t : ℤ) : ZMod p) = (0 : ℤ) := by
    push_cast
    rw [ht, ← mul_div_assoc, mul_div_cancel_left₀ _ hunit, add_neg_cancel]
  have hlinear : (p : ℤ) ∣ q+2*r*t := by
    have hv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hz
    simpa only [Int.cast_zero, zero_sub, dvd_neg] using hv
  refine ⟨r + (p : ℤ)^n*t, ?_, ?_⟩
  · exact ⟨t, by ring⟩
  · have htail : (p : ℤ) ∣ (p : ℤ)^n*t^2 :=
      dvd_trans (dvd_pow (dvd_refl (p : ℤ)) hn) (dvd_mul_right _ _)
    obtain ⟨c, hc⟩ := dvd_add hlinear htail
    use c
    calc
      _ = (r^2+d) + (p : ℤ)^n*(2*r*t + (p : ℤ)^n*t^2) := by ring
      _ = (p : ℤ)^n*(q+2*r*t+(p : ℤ)^n*t^2) := by rw [hq]; ring
      _ = _ := by rw [hc, pow_succ]; ring

/-- The root can be lifted to arbitrarily high powers with its original
orientation modulo p. -/
theorem quadratic_root_mod_pow {p : ℕ} (hp : p.Prime) {d r : ℤ}
    (hroot : (p : ℤ) ∣ r^2+d) (hsimple : ¬ (p : ℤ) ∣ 2*r) (n : ℕ) :
    ∃ s : ℤ, (p : ℤ) ∣ s-r ∧ (p : ℤ)^(n+1) ∣ s^2+d := by
  induction n with
  | zero =>
    exact ⟨r, by simp, by simpa using hroot⟩
  | succ n ih =>
    obtain ⟨s, hsr, hs⟩ := ih
    have hsimple' : ¬ (p : ℤ) ∣ 2*s := by
      intro h
      apply hsimple
      have ht := dvd_mul_of_dvd_right hsr (2 : ℤ)
      have he : 2*r = 2*s - 2*(s-r) := by ring
      rw [he]
      exact dvd_sub h ht
    obtain ⟨t, hts, ht⟩ := lift_quadratic_root hp (by omega) hs hsimple'
    refine ⟨t, ?_, ht⟩
    have hv := dvd_trans (dvd_pow (dvd_refl (p : ℤ)) (by omega : n+1 ≠ 0)) hts
    have he : t-r = (t-s)+(s-r) := by ring
    rw [he]
    exact dvd_add hv hsr

/-- Congruence beyond the valuation determines the valuation exactly. -/
theorem valuation_of_high_congruence {p n : ℕ} (hp : p.Prime) {x y : ℤ}
    (hy : y ≠ 0) (hlarge : padicValInt p y < n)
    (hcong : (p : ℤ)^n ∣ x-y) :
    x ≠ 0 ∧ padicValInt p x = padicValInt p y := by
  let _ : Fact p.Prime := ⟨hp⟩
  let k := padicValInt p y
  have hkn : k+1 ≤ n := hlarge
  have hcong' : (p : ℤ)^(k+1) ∣ x-y := dvd_trans (pow_dvd_pow _ hkn) hcong
  have hcong₀ : (p : ℤ)^k ∣ x-y :=
    dvd_trans (pow_dvd_pow _ (Nat.le_succ k)) hcong'
  have hyd : (p : ℤ)^k ∣ y := padicValInt_dvd _
  have hyn : ¬ (p : ℤ)^(k+1) ∣ y := by
    intro hd
    rcases (padicValInt_dvd_iff _ _).1 hd with hz | hv
    · exact hy hz
    · change k+1 ≤ k at hv
      omega
  have hxd : (p : ℤ)^k ∣ x := by
    rw [show x = (x-y)+y by ring]
    exact dvd_add hcong₀ hyd
  have hxn : ¬ (p : ℤ)^(k+1) ∣ x := by
    intro hd
    apply hyn
    rw [show y = x-(x-y) by ring]
    exact dvd_sub hd hcong'
  have hx : x ≠ 0 := fun h => hxn (h ▸ dvd_zero _)
  have hle := ((padicValInt_dvd_iff _ _).1 hxd).resolve_left hx
  have hlt : padicValInt p x < k+1 := by
    by_contra! h
    exact hxn ((padicValInt_dvd_iff _ _).2 (Or.inr h))
  exact ⟨hx, Nat.le_antisymm (Nat.lt_succ_iff.mp hlt) hle⟩

/-- At sufficiently high precision, the two evaluations of a primitive
chord numerator have total valuation twice that of its denominator. -/
theorem chord_evaluation_valuation {p : ℕ} (hp : p.Prime) {a b d M r : ℤ}
    (hM : M ≠ 0) (hnorm : a^2+d*b^2=M^2)
    (hroot : (p : ℤ)^(2*padicValInt p M+1) ∣ r^2+d) :
    a+r*b ≠ 0 ∧ a-r*b ≠ 0 ∧
      padicValInt p (a+r*b) + padicValInt p (a-r*b) = 2*padicValInt p M := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hval : padicValInt p (M^2) = 2*padicValInt p M := by
    rw [pow_two, padicValInt.mul hM hM, two_mul]
  have hcong : (p : ℤ)^(2*padicValInt p M+1) ∣ (a+r*b)*(a-r*b)-M^2 := by
    have he : (a+r*b)*(a-r*b)-M^2 = -(b^2*(r^2+d)) := by
      linear_combination hnorm
    rw [he, dvd_neg]
    exact dvd_mul_of_dvd_right hroot _
  obtain ⟨hne, hv⟩ := valuation_of_high_congruence hp (pow_ne_zero 2 hM)
    (by rw [hval]; omega) hcong
  have hn := mul_ne_zero_iff.mp hne
  exact ⟨hn.1, hn.2, by rw [← padicValInt.mul hn.1 hn.2, hv, hval]⟩

/-- For a primitive chord, exactly the oriented numerator can contain the
prime power. Its valuation minus the denominator valuation is the charge. -/
theorem signed_primitive_valuation {p a b M : ℕ} (hp : p.Prime) (hM : M ≠ 0)
    (hab : a.Coprime b) {d r : ℤ}
    (hnorm : (a : ℤ)^2+d*(b : ℤ)^2=(M : ℤ)^2)
    (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (hroot : (p : ℤ)^(2*padicValInt p M+1) ∣ r^2+d) :
    (padicValInt p ((a : ℤ)+r*b) : ℤ) - padicValInt p M =
      if (p : ℤ) ∣ (a : ℤ)+r*b then (padicValInt p M : ℤ)
      else -(padicValInt p M : ℤ) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hsum := (chord_evaluation_valuation hp (by exact_mod_cast hM) hnorm hroot).2.2
  have hnot : ¬ ((p : ℤ) ∣ (a : ℤ)+r*b) ∨ ¬ ((p : ℤ) ∣ (a : ℤ)-r*b) := by
    by_contra! h
    obtain ⟨hp₁, hp₂⟩ := h
    have hZ₁ : (a : ZMod p) + (r : ZMod p)*(b : ZMod p) = 0 := by
      have hZ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((a : ℤ)+r*b) 0 p).2
        (by simpa only [zero_sub, dvd_neg] using hp₁)
      push_cast at hZ
      exact hZ
    have hZ₂ : (a : ZMod p) - (r : ZMod p)*(b : ZMod p) = 0 := by
      have hZ := (ZMod.intCast_eq_intCast_iff_dvd_sub ((a : ℤ)-r*b) 0 p).2
        (by simpa only [zero_sub, dvd_neg] using hp₂)
      push_cast at hZ
      exact hZ
    have hZmul : (2 : ZMod p)*(r : ZMod p)*(b : ZMod p) = 0 := by
      linear_combination hZ₁ - hZ₂
    have hZne : (2 : ZMod p)*(r : ZMod p) ≠ 0 := by
      intro hz
      apply hsimple
      have hc : ((2*r : ℤ) : ZMod p) = (0 : ℤ) := by push_cast; exact hz
      have hv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ p).1 hc
      simpa only [zero_sub, dvd_neg] using hv
    have hbz := (mul_eq_zero.mp hZmul).resolve_left hZne
    have haz : (a : ZMod p) = 0 := by simpa [hbz] using hZ₁
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab
      ((ZMod.natCast_eq_zero_iff _ _).1 haz) ((ZMod.natCast_eq_zero_iff _ _).1 hbz))
  split
  · rename_i hplus
    rw [padicValInt.eq_zero_of_not_dvd (hnot.resolve_left (not_not_intro hplus)), add_zero] at hsum
    omega
  · rename_i hplus
    rw [padicValInt.eq_zero_of_not_dvd hplus]
    simp

theorem valuation_product {p : ℕ} [Fact p.Prime] {ι : Type*}
    (set : Finset ι) (f : ι → ℤ) (hf : ∀ i ∈ set, f i ≠ 0) :
    padicValInt p (∏ i ∈ set, f i) = ∑ i ∈ set, padicValInt p (f i) := by
  classical
  induction set using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hfi := hf i (Finset.mem_insert_self _ _)
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hi, Finset.sum_insert hi,
      padicValInt.mul hfi (Finset.prod_ne_zero_iff.mpr hfs), ih hfs]

/-- A squared phase identity modulo a sufficiently high prime power forces
the sum of the numerator valuations to equal that of the denominators. -/
theorem sum_valuations_of_squared_product {p k N : ℕ} (hp : p.Prime)
    (num den : Fin k → ℤ) (hnum : ∀ i, num i ≠ 0) (hden : ∀ i, den i ≠ 0)
    {sign : ℤ} (hsign : sign = 1 ∨ sign = -1)
    (hN : 2 * (∑ i, padicValInt p (den i)) < N)
    (hcong : (p : ℤ)^N ∣ (∏ i, num i)^2 - sign * (∏ i, den i)^2) :
    (∑ i, padicValInt p (num i)) = ∑ i, padicValInt p (den i) := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hpnum : (∏ i, num i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hnum i)
  have hpden : (∏ i, den i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hden i)
  have hsign0 : sign ≠ 0 := by rcases hsign with rfl | rfl <;> decide
  have hsignval : padicValInt p sign = 0 := by
    rcases hsign with rfl | rfl <;> simp [padicValInt]
  have hy : sign * (∏ i, den i)^2 ≠ 0 := mul_ne_zero hsign0 (pow_ne_zero 2 hpden)
  have hyval : padicValInt p (sign * (∏ i, den i)^2) =
      2 * ∑ i, padicValInt p (den i) := by
    rw [padicValInt.mul hsign0 (pow_ne_zero 2 hpden), hsignval, zero_add, pow_two,
      padicValInt.mul hpden hpden, valuation_product Finset.univ den (fun i _ => hden i), two_mul]
  have hsame := (valuation_of_high_congruence hp hy (by rw [hyval]; exact hN) hcong).2
  rw [hyval, pow_two, padicValInt.mul hpnum hpnum,
    valuation_product Finset.univ num (fun i _ => hnum i)] at hsame
  omega

end A398490

namespace A398490

/-- At a simple odd prime root, divisibility of both conjugate evaluations
forces divisibility of both quadratic coordinates to the same precision. -/
theorem prime_pow_dvd_coordinates {p a b r : ℤ} {n : ℕ}
    (hp : Prime p) (hsimple : ¬ p ∣ 2 * r)
    (hplus : p^n ∣ a + r*b) (hminus : p^n ∣ a - r*b) :
    p^n ∣ a ∧ p^n ∣ b := by
  have htwo : ¬ p ∣ 2 := fun h => hsimple (dvd_mul_of_dvd_left h r)
  constructor
  · apply hp.pow_dvd_of_dvd_mul_left n htwo
    rw [show 2*a = (a+r*b)+(a-r*b) by ring]
    exact dvd_add hplus hminus
  · apply hp.pow_dvd_of_dvd_mul_left n hsimple
    rw [show (2*r)*b = (a+r*b)-(a-r*b) by ring]
    exact dvd_sub hplus hminus

/-- The two conjugate evaluations carry products of the quadratic numerators
to products modulo any power to which the root has been lifted. -/
private theorem product_evaluation_dvd {ι : Type*} {p n : ℕ} {d r : ℤ}
    (s : Finset ι) (a b : ι → ℤ) (hroot : (p : ℤ)^n ∣ r^2+d)
    (hprod : (p : ℤ)^n ∣ ∏ j ∈ s, (a j + r*b j)) :
    let u := ∏ j ∈ s, (⟨a j, b j⟩ : Zsqrtd (-d))
    (p : ℤ)^n ∣ u.re + r*u.im := by
  let R := ZMod (p^n)
  have hzero (x : ℤ) : (x : R) = 0 ↔ (p : ℤ)^n ∣ x := by
    rw [← Int.cast_zero, ZMod.intCast_eq_intCast_iff_dvd_sub]
    simp only [zero_sub, dvd_neg, Int.natCast_pow]
  have hsq : (r : R) * (r : R) = ((-d : ℤ) : R) := by
    have h := (hzero _).2 hroot
    push_cast at h ⊢
    linear_combination h
  let eval : Zsqrtd (-d) →+* R := Zsqrtd.lift ⟨r, hsq⟩
  have heval (u : Zsqrtd (-d)) : eval u = ((u.re + r*u.im : ℤ) : R) := by
    change (u.re : R) + (u.im : R)*(r : R) = _
    dsimp [R]
    simp only [Int.cast_add, Int.cast_mul]
    ring
  apply (hzero _).mp
  rw [← heval, map_prod]
  simp_rw [heval]
  rw [← Int.cast_prod]
  exact (hzero _).mpr hprod

/-- An exponent sum on each orientation gives a common prime-power divisor
of the product's two integer coordinates. -/
theorem prime_pow_dvd_product_coordinates {ι : Type*} {p n : ℕ} {d r : ℤ}
    (s : Finset ι) (a b : ι → ℤ) (vPlus vMinus : ι → ℕ)
    (hp : Prime (p : ℤ)) (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (hroot : (p : ℤ)^n ∣ r^2+d)
    (hPlus : ∀ j ∈ s, (p : ℤ)^(vPlus j) ∣ a j + r*b j)
    (hMinus : ∀ j ∈ s, (p : ℤ)^(vMinus j) ∣ a j - r*b j)
    (hnPlus : n ≤ ∑ j ∈ s, vPlus j) (hnMinus : n ≤ ∑ j ∈ s, vMinus j) :
    let u := ∏ j ∈ s, (⟨a j, b j⟩ : Zsqrtd (-d))
    (p : ℤ)^n ∣ u.re ∧ (p : ℤ)^n ∣ u.im := by
  intro u
  have combined (v : ι → ℕ) (f : ι → ℤ)
      (hv : ∀ j ∈ s, (p : ℤ)^(v j) ∣ f j) (hn : n ≤ ∑ j ∈ s, v j) :
      (p : ℤ)^n ∣ ∏ j ∈ s, f j := by
    apply (pow_dvd_pow _ hn).trans
    rw [← Finset.prod_pow_eq_pow_sum]
    exact Finset.prod_dvd_prod_of_dvd _ _ hv
  have hplus : (p : ℤ)^n ∣ u.re + r*u.im :=
    product_evaluation_dvd s a b hroot (combined vPlus _ hPlus hnPlus)
  have hroot' : (p : ℤ)^n ∣ (-r)^2+d := by simpa only [neg_sq] using hroot
  have hminus : (p : ℤ)^n ∣ u.re + (-r)*u.im :=
    product_evaluation_dvd s a b hroot'
      (combined vMinus _ (by simpa only [neg_mul, ← sub_eq_add_neg] using hMinus) hnMinus)
  exact prime_pow_dvd_coordinates hp hsimple hplus
    (by simpa only [neg_mul, ← sub_eq_add_neg] using hminus)

/-- The denominator exponent minus the magnitude of the net signed charge
is a cancellable prime exponent in the product numerator. -/
theorem cancel_product_prime {ι : Type*} {p n : ℕ} {d r : ℤ}
    (s : Finset ι) (a b M : ι → ℤ)
    (hp : p.Prime) (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (hM : ∀ j ∈ s, M j ≠ 0)
    (hnorm : ∀ j ∈ s, (a j)^2 + d*(b j)^2 = (M j)^2)
    (hroot : (p : ℤ)^n ∣ r^2+d)
    (hlift : ∀ j ∈ s, (p : ℤ)^(2 * padicValInt p (M j) + 1) ∣ r^2+d)
    (hcancel : (n : ℤ) +
      |∑ j ∈ s, ((padicValInt p (a j + r*b j) : ℤ) - padicValInt p (M j))| ≤
        ∑ j ∈ s, (padicValInt p (M j) : ℤ)) :
    let u := ∏ j ∈ s, (⟨a j, b j⟩ : Zsqrtd (-d))
    (p : ℤ)^n ∣ u.re ∧ (p : ℤ)^n ∣ u.im := by
  let vPlus j := padicValInt p (a j + r*b j)
  let vMinus j := padicValInt p (a j - r*b j)
  let e j := padicValInt p (M j)
  have hsum : (∑ j ∈ s, vPlus j) + (∑ j ∈ s, vMinus j) = 2 * ∑ j ∈ s, e j := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j hj =>
      (chord_evaluation_valuation hp (hM j hj) (hnorm j hj) (hlift j hj)).2.2
  have hcharge : (n : ℤ) + |((∑ j ∈ s, vPlus j : ℕ) : ℤ) - (∑ j ∈ s, e j : ℕ)| ≤
      (∑ j ∈ s, e j : ℕ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact hcancel
  have hbounds := abs_le.mp (le_sub_iff_add_le'.mpr hcharge)
  apply prime_pow_dvd_product_coordinates s a b vPlus vMinus (Nat.prime_iff_prime_int.mp hp) hsimple hroot
    (fun j _ => padicValInt_dvd _) (fun j _ => padicValInt_dvd _)
  · omega
  · omega

/-- If one evaluated numerator has more prime factors than the product
denominator, the original quadratic product cannot be real. -/
theorem product_nonreal_of_excess_valuation {ι : Type*} {p : ℕ} {d r den : ℤ}
    (s : Finset ι) (a b : ι → ℤ) (hp : p.Prime) (hden : den ≠ 0)
    (hroot : (p : ℤ)^(padicValInt p den + 1) ∣ r^2+d)
    (hprod : (p : ℤ)^(padicValInt p den + 1) ∣ ∏ j ∈ s, (a j + r*b j))
    (hnorm : let u := ∏ j ∈ s, (⟨a j,b j⟩ : Zsqrtd (-d))
      u.re^2 + d*u.im^2 = den^2) :
    (∏ j ∈ s, (⟨a j,b j⟩ : Zsqrtd (-d))).im ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let u := ∏ j ∈ s, (⟨a j,b j⟩ : Zsqrtd (-d))
  change u.im ≠ 0
  change u.re^2 + d*u.im^2 = den^2 at hnorm
  intro him
  have hbad : (p : ℤ)^(padicValInt p den + 1) ∣ den := by
    have hv : (p : ℤ)^(padicValInt p den + 1) ∣ u.re + r*u.im :=
      product_evaluation_dvd s a b hroot hprod
    simp only [him, mul_zero, add_zero] at hv
    simp only [him, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hnorm
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hnorm with he | he
    · exact he ▸ hv
    · exact dvd_neg.mp (he ▸ hv)
  rcases (padicValInt_dvd_iff _ _).mp hbad with h | h
  · exact hden h
  · omega

end A398490

namespace A398490

private theorem half_coordinates_mul {d : ℤ} (hd : 4 ∣ d+1)
    (u v : Zsqrtd (-d)) (m n : ℕ)
    (hu : (2 : ℤ)^m ∣ u.re - u.im ∧ (2 : ℤ)^m ∣ 2*u.im)
    (hv : (2 : ℤ)^n ∣ v.re - v.im ∧ (2 : ℤ)^n ∣ 2*v.im) :
    (2 : ℤ)^(m+n) ∣ (u*v).re - (u*v).im ∧ (2 : ℤ)^(m+n) ∣ 2*(u*v).im := by
  obtain ⟨c, hc⟩ := hd
  rw [pow_add]
  constructor
  · have he : (u*v).re - (u*v).im =
        (u.re-u.im)*(v.re-v.im) - c*((2*u.im)*(2*v.im)) := by
      change u.re*v.re + (-d)*u.im*v.im - (u.re*v.im + u.im*v.re) = _
      linear_combination -(u.im*v.im) * hc
    rw [he]
    exact dvd_sub (mul_dvd_mul hu.1 hv.1) (dvd_mul_of_dvd_right (mul_dvd_mul hu.2 hv.2) c)
  · have he : 2*(u*v).im =
        (u.re-u.im)*(2*v.im) + (2*u.im)*(v.re-v.im) + (2*u.im)*(2*v.im) := by
      change 2*(u.re*v.im + u.im*v.re) = _
      ring
    rw [he]
    exact dvd_add (dvd_add (mul_dvd_mul hu.1 hv.2) (mul_dvd_mul hu.2 hv.1))
      (mul_dvd_mul hu.2 hv.2)

/-- In a squarefree class congruent to three modulo four, a product of
primitive rotations with at most one factor two per denominator still has
at most one factor two in its reduced quadratic coordinates. -/
theorem two_pow_dvd_product_coordinates {ι : Type*} {d : ℤ}
    (hd : 4 ∣ d+1) (s : Finset ι) (u : ι → Zsqrtd (-d)) (e : ι → ℕ)
    (he : ∀ j ∈ s, e j ≤ 1) (hpar : ∀ j ∈ s, e j = 1 → 2 ∣ (u j).re - (u j).im) :
    (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*(∏ j ∈ s, u j).re ∧
      (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*(∏ j ∈ s, u j).im := by
  have h : (2 : ℤ)^(∑ j ∈ s, e j) ∣ (∏ j ∈ s, u j).re - (∏ j ∈ s, u j).im ∧
      (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*(∏ j ∈ s, u j).im := by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.prod_insert hj]
      apply half_coordinates_mul hd
      · have hj' := Finset.mem_insert_self j s
        obtain h | h : e j = 0 ∨ e j = 1 := by have := he j hj'; omega
        · simp [h]
        · simp only [h, pow_one]
          exact ⟨hpar j hj' h, dvd_mul_right _ _⟩
      · exact ih (fun l hl => he l (Finset.mem_insert_of_mem hl))
          (fun l hl => hpar l (Finset.mem_insert_of_mem hl))
  refine ⟨?_, h.2⟩
  rw [show 2*(∏ j ∈ s, u j).re = 2*((∏ j ∈ s, u j).re - (∏ j ∈ s, u j).im) +
    2*(∏ j ∈ s, u j).im by ring]
  exact dvd_add (dvd_mul_of_dvd_right h.1 _) h.2

/-- A primitive chord with even denominator has odd coordinates and lies
in a squarefree class that is three modulo four. -/
theorem even_primitive_chord_parity {a b d M : ℕ} (hd : Squarefree d)
    (hcop : a.Coprime b) (heven : 2 ∣ M)
    (hnorm : a^2 + d*b^2 = M^2) : a % 2 = 1 ∧ b % 2 = 1 ∧ d % 4 = 3 := by
  have hb : b % 2 = 1 := by
    by_contra! h
    have hb2 : 2 ∣ b := Nat.dvd_of_mod_eq_zero (by omega)
    have hdiv : 2 ∣ a^2 := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right
      (dvd_pow hb2 (by decide : 2 ≠ 0)) d)).mpr (hnorm ▸ dvd_pow heven (by decide))
    exact Nat.prime_two.ne_one (Nat.eq_one_of_dvd_coprimes hcop
      (Nat.prime_two.dvd_of_dvd_pow hdiv) hb2)
  have hM : M^2 % 4 = 0 := by
    obtain ⟨c, hc⟩ := heven
    apply Nat.mod_eq_zero_of_dvd
    exact ⟨c^2, by rw [hc, mul_pow]; rfl⟩
  have hmod : ((a % 4)^2 + (d % 4)*(b % 4)^2) % 4 = 0 := by
    have h := congrArg (fun x : ℕ => x % 4) hnorm
    simp only [hM, Nat.add_mod, Nat.mul_mod, Nat.pow_mod, Nat.mod_mod] at h ⊢
    exact h
  have hd0 : d % 4 ≠ 0 := fun h =>
    (Nat.squarefree_iff_prime_squarefree.mp hd 2 Nat.prime_two)
      (Nat.dvd_of_mod_eq_zero h)
  have hab : a % 2 = 1 ∧ d % 4 = 3 := by
    have hfinite : ∀ A B D : Fin 4, B.val % 2 = 1 → D.val ≠ 0 →
        (A.val^2 + D.val*B.val^2) % 4 = 0 → A.val % 2 = 1 ∧ D.val = 3 := by decide
    have ha2 : a % 2 = (a % 4) % 2 := by omega
    have hb2 : b % 2 = (b % 4) % 2 := by omega
    rw [ha2]
    exact hfinite ⟨a%4, Nat.mod_lt _ (by decide)⟩ ⟨b%4, Nat.mod_lt _ (by decide)⟩
      ⟨d%4, Nat.mod_lt _ (by decide)⟩ (hb2 ▸ hb) hd0 hmod
  exact ⟨hab.1, hb, hab.2⟩

/-- The power of two in the product denominator divides both doubled
numerator coordinates, including when some factors are conjugated. -/
theorem cancel_product_two {ι : Type*} {d : ℕ} (hd : Squarefree d)
    (s : Finset ι) (a b M e : ι → ℕ) (conjugate : ι → Bool)
    (he : ∀ j ∈ s, e j ≤ 1) (heven : ∀ j ∈ s, e j = 1 → 2 ∣ M j)
    (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2 + d*(b j)^2 = (M j)^2) :
    let u := ∏ j ∈ s, (⟨a j, if conjugate j then -(b j : ℤ) else (b j : ℤ)⟩ :
      Zsqrtd (-(d : ℤ)))
    (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*u.re ∧
      (2 : ℤ)^(∑ j ∈ s, e j) ∣ 2*u.im := by
  classical
  by_cases h : ∃ j ∈ s, e j = 1
  · have parity j hj hj' :=
      even_primitive_chord_parity hd (hcop j hj) (heven j hj hj') (hnorm j hj)
    obtain ⟨j, hj, hj'⟩ := h
    have hd4 : (4 : ℤ) ∣ (d : ℤ) + 1 := by
      have hd' := (parity j hj hj').2.2
      omega
    apply two_pow_dvd_product_coordinates hd4 _ _ _ he
    intro l hl hl'
    obtain ⟨ha, hb, _⟩ := parity l hl hl'
    change (2 : ℤ) ∣ (a l : ℤ) - (if conjugate l then -(b l : ℤ) else (b l : ℤ))
    split <;> omega
  · have he0 : ∀ j ∈ s, e j = 0 := by
      intro j hj
      have hle := he j hj
      have hn : e j ≠ 1 := fun h' => h ⟨j, hj, h'⟩
      omega
    rw [Finset.sum_eq_zero he0]
    simp

end A398490

namespace A398490

open Function

/-- Multiplying quadratic numerators multiplies their squared norms. -/
theorem rotation_product_norm {ι : Type*} {d : ℤ}
    (s : Finset ι) (a b M : ι → ℤ)
    (hnorm : ∀ j ∈ s, (a j)^2 + d*(b j)^2 = (M j)^2) :
    let u := ∏ j ∈ s, (⟨a j,b j⟩ : Zsqrtd (-d))
    u.re^2 + d*u.im^2 = (∏ j ∈ s, M j)^2 := by
  intro u
  have hn (j : ι) (hj : j ∈ s) : (⟨a j,b j⟩ : Zsqrtd (-d)).norm = (M j)^2 := by
    simpa only [Zsqrtd.norm_def, pow_two, neg_mul, sub_neg_eq_add, mul_assoc] using hnorm j hj
  have h := map_prod (Zsqrtd.normMonoidHom (d := -d))
    (fun j => (⟨a j,b j⟩ : Zsqrtd (-d))) s
  change u.norm = ∏ j ∈ s, (⟨a j,b j⟩ : Zsqrtd (-d)).norm at h
  rw [Finset.prod_congr rfl hn, Finset.prod_pow] at h
  simpa only [Zsqrtd.norm_def, pow_two, neg_mul, sub_neg_eq_add, mul_assoc] using h

/-- Cancelling a common factor from the doubled coordinates gives
integer coordinates with the corresponding reduced norm. -/
private theorem norm_of_cancellation {d M : ℕ} {D : ℤ} (hD : D ≠ 0)
    (u : Zsqrtd (-(d : ℤ))) (hnorm : u.re^2 + (d : ℤ)*u.im^2 = (D * (M : ℤ))^2)
    (hre : D ∣ 2*u.re) (him : D ∣ 2*u.im) :
    ∃ a b : ℤ, 2*u.re = D*a ∧ 2*u.im = D*b ∧ a^2 + (d : ℤ)*b^2 = (2*(M : ℤ))^2 := by
  obtain ⟨a, ha⟩ := hre
  obtain ⟨b, hb⟩ := him
  have hscaled : D^2 * (a^2+(d : ℤ)*b^2) = D^2 * (2*(M : ℤ))^2 := by
    linear_combination -ha * (2*u.re + D*a) - (d : ℤ)*hb*(2*u.im + D*b) + 4*hnorm
  exact ⟨a, b, ha, hb, mul_left_cancel₀ (pow_ne_zero 2 hD) hscaled⟩

def cancellationPrime : Fin 4 → ℤ := ![2, 5, 17, 181]

private theorem cancellationPrime_coprime : Pairwise (IsCoprime on cancellationPrime) := by
  intro i j hij
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim | decide

/-- The four prime cancellations combine into a single integer norm equation. -/
theorem norm_of_prime_cancellations {d M : ℕ} {den : ℤ} (e : Fin 4 → ℕ)
    (u : Zsqrtd (-(d : ℤ))) (hnorm : u.re^2 + (d : ℤ)*u.im^2 = den^2)
    (hden : den = (∏ i, cancellationPrime i ^ e i) * (M : ℤ))
    (hre : ∀ i, cancellationPrime i ^ e i ∣ 2*u.re)
    (him : ∀ i, cancellationPrime i ^ e i ∣ 2*u.im) :
    let D := ∏ i, cancellationPrime i ^ e i
    ∃ a b : ℤ, 2*u.re = D*a ∧ 2*u.im = D*b ∧ a^2 + (d : ℤ)*b^2 = (2*(M : ℤ))^2 := by
  have hcop : Pairwise (IsCoprime on (fun i => cancellationPrime i ^ e i)) :=
    fun _ _ hij => ((cancellationPrime_coprime hij).pow_left).pow_right
  have hnz : (∏ i, cancellationPrime i ^ e i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by fin_cases i <;> decide))
  rw [hden] at hnorm
  exact norm_of_cancellation hnz u hnorm (Fintype.prod_dvd_of_coprime hcop hre)
    (Fintype.prod_dvd_of_coprime hcop him)

end A398490

namespace A398490

open scoped Real

/-- Embed the quadratic integer order using the positive square root of d. -/
noncomputable def quadraticEmbedding (d : ℕ) : Zsqrtd (-(d : ℤ)) →+* ℂ :=
  Zsqrtd.lift ⟨(Real.sqrt (d : ℝ) : ℂ) * Complex.I, by
    have h : ((Real.sqrt (d : ℝ) : ℂ)^2) = d := by
      exact_mod_cast Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
    rw [← pow_two, mul_pow, h, Complex.I_sq]
    push_cast
    ring⟩

theorem quadraticEmbedding_injective (d : ℕ) (hd : 0 < d) :
    Function.Injective (quadraticEmbedding d) := by
  apply Zsqrtd.lift_injective
  intro n h
  have hpos : 0 < (d : ℤ) := by exact_mod_cast hd
  nlinarith [mul_self_nonneg n]

theorem quadraticEmbedding_apply (d : ℕ) (a b : ℤ) :
    quadraticEmbedding d ⟨a,b⟩ =
      (a : ℂ) + (b : ℂ)*((Real.sqrt (d : ℝ) : ℂ)*Complex.I) := by
  rfl

/-- A phase identity in the quadratic order gives the same identity after
substitution of a root of −d modulo a prime power. -/
theorem evaluate_squared_phase {d p N k : ℕ} {r sign : ℤ}
    (a b M : Fin k → ℤ)
    (hroot : (p : ℤ)^N ∣ r^2+d)
    (hphase : (∏ i, (⟨a i,b i⟩ : Zsqrtd (-(d : ℤ))))^2 =
      (sign : Zsqrtd (-(d : ℤ))) * ((∏ i : Fin k, M i : ℤ) : Zsqrtd (-(d : ℤ)))^2) :
    (p : ℤ)^N ∣ (∏ i : Fin k, (a i+r*b i))^2 - sign*(∏ i : Fin k, M i)^2 := by
  have hzero : ((r^2+(d : ℤ) : ℤ) : ZMod (p^N)) = 0 := by
    have hdvd : ((p^N : ℕ) : ℤ) ∣ 0 - (r^2+(d : ℤ)) := by
      simpa only [zero_sub, dvd_neg, Int.natCast_pow] using hroot
    simpa only [Int.cast_zero] using
      (ZMod.intCast_eq_intCast_iff_dvd_sub (r^2+(d : ℤ)) 0 (p^N)).2 hdvd
  have hz : (r : ZMod (p^N)) * (r : ZMod (p^N)) = ((-(d : ℤ) : ℤ) : ZMod (p^N)) := by
    push_cast at hzero ⊢
    linear_combination hzero
  let ev : Zsqrtd (-(d : ℤ)) →+* ZMod (p^N) := Zsqrtd.lift ⟨r, hz⟩
  have hev (i : Fin k) : ev ⟨a i,b i⟩ = ((a i+r*b i : ℤ) : ZMod (p^N)) := by
    change (a i : ZMod (p^N)) + (b i : ZMod (p^N))*(r : ZMod (p^N)) = _
    push_cast
    ring
  have hr := congrArg ev hphase
  simp only [map_mul, map_pow, map_prod, map_intCast, hev] at hr
  have hcast : ((sign*(∏ i : Fin k, M i)^2 : ℤ) : ZMod (p^N)) =
      (((∏ i : Fin k, (a i+r*b i))^2 : ℤ) : ZMod (p^N)) := by
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_prod] at hr ⊢
    exact hr.symm
  simpa only [Int.natCast_pow] using (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1 hcast

/-- In a rational angle block, the squared phase of the normalized
complementary rotations is a sign. -/
theorem squared_phase_of_quadrants {d k : ℕ} (hd : 0 < d)
    (a b M : Fin k → ℤ) (angle : Fin k → ℝ) (quarters : ℤ)
    (hsum : (∑ i, angle i) = (quarters : ℝ)*π/2)
    (hsin : ∀ i, (M i : ℝ)*Real.sin (angle i) = a i)
    (hcos : ∀ i, (M i : ℝ)*Real.cos (angle i) = (b i : ℝ)*Real.sqrt (d : ℝ)) :
    ∃ sign : ℤ, (sign = 1 ∨ sign = -1) ∧
      (∏ i, (⟨a i,b i⟩ : Zsqrtd (-(d : ℤ))))^2 =
        (sign : Zsqrtd (-(d : ℤ))) * ((∏ i : Fin k, M i : ℤ) : Zsqrtd (-(d : ℤ)))^2 := by
  classical
  let β : Fin k → ℝ := fun i => π/2 - angle i
  have hβ : (∑ i, β i) = ((k : ℝ) - (quarters : ℝ))*π/2 := by
    simp [β, Finset.sum_sub_distrib, hsum, nsmul_eq_mul]
    ring
  have hfactor (i : Fin k) :
      quadraticEmbedding d ⟨a i,b i⟩ = (M i : ℂ)*Complex.exp ((β i : ℂ)*Complex.I) := by
    have hs : ((M i : ℝ) : ℂ) * (Real.sin (angle i) : ℂ) = (a i : ℂ) := by
      exact_mod_cast hsin i
    have hc : ((M i : ℝ) : ℂ) * (Real.cos (angle i) : ℂ) =
        (b i : ℂ)*(Real.sqrt (d : ℝ) : ℂ) := by exact_mod_cast hcos i
    rw [quadraticEmbedding_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [β, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
    simp only [Complex.ofReal_intCast] at hs hc
    rw [mul_add, ← mul_assoc (M i : ℂ) (Real.cos (angle i) : ℂ), hs, hc]
    ring
  have hproduct :
      (∏ i, quadraticEmbedding d ⟨a i,b i⟩) =
      ((∏ i : Fin k, M i : ℤ) : ℂ)*Complex.exp (((∑ i, β i : ℝ) : ℂ)*Complex.I) := by
    simp_rw [hfactor, Finset.prod_mul_distrib, Int.cast_prod]
    rw [← Complex.exp_sum, ← Finset.sum_mul, Complex.ofReal_sum]
  let m : ℤ := (k : ℤ) - quarters
  let sign : ℤ := if Even m then 1 else -1
  refine ⟨sign, by dsimp [sign]; split <;> simp, ?_⟩
  apply quadraticEmbedding_injective d hd
  simp only [map_mul, map_pow, map_prod, map_intCast, hproduct]
  rw [mul_pow, ← Complex.exp_nat_mul]
  have hphase : (2 : ℂ) * (((∑ i, β i : ℝ) : ℂ)*Complex.I) =
      (m : ℂ)*((π : ℂ)*Complex.I) := by
    rw [hβ]
    push_cast [m]
    ring
  norm_num only [Nat.cast_ofNat]
  rw [hphase, Complex.exp_int_mul, Complex.exp_pi_mul_I, neg_one_zpow_eq_ite]
  by_cases hm : Even m <;> simp [sign, hm]

end A398490

namespace A398490

open scoped Real

/-- The signed valuation of a chord at the chosen root orientation. -/
def valuationCharge (p : ℕ) (r : ℤ) (a b M : ℕ) : ℤ :=
  if (p : ℤ) ∣ (a : ℤ)+r*b then (padicValInt p M : ℤ) else -(padicValInt p M : ℤ)

/-- The prime charges of one rational angle block cancel. A major arc uses
the conjugate of the complementary rotation and reverses the charge. -/
theorem quadrant_block_balance {d p k : ℕ} (hd : 0 < d) (hp : p.Prime) (r : ℤ)
    (hroot : (p : ℤ) ∣ r^2+d) (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (a b M : Fin k → ℕ) (angle : Fin k → ℝ) (quarters : ℤ)
    (hM : ∀ i, M i ≠ 0) (hcop : ∀ i, (a i).Coprime (b i))
    (hnorm : ∀ i, (a i)^2+d*(b i)^2=(M i)^2)
    (hsum : (∑ i, angle i) = (quarters : ℝ)*π/2)
    (hsin : ∀ i, (M i : ℝ)*Real.sin (angle i) = a i)
    (hcos : ∀ i, (M i : ℝ)*Real.cos (angle i) =
      (if angle i ≤ π/2 then (b i : ℝ) else -(b i : ℝ))*Real.sqrt (d : ℝ)) :
    (∑ i, if angle i ≤ π/2 then valuationCharge p r (a i) (b i) (M i)
      else -valuationCharge p r (a i) (b i) (M i)) = 0 := by
  classical
  let signedB : Fin k → ℤ := fun i => if angle i ≤ π/2 then (b i : ℤ) else -(b i : ℤ)
  let total := ∑ i, padicValInt p (M i)
  obtain ⟨s, hsr, hsroot⟩ := quadratic_root_mod_pow hp hroot hsimple (2*total)
  have hsimple' : ¬ (p : ℤ) ∣ 2*s := by
    intro h
    apply hsimple
    rw [show 2*r = 2*s-2*(s-r) by ring]
    exact dvd_sub h (dvd_mul_of_dvd_right hsr 2)
  obtain ⟨sign, hsign, hphase⟩ := squared_phase_of_quadrants hd
    (fun i => a i) signedB (fun i => M i) angle quarters hsum
    (fun i => by exact_mod_cast hsin i) (fun i => by
      by_cases hi : angle i ≤ π/2 <;> simpa [signedB, hi] using hcos i)
  let num : Fin k → ℤ := fun i => (a i : ℤ)+s*signedB i
  let den : Fin k → ℤ := fun i => (M i : ℤ)
  have hsmall (i : Fin k) : (p : ℤ)^(2*padicValInt p (M i)+1) ∣ s^2+d := by
    have hi : padicValInt p (M i) ≤ total := by
      unfold total
      exact Finset.single_le_sum
        (fun j (_ : j ∈ Finset.univ) => Nat.zero_le (padicValInt p (M j)))
        (Finset.mem_univ i)
    exact dvd_trans (pow_dvd_pow _ (by omega)) hsroot
  have hn (i : Fin k) : (a i : ℤ)^2+(d : ℤ)*(b i : ℤ)^2=(M i : ℤ)^2 := by
    exact_mod_cast hnorm i
  have hv (i : Fin k) := chord_evaluation_valuation hp (by exact_mod_cast hM i) (hn i) (hsmall i)
  have hnum (i : Fin k) : num i ≠ 0 := by
    by_cases hi : angle i ≤ π/2
    · simpa [num, signedB, hi] using (hv i).1
    · simpa [num, signedB, hi, sub_eq_add_neg] using (hv i).2.1
  have horientation (i : Fin k) : ((p : ℤ) ∣ (a i : ℤ)+s*b i) ↔
      ((p : ℤ) ∣ (a i : ℤ)+r*b i) := by
    have hdiff : (p : ℤ) ∣ (s-r)*(b i : ℤ) := dvd_mul_of_dvd_left hsr _
    constructor
    · intro h
      rw [show (a i : ℤ)+r*b i = ((a i : ℤ)+s*b i)-(s-r)*b i by ring]
      exact dvd_sub h hdiff
    · intro h
      rw [show (a i : ℤ)+s*b i = ((a i : ℤ)+r*b i)+(s-r)*b i by ring]
      exact dvd_add h hdiff
  have hval (i : Fin k) : (padicValInt p ((a i : ℤ)+s*b i) : ℤ) - padicValInt p (M i) =
      valuationCharge p r (a i) (b i) (M i) := by
    simpa only [valuationCharge, horientation i] using
      signed_primitive_valuation hp (hM i) (hcop i) (hn i) hsimple' (hsmall i)
  have hval' (i : Fin k) :
      (padicValInt p (num i) : ℤ) - padicValInt p (den i) =
        if angle i ≤ π/2 then valuationCharge p r (a i) (b i) (M i)
        else -valuationCharge p r (a i) (b i) (M i) := by
    by_cases hi : angle i ≤ π/2
    · simpa [num, den, signedB, hi] using hval i
    · simp only [num, den, signedB, hi, ↓reduceIte, mul_neg, ← sub_eq_add_neg]
      rw [← hval i]
      have h := (hv i).2.2
      omega
  have hcong := evaluate_squared_phase (fun i => (a i : ℤ)) signedB den hsroot hphase
  have hsumval := sum_valuations_of_squared_product hp num den hnum
    (fun i => by dsimp [den]; exact_mod_cast hM i) hsign (by dsimp [den, total]; omega) hcong
  simp_rw [← hval']
  rw [Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (by exact_mod_cast hsumval)

end A398490

namespace A398490

def orientedChordCharge (p : ℕ) (r : ℤ) (a b M : ℕ) (conjugate : Bool) : ℤ :=
  if conjugate then -valuationCharge p r a b M else valuationCharge p r a b M

private theorem charge_at_lift {p a b M : ℕ} {d r t : ℤ}
    (hp : p.Prime) (hM : M ≠ 0) (hcop : a.Coprime b)
    (hnorm : (a : ℤ)^2 + d*(b : ℤ)^2 = (M : ℤ)^2)
    (htr : (p : ℤ) ∣ t-r) (hsimple : ¬ (p : ℤ) ∣ 2*t)
    (hroot : (p : ℤ)^(2*padicValInt p (M : ℤ)+1) ∣ t^2+d)
    (conjugate : Bool) :
    (padicValInt p ((a : ℤ) + t*(if conjugate then -(b : ℤ) else (b : ℤ))) : ℤ) -
      padicValInt p (M : ℤ) = orientedChordCharge p r a b M conjugate := by
  have hdiff : (p : ℤ) ∣ (t-r)*(b : ℤ) := dvd_mul_of_dvd_left htr _
  have hsame : (p : ℤ) ∣ (a : ℤ)+t*b ↔ (p : ℤ) ∣ (a : ℤ)+r*b := by
    constructor
    · intro h
      rw [show (a : ℤ)+r*b = ((a : ℤ)+t*b)-(t-r)*b by ring]
      exact dvd_sub h hdiff
    · intro h
      rw [show (a : ℤ)+t*b = ((a : ℤ)+r*b)+(t-r)*b by ring]
      exact dvd_add h hdiff
  have hval : (padicValInt p ((a : ℤ)+t*b) : ℤ) - padicValInt p (M : ℤ) =
      valuationCharge p r a b M := by
    simpa only [valuationCharge, hsame] using
      signed_primitive_valuation hp hM hcop hnorm hsimple hroot
  cases conjugate
  · simpa [orientedChordCharge] using hval
  · simp only [orientedChordCharge, if_true, mul_neg, ← sub_eq_add_neg]
    rw [← hval]
    have hsum := (chord_evaluation_valuation hp (by exact_mod_cast hM) hnorm hroot).2.2
    omega

/-- Charges at a fixed root determine how much of a prime cancels and
whether a product with nonzero net charge has a nonzero imaginary coordinate. -/
theorem product_reduction_at_root {ι : Type*} {p d : ℕ} {r : ℤ}
    (s : Finset ι) (a b M : ι → ℕ) (conjugate : ι → Bool)
    (hp : p.Prime) (hroot : (p : ℤ) ∣ r^2+d) (hsimple : ¬ (p : ℤ) ∣ 2*r)
    (hM : ∀ j ∈ s, M j ≠ 0) (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2+d*(b j)^2=(M j)^2) :
    let u := ∏ j ∈ s, (⟨a j, if conjugate j then -(b j : ℤ) else (b j : ℤ)⟩ :
      Zsqrtd (-(d : ℤ)))
    let D := ∑ j ∈ s, padicValInt p (M j : ℤ)
    let C := ∑ j ∈ s, orientedChordCharge p r (a j) (b j) (M j) (conjugate j)
    (∀ n : ℕ, (n : ℤ) + |C| ≤ D → (p : ℤ)^n ∣ u.re ∧ (p : ℤ)^n ∣ u.im) ∧
      (C ≠ 0 → u.im ≠ 0) := by
  intro u D C
  let : Fact p.Prime := ⟨hp⟩
  let A : ι → ℤ := fun j => a j
  let B : ι → ℤ := fun j => if conjugate j then -(b j : ℤ) else (b j : ℤ)
  let N : ι → ℤ := fun j => M j
  obtain ⟨t, htr, hlarge⟩ := quadratic_root_mod_pow hp hroot hsimple (2*D)
  have hsimple' : ¬ (p : ℤ) ∣ 2*t := by
    intro h
    apply hsimple
    rw [show 2*r = 2*t - 2*(t-r) by ring]
    exact dvd_sub h (dvd_mul_of_dvd_right htr _)
  have hlift j (hj : j ∈ s) : (p : ℤ)^(2*padicValInt p (N j)+1) ∣ t^2+d := by
    have hle : padicValInt p (N j) ≤ D :=
      Finset.single_le_sum (fun l _ => Nat.zero_le (padicValInt p (N l))) hj
    exact (pow_dvd_pow _ (by omega)).trans hlarge
  have hn j (hj : j ∈ s) : (A j)^2 + (d : ℤ)*(B j)^2 = (N j)^2 := by
    have h : (a j : ℤ)^2 + (d : ℤ)*(b j : ℤ)^2 = (M j : ℤ)^2 := by exact_mod_cast hnorm j hj
    cases hc : conjugate j <;> simpa [A, B, N, hc] using h
  have hN j (hj : j ∈ s) : N j ≠ 0 := by
    dsimp [N]
    exact_mod_cast hM j hj
  let vp : ι → ℕ := fun j => padicValInt p (A j+t*B j)
  let vm : ι → ℕ := fun j => padicValInt p (A j-t*B j)
  have hC : (∑ j ∈ s, (vp j : ℤ)) - (D : ℤ) = C := by
    change (∑ j ∈ s, (vp j : ℤ)) - (↑(∑ j ∈ s, padicValInt p (N j)) : ℤ) = _
    push_cast
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun j hj =>
      charge_at_lift hp (hM j hj) (hcop j hj) (by exact_mod_cast hnorm j hj)
        htr hsimple' (hlift j hj) (conjugate j))
  have hsum : (∑ j ∈ s, vp j) + (∑ j ∈ s, vm j) = 2*D := by
    change _ = 2*∑ j ∈ s, padicValInt p (N j)
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j hj =>
      (chord_evaluation_valuation hp (hN j hj) (hn j hj) (hlift j hj)).2.2)
  constructor
  · intro n h
    apply cancel_product_prime s A B N hp hsimple' hN hn
      ((pow_dvd_pow _ (by have := abs_nonneg C; omega)).trans hlarge) hlift
    change (n : ℤ) + |∑ j ∈ s, ((vp j : ℤ) - padicValInt p (N j))| ≤
      ∑ j ∈ s, (padicValInt p (N j) : ℤ)
    have hD : (∑ j ∈ s, (padicValInt p (N j) : ℤ)) = (D : ℤ) := by
      dsimp [D, N]
      push_cast
      rfl
    rw [Finset.sum_sub_distrib, hD, hC]
    exact h
  · intro h
    have hval : padicValInt p (∏ j ∈ s, N j) = D := valuation_product s N hN
    have hden : (∏ j ∈ s, N j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hN
    have hprecision : D + 1 ≤ 2*D+1 := by omega
    have hl : (p : ℤ)^(D+1) ∣ t^2+d := (pow_dvd_pow _ hprecision).trans hlarge
    have hln : (p : ℤ)^(D+1) ∣ (-t)^2+d := by simpa only [neg_sq] using hl
    have hC' : ((∑ j ∈ s, vp j : ℕ) : ℤ) - (D : ℤ) = C := by exact_mod_cast hC
    have hexcess (f : ι → ℤ) (hf : D+1 ≤ ∑ j ∈ s, padicValInt p (f j)) :
        (p : ℤ)^(D+1) ∣ ∏ j ∈ s, f j := by
      apply (pow_dvd_pow _ hf).trans
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_dvd_prod_of_dvd _ _ (fun j _ => padicValInt_dvd (f j))
    rcases lt_or_gt_of_ne h with hneg | hpos
    · apply product_nonreal_of_excess_valuation s A B hp hden (by rw [hval]; exact hln)
        (by rw [hval]; simpa only [neg_mul, ← sub_eq_add_neg] using
          hexcess (fun j => A j-t*B j) (by change D+1 ≤ ∑ j ∈ s, vm j; omega))
        (rotation_product_norm s A B N hn)
    · have hsum' : D+1 ≤ ∑ j ∈ s, vp j := by omega
      exact product_nonreal_of_excess_valuation s A B hp hden (by rw [hval]; exact hl)
        (by rw [hval]; exact hexcess (fun j => A j+t*B j) hsum')
        (rotation_product_norm s A B N hn)

end A398490

namespace A398490

def denominatorPrime (i : Fin 4) : ℕ := (cancellationPrime i).natAbs

theorem prime_cast (i : Fin 4) : (denominatorPrime i : ℤ) = cancellationPrime i := by
  fin_cases i <;> rfl

theorem denominator_prime (i : Fin 4) : (denominatorPrime i).Prime := by
  fin_cases i <;> decide +kernel

private theorem valuation_denominator_power (i j : Fin 4) (e : ℕ) :
    padicValInt (denominatorPrime i) (cancellationPrime j ^ e) = if i = j then e else 0 := by
  let : Fact (denominatorPrime i).Prime := ⟨denominator_prime i⟩
  rw [← prime_cast j, ← Int.natCast_pow, padicValInt.of_nat, padicValNat.pow]
  by_cases h : i = j
  · subst j
    have hp := (denominator_prime i).one_lt
    rw [padicValNat.self hp, mul_one, if_pos rfl]
  · have hnd : ¬ denominatorPrime i ∣ denominatorPrime j := by
      fin_cases i <;> fin_cases j <;> first | exact (h rfl).elim | decide
    rw [padicValNat.eq_zero_of_not_dvd hnd, mul_zero, if_neg h]

theorem valuation_denominator (i : Fin 4) (e : Fin 4 → ℕ) :
    padicValInt (denominatorPrime i) (∏ j, cancellationPrime j ^ e j) = e i := by
  let : Fact (denominatorPrime i).Prime := ⟨denominator_prime i⟩
  classical
  rw [valuation_product _ _ (fun j _ => pow_ne_zero _ (by fin_cases j <;> decide))]
  simp_rw [valuation_denominator_power, eq_comm (a := i)]
  simp

/-- The absolute net charges give the odd denominator of a product,
leaving doubled coordinates that satisfy an integer norm equation. -/
theorem norm_of_oriented_charges {ι : Type*} {d : ℕ} (hd : Squarefree d)
    (s : Finset ι) (a b M : ι → ℕ) (conjugate : ι → Bool) (e : ι → Fin 4 → ℕ)
    (r : Fin 4 → ℤ)
    (hroot : ∀ i ≠ 0, (∃ j ∈ s, 0 < e j i) →
      cancellationPrime i ∣ (r i)^2 + d ∧ ¬ cancellationPrime i ∣ 2*r i)
    (hM : ∀ j ∈ s, M j ≠ 0) (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2+d*(b j)^2=(M j)^2)
    (he : ∀ j ∈ s, e j 0 ≤ 1)
    (hfactor : ∀ j ∈ s, (M j : ℤ) = ∏ i, cancellationPrime i ^ e j i)
    (C : Fin 4 → ℤ)
    (hC : ∀ i ≠ 0, C i = ∑ j ∈ s, orientedChordCharge (denominatorPrime i) (r i)
      (a j) (b j) (M j) (conjugate j))
    (hC0 : C 0 = 0) :
    let u := ∏ j ∈ s, (⟨a j, if conjugate j then -(b j : ℤ) else (b j : ℤ)⟩ :
      Zsqrtd (-(d : ℤ)))
    let R := ∏ i, denominatorPrime i ^ (C i).natAbs
    ∃ x y : ℤ, (y = 0 ↔ u.im = 0) ∧ ((∃ i, C i ≠ 0) → y ≠ 0) ∧
      x^2 + (d : ℤ)*y^2 = (2*(R : ℤ))^2 ∧
      2*u.re*(R : ℤ) = (∏ j ∈ s, (M j : ℤ))*x ∧
      2*u.im*(R : ℤ) = (∏ j ∈ s, (M j : ℤ))*y := by
  classical
  let E (i : Fin 4) := ∑ j ∈ s, e j i
  let F (i : Fin 4) := E i - (C i).natAbs
  let u := ∏ j ∈ s, (⟨a j, if conjugate j then -(b j : ℤ) else (b j : ℤ)⟩ :
    Zsqrtd (-(d : ℤ)))
  have hval (i : Fin 4) (j : ι) (hj : j ∈ s) :
      padicValInt (denominatorPrime i) (M j : ℤ) = e j i := by
    rw [hfactor j hj, valuation_denominator]
  have hle (i : Fin 4) : (C i).natAbs ≤ E i := by
    by_cases hi : i = 0
    · simp [hi, hC0]
    rw [hC i hi]
    apply (Int.natAbs_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro j hj
    dsimp [orientedChordCharge, valuationCharge]
    split <;> split <;> simp [hval i j hj]
  have hodd (i : Fin 4) (hi : i ≠ 0) :
      (cancellationPrime i ^ F i ∣ u.re ∧ cancellationPrime i ^ F i ∣ u.im) ∧
        (C i ≠ 0 → u.im ≠ 0) := by
    by_cases h : ∃ j ∈ s, 0 < e j i
    · obtain ⟨hbase, hsimple⟩ := hroot i hi h
      have hh := product_reduction_at_root (r := r i) s a b M conjugate (denominator_prime i)
        (by simpa only [prime_cast] using hbase) (by simpa only [prime_cast] using hsimple)
        hM hcop hnorm
      dsimp only at hh
      simp_rw [prime_cast] at hh
      rw [← hC i hi] at hh
      have hv : ∑ j ∈ s, padicValInt (denominatorPrime i) (M j : ℤ) = E i :=
        Finset.sum_congr rfl (hval i)
      rw [hv] at hh
      exact ⟨hh.1 (F i) (by
        have hsplit := Nat.sub_add_cancel (hle i)
        have habs : |C i| = ((C i).natAbs : ℤ) := (Int.natCast_natAbs _).symm
        rw [habs]
        exact_mod_cast hsplit.le), hh.2⟩
    · have hzero : E i = 0 := Finset.sum_eq_zero (fun j hj =>
        Nat.eq_zero_of_not_pos (fun hpos => h ⟨j, hj, hpos⟩))
      have hc : C i = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_le_zero ((hle i).trans hzero.le))
      simp [F, hzero, hc]
  have htwo : cancellationPrime 0 ^ F 0 ∣ 2*u.re ∧ cancellationPrime 0 ^ F 0 ∣ 2*u.im := by
    have ht := cancel_product_two hd s a b M (fun j => e j 0) conjugate he (by
      intro j hj h'
      have hf := hfactor j hj
      rw [Fin.prod_univ_succ, h'] at hf
      exact_mod_cast (show (2 : ℤ) ∣ (M j : ℤ) by rw [hf]; simp [cancellationPrime])) hcop hnorm
    simpa only [F, hC0, Int.natAbs_zero, Nat.sub_zero, E, u, show cancellationPrime 0 = 2 by rfl] using ht
  have hdiv (i : Fin 4) :
      cancellationPrime i ^ F i ∣ 2*u.re ∧ cancellationPrime i ^ F i ∣ 2*u.im := by
    by_cases hi : i = 0
    · simpa only [hi] using htwo
    exact ⟨dvd_mul_of_dvd_right (hodd i hi).1.1 2, dvd_mul_of_dvd_right (hodd i hi).1.2 2⟩
  have hden : (∏ j ∈ s, (M j : ℤ)) =
      (∏ i, cancellationPrime i ^ F i) * ((∏ i, denominatorPrime i ^ (C i).natAbs : ℕ) : ℤ) := by
    simp only [Nat.cast_prod, Nat.cast_pow, prime_cast, ← Finset.prod_mul_distrib, ← pow_add]
    calc
      _ = ∏ j ∈ s, ∏ i, cancellationPrime i ^ e j i := Finset.prod_congr rfl hfactor
      _ = ∏ i, ∏ j ∈ s, cancellationPrime i ^ e j i := Finset.prod_comm
      _ = _ := by
        apply Finset.prod_congr rfl
        intro i _
        rw [Finset.prod_pow_eq_pow_sum, Nat.sub_add_cancel (hle i)]
  have hnorm' := rotation_product_norm s (fun j => a j)
    (fun j => if conjugate j then -(b j : ℤ) else (b j : ℤ)) (fun j => M j) (by
      intro j hj
      have h : (a j : ℤ)^2 + (d : ℤ)*(b j : ℤ)^2 = (M j : ℤ)^2 := by exact_mod_cast hnorm j hj
      cases hc : conjugate j <;> simpa [hc] using h)
  obtain ⟨x, y, hx, hy, hn⟩ := norm_of_prime_cancellations F u hnorm' hden
    (fun i => (hdiv i).1) (fun i => (hdiv i).2)
  have hd0 : (∏ i, cancellationPrime i ^ F i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (by fin_cases i <;> decide))
  have him : y = 0 ↔ u.im = 0 := by
    constructor
    · intro h
      simp [h] at hy
      exact hy
    · intro h
      rw [h, mul_zero] at hy
      exact (mul_eq_zero.mp hy.symm).resolve_left hd0
  refine ⟨x, y, him, ?_, hn, ?_, ?_⟩
  · intro ⟨i, hi⟩ hz
    exact (hodd i (fun h => hi (h ▸ hC0))).2 hi (him.mp hz)
  · rw [hx, hden]
    ring
  · rw [hy, hden]
    ring

/-- A zero-charge product in a non-Gaussian squarefree class is real
unless the class is three, where the nonreal coordinates have unit magnitude. -/
theorem norm_four_non_gaussian {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1) {x y : ℤ}
    (hnorm : x^2 + (d : ℤ)*y^2 = 4) :
    y = 0 ∨ (d = 3 ∧ |x| = 1 ∧ |y| = 1) := by
  by_cases hy : y = 0
  · exact Or.inl hy
  right
  have hnat : x.natAbs^2 + d*y.natAbs^2 = 4 := by
    simpa [Int.natAbs_add_of_nonneg (sq_nonneg x)
        (mul_nonneg (Int.natCast_nonneg d) (sq_nonneg y)), Int.natAbs_pow,
      Int.natAbs_mul] using congrArg Int.natAbs hnorm
  have hd0 : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hy0 : 0 < y.natAbs := Int.natAbs_pos.mpr hy
  have hdy : d ≤ d*y.natAbs^2 := by
    exact Nat.le_mul_of_pos_right _ (pow_pos hy0 _)
  have hyd : y.natAbs^2 ≤ d*y.natAbs^2 :=
    Nat.le_mul_of_pos_left _ hd0
  have hdx : d < 5 := by omega
  have hxx : x.natAbs < 3 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hyy : y.natAbs < 3 := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have hfinite : ∀ d : Fin 5, ∀ a b : Fin 3,
      Squarefree d.val → d.val ≠ 1 → 0 < b.val →
      a.val^2 + d.val*b.val^2 = 4 → d.val = 3 ∧ a.val = 1 ∧ b.val = 1 := by decide +kernel
  obtain ⟨he, hx, hy'⟩ :=
    hfinite ⟨d, hdx⟩ ⟨x.natAbs, hxx⟩ ⟨y.natAbs, hyy⟩ hd hd1 hy0 hnat
  refine ⟨he, ?_, ?_⟩
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hx
  · rw [← Int.natCast_natAbs]
    exact_mod_cast hy'

end A398490

namespace A398490

/-- A short nonzero lattice vector fixes the direction of every solution with the
same modular root. -/
theorem chord_lattice_collinear {d M a b u v r : ℤ}
    (hd : 0 < d) (hM : 0 < M)
    (hnorm : a^2 + d * b^2 = M^2)
    (hbound : u^2 + d * v^2 ≤ d * M^2)
    (hstrict : u^2 + d * v^2 < d * M^2 ∨ u*a + d*v*b ≠ 0)
    (hchord : M^2 ∣ a - r*b) (hvector : M^2 ∣ u - r*v) :
    u*b = v*a := by
  obtain ⟨c, hc⟩ := hchord
  obtain ⟨e, he⟩ := hvector
  have hdet : u*b - v*a = M^2 * (e*b - v*c) := by
    calc
      _ = (u - r*v)*b - v*(a - r*b) := by ring
      _ = _ := by rw [he, hc]; ring
  have hidentity :
      d * (u*b - v*a)^2 + (u*a + d*v*b)^2 =
        (u^2 + d*v^2) * (a^2 + d*b^2) := by ring
  have hpos : 0 < M^2 := by positivity
  have hlt : d * (u*b - v*a)^2 < d * M^2 * M^2 := by
    rw [hnorm] at hidentity
    rcases hstrict with hsmall | hdot
    · have hlt' := mul_lt_mul_of_pos_right hsmall hpos
      linarith [sq_nonneg (u*a + d*v*b)]
    · have hle := mul_le_mul_of_nonneg_right hbound hpos.le
      linarith [sq_pos_of_ne_zero hdot]
  by_contra hne
  have hk : e*b - v*c ≠ 0 := by
    intro hz
    exact hne (sub_eq_zero.mp (by simpa [hz] using hdet))
  have hksq : 1 ≤ (e*b - v*c)^2 := by
    have := sq_pos_of_ne_zero hk
    omega
  have hlo := mul_le_mul_of_nonneg_left hksq (show 0 ≤ d * M^2 * M^2 by positivity)
  rw [hdet, mul_pow] at hlt
  nlinarith

/-- Coprime nonnegative coordinates make the lattice direction unique. -/
theorem primitive_direction_eq {a b u v : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) (huv : u.Coprime v)
    (h : u*b = v*a) : a = u ∧ b = v := by
  have hau : a ∣ u := hab.dvd_mul_right.mp (h.symm ▸ dvd_mul_left a v)
  have hua : u ∣ a := huv.dvd_mul_left.mp (h ▸ dvd_mul_right u b)
  have he := Nat.dvd_antisymm hau hua
  refine ⟨he, Nat.mul_left_cancel ha ?_⟩
  simpa [← he, Nat.mul_comm v a] using h

/-- Lift all roots of −d modulo successive powers of p. -/
def liftedRoots (d p : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | e + 1 =>
    ((liftedRoots d p e).flatMap fun a =>
      (List.range p).map fun b => a + p^e * b).filter
        fun r => (r*r + d) % p^(e+1) == 0

/-- Every modular root is covered by the successive-digit enumeration. -/
theorem mem_liftedRoots {d p : ℕ} (hp : 0 < p) (e r : ℕ)
    (hr : r < p^e) (hroot : (r*r+d) % p^e = 0) :
    r ∈ liftedRoots d p e := by
  induction e generalizing r with
  | zero =>
    have hz : r = 0 := by simpa using hr
    simp [liftedRoots, hz]
  | succ e ih =>
    have hp' : 0 < p^e := pow_pos hp _
    have hrq : r / p^e < p := (Nat.div_lt_iff_lt_mul hp').2
      (by simpa [pow_succ, Nat.mul_comm] using hr)
    have he : r*r+d ≡ 0 [MOD p^(e+1)] := by simpa [Nat.ModEq] using hroot
    have hpdiv : p^e ∣ p^(e+1) := by rw [pow_succ]; exact dvd_mul_right _ _
    have ht := ((Nat.mod_modEq r (p^e)).mul (Nat.mod_modEq r (p^e))).add (Nat.ModEq.refl d)
    have hsmall : ((r % p^e)*(r % p^e)+d) % p^e = 0 := by
      simpa [Nat.ModEq] using ht.trans (he.of_dvd hpdiv)
    unfold liftedRoots
    refine List.mem_filter.mpr ⟨?_, by simpa using hroot⟩
    refine List.mem_flatMap.mpr ⟨r % p^e, ih _ (Nat.mod_lt _ hp') hsmall, ?_⟩
    refine List.mem_map.mpr ⟨r / p^e, List.mem_range.mpr hrq, ?_⟩
    simpa only [Nat.add_comm] using Nat.div_add_mod r (p^e)

end A398490

namespace A398490

private def combineRoots {m n : ℕ} (coprime : m.Coprime n)
    (left right : List ℕ) : List ℕ :=
  left.flatMap fun a => right.map fun b => (Nat.chineseRemainder coprime a b).val

private def CompleteRoots (d m : ℕ) (roots : List ℕ) : Prop :=
  ∀ r < m, (r*r+d) % m = 0 → r ∈ roots

private theorem complete_combine {d m n : ℕ} {left right : List ℕ}
    (hm : 0 < m) (hn : 0 < n) (coprime : m.Coprime n)
    (hl : CompleteRoots d m left) (hr : CompleteRoots d n right) :
    CompleteRoots d (m*n) (combineRoots coprime left right) := by
  intro r hlt hroot
  have hmod : r*r+d ≡ 0 [MOD m*n] := by simpa [Nat.ModEq] using hroot
  have hlmod := hmod.of_dvd (dvd_mul_right m n)
  have hrmod := hmod.of_dvd (dvd_mul_left n m)
  have roots_mod {p : ℕ} (hp : r*r+d ≡ 0 [MOD p]) :
      ((r%p)*(r%p)+d) % p = 0 := by
    have hv := ((Nat.mod_modEq r p).mul (Nat.mod_modEq r p)).add (Nat.ModEq.refl d)
    simpa [Nat.ModEq] using hv.trans hp
  have hleft := hl (r%m) (Nat.mod_lt _ hm) (roots_mod hlmod)
  have hright := hr (r%n) (Nat.mod_lt _ hn) (roots_mod hrmod)
  have hcong := Nat.chineseRemainder_modEq_unique coprime
    (Nat.mod_modEq r m).symm (Nat.mod_modEq r n).symm
  refine List.mem_flatMap.mpr ⟨r%m, hleft, List.mem_map.mpr ⟨r%n, hright, ?_⟩⟩
  exact (hcong.eq_of_lt_of_lt hlt
    (Nat.chineseRemainder_lt_mul coprime _ _ hm.ne' hn.ne')).symm

private theorem split_dvd_mul {a b x : ℕ} (hab : a.Coprime b) (hx : x ∣ a*b) :
    ∃ u v : ℕ, u ∣ a ∧ v ∣ b ∧ x = u*v := by
  exact ⟨x.gcd a, x.gcd b, Nat.gcd_dvd_right _ _, Nat.gcd_dvd_right _ _,
    ((Nat.gcd_mul_gcd_eq_iff_dvd_mul_of_coprime hab).2 hx).symm⟩

/-- Every denominator dividing twice the candidate radius has the enumerated
prime-power form. -/
theorem denominator_powers {M : ℕ} (hM : M ∣ 2 * 20119349125) :
    ∃ e₂ e₅ e₁₇ e₁₈₁ : ℕ,
      e₂ ≤ 1 ∧ e₅ ≤ 3 ∧ e₁₇ ≤ 3 ∧ e₁₈₁ ≤ 2 ∧
      M = 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ := by
  change M ∣ 2^1 * 5^3 * 17^3 * 181^2 at hM
  obtain ⟨x, y, hx, hy, hm⟩ := split_dvd_mul
    (by decide : (2^1 * 5^3 * 17^3).Coprime (181^2)) hM
  obtain ⟨u, v, hu, hv, hxy⟩ := split_dvd_mul
    (by decide : (2^1 * 5^3).Coprime (17^3)) hx
  obtain ⟨s, t, hs, ht, huv⟩ := split_dvd_mul
    (by decide : (2^1).Coprime (5^3)) hu
  obtain ⟨e₂, b₂, hs'⟩ := (Nat.dvd_prime_pow Nat.prime_two).1 hs
  obtain ⟨e₅, b₅, ht'⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 5)).1 ht
  obtain ⟨e₁₇, b₁₇, hv'⟩ := (Nat.dvd_prime_pow (by decide : Nat.Prime 17)).1 hv
  obtain ⟨e₁₈₁, b₁₈₁, hy'⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 181)).1 hy
  exact ⟨e₂, e₅, e₁₇, e₁₈₁, b₂, b₅, b₁₇, b₁₈₁,
    by rw [hm, hxy, huv, hs', ht', hv', hy']⟩

private theorem coprime₂₅ (a b : ℕ) : (2^a).Coprime (5^b) :=
  Nat.Coprime.pow a b (by decide)

private theorem coprime₂₅₁₇ (a b c : ℕ) :
    (2^a * 5^b).Coprime (17^c) :=
  (Nat.Coprime.pow a c (by decide)).mul_left (Nat.Coprime.pow b c (by decide))

private theorem coprime₂₅₁₇₁₈₁ (a b c e : ℕ) :
    (2^a * 5^b * 17^c).Coprime (181^e) :=
  ((Nat.Coprime.pow a e (by decide)).mul_left (Nat.Coprime.pow b e (by decide))).mul_left
    (Nat.Coprime.pow c e (by decide))

/-- Combine four root lists for these powers of the fixed primes. -/
def combineDenominatorRoots (a b c e : ℕ) (roots₂ roots₅ roots₁₇ roots₁₈₁ : List ℕ) : List ℕ :=
  combineRoots (coprime₂₅₁₇₁₈₁ a b c e)
    (combineRoots (coprime₂₅₁₇ a b c)
      (combineRoots (coprime₂₅ a b) roots₂ roots₅) roots₁₇) roots₁₈₁

/-- All square roots for the denominator with these prime exponents. -/
def denominatorRoots (d a b c e : ℕ) : List ℕ :=
  combineDenominatorRoots a b c e
    (liftedRoots d 2 a) (liftedRoots d 5 b) (liftedRoots d 17 c) (liftedRoots d 181 e)

theorem mem_denominatorRoots {d a b c e r : ℕ}
    (hlt : r < 2^a * 5^b * 17^c * 181^e)
    (hroot : (r*r+d) % (2^a * 5^b * 17^c * 181^e) = 0) :
    r ∈ denominatorRoots d a b c e := by
  unfold denominatorRoots combineDenominatorRoots
  apply complete_combine (by positivity) (by positivity)
  · apply complete_combine (by positivity) (by positivity)
    · apply complete_combine (by positivity) (by positivity)
      · exact mem_liftedRoots (by decide) a
      · exact mem_liftedRoots (by decide) b
    · exact mem_liftedRoots (by decide) c
  · exact mem_liftedRoots (by decide) e
  · exact hlt
  · exact hroot

/-- A primitive solution produces a bounded modular root and the lattice
congruence needed by the short-vector test. -/
theorem primitive_chord_root {a b d M : ℕ} (hM : 0 < M) (hab : a.Coprime b)
    (hnorm : a^2 + d*b^2 = M^2) :
    ∃ r : ℕ, r < M^2 ∧ (r*r+d) % M^2 = 0 ∧
      (M : ℤ)^2 ∣ (a : ℤ) - (r : ℤ)*(b : ℤ) := by
  have hb : b.Coprime M := by
    apply Nat.coprime_of_dvd
    intro p hp hpb hpM
    have hpb2 := dvd_pow hpb (by decide : 2 ≠ 0)
    have hpM2 := dvd_pow hpM (by decide : 2 ≠ 0)
    have hpa2 : p ∣ a^2 := by
      apply (Nat.dvd_add_iff_left (dvd_trans hpb2 (dvd_mul_left _ d))).mpr
      rw [hnorm]
      exact hpM2
    have hpa := hp.dvd_of_dvd_pow hpa2
    exact hp.ne_one (Nat.eq_one_of_dvd_coprimes hab hpa hpb)
  let _ : NeZero (M^2) := ⟨pow_ne_zero _ hM.ne'⟩
  let u : (ZMod (M^2))ˣ := ZMod.unitOfCoprime b (hb.pow_right 2)
  let x : ZMod (M^2) := (a : ZMod (M^2)) * ↑u⁻¹
  have hu : (↑u : ZMod (M^2)) = b := ZMod.coe_unitOfCoprime _ _
  have hmul : (b : ZMod (M^2)) * ↑u⁻¹ = 1 := by rw [← hu, Units.mul_inv]
  have hx : x * (b : ZMod (M^2)) = a := by
    unfold x
    rw [mul_assoc, mul_comm (↑u⁻¹ : ZMod (M^2)), hmul, mul_one]
  have hzero : (a : ZMod (M^2))^2 + (d : ZMod (M^2))*(b : ZMod (M^2))^2 = 0 := by
    exact_mod_cast (show ((a^2+d*b^2 : ℕ) : ZMod (M^2)) = 0 by
      rw [hnorm, ZMod.natCast_self])
  have he : x*x + (d : ZMod (M^2)) = 0 := by
    calc
      _ = (x*x + (d : ZMod (M^2))) * ((b : ZMod (M^2)) * ↑u⁻¹)^2 := by rw [hmul]; simp
      _ = ((x * (b : ZMod (M^2)))^2 + (d : ZMod (M^2))*(b : ZMod (M^2))^2) *
          (↑u⁻¹ : ZMod (M^2))^2 := by ring
      _ = 0 := by rw [hx, hzero, zero_mul]
  refine ⟨x.val, ZMod.val_lt x, ?_, ?_⟩
  · have hmod := (ZMod.natCast_eq_natCast_iff (x.val*x.val+d) 0 (M^2)).mp
      (by push_cast; rw [ZMod.natCast_zmod_val]; exact he)
    simpa [Nat.ModEq] using hmod
  · have hrel := (ZMod.natCast_eq_natCast_iff (x.val*b) a (M^2)).mp
      (by push_cast; rw [ZMod.natCast_zmod_val]; exact hx)
    exact_mod_cast (Nat.modEq_iff_dvd.mp hrel)

/-- The root of any primitive chord at the counterexample radius is covered by
one of the finitely many lists of CRT residues. -/
theorem chord_root_in_enumeration {a b d M : ℕ}
    (hM : 0 < M) (hdiv : M ∣ 2 * 20119349125) (hab : a.Coprime b)
    (hnorm : a^2 + d*b^2 = M^2) :
    ∃ e₂ e₅ e₁₇ e₁₈₁ r : ℕ,
      e₂ ≤ 1 ∧ e₅ ≤ 3 ∧ e₁₇ ≤ 3 ∧ e₁₈₁ ≤ 2 ∧
      M = 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ ∧
      r ∈ denominatorRoots d (e₂*2) (e₅*2) (e₁₇*2) (e₁₈₁*2) ∧
      (M : ℤ)^2 ∣ (a : ℤ) - (r : ℤ)*(b : ℤ) := by
  obtain ⟨e₂, e₅, e₁₇, e₁₈₁, h₂, h₅, h₁₇, h₁₈₁, hm⟩ := denominator_powers hdiv
  obtain ⟨r, hr, hz, hd⟩ := primitive_chord_root hM hab hnorm
  have he : M^2 = 2^(e₂*2) * 5^(e₅*2) * 17^(e₁₇*2) * 181^(e₁₈₁*2) := by
    rw [hm]
    simp only [mul_pow, pow_mul]
  rw [he] at hr hz
  exact ⟨e₂, e₅, e₁₇, e₁₈₁, r, h₂, h₅, h₁₇, h₁₈₁, hm,
    mem_denominatorRoots hr hz, hd⟩

end A398490

namespace A398490

/-- The seven ordinary fields and the Gaussian field remaining after the short-norm check. -/
def scoreField : Fin 8 → ℕ := ![59, 154, 219, 429, 1131, 2211, 2491, 1]

def angleWeight : Fin 8 → ℤ := ![5732, 9549, 15915, 22282, 5730, 1932, 4463, 487100]

def scoreFloor : Fin 8 → ℤ := ![500, 500, 500, 500, 500, 500, 500, 9990]

def weight₅ : Fin 8 → ℤ := ![-6, -74, 304, -122, -113, -170, 366, 3393]
def weight₁₇ : Fin 8 → ℤ := ![267, -119, -43, -145, -154, 218, 413, 1384]
def weight₁₈₁ : Fin 8 → ℤ := ![661, 456, 97, -192, 56, -41, 145, 3782]

def signedPower (d p e a b : ℕ) : ℤ :=
  let root := (liftedRoots d p 1).headD 0
  if (a + b*root) % p = 0 then e else -(e : ℤ)

def primeCharge (i : Fin 8) (e₅ e₁₇ e₁₈₁ a b : ℕ) : ℤ :=
  weight₅ i * signedPower (scoreField i) 5 e₅ a b +
    weight₁₇ i * signedPower (scoreField i) 17 e₁₇ a b +
    weight₁₈₁ i * signedPower (scoreField i) 181 e₁₈₁ a b

private abbrev LatticeVector := ℕ × ℤ

private def weightedNorm (d : ℕ) (vector : LatticeVector) : ℤ :=
  (vector.1 : ℤ)^2 + (d : ℤ)*vector.2^2

private def shorter (d : ℕ) (a b : LatticeVector) : LatticeVector :=
  if weightedNorm d a ≤ weightedNorm d b then a else b

private def euclidShort (d : ℕ) : ℕ → LatticeVector → LatticeVector → LatticeVector
  | 0, a, b => shorter d a b
  | fuel+1, a, b =>
    if b.1 = 0 then shorter d a b
    else shorter d a (euclidShort d fuel b (a.1 % b.1, a.2 - (a.1 / b.1 : ℕ)*b.2))

private def shortVector (d M root : ℕ) : LatticeVector :=
  let (u,v) := euclidShort d 256 (M^2, 0) (root, 1)
  if d = 1 ∧ v < 0 then (v.natAbs, u) else (u,v)

private def checkChord (i : Fin 8) (M e₅ e₁₇ e₁₈₁ a b : ℕ) : Bool :=
  if 0 < a ∧ 0 < b ∧ a^2 + scoreField i*b^2 = M^2 then
    let charge := primeCharge i e₅ e₁₇ e₁₈₁ a b
    decide (scoreFloor i * (M : ℤ) ≤ charge * (M : ℤ) + angleWeight i * (a : ℤ)) &&
      decide (2 * scoreFloor i ≤ -2 * charge + 3 * angleWeight i)
  else true

private def checkRoot (i : Fin 8) (M e₅ e₁₇ e₁₈₁ root : ℕ) : Bool :=
  let d := scoreField i
  let (u,v) := shortVector d M root
  decide ((M : ℤ)^2 ∣ (u : ℤ) - (root : ℤ)*v) &&
    decide (0 < weightedNorm d (u,v)) &&
    decide (weightedNorm d (u,v) ≤ (d : ℤ)*(M : ℤ)^2) &&
    decide (weightedNorm d (u,v) < (d : ℤ)*(M : ℤ)^2 ∨ 0 ≤ v) &&
    (if 0 < v then
      let g := Nat.gcd u v.natAbs
      checkChord i M e₅ e₁₇ e₁₈₁ (u/g) (v.natAbs/g)
    else true)

section

private def rootsTable2 (i : Fin 8) (e : ℕ) : List ℕ :=
  ((![[[0], [1, 3]],
     [[0], []],
     [[0], [1, 3]],
     [[0], []],
     [[0], [1, 3]],
     [[0], [1, 3]],
     [[0], [1, 3]],
     [[0], []]] : Fin 8 → List (List ℕ)) i).getD e []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootsTable2_eq : ∀ (i : Fin 8) (e : Fin 2),
    rootsTable2 i e.val = liftedRoots (scoreField i) 2 (2*e.val) := by
  decide +kernel

private def rootsTable5 (i : Fin 8) (e : ℕ) : List ℕ :=
  ((![[[0], [21, 4], [396, 229], [14146, 1479]],
     [[0], [11, 14], [311, 314], [6561, 9064]],
     [[0], [16, 9], [216, 409], [216, 15409]],
     [[0], [11, 14], [611, 14], [10611, 5014]],
     [[0], [12, 13], [37, 588], [2537, 13088]],
     [[0], [17, 8], [17, 608], [11892, 3733]],
     [[0], [22, 3], [622, 3], [5622, 10003]],
     [[0], [7, 18], [182, 443], [14557, 1068]]] : Fin 8 → List (List ℕ)) i).getD e []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootsTable5_eq : ∀ (i : Fin 8) (e : Fin 4),
    rootsTable5 i e.val = liftedRoots (scoreField i) 5 (2*e.val) := by
  decide +kernel

private def rootsTable17 (i : Fin 8) (e : ℕ) : List ℕ :=
  ((![[[0], [88, 201], [35635, 47886], [24089683, 47886]],
     [[0], [55, 234], [75195, 8326], [3750119, 20387450]],
     [[0], [57, 232], [43985, 39536], [14409597, 9727972]],
     [[0], [212, 77], [35759, 47762], [16489396, 7648173]],
     [[0], [5, 284], [50002, 33519], [3474363, 20663206]],
     [[0], [123, 166], [10238, 73283], [10867968, 13269601]],
     [[0], [158, 131], [14608, 68913], [23400488, 737081]],
     [[0], [38, 251], [27493, 56028], [23747457, 390112]]] : Fin 8 → List (List ℕ)) i).getD e []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootsTable17_eq : ∀ (i : Fin 8) (e : Fin 4),
    rootsTable17 i e.val = liftedRoots (scoreField i) 17 (2*e.val) := by
  decide +kernel

private def rootsTable181 (i : Fin 8) (e : ℕ) : List ℕ :=
  ((![[[0], [20113, 12648], [789724018, 283559103]],
     [[0], [23612, 9149], [952975580, 120307541]],
     [[0], [2733, 30028], [90717942, 982565179]],
     [[0], [21784, 10977], [777604119, 295679002]],
     [[0], [9321, 23440], [246994500, 826288621]],
     [[0], [2079, 30682], [34073519, 1039209602]],
     [[0], [14542, 18219], [888296296, 184986825]],
     [[0], [3458, 29303], [282599844, 790683277]]] : Fin 8 → List (List ℕ)) i).getD e []

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem rootsTable181_eq : ∀ (i : Fin 8) (e : Fin 3),
    rootsTable181 i e.val = liftedRoots (scoreField i) 181 (2*e.val) := by
  decide +kernel

private def checkDenominator (i : Fin 8) (e₂ e₅ e₁₇ e₁₈₁ : ℕ) : Bool :=
  let M := 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁
  (combineDenominatorRoots (2*e₂) (2*e₅) (2*e₁₇) (2*e₁₈₁)
    (rootsTable2 i e₂) (rootsTable5 i e₅) (rootsTable17 i e₁₇) (rootsTable181 i e₁₈₁)).all
    (checkRoot i M e₅ e₁₇ e₁₈₁)


private def checkSlice (i : Fin 8) (e₂ : ℕ) : Bool :=
  (List.range 4).all fun e₅ =>
    (List.range 4).all fun e₁₇ =>
      (List.range 3).all fun e₁₈₁ => checkDenominator i e₂ e₅ e₁₇ e₁₈₁

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_0_0 : checkSlice 0 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_0_1 : checkSlice 0 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_1_0 : checkSlice 1 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_1_1 : checkSlice 1 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_2_0 : checkSlice 2 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_2_1 : checkSlice 2 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_3_0 : checkSlice 3 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_3_1 : checkSlice 3 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_4_0 : checkSlice 4 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_4_1 : checkSlice 4 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_5_0 : checkSlice 5 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_5_1 : checkSlice 5 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_6_0 : checkSlice 6 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_6_1 : checkSlice 6 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_7_0 : checkSlice 7 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked_7_1 : checkSlice 7 1 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checkedSlice (i : Fin 8) (e₂ : Fin 2) : checkSlice i e₂.val = true := by
  fin_cases i <;> fin_cases e₂
  · exact checked_0_0
  · exact checked_0_1
  · exact checked_1_0
  · exact checked_1_1
  · exact checked_2_0
  · exact checked_2_1
  · exact checked_3_0
  · exact checked_3_1
  · exact checked_4_0
  · exact checked_4_1
  · exact checked_5_0
  · exact checked_5_1
  · exact checked_6_0
  · exact checked_6_1
  · exact checked_7_0
  · exact checked_7_1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem checked (i : Fin 8) (e₂ : Fin 2) (e₅ e₁₇ : Fin 4) (e₁₈₁ : Fin 3) :
    checkDenominator i e₂.val e₅.val e₁₇.val e₁₈₁.val = true := by
  have h := checkedSlice i e₂
  unfold checkSlice at h
  have h₅ := List.all_eq_true.mp h e₅.val (List.mem_range.mpr e₅.isLt)
  have h₁₇ := List.all_eq_true.mp h₅ e₁₇.val (List.mem_range.mpr e₁₇.isLt)
  exact List.all_eq_true.mp h₁₇ e₁₈₁.val (List.mem_range.mpr e₁₈₁.isLt)

end

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
/-- Every primitive chord in a listed field satisfies both of the finite
minor-arc and major-arc score inequalities. -/
theorem primitive_chord_scores {i : Fin 8} {M a b : ℕ}
    (hM : 0 < M) (hdiv : M ∣ 2 * 20119349125)
    (ha : 0 < a) (hb : 0 < b) (hab : a.Coprime b)
    (hnorm : a^2 + scoreField i*b^2 = M^2) :
    ∃ e₂ e₅ e₁₇ e₁₈₁ : ℕ,
      e₂ ≤ 1 ∧ e₅ ≤ 3 ∧ e₁₇ ≤ 3 ∧ e₁₈₁ ≤ 2 ∧
      M = 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ ∧
      scoreFloor i * (M : ℤ) ≤ primeCharge i e₅ e₁₇ e₁₈₁ a b * (M : ℤ) +
        angleWeight i * (a : ℤ) ∧
      2 * scoreFloor i ≤ -2 * primeCharge i e₅ e₁₇ e₁₈₁ a b + 3 * angleWeight i := by
  obtain ⟨e₂, e₅, e₁₇, e₁₈₁, r, h₂, h₅, h₁₇, h₁₈₁, he, hr, hc⟩ :=
    chord_root_in_enumeration hM hdiv hab hnorm
  have hslice := checked i ⟨e₂, by omega⟩ ⟨e₅, by omega⟩ ⟨e₁₇, by omega⟩ ⟨e₁₈₁, by omega⟩
  change checkDenominator i e₂ e₅ e₁₇ e₁₈₁ = true at hslice
  have hroot : checkRoot i M e₅ e₁₇ e₁₈₁ r = true := by
    unfold checkDenominator at hslice
    rw [rootsTable2_eq i ⟨e₂, by omega⟩, rootsTable5_eq i ⟨e₅, by omega⟩,
      rootsTable17_eq i ⟨e₁₇, by omega⟩, rootsTable181_eq i ⟨e₁₈₁, by omega⟩] at hslice
    rw [he]
    apply List.all_eq_true.mp hslice
    simpa only [Nat.mul_comm 2, denominatorRoots] using hr
  obtain ⟨u, v, huv⟩ : ∃ u : ℕ, ∃ v : ℤ, shortVector (scoreField i) M r = (u,v) := by
    exact ⟨_, _, rfl⟩
  have hparts :
      ((M : ℤ)^2 ∣ (u : ℤ) - (r : ℤ)*v) ∧
      0 < weightedNorm (scoreField i) (u,v) ∧
      weightedNorm (scoreField i) (u,v) ≤ (scoreField i : ℤ)*(M : ℤ)^2 ∧
      (weightedNorm (scoreField i) (u,v) < (scoreField i : ℤ)*(M : ℤ)^2 ∨ 0 ≤ v) ∧
      (if 0 < v then
        let g := Nat.gcd u v.natAbs
        checkChord i M e₅ e₁₇ e₁₈₁ (u/g) (v.natAbs/g)
      else true) = true := by
    simpa only [checkRoot, huv, Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hroot
  obtain ⟨hvd, hp, hbound, hsmall, htest⟩ := hparts
  have hd : 0 < (scoreField i : ℤ) := by fin_cases i <;> decide
  have har : 0 < (a : ℤ) := by exact_mod_cast ha
  have hbr : 0 < (b : ℤ) := by exact_mod_cast hb
  have hur : 0 ≤ (u : ℤ) := by positivity
  have hsufficient : (u : ℤ)^2 + (scoreField i : ℤ)*v^2 < (scoreField i : ℤ)*(M : ℤ)^2 ∨
      (u : ℤ)*(a : ℤ) + (scoreField i : ℤ)*v*(b : ℤ) ≠ 0 := by
    rcases hsmall with hlt | hv
    · exact Or.inl hlt
    · apply Or.inr
      have hnonzero : 0 < (u : ℤ) ∨ 0 < v := by
        by_contra! hz
        have hu0 : u = 0 := by omega
        have hv0 : v = 0 := by omega
        simp [weightedNorm, hu0, hv0] at hp
      rcases hnonzero with hu | hv'
      · have hpositive : 0 < (u : ℤ)*(a : ℤ) + (scoreField i : ℤ)*v*(b : ℤ) := by positivity
        exact hpositive.ne'
      · have hpositive : 0 < (u : ℤ)*(a : ℤ) + (scoreField i : ℤ)*v*(b : ℤ) := by positivity
        exact hpositive.ne'
  have hdir := chord_lattice_collinear hd (by exact_mod_cast hM)
    (by exact_mod_cast hnorm) hbound hsufficient hc hvd
  have hv : 0 < v := by
    by_contra! hv
    have hprod := mul_nonneg hur hbr.le
    have hva : v = 0 := by
      by_contra hh
      have := mul_neg_of_neg_of_pos (lt_of_le_of_ne hv hh) har
      linarith
    have huz : u = 0 := by
      have hh : (u : ℤ) * (b : ℤ) = 0 := by simpa [hva] using hdir
      exact_mod_cast (mul_eq_zero.mp hh).resolve_right hbr.ne'
    simp [weightedNorm, huz, hva] at hp
  have hu : 0 < u := by
    by_contra! hu
    have := mul_pos hv har
    simp [Nat.eq_zero_of_le_zero hu] at hdir
    omega
  let g := u.gcd v.natAbs
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hu
  have hdira : u*b = v.natAbs*a := by
    have hvabs : (v.natAbs : ℤ) = v := by omega
    exact_mod_cast (show (u : ℤ)*(b : ℤ) = (v.natAbs : ℤ)*(a : ℤ) by rw [hvabs, hdir])
  have hcancel : (u/g)*b = (v.natAbs/g)*a := by
    apply Nat.mul_left_cancel hg
    have hu' : g * (u/g) = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u v.natAbs)
    have hv' : g * (v.natAbs/g) = v.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right u v.natAbs)
    calc
      _ = u*b := by rw [← Nat.mul_assoc, hu']
      _ = v.natAbs*a := hdira
      _ = _ := by rw [← Nat.mul_assoc, hv']
  obtain ⟨ha', hb'⟩ := primitive_direction_eq ha hab (Nat.coprime_div_gcd_div_gcd hg) hcancel
  have hs : checkChord i M e₅ e₁₇ e₁₈₁ a b = true := by
    simpa only [hv, ↓reduceIte, ← ha', ← hb'] using htest
  refine ⟨e₂, e₅, e₁₇, e₁₈₁, h₂, h₅, h₁₇, h₁₈₁, he, ?_⟩
  simpa only [checkChord, ha, hb, hnorm, and_self, ↓reduceIte, Bool.and_eq_true,
    decide_eq_true_eq] using hs

end A398490

namespace A398490

open OMA.S_oeis_a398490
open scoped Real

/-- A chord-length certificate is valid for minor arcs, and a major arc
has half-angle at least 3/2 radians. -/
theorem half_angle_lower {s angle : ℝ} (hpos : 0 < angle)
    (hs : Real.sin angle = s) :
    (if angle ≤ π / 2 then s else 3 / 2) ≤ angle := by
  split
  · rw [← hs]
    exact Real.sin_le hpos.le
  · linarith [Real.pi_gt_three]

/-- Summing a score cancels its ideal-exponent contributions. -/
theorem bound_from_scores {k : ℕ} (charge lower angle : Fin k → ℝ)
    (weight minimum : ℝ) (hweight : 0 ≤ weight)
    (hbalanced : ∑ i, charge i = 0)
    (hlower : ∀ i, lower i ≤ angle i)
    (hscores : ∀ i, minimum ≤ charge i + weight * lower i) :
    (k : ℝ) * minimum ≤ weight * ∑ i, angle i := by
  have hstep (i : Fin k) : minimum ≤ charge i + weight * angle i :=
    (hscores i).trans (add_le_add_right (mul_le_mul_of_nonneg_left (hlower i) hweight) _)
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hstep i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_add_distrib, ← Finset.mul_sum, hbalanced, zero_add] at hsum
  exact hsum

/-- Extract the half-angle parametrization of a polygon from the merged statement. -/
theorem half_angles_of_inscribable {r k : ℕ} (h : Inscribable r k) :
    ∃ (side : Fin k → ℕ) (angle : Fin k → ℝ),
      (∀ i, 0 < side i ∧ side i ≤ 2 * r) ∧
      (∀ i, 0 < angle i) ∧ (∑ i, angle i) = π ∧
      ∀ i, (side i : ℝ) = 2 * r * Real.sin (angle i) := by
  obtain ⟨_, side, central, hside, hcentral, hsum, hchord⟩ := h
  refine ⟨side, fun i => central i / 2, ?_, fun i => div_pos (hcentral i) (by norm_num), ?_, hchord⟩
  · intro i
    refine ⟨hside i, ?_⟩
    have hu : (side i : ℝ) ≤ 2 * (r : ℝ) := by
      rw [hchord i]
      simpa using mul_le_mul_of_nonneg_left (Real.sin_le_one (central i / 2))
        (show 0 ≤ 2 * (r : ℝ) by positivity)
    exact_mod_cast hu
  · simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, hsum]
    ring

/-- The squarefree part of a nonzero natural number exists by removing square divisors. -/
theorem exists_squarefree_factor (n : ℕ) (hn : n ≠ 0) :
    ∃ d b : ℕ, Squarefree d ∧ n = d * b^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsf : Squarefree n
    · exact ⟨n, 1, hsf, by simp⟩
    · have hbad : ∃ p : ℕ, ∃ _ : p.Prime, p * p ∣ n := by
        simpa only [Nat.squarefree_iff_prime_squarefree, not_forall, not_not] using hsf
      obtain ⟨p, hp, m, hm⟩ := hbad
      have hm0 : m ≠ 0 := by
        intro he
        apply hn
        simp [hm, he]
      have hlt : m < n := by
        rw [hm]
        have hp' := hp.two_le
        calc
          m = 1 * m := by simp
          _ < (p * p) * m := Nat.mul_lt_mul_of_pos_right (by nlinarith) (Nat.pos_of_ne_zero hm0)
      obtain ⟨d, b, hd, hb⟩ := ih m hlt hm0
      exact ⟨d, p * b, hd, by rw [hm, hb]; ring⟩

/-- A nondiameter integer chord determines a positive squarefree class. -/
theorem squarefree_chord {r side : ℕ} {angle : ℝ} (hsmall : side < 2 * r)
    (hs : (side : ℝ) = 2 * r * Real.sin angle) :
    ∃ d b : ℕ, Squarefree d ∧ 0 < b ∧
      side^2 + d * b^2 = (2 * r)^2 ∧
      (2 * (r : ℝ) * Real.cos angle)^2 = (d : ℝ) * (b : ℝ)^2 := by
  have hlt : side^2 < (2 * r)^2 := by gcongr
  obtain ⟨d, b, hd, hdb⟩ :=
    exists_squarefree_factor ((2 * r)^2 - side^2) (Nat.ne_of_gt (Nat.sub_pos_of_lt hlt))
  have he : side^2 + d * b^2 = (2 * r)^2 := by omega
  refine ⟨d, b, hd, ?_, he, ?_⟩
  · by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hdb
    omega
  · have her : (side : ℝ)^2 + (d : ℝ) * (b : ℝ)^2 = (2 * (r : ℝ))^2 := by
      exact_mod_cast he
    have htrig := congrArg (fun x : ℝ => (2 * (r : ℝ))^2 * x)
      (Real.sin_sq_add_cos_sq angle)
    rw [hs] at her
    nlinarith

/-- Divide the chord equation by the common square of the coordinates. -/
theorem primitive_chord_data {x y d r : ℕ} (hx : 0 < x)
    (h : x^2 + d * y^2 = r^2) :
    ∃ g a b M : ℕ, 0 < g ∧ a.Coprime b ∧ M ∣ r ∧
      x = g * a ∧ y = g * b ∧ r = g * M ∧ a^2 + d * b^2 = M^2 := by
  let g := x.gcd y
  let a := x / g
  let b := y / g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left y hx
  have ha : g * a = x := Nat.mul_div_cancel' (Nat.gcd_dvd_left x y)
  have hb : g * b = y := Nat.mul_div_cancel' (Nat.gcd_dvd_right x y)
  have he : g^2 * (a^2 + d * b^2) = r^2 := by
    calc
      _ = (g * a)^2 + d * (g * b)^2 := by ring
      _ = r^2 := by rw [ha, hb, h]
  have hdiv : g ∣ r := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).1
    ⟨a^2 + d * b^2, he.symm⟩
  let M := r / g
  have hM : g * M = r := Nat.mul_div_cancel' hdiv
  refine ⟨g, a, b, M, hg, Nat.coprime_div_gcd_div_gcd hg, ⟨g, ?_⟩,
    ha.symm, hb.symm, hM.symm, ?_⟩
  · rw [Nat.mul_comm]
    exact hM.symm
  · apply Nat.mul_left_cancel (pow_pos hg 2)
    rw [he, ← hM, mul_pow]

/-- The integer inequalities used by the field tables imply the real
per-chord bounds. Only the cancellation of the signed charges is external. -/
theorem bound_from_integer_scores {k : ℕ} (a M : Fin k → ℕ) (angle : Fin k → ℝ)
    (charge : Fin k → ℤ) (weight floor : ℤ)
    (hw₀ : 0 ≤ weight)
    (hM : ∀ i, 0 < M i) (hangle : ∀ i, 0 < angle i)
    (hsin : ∀ i, Real.sin (angle i) = (a i : ℝ) / (M i : ℝ))
    (hbalance : ∑ i, (if angle i ≤ π / 2 then charge i else -charge i) = 0)
    (hminor : ∀ i, floor * (M i : ℤ) ≤ charge i * (M i : ℤ) + weight * (a i : ℤ))
    (hmajor : ∀ i, 2 * floor ≤ -2 * charge i + 3 * weight) :
    (k : ℝ) * (floor : ℝ) ≤ (weight : ℝ) * ∑ i, angle i := by
  classical
  let oriented : Fin k → ℝ := fun i =>
    ((if angle i ≤ π / 2 then charge i else -charge i : ℤ) : ℝ)
  let lower : Fin k → ℝ := fun i => if angle i ≤ π / 2 then (a i : ℝ) / (M i : ℝ) else 3/2
  have hw : 0 ≤ (weight : ℝ) := by exact_mod_cast hw₀
  have hbal : ∑ i, oriented i = 0 := by
    unfold oriented
    exact_mod_cast hbalance
  have hlow (i : Fin k) : lower i ≤ angle i := half_angle_lower (hangle i) (hsin i)
  have hscore (i : Fin k) : (floor : ℝ) ≤ oriented i + (weight : ℝ) * lower i := by
    by_cases hi : angle i ≤ π / 2
    · simp only [oriented, lower, hi, ↓reduceIte]
      have h : (floor : ℝ) * (M i : ℝ) ≤ (charge i : ℝ) * (M i : ℝ) + (weight : ℝ) * (a i : ℝ) := by
        exact_mod_cast hminor i
      calc
        (floor : ℝ) ≤ ((charge i : ℝ) * (M i : ℝ) + (weight : ℝ)*(a i : ℝ)) / (M i : ℝ) :=
          (le_div_iff₀ (by exact_mod_cast hM i)).mpr h
        _ = _ := by
          have hm : (M i : ℝ) ≠ 0 := by exact_mod_cast (hM i).ne'
          field_simp [hm]
    · simp only [oriented, lower, hi, ↓reduceIte, Int.cast_neg]
      have h : 2 * (floor : ℝ) ≤ -2 * (charge i : ℝ) + 3 * (weight : ℝ) := by
        exact_mod_cast hmajor i
      linarith
  exact bound_from_scores oriented lower angle (weight : ℝ) (floor : ℝ) hw hbal hlow hscore

end A398490

namespace A398490

open scoped Real

private theorem chord_scores_with_diameter {i : Fin 8} {M a b : ℕ}
    (hM : 0 < M) (hdiv : M ∣ 2 * 20119349125) (ha : 0 < a)
    (hcop : a.Coprime b) (hnorm : a^2 + scoreField i * b^2 = M^2) :
    ∃ e₂ e₅ e₁₇ e₁₈₁ : ℕ, M = 2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ ∧
      scoreFloor i * (M : ℤ) ≤ primeCharge i e₅ e₁₇ e₁₈₁ a b * (M : ℤ) +
        angleWeight i * (a : ℤ) ∧
      2 * scoreFloor i ≤ -2 * primeCharge i e₅ e₁₇ e₁₈₁ a b + 3 * angleWeight i := by
  by_cases hb : b = 0
  · subst b
    have ha' : a = 1 := (Nat.coprime_zero_right a).mp hcop
    subst a
    have hm : M = 1 := by norm_num at hnorm; nlinarith
    subst M
    refine ⟨0, 0, 0, 0, by simp, ?_, ?_⟩
    all_goals fin_cases i <;> norm_num [primeCharge, signedPower, scoreFloor, angleWeight]
  · obtain ⟨e₂, e₅, e₁₇, e₁₈₁, _, _, _, _, hf, hminor, hmajor⟩ :=
      primitive_chord_scores hM hdiv ha (Nat.pos_of_ne_zero hb) hcop hnorm
    exact ⟨e₂, e₅, e₁₇, e₁₈₁, hf, hminor, hmajor⟩

/-- The verified field tables give the side-count bound once prime balance
has been proved for the block. -/
theorem field_bound_of_balance {k : ℕ} (i : Fin 8) (a b M : Fin k → ℕ)
    (angle : Fin k → ℝ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (ha : ∀ j, 0 < a j)
    (hcoprime : ∀ j, (a j).Coprime (b j))
    (hnorm : ∀ j, (a j)^2 + scoreField i*(b j)^2 = (M j)^2)
    (hangle : ∀ j, 0 < angle j)
    (hsin : ∀ j, Real.sin (angle j) = (a j : ℝ) / (M j : ℝ))
    (hbalance : ∀ e₂ e₅ e₁₇ e₁₈₁ : Fin k → ℕ,
      (∀ j, M j = 2^(e₂ j) * 5^(e₅ j) * 17^(e₁₇ j) * 181^(e₁₈₁ j)) →
      (∑ j, if angle j ≤ π / 2 then primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)
        else -primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)) = 0) :
    (k : ℝ) ≤ 49 * ∑ j, angle j := by
  choose e₂ e₅ e₁₇ e₁₈₁ hfactor hminor hmajor using
    (fun j => chord_scores_with_diameter (hM j) (hdiv j) (ha j) (hcoprime j) (hnorm j))
  have hw : 0 ≤ angleWeight i := by fin_cases i <;> decide
  have hf : 0 < (scoreFloor i : ℝ) := by fin_cases i <;> norm_num [scoreFloor]
  have hwf : (angleWeight i : ℝ) ≤ 49 * (scoreFloor i : ℝ) := by
    fin_cases i <;> norm_num [angleWeight, scoreFloor]
  have hscore := bound_from_integer_scores a M angle
    (fun j => primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j))
    (angleWeight i) (scoreFloor i) hw hM hangle hsin
    (hbalance e₂ e₅ e₁₇ e₁₈₁ hfactor) hminor hmajor
  have hsum : 0 ≤ ∑ j, angle j := Finset.sum_nonneg (fun j _ => (hangle j).le)
  apply le_of_mul_le_mul_right _ hf
  calc
    (k : ℝ) * (scoreFloor i : ℝ) ≤ (angleWeight i : ℝ) * ∑ j, angle j := hscore
    _ ≤ (49 * (scoreFloor i : ℝ)) * ∑ j, angle j := mul_le_mul_of_nonneg_right hwf hsum
    _ = (49 * ∑ j, angle j) * (scoreFloor i : ℝ) := by ring

end A398490

namespace A398490

open scoped Real

private def scoreRoot (i : Fin 8) (p : ℕ) : ℕ :=
  (liftedRoots (scoreField i) p 1).headD 0

set_option maxRecDepth 4096 in
private theorem scoreRoot_specs (i : Fin 8) (p : ℕ) (hp : p = 5 ∨ p = 17 ∨ p = 181) :
    p.Prime ∧ (p : ℤ) ∣ (scoreRoot i p : ℤ)^2 + scoreField i ∧
      ¬ (p : ℤ) ∣ 2 * (scoreRoot i p : ℤ) := by
  rcases hp with rfl | rfl | rfl <;> fin_cases i <;> decide

private theorem valuation_factor (p e₂ e₅ e₁₇ e₁₈₁ : ℕ) (hp : p.Prime) :
    padicValInt p (↑(2^e₂ * 5^e₅ * 17^e₁₇ * 181^e₁₈₁ : ℕ) : ℤ) =
      e₂ * padicValNat p 2 + e₅ * padicValNat p 5 +
        e₁₇ * padicValNat p 17 + e₁₈₁ * padicValNat p 181 := by
  let : Fact p.Prime := ⟨hp⟩
  rw [padicValInt.of_nat, padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity),
    padicValNat.mul (by positivity) (by positivity)]
  simp only [padicValNat.pow]

private theorem charge_eq (i : Fin 8) (p e a b M : ℕ) (he : padicValInt p M = e) :
    signedPower (scoreField i) p e a b = valuationCharge p (scoreRoot i p) a b M := by
  have hd : (a + b * scoreRoot i p) % p = 0 ↔
      (p : ℤ) ∣ (a : ℤ) + (scoreRoot i p : ℤ) * b := by
    rw [← Nat.dvd_iff_mod_eq_zero, mul_comm (scoreRoot i p : ℤ)]
    exact_mod_cast (Iff.rfl : (p ∣ a + b * scoreRoot i p) ↔ _)
  change (if (a + b * scoreRoot i p) % p = 0 then (e : ℤ) else -(e : ℤ)) = _
  simp only [hd, valuationCharge, he]

/-- A nondiameter chord gives primitive coordinates for the field bound. -/
theorem primitive_data_of_chord {r side : ℕ} {angle : ℝ}
    (hside : 0 < side) (hsmall : side < 2 * r)
    (hs : (side : ℝ) = 2 * r * Real.sin angle) :
    ∃ d a b M : ℕ, Squarefree d ∧ 0 < a ∧ 0 < b ∧ 0 < M ∧ M ∣ 2 * r ∧
      a.Coprime b ∧ a^2 + d * b^2 = M^2 ∧
      Real.sin angle = (a : ℝ) / (M : ℝ) := by
  obtain ⟨d, y, hd, hy, hnorm, _⟩ := squarefree_chord hsmall hs
  obtain ⟨g, a, b, M, hg, hcop, hdiv, ha, hb, hM, hprim⟩ :=
    primitive_chord_data hside hnorm
  have ha' : 0 < a := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at ha
    omega
  have hb' : 0 < b := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hb
    omega
  have hM' : 0 < M := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hM
    omega
  refine ⟨d, a, b, M, hd, ha', hb', hM', hdiv, hcop, hprim, ?_⟩
  have haR : (side : ℝ) = (g : ℝ) * (a : ℝ) := by exact_mod_cast ha
  have hMR : 2 * (r : ℝ) = (g : ℝ) * (M : ℝ) := by exact_mod_cast hM
  have hgR : (g : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  apply (eq_div_iff (by exact_mod_cast hM'.ne')).2
  apply mul_left_cancel₀ hgR
  rw [haR, hMR] at hs
  calc
    (g : ℝ) * (Real.sin angle * M) = ((g : ℝ) * M) * Real.sin angle := by ring
    _ = (g : ℝ) * a := hs.symm

/-- The primitive norm equation determines the cosine with its geometric sign. -/
theorem primitive_chord_cos {a b d M : ℕ} {angle : ℝ}
    (hM : 0 < M) (hangle : 0 ≤ angle) (hupper : angle ≤ π)
    (hnorm : a^2 + d * b^2 = M^2)
    (hsin : Real.sin angle = (a : ℝ) / (M : ℝ)) :
    (M : ℝ) * Real.cos angle =
      (if angle ≤ π / 2 then (b : ℝ) else -(b : ℝ)) * Real.sqrt (d : ℝ) := by
  have hm : 0 < (M : ℝ) := by exact_mod_cast hM
  have hmul := (eq_div_iff hm.ne').mp hsin
  have hnorm' : (a : ℝ)^2 + (d : ℝ) * (b : ℝ)^2 = (M : ℝ)^2 := by
    exact_mod_cast hnorm
  have hsq : ((M : ℝ) * Real.cos angle)^2 = ((b : ℝ) * Real.sqrt (d : ℝ))^2 := by
    rw [mul_pow (b : ℝ), Real.sq_sqrt (by positivity)]
    have htrig := congrArg (fun x : ℝ => (M : ℝ)^2 * x) (Real.sin_sq_add_cos_sq angle)
    rw [mul_add, ← mul_pow, ← mul_pow, mul_comm (M : ℝ) (Real.sin angle), hmul] at htrig
    nlinarith
  have hb : 0 ≤ (b : ℝ) * Real.sqrt (d : ℝ) := by positivity
  by_cases h : angle ≤ π / 2
  · rw [if_pos h]
    have hc := Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      (show -(π / 2) ≤ angle by linarith [Real.pi_pos]) h
    have hmcos := mul_nonneg hm.le hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he <;> linarith
  · rw [if_neg h, neg_mul]
    have hc := Real.cos_nonpos_of_pi_div_two_le_of_le (le_of_not_ge h)
      (show angle ≤ π + π / 2 by linarith [Real.pi_pos])
    have hmcos := mul_nonpos_of_nonneg_of_nonpos hm.le hc
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he <;> linarith

set_option maxRecDepth 4096 in
/-- A block in a score field whose angles sum to a multiple of π/2
satisfies that field's certified side-count bound. -/
theorem certified_field_bound {k : ℕ} (i : Fin 8) (a b M : Fin k → ℕ)
    (angle : Fin k → ℝ) (quarters : ℤ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (ha : ∀ j, 0 < a j)
    (hcop : ∀ j, (a j).Coprime (b j))
    (hnorm : ∀ j, (a j)^2 + scoreField i * (b j)^2 = (M j)^2)
    (hangle : ∀ j, 0 < angle j) (hle : ∑ j, angle j ≤ π)
    (hsum : ∑ j, angle j = (quarters : ℝ) * π / 2)
    (hsin : ∀ j, Real.sin (angle j) = (a j : ℝ) / (M j : ℝ)) :
    (k : ℝ) ≤ 49 * ∑ j, angle j := by
  have hcos j := primitive_chord_cos (hM j) (hangle j).le
    ((Finset.single_le_sum (fun l _ => (hangle l).le) (Finset.mem_univ j)).trans hle)
    (hnorm j) (hsin j)
  apply field_bound_of_balance i a b M angle hM hdiv ha hcop hnorm hangle hsin
  intro e₂ e₅ e₁₇ e₁₈₁ hfactor
  have hd : 0 < scoreField i := by fin_cases i <;> decide
  let oriented (p : ℕ) (j : Fin k) : ℤ :=
    if angle j ≤ π / 2 then valuationCharge p (scoreRoot i p) (a j) (b j) (M j)
    else -valuationCharge p (scoreRoot i p) (a j) (b j) (M j)
  have balance (p : ℕ) (hp : p = 5 ∨ p = 17 ∨ p = 181) :
      ∑ j, oriented p j = 0 := by
    obtain ⟨prime, root, simple⟩ := scoreRoot_specs i p hp
    exact quadrant_block_balance hd prime (scoreRoot i p) root simple a b M angle quarters
      (fun j => (hM j).ne') hcop hnorm hsum
      (fun j => by rw [mul_comm]; exact (eq_div_iff (by exact_mod_cast (hM j).ne')).mp (hsin j)) hcos
  have val₅ (j : Fin k) : padicValInt 5 (M j) = e₅ j := by
    rw [hfactor j, valuation_factor _ _ _ _ _ (by decide)]
    simp only [show padicValNat 5 2 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 5 5 = 1 from padicValNat.self (by decide),
      show padicValNat 5 17 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 5 181 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),
      mul_zero, mul_one, zero_add, add_zero]
  have val₁₇ (j : Fin k) : padicValInt 17 (M j) = e₁₇ j := by
    rw [hfactor j, valuation_factor _ _ _ _ _ (by decide)]
    simp only [show padicValNat 17 2 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 17 5 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),
      show padicValNat 17 17 = 1 from padicValNat.self (by decide), show padicValNat 17 181 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),
      mul_zero, mul_one, zero_add, add_zero]
  have val₁₈₁ (j : Fin k) : padicValInt 181 (M j) = e₁₈₁ j := by
    rw [hfactor j, valuation_factor _ _ _ _ _ (by decide)]
    simp only [show padicValNat 181 2 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 181 5 = 0 from padicValNat.eq_zero_of_not_dvd (by decide),
      show padicValNat 181 17 = 0 from padicValNat.eq_zero_of_not_dvd (by decide), show padicValNat 181 181 = 1 from padicValNat.self (by decide),
      mul_zero, mul_one, zero_add, add_zero]
  have combine (j : Fin k) :
      (if angle j ≤ π / 2 then primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)
       else -primeCharge i (e₅ j) (e₁₇ j) (e₁₈₁ j) (a j) (b j)) =
        weight₅ i * oriented 5 j + weight₁₇ i * oriented 17 j + weight₁₈₁ i * oriented 181 j := by
    simp only [primeCharge, charge_eq i 5 _ _ _ _ (val₅ j),
      charge_eq i 17 _ _ _ _ (val₁₇ j), charge_eq i 181 _ _ _ _ (val₁₈₁ j), oriented]
    split <;> simp_all
    ring
  simp_rw [combine, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [show ∑ j, oriented 5 j = 0 from balance 5 (by decide),
    show ∑ j, oriented 17 j = 0 from balance 17 (by decide),
    show ∑ j, oriented 181 j = 0 from balance 181 (by decide)]
  simp

end A398490

namespace A398490

open scoped Real

noncomputable def chordConjugate (θ : ℝ) : Bool := decide (π / 2 < θ)

/-- The product of complementary chord rotations has angle equal to the
sum of the complementary half-angles. -/
theorem complementary_product_phase {ι : Type*} (d : ℕ) (s : Finset ι)
    (a b M : ι → ℕ) (θ : ι → ℝ)
    (hM : ∀ j ∈ s, 0 < M j) (hθ : ∀ j ∈ s, 0 ≤ θ j) (hle : ∀ j ∈ s, θ j ≤ π)
    (hnorm : ∀ j ∈ s, (a j)^2+d*(b j)^2=(M j)^2)
    (hsin : ∀ j ∈ s, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    let u := ∏ j ∈ s, (⟨a j, if chordConjugate (θ j) then -(b j : ℤ) else (b j : ℤ)⟩ :
      Zsqrtd (-(d : ℤ)))
    quadraticEmbedding d u = (∏ j ∈ s, (M j : ℂ)) *
      Complex.exp ((↑(∑ j ∈ s, (π/2 - θ j)) : ℂ) * Complex.I) := by
  intro u
  let signedB (j : ι) : ℤ := if chordConjugate (θ j) then -(b j : ℤ) else (b j : ℤ)
  change quadraticEmbedding d (∏ j ∈ s, ⟨a j, signedB j⟩) = _
  rw [map_prod]
  have hf (j : ι) (hj : j ∈ s) :
      quadraticEmbedding d ⟨a j, signedB j⟩ =
        (M j : ℂ) * Complex.exp ((↑(π/2 - θ j) : ℂ) * Complex.I) := by
    have hm : (M j : ℝ) ≠ 0 := by exact_mod_cast (hM j hj).ne'
    have hs : (M j : ℝ)*Real.sin (θ j) = a j := by
      rw [mul_comm]
      exact (eq_div_iff hm).mp (hsin j hj)
    have hc : (M j : ℝ)*Real.cos (θ j) = (signedB j : ℝ)*Real.sqrt (d : ℝ) := by
      have h := primitive_chord_cos (hM j hj) (hθ j hj) (hle j hj) (hnorm j hj) (hsin j hj)
      by_cases ht : θ j ≤ π/2
      · simpa [signedB, chordConjugate, ht, not_lt_of_ge ht] using h
      · have ht' := lt_of_not_ge ht
        simpa [signedB, chordConjugate, ht, ht'] using h
    have hs' : (M j : ℂ) * (Real.sin (θ j) : ℂ) = a j := by exact_mod_cast hs
    have hc' : (M j : ℂ) * (Real.cos (θ j) : ℂ) =
      (signedB j : ℂ) * (Real.sqrt (d : ℝ) : ℂ) := by exact_mod_cast hc
    rw [quadraticEmbedding_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, mul_add, ← mul_assoc (M j : ℂ) (Real.cos (θ j) : ℂ), hs', hc']
    simp
    ring
  rw [Finset.prod_congr rfl hf, Finset.prod_mul_distrib, ← Complex.exp_sum,
    ← Finset.sum_mul, Complex.ofReal_sum]

/-- For an ordinary non-Gaussian block a real complementary product forces
a quadrant sum whose winding has the same parity as the chord count. The
Eisenstein case instead allows multiples of π/6. -/
theorem zero_charge_angles {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {x y den : ℤ} (hden : den ≠ 0) (u : Zsqrtd (-(d : ℤ))) (β θ : ℝ) (m : ℕ)
    (hβ : β = m * π/2 - θ)
    (hphase : quadraticEmbedding d u = (den : ℂ) * Complex.exp ((β : ℂ) * Complex.I))
    (hcoords : 2*u.re = den*x ∧ 2*u.im = den*y)
    (hnorm : x^2+(d : ℤ)*y^2=4) :
    (∃ q : ℤ, θ = (q : ℝ)*π/2 ∧ q % 2 = (m : ℤ) % 2) ∨
      (d = 3 ∧ ∃ q : ℤ, θ = (q : ℝ)*π/6) := by
  have hphase' := hphase
  rw [show u = ⟨u.re,u.im⟩ by cases u; rfl, quadraticEmbedding_apply, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin] at hphase'
  have hre : (u.re : ℝ) = (den : ℝ)*Real.cos β := by
    have h := congrArg Complex.re hphase'
    simpa [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have him : (u.im : ℝ)*Real.sqrt (d : ℝ) = (den : ℝ)*Real.sin β := by
    have h := congrArg Complex.im hphase'
    simpa [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im, ← Complex.ofReal_cos, ← Complex.ofReal_sin] using h
  have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden
  rcases norm_four_non_gaussian hd hd1 hnorm with hy | ⟨h3, hx, _⟩
  · left
    have him0 : u.im = 0 := by
      have h := hcoords.2
      rw [hy, mul_zero] at h
      omega
    rw [him0, Int.cast_zero, zero_mul] at him
    have hsin : Real.sin β = 0 := (mul_eq_zero.mp him.symm).resolve_left hdenR
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp hsin
    refine ⟨(m : ℤ)-2*k, ?_, by omega⟩
    push_cast
    linarith
  · right
    have hcos : 2 * Real.cos β = (x : ℝ) := by
      apply mul_left_cancel₀ hdenR
      have hc : 2*(u.re : ℝ) = (den : ℝ)*(x : ℝ) := by exact_mod_cast hcoords.1
      rw [hre] at hc
      linear_combination hc
    have hx' : x = 1 ∨ x = -1 := by
      rcases le_total 0 x with h | h
      · left; simpa [abs_of_nonneg h] using hx
      · right; rw [abs_of_nonpos h] at hx; omega
    have hcos' : Real.cos (3*β) = 1 ∨ Real.cos (3*β) = -1 := by
      rw [Real.cos_three_mul]
      rcases hx' with hx' | hx'
      · right
        rw [hx'] at hcos
        norm_num at hcos
        have hh : Real.cos β = 1/2 := by linarith
        norm_num [hh]
      · left
        rw [hx'] at hcos
        norm_num at hcos
        have hh : Real.cos β = -(1/2) := by linarith
        norm_num [hh]
    obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp (Real.sin_eq_zero_iff_cos_eq.mpr hcos')
    refine ⟨h3, 3*(m : ℤ)-2*k, ?_⟩
    push_cast
    linarith

/-- An actual finite collection of balanced chord rotations gives the
ordinary or Eisenstein angle quantization. -/
theorem balanced_chord_sum_angles {ι : Type*} {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1)
    (s : Finset ι) (a b M : ι → ℕ) (θ : ι → ℝ) (e : ι → Fin 4 → ℕ) (r : Fin 4 → ℤ)
    (hroot : ∀ i ≠ 0, (∃ j ∈ s, 0 < e j i) →
      cancellationPrime i ∣ (r i)^2 + d ∧ ¬ cancellationPrime i ∣ 2*r i)
    (hM : ∀ j ∈ s, 0 < M j) (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2+d*(b j)^2=(M j)^2)
    (he : ∀ j ∈ s, e j 0 ≤ 1)
    (hfactor : ∀ j ∈ s, (M j : ℤ) = ∏ i, cancellationPrime i ^ e j i)
    (hθ : ∀ j ∈ s, 0 ≤ θ j) (hle : ∀ j ∈ s, θ j ≤ π)
    (hsin : ∀ j ∈ s, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ))
    (hC : ∀ i ≠ 0, ∑ j ∈ s, orientedChordCharge (denominatorPrime i) (r i)
      (a j) (b j) (M j) (chordConjugate (θ j)) = 0) :
    (∃ q : ℤ, (∑ j ∈ s, θ j) = (q : ℝ)*π/2 ∧ q % 2 = (s.card : ℤ) % 2) ∨
      (d = 3 ∧ ∃ q : ℤ, (∑ j ∈ s, θ j) = (q : ℝ)*π/6) := by
  let u := ∏ j ∈ s, (⟨a j, if chordConjugate (θ j) then -(b j : ℤ) else (b j : ℤ)⟩ :
    Zsqrtd (-(d : ℤ)))
  let den := ∏ j ∈ s, (M j : ℤ)
  let β := ∑ j ∈ s, (π/2 - θ j)
  obtain ⟨x, y, _, _, hn, hre, him⟩ := norm_of_oriented_charges hd s a b M
    (fun j => chordConjugate (θ j)) e r hroot (fun j hj => (hM j hj).ne') hcop hnorm
    he hfactor (fun _ => 0) (fun i hi => (hC i hi).symm) rfl
  simp only [Int.natAbs_zero, pow_zero, Finset.prod_const_one, Nat.cast_one, mul_one] at hn hre him
  have hden : den ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun j hj => by exact_mod_cast (hM j hj).ne')
  have hβ : β = (s.card : ℝ)*π/2 - ∑ j ∈ s, θ j := by
    simp [β, Finset.sum_sub_distrib, nsmul_eq_mul]
    ring
  have hp : quadraticEmbedding d u = (den : ℂ) * Complex.exp ((β : ℂ)*Complex.I) := by
    simpa only [den, Int.cast_prod, Int.cast_natCast] using
      complementary_product_phase d s a b M θ hM hθ hle hnorm hsin
  exact zero_charge_angles hd hd1 hden u β _ s.card hβ hp ⟨hre, him⟩ (by norm_num at hn ⊢; exact hn)

/-- Positive quadrant winding and its parity impose the circuit length threshold. -/
theorem competing_length_of_quadrants {θ : ℝ} {m : ℕ} {q : ℤ} (hθ : 0 < θ)
    (hquad : θ = (q : ℝ)*π/2) (hpar : q % 2 = (m : ℤ) % 2)
    (hdense : 49*θ < (m : ℝ)) : (77 ≤ m ∧ m % 2 = 1) ∨ 154 ≤ m := by
  have hq : 0 < q := by
    have hqr := pos_of_mul_pos_left (show 0 < (q : ℝ)*π by linarith) Real.pi_pos.le
    exact_mod_cast hqr
  have angle_ge {n : ℤ} (h : n ≤ q) : (n : ℝ)*π/2 ≤ θ := by
    rw [hquad]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast h) Real.pi_pos.le) (by norm_num)
  by_cases hm : m % 2 = 1
  · left
    refine ⟨?_, hm⟩
    have hangle := angle_ge (show 1 ≤ q by omega)
    have hlen : (76 : ℝ) < (m : ℝ) := by linarith [Real.pi_gt_d2]
    exact Nat.succ_le_of_lt (by exact_mod_cast hlen)
  · right
    have hangle := angle_ge (show 2 ≤ q by omega)
    have hlen : (153 : ℝ) < (m : ℝ) := by linarith [Real.pi_gt_d2]
    exact Nat.succ_le_of_lt (by exact_mod_cast hlen)

/-- A positive sum quantized in multiples of π/6 exceeds the gain
available to any six-chord circuit. -/
theorem eisenstein_small_circuit_bound {θ : ℝ} {m : ℕ} (hθ : 0 < θ)
    (hquant : ∃ q : ℤ, θ = (q : ℝ)*π/6) (hm : m ≤ 6) : (m : ℝ) ≤ 49*θ := by
  obtain ⟨q, hq⟩ := hquant
  have hpos : 0 < q := by
    have hr := pos_of_mul_pos_left (show 0 < (q : ℝ)*π by linarith) Real.pi_pos.le
    exact_mod_cast hr
  have hle : (1 : ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have hbound := mul_le_mul_of_nonneg_right hle Real.pi_pos.le
  have hm' : (m : ℝ) ≤ 6 := by exact_mod_cast hm
  linarith [Real.pi_gt_three]

end A398490

namespace A398490

open scoped Real

/-- Primitive rotations in a common squarefree class with fixed prime
orientations and denominator factorizations. -/
structure ChordFamily (ι : Type*) (d : ℕ) where
  a : ι → ℕ
  b : ι → ℕ
  M : ι → ℕ
  angle : ι → ℝ
  e : ι → Fin 4 → ℕ
  root : Fin 4 → ℤ
  positiveM : ∀ j, 0 < M j
  coprime : ∀ j, (a j).Coprime (b j)
  norm : ∀ j, (a j)^2 + d*(b j)^2 = (M j)^2
  factor : ∀ j, (M j : ℤ) = ∏ i, cancellationPrime i ^ e j i
  evenExponent : ∀ j, e j 0 ≤ 1
  root_spec : ∀ i ≠ 0, (∃ j, 0 < e j i) →
    cancellationPrime i ∣ (root i)^2 + d ∧ ¬ cancellationPrime i ∣ 2*root i
  positiveAngle : ∀ j, 0 < angle j
  angle_le : ∀ j, angle j ≤ π
  sine : ∀ j, Real.sin (angle j) = (a j : ℝ) / (M j : ℝ)

namespace ChordFamily

def reindex {ι κ : Type*} {d : ℕ} (P : ChordFamily ι d) (f : κ → ι) :
    ChordFamily κ d where
  a := P.a ∘ f
  b := P.b ∘ f
  M := P.M ∘ f
  angle := P.angle ∘ f
  e := P.e ∘ f
  root := P.root
  positiveM j := P.positiveM (f j)
  coprime j := P.coprime (f j)
  norm j := P.norm (f j)
  factor j := P.factor (f j)
  evenExponent j := P.evenExponent (f j)
  root_spec i hi h := P.root_spec i hi (by
    obtain ⟨j, hj⟩ := h
    exact ⟨f j, hj⟩)
  positiveAngle j := P.positiveAngle (f j)
  angle_le j := P.angle_le (f j)
  sine j := P.sine (f j)

noncomputable def charge {ι : Type*} {d : ℕ} (P : ChordFamily ι d) (j : ι) (i : Fin 4) : ℤ :=
  if i = 0 then 0 else orientedChordCharge (denominatorPrime i) (P.root i)
    (P.a j) (P.b j) (P.M j) (chordConjugate (P.angle j))

theorem abs_charge {ι : Type*} {d : ℕ} (P : ChordFamily ι d) (j : ι) (i : Fin 4) (hi : i ≠ 0) :
    |P.charge j i| = (P.e j i : ℤ) := by
  have h := valuation_denominator i (P.e j)
  rw [← P.factor j] at h
  rw [charge, if_neg hi, orientedChordCharge, valuationCharge, h]
  split <;> split <;> simp

/-- A quadrant sum balances every coordinate of the block's charge vector. -/
theorem charge_balance {d n : ℕ} (P : ChordFamily (Fin n) d) (hd : 0 < d) (q : ℤ)
    (hsum : (∑ j, P.angle j) = (q : ℝ)*π/2) (i : Fin 4) :
    ∑ j, P.charge j i = 0 := by
  by_cases hi : i = 0
  · simp [hi, charge]
  by_cases h : ∃ j, 0 < P.e j i
  · obtain ⟨hr, hs⟩ := P.root_spec i hi h
    have hsin (j : Fin n) : (P.M j : ℝ)*Real.sin (P.angle j) = P.a j := by
      rw [mul_comm]
      exact (eq_div_iff (by exact_mod_cast (P.positiveM j).ne')).mp (P.sine j)
    have hcos (j : Fin n) : (P.M j : ℝ)*Real.cos (P.angle j) =
        (if P.angle j ≤ π/2 then (P.b j : ℝ) else -(P.b j : ℝ))*Real.sqrt (d : ℝ) :=
      primitive_chord_cos (P.positiveM j) (P.positiveAngle j).le (P.angle_le j) (P.norm j) (P.sine j)
    have hb := quadrant_block_balance hd (denominator_prime i) (P.root i)
      (by simpa only [prime_cast] using hr) (by simpa only [prime_cast] using hs)
      P.a P.b P.M P.angle q (fun j => (P.positiveM j).ne') P.coprime P.norm hsum hsin hcos
    have he (j : Fin n) : P.charge j i =
        if P.angle j ≤ π/2 then valuationCharge (denominatorPrime i) (P.root i) (P.a j) (P.b j) (P.M j)
        else -valuationCharge (denominatorPrime i) (P.root i) (P.a j) (P.b j) (P.M j) := by
      by_cases hj : P.angle j ≤ π/2
      · simp [charge, hi, orientedChordCharge, chordConjugate, hj, not_lt_of_ge hj]
      · simp [charge, hi, orientedChordCharge, chordConjugate, hj, lt_of_not_ge hj]
    simpa only [he] using hb
  · apply Finset.sum_eq_zero
    intro j _
    have he : P.e j i = 0 := Nat.eq_zero_of_not_pos (fun hj => h ⟨j, hj⟩)
    have hz := P.abs_charge j i hi
    rw [he, Nat.cast_zero, abs_eq_zero] at hz
    exact hz

/-- Repeated chord indices realize an integer circuit's weighted sum and mass. -/
theorem weighted_angles {ι : Type*} {d : ℕ} [Fintype ι]
    (P : ChordFamily ι d) (hd : Squarefree d) (hd1 : d ≠ 1) (m : ι → ℕ)
    (hzero : ∀ i, ∑ j, (m j : ℤ) * P.charge j i = 0) :
    (∃ q : ℤ, (∑ j, (m j : ℝ) * P.angle j) = (q : ℝ)*π/2 ∧
      q % 2 = (↑(∑ j, m j) : ℤ) % 2) ∨
      (d = 3 ∧ ∃ q : ℤ, (∑ j, (m j : ℝ) * P.angle j) = (q : ℝ)*π/6) := by
  classical
  let J := Σ j : ι, Fin (m j)
  let Q := P.reindex (fun j : J => j.1)
  have hs : (∑ j : J, Q.angle j) = ∑ j, (m j : ℝ) * P.angle j := by
    rw [Fintype.sum_sigma]
    simp [Q, reindex, nsmul_eq_mul]
  have hc (i : Fin 4) (hi : i ≠ 0) : ∑ j : J, orientedChordCharge (denominatorPrime i) (Q.root i)
      (Q.a j) (Q.b j) (Q.M j) (chordConjugate (Q.angle j)) = 0 := by
    rw [Fintype.sum_sigma]
    simpa [Q, reindex, nsmul_eq_mul, charge, hi] using hzero i
  have h := balanced_chord_sum_angles hd hd1 (Finset.univ : Finset J)
    Q.a Q.b Q.M Q.angle Q.e Q.root
    (fun i hi h => Q.root_spec i hi (by obtain ⟨j, _, hj⟩ := h; exact ⟨j, hj⟩))
    (fun j _ => Q.positiveM j) (fun j _ => Q.coprime j) (fun j _ => Q.norm j)
    (fun j _ => Q.evenExponent j) (fun j _ => Q.factor j) (fun j _ => (Q.positiveAngle j).le)
    (fun j _ => Q.angle_le j) (fun j _ => Q.sine j) hc
  have hcard : Fintype.card J = ∑ j, m j := by
    dsimp [J]
    simp
  simpa only [hs, Finset.card_univ, hcard] using h

/-- An integer combination of chord charges is realized by repeating
each rotation or its conjugate. A nonzero combination gives a short norm. -/
theorem norm_of_integer_combination {ι : Type*} {d : ℕ} [Fintype ι]
    (P : ChordFamily ι d) (hd : Squarefree d) (c : ι → ℤ) (C : Fin 4 → ℤ)
    (hC : ∀ i, ∑ j, c j * P.charge j i = C i) (hnz : ∃ i, C i ≠ 0) :
    ∃ x y : ℕ, 0 < y ∧ x^2 + d*y^2 = (2 * ∏ i, denominatorPrime i ^ (C i).natAbs)^2 := by
  classical
  let J := Σ j : ι, Fin (c j).natAbs
  let Q := P.reindex (fun j : J => j.1)
  let orient (j : ι) : Bool := if c j < 0 then !(chordConjugate (P.angle j))
    else chordConjugate (P.angle j)
  have hc0 : C 0 = 0 := by simpa [charge] using (hC 0).symm
  have hc (i : Fin 4) (hi : i ≠ 0) :
      C i = ∑ j : J, orientedChordCharge (denominatorPrime i) (Q.root i)
        (Q.a j) (Q.b j) (Q.M j) (orient j.1) := by
    rw [Fintype.sum_sigma]
    rw [← hC i]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Q,
      reindex, Function.comp_apply, charge, if_neg hi]
    by_cases hneg : c j < 0
    · have hcast : ((c j).natAbs : ℤ) = -(c j) := by rw [Int.natCast_natAbs, abs_of_neg hneg]
      rw [hcast]
      simp only [orient, if_pos hneg, orientedChordCharge]
      cases chordConjugate (P.angle j) <;> simp
    · have hcast : ((c j).natAbs : ℤ) = c j := by
        rw [Int.natCast_natAbs, abs_of_nonneg (le_of_not_gt hneg)]
      rw [hcast]
      simp only [orient, if_neg hneg]
  obtain ⟨x, y, _, hy, hnorm, _, _⟩ := norm_of_oriented_charges hd (Finset.univ : Finset J)
    Q.a Q.b Q.M (fun j => orient j.1) Q.e Q.root
    (fun i hi h => Q.root_spec i hi (by obtain ⟨j, _, hj⟩ := h; exact ⟨j, hj⟩))
    (fun j _ => (Q.positiveM j).ne') (fun j _ => Q.coprime j)
    (fun j _ => Q.norm j) (fun j _ => Q.evenExponent j) (fun j _ => Q.factor j) C hc hc0
  refine ⟨x.natAbs, y.natAbs, Int.natAbs_pos.mpr (hy hnz), ?_⟩
  simpa only [Int.natAbs_add_of_nonneg (sq_nonneg x)
      (mul_nonneg (Int.natCast_nonneg d) (sq_nonneg y)), Int.natAbs_pow, Int.natAbs_mul,
      Int.natAbs_natCast, show (2 : ℤ).natAbs = 2 by decide]
    using congrArg Int.natAbs hnorm

end ChordFamily

end A398490

namespace A398490

/-- A finite support and its coefficients form a positive dependence that
has positive total gain. -/
def DenseRelation {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) : Prop :=
  (∀ i ∈ s, 0 < w i) ∧ (∀ c, ∑ i ∈ s, w i * v i c = 0) ∧
    0 < ∑ i ∈ s, w i * gain i

/-- A positive dependence of positive gain contains one whose support
cannot be reduced while retaining positive gain. -/
theorem exists_minimal_dense_relation {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : DenseRelation v gain s w) :
    ∃ t ⊆ s, ∃ u : ι → ℝ, DenseRelation v gain t u ∧
      ∀ l ⊂ t, ¬ ∃ z : ι → ℝ, DenseRelation v gain l z := by
  classical
  induction s using Finset.strongInduction generalizing w with
  | H s ih =>
    by_cases h : ∃ t ⊂ s, ∃ u : ι → ℝ, DenseRelation v gain t u
    · obtain ⟨t, ht, u, hu⟩ := h
      obtain ⟨l, hlt, z, hz, hmin⟩ := ih t ht u hu
      exact ⟨l, hlt.trans ht.le, z, hz, hmin⟩
    · exact ⟨s, Finset.Subset.refl _, w, hw, fun t ht hu => h ⟨t, ht, hu⟩⟩

/-- Moving along a balanced direction of nonnegative gain until a first
coefficient vanishes preserves the relation and its positive gain. -/
theorem shorten_dense_relation {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w z : ι → ℝ) (hw : DenseRelation v gain s w)
    (hz : ∀ c, ∑ i ∈ s, z i * v i c = 0)
    (hgain : 0 ≤ ∑ i ∈ s, z i * gain i)
    (hnegative : ∃ j ∈ s, z j < 0) :
    ∃ t ⊂ s, ∃ u : ι → ℝ, DenseRelation v gain t u := by
  classical
  let negative := s.filter (fun i => z i < 0)
  have hne : negative.Nonempty := by
    obtain ⟨j, hj, hn⟩ := hnegative
    exact ⟨j, Finset.mem_filter.mpr ⟨hj, hn⟩⟩
  obtain ⟨j, hj, hmin⟩ := Finset.exists_min_image negative (fun i => w i / (-z i)) hne
  have hj' := Finset.mem_filter.mp hj
  let step := w j / (-z j)
  have hstep : 0 < step := div_pos (hw.1 j hj'.1) (neg_pos.mpr hj'.2)
  let u : ι → ℝ := fun i => w i + step * z i
  have hu (i : ι) (hi : i ∈ s) : 0 ≤ u i := by
    by_cases hneg : z i < 0
    · have hle := hmin i (Finset.mem_filter.mpr ⟨hi, hneg⟩)
      have hs := (le_div_iff₀ (neg_pos.mpr hneg)).mp hle
      change step * (-z i) ≤ w i at hs
      change 0 ≤ w i + step * z i
      linarith
    · exact add_nonneg (hw.1 i hi).le (mul_nonneg hstep.le (le_of_not_gt hneg))
  have hjzero : u j = 0 := by
    have hne' : -z j ≠ 0 := (neg_pos.mpr hj'.2).ne'
    have he : step * (-z j) = w j := div_mul_cancel₀ _ hne'
    change w j + step * z j = 0
    linarith
  let t := s.filter (fun i => 0 < u i)
  have hts : t ⊂ s := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩
    intro h
    have hjt : j ∈ t := h.symm ▸ hj'.1
    exact (ne_of_gt (Finset.mem_filter.mp hjt).2) hjzero
  have hsum (f : ι → ℝ) :
      ∑ i ∈ t, u i * f i = (∑ i ∈ s, w i * f i) + step * (∑ i ∈ s, z i * f i) := by
    rw [Finset.sum_filter]
    calc
      _ = ∑ i ∈ s, u i * f i := by
        apply Finset.sum_congr rfl
        intro i hi
        by_cases hp : 0 < u i
        · rw [if_pos hp]
        · have hz' : u i = 0 := le_antisymm (le_of_not_gt hp) (hu i hi)
          simp [hz']
      _ = _ := by
        simp only [u, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]
  refine ⟨t, hts, u, fun i hi => (Finset.mem_filter.mp hi).2, fun c => ?_, ?_⟩
  · rw [hsum, hw.2.1 c, hz c]
    simp
  · rw [hsum]
    exact add_pos_of_pos_of_nonneg hw.2.2 (mul_nonneg hstep.le hgain)

private theorem negative_of_nonzero_zero_sum {ι : Type*} (s : Finset ι)
    (z : ι → ℝ) (hmass : ∑ i ∈ s, z i = 0) (hnz : ∃ i ∈ s, z i ≠ 0) :
    ∃ j ∈ s, z j < 0 := by
  by_contra! hn
  obtain ⟨i, hi, hne⟩ := hnz
  exact hne ((Finset.sum_eq_zero_iff_of_nonneg hn).mp hmass i hi)

/-- A minimal positive relation admits no nonzero balanced variation
that preserves its total mass. -/
theorem minimal_dense_relation_mass_unique {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : DenseRelation v gain s w)
    (hmin : ∀ t ⊂ s, ¬ ∃ u : ι → ℝ, DenseRelation v gain t u)
    (z : ι → ℝ) (hz : ∀ c, ∑ i ∈ s, z i * v i c = 0)
    (hmass : ∑ i ∈ s, z i = 0) : ∀ i ∈ s, z i = 0 := by
  by_contra! hne
  suffices hbad : ∃ t ⊂ s, ∃ u : ι → ℝ, DenseRelation v gain t u by
    obtain ⟨t, ht, hu⟩ := hbad
    exact hmin t ht hu
  by_cases hgain : 0 ≤ ∑ i ∈ s, z i * gain i
  · exact shorten_dense_relation v gain s w z hw hz hgain
      (negative_of_nonzero_zero_sum s z hmass hne)
  · have hm : ∑ i ∈ s, (-z i) = 0 := by simp [hmass]
    apply shorten_dense_relation v gain s w (fun i => -z i) hw
    · intro c
      simp only [neg_mul, Finset.sum_neg_distrib, hz c, neg_zero]
    · simp only [neg_mul, Finset.sum_neg_distrib, neg_nonneg]
      exact le_of_not_ge hgain
    · apply negative_of_nonzero_zero_sum s _ hm
      simpa only [neg_ne_zero] using hne

/-- Every balanced vector on a minimal dense support is a scalar
multiple of its positive coefficients. -/
theorem minimal_dense_relation_proportional {ι τ : Type*} (v : ι → τ → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : DenseRelation v gain s w)
    (hmin : ∀ t ⊂ s, ¬ ∃ u : ι → ℝ, DenseRelation v gain t u)
    (z : ι → ℝ) (hz : ∀ c, ∑ i ∈ s, z i * v i c = 0) :
    ∃ q : ℝ, ∀ i ∈ s, z i = q*w i := by
  have hnonempty : s.Nonempty := by
    by_contra! h
    have he := hw.2.2
    simp [h] at he
  have hmass : 0 < ∑ i ∈ s, w i := Finset.sum_pos hw.1 hnonempty
  let q := (∑ i ∈ s, z i) / (∑ i ∈ s, w i)
  let g := fun i => z i - q*w i
  have hg (c : τ) : ∑ i ∈ s, g i * v i c = 0 := by
    simp only [g, sub_mul, mul_assoc, Finset.sum_sub_distrib, ← Finset.mul_sum, hz c, hw.2.1 c,
      mul_zero, sub_zero]
  have hg0 : ∑ i ∈ s, g i = 0 := by
    simp only [g, Finset.sum_sub_distrib, ← Finset.mul_sum, q,
      div_mul_cancel₀ _ hmass.ne', sub_self]
  refine ⟨q, fun i hi => ?_⟩
  exact sub_eq_zero.mp (minimal_dense_relation_mass_unique v gain s w hw hmin g hg hg0 i hi)

/-- There are at most one more supported coefficients than ambient
coordinates in a minimal positive relation. -/
theorem minimal_dense_relation_card {ι : Type*} {n : ℕ}
    (v : ι → Fin n → ℝ) (gain : ι → ℝ) (s : Finset ι) (w : ι → ℝ)
    (hw : DenseRelation v gain s w)
    (hmin : ∀ t ⊂ s, ¬ ∃ u : ι → ℝ, DenseRelation v gain t u) :
    s.card ≤ n+1 := by
  classical
  let lifted : s → (Fin n → ℝ) × ℝ := fun i => (v i, 1)
  have hind : LinearIndependent ℝ lifted := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    let z : ι → ℝ := fun j => if h : j ∈ s then g ⟨j, h⟩ else 0
    have hz (j : s) : z j = g j := dif_pos j.property
    have hbalance (c : Fin n) : ∑ j ∈ s, z j * v j c = 0 := by
      rw [← Finset.sum_coe_sort s]
      let L : ((Fin n → ℝ) × ℝ) →+ ℝ :=
        { toFun := fun p => p.1 c, map_zero' := rfl, map_add' := fun _ _ => rfl }
      have hc := congrArg L hg
      rw [map_sum, map_zero] at hc
      simpa [L, lifted, hz, smul_eq_mul] using hc
    have hmass : ∑ j ∈ s, z j = 0 := by
      rw [← Finset.sum_coe_sort s]
      have hc := congrArg (AddMonoidHom.snd (Fin n → ℝ) ℝ) hg
      rw [map_sum, map_zero] at hc
      simpa [lifted, hz] using hc
    rw [← hz i]
    exact minimal_dense_relation_mass_unique v gain s w hw hmin z hbalance hmass i i.property
  simpa [Module.finrank_prod, Module.finrank_pi] using hind.fintype_card_le_finrank

end A398490

namespace A398490

def det3 (a b c : Fin 3 → ℤ) : ℤ :=
  a 0 * (b 1 * c 2 - b 2 * c 1) -
    a 1 * (b 0 * c 2 - b 2 * c 0) +
    a 2 * (b 0 * c 1 - b 1 * c 0)

def signedMinors (v : Fin 4 → Fin 3 → ℤ) : Fin 4 → ℤ :=
  ![det3 (v 1) (v 2) (v 3), -det3 (v 0) (v 2) (v 3),
    det3 (v 0) (v 1) (v 3), -det3 (v 0) (v 1) (v 2)]

theorem signed_minors_balance (v : Fin 4 → Fin 3 → ℤ) (c : Fin 3) :
    ∑ j, signedMinors v j * v j c = 0 := by
  fin_cases c <;> simp [Fin.sum_univ_succ, signedMinors, det3] <;> ring

def circuitDivisor (v : Fin 4 → Fin 3 → ℤ) : ℕ :=
  ((signedMinors v 0).natAbs.gcd (signedMinors v 1).natAbs).gcd
    ((signedMinors v 2).natAbs.gcd (signedMinors v 3).natAbs)

def primitiveCircuitWeight (v : Fin 4 → Fin 3 → ℤ) (j : Fin 4) : ℕ :=
  (signedMinors v j).natAbs / circuitDivisor v

theorem circuitDivisor_dvd (v : Fin 4 → Fin 3 → ℤ) (j : Fin 4) :
    circuitDivisor v ∣ (signedMinors v j).natAbs := by
  unfold circuitDivisor
  fin_cases j
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_left _ _).trans (Nat.gcd_dvd_right _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  · exact (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)

/-- The absolute maximal minors divided by their gcd give the primitive
positive dependence, preserving the original gain inequality. -/
theorem dense_relation_of_primitive_minors (v : Fin 4 → Fin 3 → ℤ) (gain w : Fin 4 → ℝ)
    (hw : DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w)
    (hmin : ∀ t ⊂ (Finset.univ : Finset (Fin 4)), ¬
      ∃ w' : Fin 4 → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain t w')
    (hnz : ∃ j, signedMinors v j ≠ 0) :
    DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ
      (fun j => (primitiveCircuitWeight v j : ℝ)) := by
  obtain ⟨q, hq⟩ := minimal_dense_relation_proportional (fun j c => (v j c : ℝ))
    gain Finset.univ w hw hmin (fun j => (signedMinors v j : ℝ))
    (fun c => by exact_mod_cast signed_minors_balance v c)
  have hq0 : q ≠ 0 := by
    obtain ⟨j, hj⟩ := hnz
    intro he
    have he' := hq j (Finset.mem_univ j)
    rw [he, zero_mul] at he'
    exact hj (by exact_mod_cast he')
  have hg0 : circuitDivisor v ≠ 0 := by
    obtain ⟨j, hj⟩ := hnz
    intro he
    have h := circuitDivisor_dvd v j
    rw [he, zero_dvd_iff, Int.natAbs_eq_zero] at h
    exact hj h
  have hg : 0 < (circuitDivisor v : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hg0
  let scale := |q| / (circuitDivisor v : ℝ)
  have hs : 0 < scale := div_pos (abs_pos.mpr hq0) hg
  have hweight (j : Fin 4) (hj : j ∈ (Finset.univ : Finset (Fin 4))) :
      (primitiveCircuitWeight v j : ℝ) = scale * w j := by
    have hdiv := Nat.div_mul_cancel (circuitDivisor_dvd v j)
    have hc : (primitiveCircuitWeight v j : ℝ) * (circuitDivisor v : ℝ) =
        ((signedMinors v j).natAbs : ℝ) := by exact_mod_cast hdiv
    have habs : ((signedMinors v j).natAbs : ℝ) = |(signedMinors v j : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    have he := hc.trans habs
    rw [hq j hj, abs_mul, abs_of_pos (hw.1 j hj)] at he
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hg.ne').mpr he
  refine ⟨fun j hj => by dsimp only; rw [hweight j hj]; exact mul_pos hs (hw.1 j hj), ?_, ?_⟩
  · intro c
    rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x * v j c) (hweight j hj))]
    simp only [mul_assoc, ← Finset.mul_sum, hw.2.1 c, mul_zero]
  · rw [Finset.sum_congr rfl (fun j hj => congrArg (fun x : ℝ => x * gain j) (hweight j hj))]
    simp only [mul_assoc, ← Finset.mul_sum]
    exact mul_pos hs hw.2.2

private theorem det_smul_mem {S : Submodule ℤ (Fin 3 → ℤ)}
    {a b c : Fin 3 → ℤ} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (x : Fin 3 → ℤ) :
    det3 a b c • x ∈ S := by
  have h : det3 a b c • x = det3 x b c • a + det3 a x c • b + det3 a b x • c := by
    ext i
    fin_cases i <;> simp [Pi.smul_apply, det3] <;> ring
  rw [h]
  exact S.add_mem (S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)) (S.smul_mem _ hc)

private theorem gcd_smul_mem {S : Submodule ℤ (Fin 3 → ℤ)} {a b : ℤ} {x : Fin 3 → ℤ}
    (ha : a • x ∈ S) (hb : b • x ∈ S) : (a.gcd b : ℤ) • x ∈ S := by
  rw [Int.gcd_eq_gcd_ab, add_smul, mul_comm a, mul_comm b, mul_smul, mul_smul]
  exact S.add_mem (S.smul_mem _ ha) (S.smul_mem _ hb)

/-- The gcd of the maximal minors times any integer vector belongs to
the integer span of the circuit vectors. -/
theorem circuit_divisor_smul_mem_span (v : Fin 4 → Fin 3 → ℤ) (x : Fin 3 → ℤ) :
    (circuitDivisor v : ℤ) • x ∈ Submodule.span ℤ (Set.range v) := by
  let S := Submodule.span ℤ (Set.range v)
  have hv (j : Fin 4) : v j ∈ S := Submodule.subset_span (Set.mem_range_self j)
  have h (j : Fin 4) : signedMinors v j • x ∈ S := by
    fin_cases j
    · exact det_smul_mem (hv 1) (hv 2) (hv 3) x
    · change (-det3 (v 0) (v 2) (v 3)) • x ∈ S
      rw [neg_smul]
      exact S.neg_mem (det_smul_mem (hv 0) (hv 2) (hv 3) x)
    · exact det_smul_mem (hv 0) (hv 1) (hv 3) x
    · change (-det3 (v 0) (v 1) (v 2)) • x ∈ S
      rw [neg_smul]
      exact S.neg_mem (det_smul_mem (hv 0) (hv 1) (hv 2) x)
  exact gcd_smul_mem (gcd_smul_mem (h 0) (h 1)) (gcd_smul_mem (h 2) (h 3))

end A398490

namespace A398490

def chargeLimit : Fin 3 → ℤ := ![3, 3, 2]

private def corner (s : Fin 3 → Bool) (i : Fin 3) : ℤ :=
  if s i then chargeLimit i else -chargeLimit i

private theorem det_corner_left (a b c : Fin 3 → ℤ)
    (ha : ∀ i, |a i| ≤ chargeLimit i) :
    ∃ s : Fin 3 → Bool, |det3 a b c| ≤ |det3 (corner s) b c| := by
  let k : Fin 3 → ℤ := ![b 1*c 2-b 2*c 1, -(b 0*c 2-b 2*c 0), b 0*c 1-b 1*c 0]
  let s : Fin 3 → Bool := fun i => decide (0 ≤ k i)
  have he (x : Fin 3 → ℤ) : det3 x b c = x 0*k 0 + x 1*k 1 + x 2*k 2 := by
    simp [det3, k]
    ring
  have hs (i : Fin 3) : corner s i * k i = chargeLimit i * |k i| := by
    by_cases h : 0 ≤ k i
    · simp [corner, s, h, abs_of_nonneg h]
    · simp [corner, s, h, abs_of_neg (lt_of_not_ge h)]
  have hcoef (i : Fin 3) : |a i*k i| ≤ corner s i*k i := by
    rw [abs_mul, hs]
    exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)
  refine ⟨s, ?_⟩
  calc
    |det3 a b c| ≤ |a 0*k 0| + |a 1*k 1| + |a 2*k 2| := by
      rw [he a]
      exact (abs_add_le (a 0*k 0 + a 1*k 1) (a 2*k 2)).trans
        (add_le_add (abs_add_le (a 0*k 0) (a 1*k 1)) le_rfl)
    _ ≤ corner s 0*k 0 + corner s 1*k 1 + corner s 2*k 2 :=
      add_le_add (add_le_add (hcoef 0) (hcoef 1)) (hcoef 2)
    _ ≤ |det3 (corner s) b c| := by rw [← he (corner s)]; exact le_abs_self _

private theorem det_rotate (a b c : Fin 3 → ℤ) : det3 a b c = det3 b c a := by
  unfold det3
  ring

private theorem corner_max :
    ∀ a b c : Fin 3 → Bool, |det3 (corner a) (corner b) (corner c)| ≤ 72 := by
  decide +kernel

/-- The largest absolute minor in the charge box is 72. The determinant
is linear in each column, so its absolute maximum is attained at corners. -/
theorem charge_det_le (a b c : Fin 3 → ℤ)
    (ha : ∀ i, |a i| ≤ chargeLimit i) (hb : ∀ i, |b i| ≤ chargeLimit i)
    (hc : ∀ i, |c i| ≤ chargeLimit i) : |det3 a b c| ≤ 72 := by
  obtain ⟨a', ha'⟩ := det_corner_left a b c ha
  obtain ⟨b', hb'⟩ := det_corner_left b c (corner a') hb
  obtain ⟨c', hc'⟩ := det_corner_left c (corner a') (corner b') hc
  calc
    _ ≤ |det3 (corner a') b c| := ha'
    _ = |det3 b c (corner a')| := by rw [det_rotate (corner a') b c]
    _ ≤ |det3 (corner b') c (corner a')| := hb'
    _ = |det3 c (corner a') (corner b')| := by rw [det_rotate (corner b') c (corner a')]
    _ ≤ |det3 (corner c') (corner a') (corner b')| := hc'
    _ ≤ 72 := corner_max c' a' b'

/-- The circuit index times the primitive length is the sum of the
absolute maximal minors, hence is at most 288. -/
theorem circuit_scaled_length_le (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i) :
    circuitDivisor v * (∑ j, primitiveCircuitWeight v j) ≤ 288 := by
  have hminor (j : Fin 4) : (signedMinors v j).natAbs ≤ 72 := by
    have h : |signedMinors v j| ≤ 72 := by
      fin_cases j <;> simp [signedMinors, charge_det_le, hv]
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ _ : Fin 4, (72 : ℕ) := by
      apply Finset.sum_le_sum
      intro j _
      rw [primitiveCircuitWeight, Nat.mul_comm, Nat.div_mul_cancel (circuitDivisor_dvd v j)]
      exact hminor j
    _ = 288 := by decide

/-- A four-column circuit of length at least 77 has index at most three. -/
theorem circuit_divisor_le_three (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i)
    (hlen : 77 ≤ ∑ j, primitiveCircuitWeight v j) : circuitDivisor v ≤ 3 := by
  have h := (Nat.mul_le_mul_left (circuitDivisor v) hlen).trans (circuit_scaled_length_le v hv)
  omega

end A398490

namespace A398490

def chargeVolume (v : Fin 4 → Fin 3 → ℤ) : ℤ := ∑ j, signedMinors v j

private theorem volume_difference (v : Fin 4 → Fin 3 → ℤ) :
    chargeVolume v = det3 (v 1-v 0) (v 2-v 0) (v 3-v 0) := by
  simp [chargeVolume, Fin.sum_univ_succ, signedMinors, det3]
  ring

private theorem even_det_of_even_row (a b c : Fin 3 → ℤ) (i : Fin 3)
    (ha : 2 ∣ a i) (hb : 2 ∣ b i) (hc : 2 ∣ c i) : 2 ∣ det3 a b c := by
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨z, hz⟩ := hc
  fin_cases i
  · change a 0 = 2*x at hx
    change b 0 = 2*y at hy
    change c 0 = 2*z at hz
    rw [det3, hx, hy, hz]
    ring_nf
    omega
  · change a 1 = 2*x at hx
    change b 1 = 2*y at hy
    change c 1 = 2*z at hz
    rw [det3, hx, hy, hz]
    ring_nf
    omega
  · change a 2 = 2*x at hx
    change b 2 = 2*y at hy
    change c 2 = 2*z at hz
    rw [det3, hx, hy, hz]
    ring_nf
    omega

private theorem row_square_bound (v : Fin 4 → Fin 3 → ℤ) (i : Fin 3)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i) (hodd : ¬ 2 ∣ chargeVolume v) :
    ∑ j, (v j i)^2 ≤ 3*(chargeLimit i)^2 + (chargeLimit i-1)^2 := by
  have hsmall : ∃ j, |v j i| ≤ chargeLimit i-1 := by
    by_contra! h
    have he j : |v j i| = chargeLimit i := le_antisymm (hv j i) (by have := h j; omega)
    have hpar j : v j i % 2 = chargeLimit i % 2 := by
      have hj := he j
      by_cases hj' : 0 ≤ v j i
      · rw [abs_of_nonneg hj'] at hj
        rw [hj]
      · rw [abs_of_neg (lt_of_not_ge hj')] at hj
        omega
    have hdiff j : 2 ∣ v j i - v 0 i := by
      have h := hpar j
      have h₀ := hpar 0
      omega
    apply hodd
    rw [volume_difference]
    exact even_det_of_even_row _ _ _ i (hdiff 1) (hdiff 2) (hdiff 3)
  obtain ⟨j, hj⟩ := hsmall
  have hs : (v j i)^2 ≤ (chargeLimit i-1)^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hj 2
  have hrest : (∑ l ∈ (Finset.univ : Finset (Fin 4)).erase j, (v l i)^2) ≤ 3*(chargeLimit i)^2 := by
    calc
      _ ≤ ∑ _ ∈ (Finset.univ : Finset (Fin 4)).erase j, (chargeLimit i)^2 := by
        apply Finset.sum_le_sum
        intro l _
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hv l i) 2
      _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ j)]
  have hsum := Finset.sum_erase_add Finset.univ (fun j => (v j i)^2) (Finset.mem_univ j)
  rw [← hsum]
  exact add_le_add hrest hs

private def rowSquare (x : Fin 4 → ℤ) : ℤ := ∑ j, (x j)^2

private def firstMinors (x : Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![x 1-x 0, x 2-x 0, x 3-x 0, x 2-x 1, x 3-x 1, x 3-x 2]

private def complementaryMinors (y z : Fin 4 → ℤ) : Fin 6 → ℤ :=
  ![y 2*z 3-y 3*z 2, -(y 1*z 3-y 3*z 1), y 1*z 2-y 2*z 1,
    y 0*z 3-y 3*z 0, -(y 0*z 2-y 2*z 0), y 0*z 1-y 1*z 0]

private theorem chargeVolume_sq_le (v : Fin 4 → Fin 3 → ℤ) :
    (chargeVolume v)^2 ≤ 4 * rowSquare (fun j => v j 0) *
      rowSquare (fun j => v j 1) * rowSquare (fun j => v j 2) := by
  let x : Fin 4 → ℤ := fun j => v j 0
  let y : Fin 4 → ℤ := fun j => v j 1
  let z : Fin 4 → ℤ := fun j => v j 2
  let A := firstMinors x
  let B := complementaryMinors y z
  have hv : chargeVolume v = ∑ j, A j * B j := by
    simp [chargeVolume, Fin.sum_univ_succ, signedMinors, det3,
      A, B, x, y, z, firstMinors, complementaryMinors]
    ring
  have hA : ∑ j, (A j)^2 ≤ 4 * rowSquare x := by
    have he : ∑ j, (A j)^2 = 4 * rowSquare x - (∑ j, x j)^2 := by
      simp [A, firstMinors, rowSquare, Fin.sum_univ_succ]
      ring
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  have hB : ∑ j, (B j)^2 ≤ rowSquare y * rowSquare z := by
    have he : ∑ j, (B j)^2 = rowSquare y * rowSquare z - (∑ j, y j*z j)^2 := by
      simp [B, complementaryMinors, rowSquare, Fin.sum_univ_succ]
      ring
    rw [he]
    exact sub_le_self _ (sq_nonneg _)
  rw [hv]
  calc
    _ ≤ (∑ j, (A j)^2) * (∑ j, (B j)^2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ A B
    _ ≤ (4 * rowSquare x) * (rowSquare y * rowSquare z) :=
      mul_le_mul hA hB (Finset.sum_nonneg (fun j _ => sq_nonneg (B j))) (by unfold rowSquare; positivity)
    _ = _ := by ring

/-- An odd signed minor sum is strictly smaller than the threshold for
an index-three circuit of odd length at least 77. -/
theorem odd_charge_volume_lt (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i) (hodd : ¬ 2 ∣ chargeVolume v) :
    |chargeVolume v| < 231 := by
  have h₀ : rowSquare (fun j => v j 0) ≤ 31 := by
    simpa [chargeLimit, rowSquare] using row_square_bound v 0 hv hodd
  have h₁ : rowSquare (fun j => v j 1) ≤ 31 := by
    simpa [chargeLimit, rowSquare] using row_square_bound v 1 hv hodd
  have h₂ : rowSquare (fun j => v j 2) ≤ 13 := by
    simpa [chargeLimit, rowSquare] using row_square_bound v 2 hv hodd
  have hbound : (chargeVolume v)^2 ≤ 4*31*31*13 := by
    refine (chargeVolume_sq_le v).trans ?_
    gcongr <;> unfold rowSquare <;> positivity
  rw [← sq_abs] at hbound
  by_contra! h
  have hs := pow_le_pow_left₀ (by decide : (0 : ℤ) ≤ 231) h 2
  norm_num at hbound hs
  omega

/-- Every positive full-rank circuit that meets the odd or even length
threshold has index one or two. -/
theorem competing_circuit_small_index (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i)
    (hsign : (∀ j, 0 ≤ signedMinors v j) ∨ (∀ j, signedMinors v j ≤ 0))
    (hcompete : let m := ∑ j, primitiveCircuitWeight v j
      (77 ≤ m ∧ m % 2 = 1) ∨ 154 ≤ m) :
    circuitDivisor v = 1 ∨ circuitDivisor v = 2 := by
  let m := ∑ j, primitiveCircuitWeight v j
  change (77 ≤ m ∧ m % 2 = 1) ∨ 154 ≤ m at hcompete
  have hm : 77 ≤ m := by omega
  have hle := circuit_divisor_le_three v hv hm
  have hne : circuitDivisor v ≠ 0 := by
    intro h
    have hzero (j : Fin 4) : primitiveCircuitWeight v j = 0 := by
      simp [primitiveCircuitWeight, h]
    simp [m, hzero] at hm
  suffices hn3 : circuitDivisor v ≠ 3 by omega
  intro h3
  rcases hcompete with hodd | heven
  · have hmass : |chargeVolume v| = (circuitDivisor v : ℤ) * (m : ℤ) := by
      have hterm (j : Fin 4) : |signedMinors v j| =
          (circuitDivisor v : ℤ) * (primitiveCircuitWeight v j : ℤ) := by
        rw [← Int.natCast_natAbs]
        exact_mod_cast (Nat.div_mul_cancel (circuitDivisor_dvd v j)).symm.trans (Nat.mul_comm _ _)
      have habs : |chargeVolume v| = ∑ j, |signedMinors v j| := by
        rcases hsign with h | h
        · rw [chargeVolume, abs_of_nonneg (Finset.sum_nonneg (fun j _ => h j))]
          exact Finset.sum_congr rfl (fun j _ => (abs_of_nonneg (h j)).symm)
        · rw [chargeVolume, abs_of_nonpos (Finset.sum_nonpos (fun j _ => h j)),
            ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl (fun j _ => (abs_of_nonpos (h j)).symm)
      rw [habs]
      simp only [hterm, ← Finset.mul_sum, m, Nat.cast_sum]
    rw [h3] at hmass
    have hParity : ¬ 2 ∣ chargeVolume v := by
      intro he
      have he' : (2 : ℤ) ∣ |chargeVolume v| := by
        by_cases h : 0 ≤ chargeVolume v
        · simpa only [abs_of_nonneg h] using he
        · simpa only [abs_of_neg (lt_of_not_ge h), dvd_neg] using he
      omega
    have hshort := odd_charge_volume_lt v hv hParity
    omega
  · have h := circuit_scaled_length_le v hv
    change circuitDivisor v * m ≤ 288 at h
    rw [h3] at h
    omega

end A398490

namespace A398490

private def augmented (v : Fin 4 → Fin 3 → ℤ) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => Fin.cases 1 (fun c => (v j c : ℝ)) i

private theorem augmented_det (v : Fin 4 → Fin 3 → ℤ) :
    (augmented v).det = (chargeVolume v : ℝ) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, augmented, Fin.cases_zero,
    Fin.cases_succ, Fin.sum_univ_succ, Fin.sum_univ_zero, Fin.val_zero, Fin.val_succ,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Fin.zero_succAbove, Fin.succ_succAbove_zero, Fin.succ_succAbove_one]
  simp only [chargeVolume, signedMinors, det3, Fin.sum_univ_succ, Fin.sum_univ_zero]
  push_cast
  simp [Fin.succAbove]
  simp only [show ∀ f : Fin 3 → ℝ, Fin.cases 1 f (1 : Fin 4) = f 0 from fun _ => rfl,
    show ∀ f : Fin 3 → ℝ, Fin.cases 1 f (2 : Fin 4) = f 1 from fun _ => rfl]
  ring

/-- Four terms in a minimal dense relation have a nonzero maximal minor. -/
theorem minimal_four_has_minor (v : Fin 4 → Fin 3 → ℤ) (gain w : Fin 4 → ℝ)
    (hw : DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w)
    (hmin : ∀ t ⊂ (Finset.univ : Finset (Fin 4)), ¬
      ∃ w' : Fin 4 → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain t w') :
    ∃ j, signedMinors v j ≠ 0 := by
  have hind : LinearIndependent ℝ (augmented v).col := by
    rw [Fintype.linearIndependent_iff]
    intro z hz
    have atrow (i : Fin 4) : ∑ j, z j * augmented v i j = 0 := by
      have h := congrFun hz i
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, Pi.zero_apply] using h
    have hmass : ∑ j, z j = 0 := by simpa [augmented] using atrow 0
    have hbalance (i : Fin 3) : ∑ j, z j * (v j i : ℝ) = 0 := by
      simpa [augmented] using atrow i.succ
    exact fun j => minimal_dense_relation_mass_unique (fun j c => (v j c : ℝ))
      gain Finset.univ w hw hmin z hbalance hmass j (Finset.mem_univ j)
  have hu : IsUnit (augmented v) :=
    Matrix.mulVec_injective_iff_isUnit.mp (Matrix.mulVec_injective_iff.mpr hind)
  have hd := (hu.map Matrix.detMonoidHom).ne_zero
  change (augmented v).det ≠ 0 at hd
  rw [augmented_det] at hd
  by_contra! h
  exact hd (by simp [chargeVolume, h])

/-- The maximal minors of a positive minimal relation have one sign. -/
theorem minimal_four_minor_sign (v : Fin 4 → Fin 3 → ℤ) (gain w : Fin 4 → ℝ)
    (hw : DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w)
    (hmin : ∀ t ⊂ (Finset.univ : Finset (Fin 4)), ¬
      ∃ w' : Fin 4 → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain t w') :
    (∀ j, 0 ≤ signedMinors v j) ∨ (∀ j, signedMinors v j ≤ 0) := by
  obtain ⟨q, hq⟩ := minimal_dense_relation_proportional (fun j c => (v j c : ℝ))
    gain Finset.univ w hw hmin (fun j => (signedMinors v j : ℝ))
    (fun c => by exact_mod_cast signed_minors_balance v c)
  rcases le_total 0 q with h | h
  · left
    intro j
    have hj := Finset.mem_univ j
    exact_mod_cast (hq j hj ▸ mul_nonneg h (hw.1 j hj).le : _)
  · right
    intro j
    have hj := Finset.mem_univ j
    exact_mod_cast (hq j hj ▸ mul_nonpos_of_nonpos_of_nonneg h (hw.1 j hj).le : _)

/-- A competing four-chord circuit generates a short vector supported
on the first prime, with its first coordinate either one or two. -/
theorem competing_circuit_short_vector (v : Fin 4 → Fin 3 → ℤ)
    (hv : ∀ j i, |v j i| ≤ chargeLimit i)
    (hsign : (∀ j, 0 ≤ signedMinors v j) ∨ (∀ j, signedMinors v j ≤ 0))
    (hcompete : let m := ∑ j, primitiveCircuitWeight v j
      (77 ≤ m ∧ m % 2 = 1) ∨ 154 ≤ m) :
    ∃ (c : Fin 4 → ℤ) (e : ℕ), (e = 1 ∨ e = 2) ∧
      ∀ i, ∑ j, c j * v j i = if i = 0 then (e : ℤ) else 0 := by
  let e₀ : Fin 3 → ℤ := fun i => if i = 0 then 1 else 0
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (circuit_divisor_smul_mem_span v e₀)
  refine ⟨c, circuitDivisor v, competing_circuit_small_index v hv hsign hcompete, fun i => ?_⟩
  have hi := congrFun hc i
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.intCast_apply, Int.cast_id, e₀, mul_ite, mul_one, mul_zero]
    using hi

end A398490

namespace A398490

private def IntDenseRelation {n : ℕ} (v : Fin n → Fin 3 → ℤ) (gain w : Fin n → ℝ) : Prop :=
  DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w

private def MinimalSupport {n : ℕ} (v : Fin n → Fin 3 → ℤ) (gain : Fin n → ℝ) : Prop :=
  ∀ s ⊂ (Finset.univ : Finset (Fin n)), ¬
    ∃ w : Fin n → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain s w

private theorem abs_coefficients {n : ℕ} (v : Fin n → Fin 3 → ℤ) (gain w : Fin n → ℝ)
    (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain)
    (z : Fin n → ℤ) (hz : ∀ c, ∑ j, z j * v j c = 0) (hne : ∃ j, z j ≠ 0) :
    IntDenseRelation v gain (fun j => ((z j).natAbs : ℝ)) := by
  obtain ⟨q, hq⟩ := minimal_dense_relation_proportional (fun j c => (v j c : ℝ))
    gain Finset.univ w hw hm (fun j => (z j : ℝ)) (fun c => by exact_mod_cast hz c)
  have hq0 : q ≠ 0 := by
    obtain ⟨j, hj⟩ := hne
    intro h
    have he := hq j (Finset.mem_univ j)
    rw [h, zero_mul] at he
    exact hj (by exact_mod_cast he)
  have hweight (j : Fin n) : ((z j).natAbs : ℝ) = |q| * w j := by
    rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs, hq j (Finset.mem_univ j),
      abs_mul, abs_of_pos (hw.1 j (Finset.mem_univ j))]
  have hqpos := abs_pos.mpr hq0
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · dsimp only
    rw [hweight]
    exact mul_pos hqpos (hw.1 j hj)
  · intro c
    simp only [hweight, mul_assoc, ← Finset.mul_sum, hw.2.1 c, mul_zero]
  · simp only [hweight, mul_assoc, ← Finset.mul_sum]
    exact mul_pos hqpos hw.2.2

private theorem first_two_differ {n : ℕ} (v : Fin (n+2) → Fin 3 → ℤ)
    (gain w : Fin (n+2) → ℝ) (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain) :
    ∃ c, v 0 c ≠ v 1 c := by
  classical
  by_contra! h
  let z : Fin (n+2) → ℝ := fun j => if j = 0 then 1 else if j = 1 then -1 else 0
  have hbal (c : Fin 3) : ∑ j, z j * (v j c : ℝ) = 0 := by
    have hterm (j : Fin (n+2)) : z j * (v j c : ℝ) =
        (if j = 0 then (v 0 c : ℝ) else 0) + (if j = 1 then -(v 1 c : ℝ) else 0) := by
      by_cases h0 : j = 0
      · subst j
        simp [z]
      · by_cases h1 : j = 1
        · subst j
          simp [z]
        · simp [z, h0, h1]
    simp [hterm, Finset.sum_add_distrib, h c]
  have hmass : ∑ j, z j = 0 := by
    have hterm (j : Fin (n+2)) : z j =
        (if j = 0 then (1 : ℝ) else 0) + (if j = 1 then -1 else 0) := by
      by_cases h0 : j = 0
      · subst j
        simp [z]
      · simp [z, h0]
    simp [hterm, Finset.sum_add_distrib]
  have he := minimal_dense_relation_mass_unique (fun j c => (v j c : ℝ)) gain
    Finset.univ w hw hm z hbal hmass 0 (Finset.mem_univ 0)
  simp [z] at he

private theorem singleton_weights (v : Fin 1 → Fin 3 → ℤ) (gain w : Fin 1 → ℝ)
    (hw : IntDenseRelation v gain w) :
    IntDenseRelation v gain (fun _ => 1) := by
  have hp := hw.1 0 (Finset.mem_univ 0)
  refine ⟨fun _ _ => zero_lt_one, ?_, ?_⟩
  · intro c
    have hc := hw.2.1 c
    simp only [Fin.sum_univ_one] at hc ⊢
    exact (mul_eq_zero.mp hc).resolve_left hp.ne' |> fun h => by simp [h]
  · have hc := hw.2.2
    simp only [Fin.sum_univ_one] at hc ⊢
    simpa using pos_of_mul_pos_right hc hp.le

private theorem pair_weights (v : Fin 2 → Fin 3 → ℤ) (gain w : Fin 2 → ℝ)
    (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain) (hv : ∀ j c, |v j c| ≤ 3) :
    ∃ m : Fin 2 → ℕ, IntDenseRelation v gain (fun j => (m j : ℝ)) ∧ ∀ j, m j ≤ 3 := by
  obtain ⟨r, hr⟩ := first_two_differ v gain w hw hm
  let z : Fin 2 → ℤ := ![v 1 r, -v 0 r]
  have hbalance (c : Fin 3) : ∑ j, z j * v j c = 0 := by
    have h₀ := hw.2.1 r
    have h₁ := hw.2.1 c
    simp only [Fin.sum_univ_two] at h₀ h₁
    have h : (w 0 : ℝ) * ((v 1 r : ℝ) * v 0 c - (v 0 r : ℝ) * v 1 c) = 0 := by
      linear_combination (v 1 r : ℝ)*h₁ - (v 1 c : ℝ)*h₀
    have h' := (mul_eq_zero.mp h).resolve_left (hw.1 0 (Finset.mem_univ 0)).ne'
    simp [Fin.sum_univ_two, z]
    exact_mod_cast h'
  have hnz : ∃ j, z j ≠ 0 := by
    by_contra! h
    have h₀ := h 0
    have h₁ := h 1
    simp [z] at h₀ h₁
    exact hr (h₁.trans h₀.symm)
  refine ⟨fun j => (z j).natAbs, abs_coefficients v gain w hw hm z hbalance hnz, ?_⟩
  intro j
  have h (i : Fin 2) : (v i r).natAbs ≤ 3 := by
    have hi := hv i r
    rw [← Int.natCast_natAbs] at hi
    exact_mod_cast hi
  fin_cases j <;> simp [z, h]

private def cross (x y : Fin 3 → ℤ) : Fin 3 → ℤ :=
  ![x 1*y 2-x 2*y 1, x 2*y 0-x 0*y 2, x 0*y 1-x 1*y 0]

private theorem triple_cross_ne_zero (v : Fin 3 → Fin 3 → ℤ) (gain w : Fin 3 → ℝ)
    (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain) :
    ∃ r c j : Fin 3, cross (fun i => v i r) (fun i => v i c) j ≠ 0 := by
  obtain ⟨r, hr⟩ := first_two_differ v gain w hw hm
  by_contra! h
  let z : Fin 3 → ℝ := fun j => (cross (fun i => v i r) (fun _ => 1) j : ℝ)
  have hmass : ∑ j, z j = 0 := by
    simp [Fin.sum_univ_three, z, cross]
  have hbal (c : Fin 3) : ∑ j, z j * (v j c : ℝ) = 0 := by
    have h0 : (cross (fun i => v i r) (fun i => v i c) 0 : ℝ) = 0 := by exact_mod_cast h r c 0
    have h1 : (cross (fun i => v i r) (fun i => v i c) 1 : ℝ) = 0 := by exact_mod_cast h r c 1
    have h2 : (cross (fun i => v i r) (fun i => v i c) 2 : ℝ) = 0 := by exact_mod_cast h r c 2
    simp [z, cross, Fin.sum_univ_three] at h0 h1 h2 ⊢
    linear_combination -h0-h1-h2
  have he := minimal_dense_relation_mass_unique (fun j c => (v j c : ℝ)) gain Finset.univ w
    hw hm z hbal hmass 2 (Finset.mem_univ 2)
  apply hr
  have he' : (v 0 r : ℝ) - (v 1 r : ℝ) = 0 := by simpa [z, cross] using he
  exact_mod_cast sub_eq_zero.mp he'

private theorem triple_weights (v : Fin 3 → Fin 3 → ℤ) (gain w : Fin 3 → ℝ)
    (hw : IntDenseRelation v gain w) (hm : MinimalSupport v gain) (hv : ∀ j c, |v j c| ≤ 3) :
    ∃ m : Fin 3 → ℕ, IntDenseRelation v gain (fun j => (m j : ℝ)) ∧ ∀ j, m j ≤ 18 := by
  obtain ⟨r, s, i, hi⟩ := triple_cross_ne_zero v gain w hw hm
  let z := cross (fun j => v j r) (fun j => v j s)
  have hbal (c : Fin 3) : ∑ j, z j * v j c = 0 := by
    let x : Fin 3 → ℝ := fun j => v j r
    let y : Fin 3 → ℝ := fun j => v j s
    let t : Fin 3 → ℝ := fun j => v j c
    have hrow (i : Fin 3) :
        w 0 * (v 0 i : ℝ) + w 1 * (v 1 i : ℝ) + w 2 * (v 2 i : ℝ) = 0 := by
      simpa only [Fin.sum_univ_three] using hw.2.1 i
    have hx : w 0*x 0 + w 1*x 1 + w 2*x 2 = 0 := hrow r
    have hy : w 0*y 0 + w 1*y 1 + w 2*y 2 = 0 := hrow s
    have ht : w 0*t 0 + w 1*t 1 + w 2*t 2 = 0 := hrow c
    have h : w 2 * ((x 1*y 2-x 2*y 1)*t 0 + (x 2*y 0-x 0*y 2)*t 1 +
        (x 0*y 1-x 1*y 0)*t 2) = 0 := by
      linear_combination (y 0*t 1-y 1*t 0)*hx + (t 0*x 1-t 1*x 0)*hy +
        (x 0*y 1-x 1*y 0)*ht
    have hd := (mul_eq_zero.mp h).resolve_left (hw.1 2 (Finset.mem_univ 2)).ne'
    have he : ((∑ j, z j * v j c : ℤ) : ℝ) = 0 := by
      push_cast
      simpa [Fin.sum_univ_three, z, cross, x, y, t] using hd
    exact_mod_cast he
  refine ⟨fun j => (z j).natAbs, abs_coefficients v gain w hw hm z hbal ⟨i, hi⟩, ?_⟩
  have hterm (a b c d : Fin 3) :
      |v a r * v b s - v c r * v d s| ≤ 18 := by
    have hp (i j : Fin 3) : |v i r * v j s| ≤ 9 := by
      rw [abs_mul]
      exact mul_le_mul (hv i r) (hv j s) (abs_nonneg _) (by decide)
    have h := abs_add_le (v a r * v b s) (-(v c r * v d s))
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (add_le_add (hp _ _) (hp _ _))
  intro j
  have h : |z j| ≤ 18 := by
    fin_cases j
    · exact hterm 1 2 2 1
    · exact hterm 2 0 0 2
    · exact hterm 0 1 1 0
  rw [← Int.natCast_natAbs] at h
  exact_mod_cast h

/-- A minimal dense support of at most three chords has positive integer
weights with total at most 54, or at most six for a pair. -/
theorem small_circuit_weights {n : ℕ} (v : Fin n → Fin 3 → ℤ) (gain w : Fin n → ℝ)
    (hw : DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ w)
    (hm : ∀ s ⊂ (Finset.univ : Finset (Fin n)), ¬
      ∃ w' : Fin n → ℝ, DenseRelation (fun j c => (v j c : ℝ)) gain s w')
    (hv : ∀ j c, |v j c| ≤ 3) (hn : n ≤ 3) :
    ∃ m : Fin n → ℕ, DenseRelation (fun j c => (v j c : ℝ)) gain Finset.univ
      (fun j => (m j : ℝ)) ∧ ∑ j, m j ≤ if n ≤ 2 then 6 else 54 := by
  interval_cases n
  · simpa using hw.2.2
  · exact ⟨fun _ => 1, by simpa only [IntDenseRelation, Nat.cast_one] using singleton_weights v gain w hw, by decide⟩
  · obtain ⟨m, hm', hb⟩ := pair_weights v gain w hw hm hv
    refine ⟨m, hm', (Finset.sum_le_sum (fun j _ => hb j)).trans ?_⟩
    norm_num
  · obtain ⟨m, hm', hb⟩ := triple_weights v gain w hw hm hv
    refine ⟨m, hm', (Finset.sum_le_sum (fun j _ => hb j)).trans ?_⟩
    norm_num

end A398490

namespace A398490

private def shortNorm : Fin 3 → ℕ := ![5, 17, 25]

/-- The primes 5, 17, and 181 must each have a nonzero square root of −d
modulo that prime if the competing circuit has full rank. -/
def SplitTest (d p : ℕ) : Bool :=
  (List.range p).any fun a => a != 0 && (a * a + d) % p == 0

theorem splitTest_of_root {d p a : ℕ} (ha : a < p) (ha0 : a ≠ 0)
    (h : (a * a + d) % p = 0) : SplitTest d p = true := by
  unfold SplitTest
  exact List.any_eq_true.mpr ⟨a, List.mem_range.mpr ha, by simp [ha0, h]⟩

/-- Every prime in a primitive denominator has a nonzero root of `-d`
when the chord belongs to a squarefree class. -/
theorem splitTest_of_primitive_denominator {a b d M p : ℕ}
    (hd : Squarefree d) (hp : p.Prime) (hM : 0 < M) (hpM : p ∣ M)
    (hcop : a.Coprime b) (hnorm : a^2 + d * b^2 = M^2) :
    SplitTest d p = true := by
  obtain ⟨r, _, hr, _⟩ := primitive_chord_root hM hcop hnorm
  have hroot : M^2 ∣ r*r+d := Nat.dvd_of_mod_eq_zero hr
  have hpow : p^2 ∣ M^2 := pow_dvd_pow_of_dvd hpM 2
  have hr0 : r % p ≠ 0 := by
    intro hz
    have hrp : p ∣ r := Nat.dvd_of_mod_eq_zero hz
    have hrr : p*p ∣ r*r := mul_dvd_mul hrp hrp
    have hpd : p*p ∣ d := (Nat.dvd_add_iff_right hrr).mpr
      (by simpa only [pow_two] using hpow.trans hroot)
    exact (Nat.squarefree_iff_prime_squarefree.mp hd p hp) hpd
  apply splitTest_of_root (Nat.mod_lt r hp.pos) hr0
  have hrp : p ∣ r*r+d := (hpM.trans (dvd_pow_self M (by decide))).trans hroot
  simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using Nat.mod_eq_zero_of_dvd hrp

def candidateFields : Finset ℕ := {1, 59, 154, 219, 429, 1131, 2211, 2491}

private def fieldFrom (i : Fin 3) (a b : ℕ) : ℕ :=
  ((2 * shortNorm i)^2 - a^2) / b^2

private theorem finite_field_check :
    ∀ (i : Fin 3) (a : Fin 50) (b : Fin 51),
      a.val < 2 * shortNorm i → 0 < b.val →
      b.val^2 ∣ (2 * shortNorm i)^2 - a.val^2 →
      Squarefree (fieldFrom i a.val b.val) →
      SplitTest (fieldFrom i a.val b.val) 5 = true →
      SplitTest (fieldFrom i a.val b.val) 17 = true →
      SplitTest (fieldFrom i a.val b.val) 181 = true →
      fieldFrom i a.val b.val ∈ candidateFields := by
  decide +kernel

/-- The three short norms leave eight possible squarefree classes,
including the Gaussian class. -/
theorem mem_candidateFields {M a b d : ℕ} (hM : M = 5 ∨ M = 17 ∨ M = 25)
    (hb : 0 < b) (hd : Squarefree d) (hnorm : a^2 + d * b^2 = (2 * M)^2)
    (h5 : SplitTest d 5 = true) (h17 : SplitTest d 17 = true)
    (h181 : SplitTest d 181 = true) : d ∈ candidateFields := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero hd.ne_zero
  have hM' : M ≤ 25 := by rcases hM with h | h | h <;> omega
  have hb2 : b^2 ≤ d * b^2 := by
    simpa using Nat.mul_le_mul_right (b^2) (Nat.one_le_iff_ne_zero.mpr hdpos.ne')
  have hal : a < 2 * M := by
    by_contra! h
    have ha2 := Nat.pow_le_pow_left h 2
    have hp : 0 < d * b^2 := by positivity
    omega
  have hbl : b ≤ 2 * M := by
    by_contra! hh
    have hlt : (2 * M)^2 < b^2 := by gcongr
    omega
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, shortNorm i = M := by
    rcases hM with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  let fa : Fin 50 := ⟨a, by omega⟩
  let fb : Fin 51 := ⟨b, by omega⟩
  have hdiff : (2 * M)^2 - a^2 = d * b^2 := by omega
  have he : fieldFrom i fa.val fb.val = d := by
    unfold fieldFrom
    change ((2 * shortNorm i)^2 - a^2) / b^2 = d
    rw [hi, hdiff, Nat.mul_div_cancel]
    positivity
  have hdiv : fb.val^2 ∣ (2 * shortNorm i)^2 - fa.val^2 := by
    change b^2 ∣ (2 * shortNorm i)^2 - a^2
    rw [hi, hdiff]
    exact dvd_mul_left _ _
  rw [← he]
  exact finite_field_check i fa fb (by simpa [fa, hi] using hal) hb hdiv
    (he.symm ▸ hd) (he.symm ▸ h5) (he.symm ▸ h17) (he.symm ▸ h181)

end A398490

namespace A398490

open scoped Real

/-- Reindex a minimal dense support by its cardinality. -/
theorem dense_support_reindex {ι : Type*} {r : ℕ} (v : ι → Fin r → ℝ) (gain : ι → ℝ)
    (s : Finset ι) (w : ι → ℝ) (hw : DenseRelation v gain s w) :
    ∃ n ≤ r+1, ∃ (f : Fin n ↪ ι) (u : Fin n → ℝ),
      DenseRelation (v ∘ f) (gain ∘ f) Finset.univ u ∧
      ∀ l ⊂ (Finset.univ : Finset (Fin n)), ¬
        ∃ z : Fin n → ℝ, DenseRelation (v ∘ f) (gain ∘ f) l z := by
  classical
  obtain ⟨t, _, z, hz, hmin⟩ := exists_minimal_dense_relation v gain s w hw
  let e := (Fintype.equivFin (↥t)).symm
  let f := e.toEmbedding.trans (Function.Embedding.subtype fun j => j ∈ t)
  have ht : (Finset.univ.map f) = t := by
    ext j
    constructor
    · intro hj
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hj
      exact (e i).property
    · intro hj
      exact Finset.mem_map.mpr ⟨e.symm ⟨j,hj⟩, Finset.mem_univ _, by
        change (e (e.symm ⟨j,hj⟩)).val = j
        simp⟩
  refine ⟨Fintype.card (↥t), ?_, f, z ∘ f, ?_, ?_⟩
  · simpa only [Fintype.card_coe] using minimal_dense_relation_card v gain t z hz hmin
  · refine ⟨fun j _ => hz.1 (f j) (e j).property, fun c => ?_, ?_⟩
    · simpa only [← ht, Finset.sum_map, Function.comp_apply] using hz.2.1 c
    · simpa only [← ht, Finset.sum_map, Function.comp_apply] using hz.2.2
  · intro l hl h
    obtain ⟨p, hp⟩ := h
    let extP := Function.extend f p (fun _ => 0)
    have he (j) : extP (f j) = p j := f.injective.extend_apply p _ j
    have hs : l.map f ⊂ t := by
      have hs' : l.map f ⊂ Finset.univ.map f := Finset.map_ssubset_map.mpr hl
      simpa only [ht] using hs'
    apply hmin _ hs
    refine ⟨extP, ?_, ?_, ?_⟩
    · intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hj
      rw [he]
      exact hp.1 i hi
    · intro c
      simpa only [Finset.sum_map, he, Function.comp_apply] using hp.2.1 c
    · simpa only [Finset.sum_map, he, Function.comp_apply] using hp.2.2

namespace ChordFamily

private theorem weighted_gain_data {d n : ℕ} (P : ChordFamily (Fin n) d)
    (m : Fin n → ℕ)
    (hw : DenseRelation (fun j (i : Fin 3) => (P.charge j i.succ : ℝ))
      (fun j => 1-49*P.angle j) Finset.univ (fun j => (m j : ℝ))) :
    (∀ i, ∑ j, (m j : ℤ) * P.charge j i = 0) ∧
      (0 < ∑ j, (m j : ℝ)*P.angle j) ∧
      (49*(∑ j, (m j : ℝ)*P.angle j) < (↑(∑ j, m j) : ℝ)) := by
  have hzero (i : Fin 4) : ∑ j, (m j : ℤ) * P.charge j i = 0 := by
    refine Fin.cases ?_ (fun c => ?_) i
    · simp [charge]
    · have hc : ∑ j, (m j : ℝ) * (P.charge j c.succ : ℝ) = 0 := hw.2.1 c
      exact_mod_cast hc
  have hangle : 0 < ∑ j, (m j : ℝ) * P.angle j := by
    have hn : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra! h
      have hh := hw.2.2
      simp [h] at hh
    exact Finset.sum_pos (fun j hj => mul_pos (hw.1 j hj) (P.positiveAngle j)) hn
  have hdense : 49*(∑ j, (m j : ℝ)*P.angle j) < (↑(∑ j, m j) : ℝ) := by
    have hh := hw.2.2
    push_cast
    have hmul (j : Fin n) : (m j : ℝ) * (49 * P.angle j) = 49 * ((m j : ℝ) * P.angle j) :=
      mul_left_comm _ _ _
    simp only [mul_sub, mul_one, hmul, Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
    exact sub_pos.mp hh
  exact ⟨hzero, hangle, hdense⟩

private theorem weighted_gain_length {d n : ℕ} (P : ChordFamily (Fin n) d)
    (hd : Squarefree d) (hd1 : d ≠ 1) (hd3 : d ≠ 3) (m : Fin n → ℕ)
    (hw : DenseRelation (fun j (i : Fin 3) => (P.charge j i.succ : ℝ))
      (fun j => 1-49*P.angle j) Finset.univ (fun j => (m j : ℝ))) :
    let k := ∑ j, m j
    (77 ≤ k ∧ k % 2 = 1) ∨ 154 ≤ k := by
  obtain ⟨hzero, hangle, hdense⟩ := P.weighted_gain_data m hw
  rcases P.weighted_angles hd hd1 m hzero with ⟨q, hq, hpar⟩ | ⟨h3, _⟩
  · exact competing_length_of_quadrants hangle hq hpar hdense
  · exact (hd3 h3).elim

private theorem split_of_nonzero_charge {d : ℕ} {ι : Type*} (P : ChordFamily ι d)
    (hd : Squarefree d) (j : ι) (i : Fin 4) (hi : i ≠ 0) (h : P.charge j i ≠ 0) :
    SplitTest d (denominatorPrime i) = true := by
  have he : P.e j i ≠ 0 := by
    intro hz
    have ha := P.abs_charge j i hi
    rw [hz, Nat.cast_zero, abs_eq_zero] at ha
    exact h ha
  apply splitTest_of_primitive_denominator hd (denominator_prime i) (P.positiveM j)
    _ (P.coprime j) (P.norm j)
  have hp : cancellationPrime i ∣ (P.M j : ℤ) := by
    rw [P.factor]
    exact (dvd_pow_self _ he).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  rw [← prime_cast] at hp
  exact_mod_cast hp

/-- A dense ordinary block outside the certified fields is impossible.
Its minimal positive circuit would yield a norm with denominator 5 or 25. -/
theorem ordinary_dense_mem_candidates {d k : ℕ} (P : ChordFamily (Fin k) d)
    (hd : Squarefree d) (hd1 : d ≠ 1) (hd3 : d ≠ 3)
    (hb : ∀ j (i : Fin 3), |P.charge j i.succ| ≤ chargeLimit i)
    (q : ℤ) (hq : ∑ j, P.angle j = (q : ℝ)*π/2)
    (hdense : 49 * (∑ j, P.angle j) < (k : ℝ)) : d ∈ candidateFields := by
  let gain (j : Fin k) : ℝ := 1-49*P.angle j
  let v (j : Fin k) (i : Fin 3) : ℝ := (P.charge j i.succ : ℝ)
  have hrel : DenseRelation v gain Finset.univ (fun _ => 1) := by
    refine ⟨fun _ _ => zero_lt_one, fun c => ?_, ?_⟩
    · have hc := P.charge_balance (Nat.pos_of_ne_zero hd.ne_zero) q hq c.succ
      simp only [v, one_mul]
      exact_mod_cast hc
    · simp only [gain, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact sub_pos.mpr hdense
  obtain ⟨n, hn, f, w, hw, hmin⟩ :=
    dense_support_reindex v gain Finset.univ (fun _ => 1) hrel
  let Q := P.reindex f
  let V (j : Fin n) (i : Fin 3) : ℤ := Q.charge j i.succ
  have hQ (j : Fin n) (i : Fin 3) : |V j i| ≤ chargeLimit i := hb (f j) i
  by_cases hsmall : n ≤ 3
  · obtain ⟨m, hm, hlen⟩ := small_circuit_weights V (gain ∘ f) w hw hmin
      (fun j i => (hQ j i).trans (by fin_cases i <;> decide)) hsmall
    have hh := Q.weighted_gain_length hd hd1 hd3 m hm
    split at hlen <;> omega
  have hn4 : n = 4 := by omega
  subst n
  have hminor := minimal_four_has_minor V (gain ∘ f) w hw hmin
  have hsign := minimal_four_minor_sign V (gain ∘ f) w hw hmin
  have hweights := dense_relation_of_primitive_minors V (gain ∘ f) w hw hmin hminor
  have hlength := Q.weighted_gain_length hd hd1 hd3 (primitiveCircuitWeight V) hweights
  obtain ⟨c, e, he, hc⟩ := competing_circuit_short_vector V hQ hsign hlength
  let C (i : Fin 4) : ℤ := if i = 1 then e else 0
  have hC (i : Fin 4) : ∑ j, c j * Q.charge j i = C i := by
    refine Fin.cases ?_ (fun i => ?_) i
    · simp [charge, C]
    · have hi : i.succ = (1 : Fin 4) ↔ i = 0 := by
        fin_cases i <;> decide
      simpa only [C, hi] using hc i
  have hnz : ∃ i, C i ≠ 0 := by
    refine ⟨1, ?_⟩
    rcases he with rfl | rfl <;> decide
  obtain ⟨a, b, hbpos, hab⟩ := Q.norm_of_integer_combination hd c C hC hnz
  let M := ∏ i, denominatorPrime i ^ (C i).natAbs
  have hM : M = 5 ∨ M = 17 ∨ M = 25 := by
    rcases he with rfl | rfl
    · left; decide +kernel
    · right; right; decide +kernel
  have hs (i : Fin 3) : SplitTest d (denominatorPrime i.succ) = true := by
    have hrow : ∃ j, V j i ≠ 0 := by
      by_contra! h
      obtain ⟨j, hj⟩ := hminor
      apply hj
      fin_cases i
      · change ∀ j, V j 0 = 0 at h
        fin_cases j <;> simp [signedMinors, det3, h]
      · change ∀ j, V j 1 = 0 at h
        fin_cases j <;> simp [signedMinors, det3, h]
      · change ∀ j, V j 2 = 0 at h
        fin_cases j <;> simp [signedMinors, det3, h]
    obtain ⟨j, hj⟩ := hrow
    exact split_of_nonzero_charge Q hd j i.succ (Fin.succ_ne_zero i) hj
  exact mem_candidateFields hM hbpos hd hab (hs 0) (hs 1) (hs 2)

/-- In the Eisenstein class only the charge at 181 can be nonzero. -/
theorem eisenstein_charge_zero {ι : Type*} (P : ChordFamily ι 3) (j : ι)
    (i : Fin 4) (hi : i ≠ 3) : P.charge j i = 0 := by
  have h5 : P.charge j 1 = 0 := by
    by_contra! h
    have hfalse := split_of_nonzero_charge P (by decide +kernel) j 1 (by decide) h
    exact (by decide : SplitTest 3 (denominatorPrime 1) ≠ true) hfalse
  have h17 : P.charge j 2 = 0 := by
    by_contra! h
    have hfalse := split_of_nonzero_charge P (by decide +kernel) j 2 (by decide) h
    exact (by decide : SplitTest 3 (denominatorPrime 2) ≠ true) hfalse
  fin_cases i
  · simp [charge]
  · exact h5
  · exact h17
  · exact (hi rfl).elim

/-- Only one charge coordinate survives in an Eisenstein block. Its
minimal dense circuit would have at most two chords and length at most six. -/
theorem eisenstein_block_density {k : ℕ} (P : ChordFamily (Fin k) 3)
    (hb : ∀ j, |P.charge j 3| ≤ 3) (q : ℤ) (hq : ∑ j, P.angle j = (q : ℝ)*π/2) :
    (k : ℝ) ≤ 49*(∑ j, P.angle j) := by
  by_contra! hdense
  let gain (j : Fin k) : ℝ := 1-49*P.angle j
  let v (j : Fin k) (_ : Fin 1) : ℝ := P.charge j 3
  have hrel : DenseRelation v gain Finset.univ (fun _ => 1) := by
    refine ⟨fun _ _ => zero_lt_one, fun c => ?_, ?_⟩
    · have hc := P.charge_balance (by decide) q hq 3
      simp only [v, one_mul]
      exact_mod_cast hc
    · simp only [gain, one_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact sub_pos.mpr hdense
  obtain ⟨n, hn, f, w, hw, hmin⟩ := dense_support_reindex v gain Finset.univ (fun _ => 1) hrel
  let Q := P.reindex f
  let V (j : Fin n) (i : Fin 3) := Q.charge j i.succ
  have hfull {s : Finset (Fin n)} {m : Fin n → ℝ}
      (h : DenseRelation (v ∘ f) (gain ∘ f) s m) :
      DenseRelation (fun j c => (V j c : ℝ)) (gain ∘ f) s m := by
    refine ⟨h.1, ?_, h.2.2⟩
    intro i
    by_cases hi : i.succ = 3
    · have h' : ∑ j ∈ s, m j * (Q.charge j 3 : ℝ) = 0 := h.2.1 0
      simpa only [V, hi] using h'
    · simp [V, Q.eisenstein_charge_zero _ _ hi]
  have hminimal : ∀ s ⊂ (Finset.univ : Finset (Fin n)), ¬
      ∃ z : Fin n → ℝ, DenseRelation (fun j i => (V j i : ℝ)) (gain ∘ f) s z := by
    intro s hs h
    obtain ⟨z, hz⟩ := h
    apply hmin s hs
    refine ⟨z, hz.1, fun _ => ?_, hz.2.2⟩
    exact hz.2.1 2
  have hbound (j : Fin n) (i : Fin 3) : |V j i| ≤ 3 := by
    by_cases hi : i.succ = 3
    · have h' : |Q.charge j 3| ≤ 3 := hb (f j)
      simpa only [V, hi] using h'
    · simp [V, Q.eisenstein_charge_zero _ _ hi]
  obtain ⟨m, hm, hmLen⟩ := small_circuit_weights V (gain ∘ f) w (hfull hw) hminimal hbound
    (by omega)
  rw [if_pos hn] at hmLen
  obtain ⟨hzero, hangle, hover⟩ := Q.weighted_gain_data m hm
  have hquant : ∃ q : ℤ, (∑ j, (m j : ℝ) * Q.angle j) = (q : ℝ)*π/6 := by
    rcases Q.weighted_angles (by decide +kernel) (by decide) m hzero with ⟨q, hq', _⟩ | ⟨_, h⟩
    · refine ⟨3*q, ?_⟩
      rw [hq']
      push_cast
      ring
    · exact h
  exact (not_lt_of_ge (eisenstein_small_circuit_bound hangle hquant hmLen)) hover

end ChordFamily

end A398490

namespace A398490

/-- Pairwise sign separation forces each factor of a product relation to have
two-power order. Each step doubles the exponents and removes a factor. -/
theorem phase_two_power {ι G : Type*} [CommGroup G] (z : ι → G) (t : ι)
    (separate : ∀ j ≠ t, ∃ f : G →* G,
      f (z t) = z t ∧ f (z j) = (z j)⁻¹ ∧
        ∀ l, f (z l) = z l ∨ f (z l) = (z l)⁻¹)
    (s : Finset ι) (ht : t ∈ s) (n : ℕ)
    (hprod : ∏ l ∈ s, z l ^ (2 ^ n : ℕ) = 1) :
    ∃ m : ℕ, z t ^ (2 ^ m : ℕ) = 1 := by
  classical
  induction s using Finset.strongInduction generalizing n with
  | H s ih =>
    by_cases hs : s = {t}
    · subst s
      exact ⟨n, by simpa using hprod⟩
    obtain ⟨j, hj, hjt⟩ : ∃ j ∈ s, j ≠ t := by
      by_contra! h
      exact hs (Finset.eq_singleton_iff_unique_mem.mpr ⟨ht, h⟩)
    obtain ⟨f, hft, hfj, hf⟩ := separate j hjt
    let keep := s.filter (fun l => l ≠ j ∧ f (z l) = z l)
    have hkeep : ∀ l ∈ s,
        (z l ^ (2 ^ n : ℕ)) * f (z l ^ (2 ^ n : ℕ)) =
          if l ∈ keep then z l ^ (2 ^ (n + 1) : ℕ) else 1 := by
      intro l hl
      rw [map_pow]
      by_cases hk : l ∈ keep
      · have hfixed := (Finset.mem_filter.mp hk).2.2
        rw [if_pos hk, hfixed, ← pow_add, pow_succ, Nat.mul_two]
      · have hinv : f (z l) = (z l)⁻¹ := by
          by_cases hlj : l = j
          · simpa [hlj] using hfj
          · rcases hf l with hfixed | hinv
            · exact (hk (Finset.mem_filter.mpr ⟨hl, hlj, hfixed⟩)).elim
            · exact hinv
        rw [if_neg hk, hinv, inv_pow, mul_inv_cancel]
    have hprod' : (∏ l ∈ keep, z l ^ (2 ^ (n + 1) : ℕ)) = 1 := by
      calc
        _ = ∏ l ∈ s, if l ∈ keep then z l ^ (2 ^ (n + 1) : ℕ) else 1 := by
          rw [← Finset.prod_filter]
          have he : s.filter (fun l => l ∈ keep) = keep := by
            ext l
            simp only [Finset.mem_filter]
            exact and_iff_right_of_imp (fun hl => Finset.filter_subset _ _ hl)
          rw [he]
        _ = ∏ l ∈ s, (z l ^ (2 ^ n : ℕ)) * f (z l ^ (2 ^ n : ℕ)) :=
          Finset.prod_congr rfl (fun l hl => (hkeep l hl).symm)
        _ = 1 := by rw [Finset.prod_mul_distrib, ← map_prod, hprod, map_one, mul_one]
    have hstrict : keep ⊂ s := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨Finset.filter_subset _ _, fun he => ?_⟩
      have hj' : j ∈ keep := he.symm ▸ hj
      exact (Finset.mem_filter.mp hj').2.1 rfl
    exact ih keep hstrict (Finset.mem_filter.mpr ⟨ht, hjt.symm, hft⟩) _ hprod'

/-- Opposite signs suffice for separation, since inversion reverses every
sign and preserves products in a commutative group. -/
theorem phase_two_power_of_opposite_signs {ι G : Type*} [CommGroup G] (z : ι → G) (t : ι)
    (separate : ∀ j ≠ t, ∃ f : G →* G,
      ((f (z t) = z t ∧ f (z j) = (z j)⁻¹) ∨
        (f (z t) = (z t)⁻¹ ∧ f (z j) = z j)) ∧
      ∀ l, f (z l) = z l ∨ f (z l) = (z l)⁻¹)
    (s : Finset ι) (ht : t ∈ s) (hprod : ∏ l ∈ s, z l = 1) :
    ∃ m : ℕ, z t ^ (2 ^ m : ℕ) = 1 := by
  refine phase_two_power z t (fun j hj => ?_) s ht 0 (by simpa using hprod)
  obtain ⟨f, hpair, hall⟩ := separate j hj
  rcases hpair with ⟨ht', hj'⟩ | ⟨ht', hj'⟩
  · exact ⟨f, ht', hj', hall⟩
  let g : G →* G :=
    { toFun := fun x => (f x)⁻¹
      map_one' := by simp
      map_mul' := fun x y => by simp [mul_inv_rev, mul_comm] }
  refine ⟨g, ?_, ?_, fun l => ?_⟩
  · change (f (z t))⁻¹ = z t
    simp [ht']
  · change (f (z j))⁻¹ = (z j)⁻¹
    rw [hj']
  · rcases hall l with hl | hl
    · right
      change (f (z l))⁻¹ = (z l)⁻¹
      rw [hl]
    · left
      change (f (z l))⁻¹ = z l
      simp [hl]

end A398490

namespace A398490

private theorem radical_sign {F K : Type*} [Field F] [Field K] [Algebra F K]
    (σ : K ≃ₐ[F] K) {x : K} {d : F} (hx : x^2 = algebraMap F K d) :
    σ x = x ∨ σ x = -x := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← map_pow, hx, σ.commutes]

/-- If the product of two quadratic radicals is outside the base field,
some automorphism acts on them with opposite signs. -/
theorem radical_opposite_signs {F K : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] {x y : K} {d e : F}
    (hx : x^2 = algebraMap F K d) (hy : y^2 = algebraMap F K e)
    (hxy : x * y ∉ (⊥ : IntermediateField F K)) :
    ∃ σ : K ≃ₐ[F] K, (σ x = x ∧ σ y = -y) ∨ (σ x = -x ∧ σ y = y) := by
  rw [InfiniteGalois.mem_bot_iff_fixed] at hxy
  push Not at hxy
  obtain ⟨σ, hσ⟩ := hxy
  refine ⟨σ, ?_⟩
  rcases radical_sign σ hx with hx' | hx' <;> rcases radical_sign σ hy with hy' | hy'
  · exfalso
    exact hσ (by rw [map_mul, hx', hy'])
  · exact Or.inl ⟨hx', hy'⟩
  · exact Or.inr ⟨hx', hy'⟩
  · exfalso
    exact hσ (by rw [map_mul, hx', hy', neg_mul_neg])

private theorem squarefree_dvd_of_product_square {d e : ℕ} (hd : Squarefree d)
    (h : IsSquare (d * e)) : d ∣ e := by
  obtain ⟨m, hm⟩ := h
  have hdvd : d ∣ m := (hd.dvd_pow_iff_dvd (by decide : 2 ≠ 0)).mp
    (by rw [pow_two, ← hm]; exact dvd_mul_right d e)
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨c^2, Nat.mul_left_cancel (Nat.pos_of_ne_zero hd.ne_zero) ?_⟩
  rw [hm, hc]
  ring

/-- Distinct squarefree classes give radicals whose product is outside ℚ. -/
theorem squarefree_radical_product_not_rational {K : Type*} [Field K] [Algebra ℚ K]
    {d e : ℕ} (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e)
    {x y : K} (hx : x^2 = -(d : K)) (hy : y^2 = -(e : K)) :
    x * y ∉ (⊥ : IntermediateField ℚ K) := by
  intro h
  obtain ⟨q, hq⟩ := IntermediateField.mem_bot.mp h
  have hrat : (d * e : ℚ) = q * q := by
    apply (algebraMap ℚ K).injective
    rw [map_mul, map_mul, hq, ← pow_two, mul_pow, hx, hy, neg_mul_neg]
    simp only [map_natCast]
  have hs : IsSquare (d * e) := Rat.isSquare_natCast_iff.mp
    ⟨q, by simpa only [Nat.cast_mul] using hrat⟩
  apply hne
  exact Nat.dvd_antisymm (squarefree_dvd_of_product_square hd hs)
    (squarefree_dvd_of_product_square he (by simpa only [Nat.mul_comm e d] using hs))

/-- A product relation among norm-one quadratic phases forces each phase to
have two-power order if the corresponding radical products are outside the base field. -/
theorem quadratic_phase_two_power {F K ι : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] (δ : ι → K) (d a b : ι → F) (z : ι → Kˣ)
    (hd : ∀ j, (δ j)^2 = algebraMap F K (d j))
    (hz : ∀ j, (z j : K) = algebraMap F K (a j) + algebraMap F K (b j) * δ j)
    (hinv : ∀ j, ((z j)⁻¹ : Kˣ).val =
      algebraMap F K (a j) - algebraMap F K (b j) * δ j)
    (t : ι) (hpair : ∀ j ≠ t, δ t * δ j ∉ (⊥ : IntermediateField F K))
    (s : Finset ι) (ht : t ∈ s) (hprod : ∏ j ∈ s, z j = 1) :
    ∃ m : ℕ, z t ^ (2 ^ m : ℕ) = 1 := by
  apply phase_two_power_of_opposite_signs z t _ s ht hprod
  intro j hj
  obtain ⟨σ, hσ⟩ := radical_opposite_signs (hd t) (hd j) (hpair j hj)
  let f : Kˣ →* Kˣ := Units.map σ.toMonoidHom
  have fixed (l : ι) (h : σ (δ l) = δ l) : f (z l) = z l := by
    apply Units.ext
    change σ (z l : K) = (z l : K)
    rw [hz, map_add, map_mul, σ.commutes, σ.commutes, h]
  have inverted (l : ι) (h : σ (δ l) = -δ l) : f (z l) = (z l)⁻¹ := by
    apply Units.ext
    change σ (z l : K) = ((z l)⁻¹ : Kˣ).val
    rw [hz, hinv, map_add, map_mul, σ.commutes, σ.commutes, h, mul_neg, sub_eq_add_neg]
  refine ⟨f, ?_, fun l => (radical_sign σ (hd l)).imp (fixed l) (inverted l)⟩
  rcases hσ with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨fixed t h₁, inverted j h₂⟩
  · exact Or.inr ⟨inverted t h₁, fixed j h₂⟩

end A398490

namespace A398490

/-- The trace of a phase is its sum with its inverse. A rational trace
remains rational after squaring. -/
private theorem square_trace {K : Type*} [Field K] (z : K) (hz : z ≠ 0) :
    z^2 + (z^2)⁻¹ = (z + z⁻¹)^2 - 2 := by
  rw [← inv_pow]
  field_simp [hz]
  ring

/-- A phase of two-power order with rational trace has order dividing four. -/
theorem phase_fourth_of_rational_trace {K : Type*} [Field K] [Algebra ℚ K]
    {z : K} {n : ℕ} (hpow : z ^ (2 ^ n : ℕ) = 1)
    (htrace : ∃ q : ℚ, z + z⁻¹ = algebraMap ℚ K q) :
    z^4 = 1 := by
  induction n generalizing z with
  | zero =>
    have hz : z = 1 := by simpa using hpow
    simp [hz]
  | succ n ih =>
    have hz : z ≠ 0 := by
      intro he
      simp [he] at hpow
    obtain ⟨q, hq⟩ := htrace
    have h8 : z^8 = 1 := by
      have h := ih (z := z^2) (by rwa [← pow_mul, Nat.mul_comm 2, ← pow_succ])
        ⟨q^2 - 2, by rw [square_trace z hz, hq, map_sub, map_pow, map_ofNat]⟩
      rwa [← pow_mul] at h
    have h4 : (z^4)^2 = (1 : K)^2 := by rw [← pow_mul, one_pow, show 4 * 2 = 8 by decide, h8]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h4 with h | h
    · exact h
    · exfalso
      have hzinv : (z^2)⁻¹ = -z^2 := by
        apply inv_eq_of_mul_eq_one_right
        rw [mul_neg, ← pow_add, show 2 + 2 = 4 by decide, h, neg_neg]
      have h' := square_trace z hz
      rw [hzinv, add_neg_cancel, hq, ← map_pow, ← map_ofNat (algebraMap ℚ K), ← map_sub] at h'
      have hq' : q^2 - 2 = 0 := (algebraMap ℚ K).injective (by simpa using h'.symm)
      have hs : IsSquare (2 : ℚ) := ⟨q, by simpa [pow_two] using (sub_eq_zero.mp hq').symm⟩
      exact Nat.prime_two.not_isSquare ((Rat.isSquare_natCast_iff (n := 2)).mp hs)

/-- A non-Gaussian quadratic field cannot supply a phase of order four. -/
theorem phase_square_of_non_gaussian {K : Type*} [Field K] [Algebra ℚ K]
    {d : ℕ} (hd : Squarefree d) (hd1 : d ≠ 1)
    {δ z : K} (hδ : δ^2 = -(d : K)) (a b : ℚ)
    (hz : z = algebraMap ℚ K a + algebraMap ℚ K b * δ)
    (hinv : z⁻¹ = algebraMap ℚ K a - algebraMap ℚ K b * δ)
    (hfourth : z^4 = 1) : z^2 = 1 := by
  have hsq : (z^2)^2 = (1 : K)^2 := by rw [← pow_mul, one_pow]; exact hfourth
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact h
  · exfalso
    have hneg : z⁻¹ = -z := by
      apply inv_eq_of_mul_eq_one_right
      rw [mul_neg, ← pow_two, h, neg_neg]
    have hzero : algebraMap ℚ K a + algebraMap ℚ K a = 0 := by
      have hsum : z + z⁻¹ = 0 := by rw [hneg, add_neg_cancel]
      rw [hinv, hz] at hsum
      linear_combination hsum
    have ha : a = 0 := by
      have haa : a + a = 0 := (algebraMap ℚ K).injective (by simpa only [map_add, map_zero] using hzero)
      linarith
    rw [ha, map_zero, zero_add] at hz
    have hb : (algebraMap ℚ K (b^2 * (d : ℚ))) = 1 := by
      rw [hz, mul_pow, hδ, mul_neg, neg_eq_iff_eq_neg, ← map_pow] at h
      simpa only [map_mul, map_natCast, neg_neg] using h
    have hb' : b^2 * (d : ℚ) = 1 := (algebraMap ℚ K).injective (by simpa using hb)
    have hb0 : b ≠ 0 := by
      intro he
      simp [he] at hb'
    have hdq : IsSquare (d : ℚ) := ⟨b⁻¹, by
      field_simp
      linear_combination hb'⟩
    obtain ⟨m, hm⟩ := Rat.isSquare_natCast_iff.mp hdq
    exact hd1 (by
      have hu : IsUnit m := hd m (by rw [hm])
      simpa [Nat.isUnit_iff.mp hu] using hm)

/-- A fourth power of one for the doubled-angle phase gives a
multiple of π/4 for the original angle. -/
theorem angle_of_phase_fourth (θ : ℝ)
    (h : Complex.exp (2 * (θ : ℂ) * Complex.I)^4 = 1) :
    ∃ m : ℤ, θ = (m : ℝ) * Real.pi / 4 := by
  rw [← Complex.exp_nat_mul] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hm
  norm_num [Complex.mul_I_im, Complex.mul_re] at hi
  refine ⟨m, ?_⟩
  linarith

/-- A square of one for the doubled-angle phase gives a multiple of π/2. -/
theorem angle_of_phase_square (θ : ℝ)
    (h : Complex.exp (2 * (θ : ℂ) * Complex.I)^2 = 1) :
    ∃ m : ℤ, θ = (m : ℝ) * Real.pi / 2 := by
  rw [← Complex.exp_nat_mul] at h
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h
  have hi := congrArg Complex.im hm
  norm_num [Complex.mul_I_im, Complex.mul_re] at hi
  exact ⟨m, by linarith⟩

end A398490

namespace A398490

open scoped Real

noncomputable def chordRadical (d : ℕ) : ℂ := (Real.sqrt (d : ℝ) : ℂ) * Complex.I

theorem chordRadical_sq (d : ℕ) : chordRadical d ^ 2 = -(d : ℂ) := by
  have hs : ((Real.sqrt (d : ℝ) : ℂ)^2) = d := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ (d : ℝ) by positivity)
  rw [chordRadical, mul_pow, hs, Complex.I_sq, mul_neg_one]

/-- The two orientations of a doubled chord angle have the same rational
part and opposite radical coefficients. -/
theorem chord_phase_pair {a b d M : ℕ} {θ : ℝ}
    (hM : 0 < M) (hθ : 0 ≤ θ) (hπ : θ ≤ π)
    (hnorm : a^2 + d * b^2 = M^2) (hsin : Real.sin θ = (a : ℝ) / (M : ℝ)) :
    ∃ x y : ℚ,
      Complex.exp (2 * (θ : ℂ) * Complex.I) = (x : ℂ) + (y : ℂ) * chordRadical d ∧
      Complex.exp (-(2 * (θ : ℂ) * Complex.I)) = (x : ℂ) - (y : ℂ) * chordRadical d := by
  let c : ℚ := if θ ≤ π / 2 then b else -(b : ℚ)
  let x : ℚ := 1 - 2 * ((a : ℚ) / M)^2
  let y : ℚ := 2 * ((a : ℚ) / M) * (c / M)
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast hM.ne'
  have hc : Real.cos θ = ((c : ℝ) / M) * Real.sqrt (d : ℝ) := by
    have h := primitive_chord_cos hM hθ hπ hnorm hsin
    rw [div_mul_eq_mul_div]
    apply (eq_div_iff hm).2
    rw [mul_comm (Real.cos θ), h]
    by_cases ht : θ ≤ π / 2 <;> simp [c, ht]
  have hre : Real.cos (2 * θ) = (x : ℝ) := by
    rw [Real.cos_two_mul_eq_one_sub, hsin]
    push_cast [x]
    rfl
  have him : Real.sin (2 * θ) = (y : ℝ) * Real.sqrt (d : ℝ) := by
    rw [Real.sin_two_mul, hsin, hc]
    push_cast [y]
    ring
  have hpos :
      Complex.exp ((↑(2 * θ) : ℂ) * Complex.I) = (x : ℂ) + (y : ℂ) * chordRadical d := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hre, him, chordRadical]
    push_cast
    ring
  have hneg :
      Complex.exp ((↑(-(2 * θ)) : ℂ) * Complex.I) = (x : ℂ) - (y : ℂ) * chordRadical d := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg,
      hre, him, chordRadical]
    push_cast
    ring
  exact ⟨x, y, by simpa using hpos, by simpa only [Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, neg_mul] using hneg⟩

/-- Rational quadratic coordinates are preserved when the chord phases of
one squarefree class are multiplied. -/
theorem block_phase_pair {ι : Type*} (d : ℕ) (s : Finset ι) (θ : ι → ℝ)
    (chord : ∀ i ∈ s, ∃ x y : ℚ,
      Complex.exp (2 * (θ i : ℂ) * Complex.I) = (x : ℂ) + (y : ℂ) * chordRadical d ∧
      Complex.exp (-(2 * (θ i : ℂ) * Complex.I)) = (x : ℂ) - (y : ℂ) * chordRadical d) :
    ∃ x y : ℚ,
      Complex.exp (2 * (↑(∑ i ∈ s, θ i) : ℂ) * Complex.I) =
        (x : ℂ) + (y : ℂ) * chordRadical d ∧
      Complex.exp (-(2 * (↑(∑ i ∈ s, θ i) : ℂ) * Complex.I)) =
        (x : ℂ) - (y : ℂ) * chordRadical d := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, 0, by simp, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨a, b, ha, hb⟩ := chord i (Finset.mem_insert_self _ _)
    obtain ⟨x, y, hx, hy⟩ := ih (fun j hj => chord j (Finset.mem_insert_of_mem hj))
    refine ⟨a*x - (d : ℚ)*b*y, a*y + b*x, ?_, ?_⟩
    · rw [Finset.sum_insert hi, Complex.ofReal_add, mul_add, add_mul, Complex.exp_add, ha, hx]
      push_cast
      linear_combination b.cast * y.cast * chordRadical_sq d
    · rw [Finset.sum_insert hi, Complex.ofReal_add, mul_add, add_mul, neg_add, Complex.exp_add, hb, hy]
      push_cast
      linear_combination b.cast * y.cast * chordRadical_sq d

end A398490

namespace A398490

open scoped Real

private noncomputable def algebraicRadical (d : ℕ) : algebraicClosure ℚ ℂ :=
  ⟨chordRadical d, mem_algebraicClosure_iff'.mpr <|
    IsIntegral.of_pow (R := ℚ) (by decide : 0 < 2) (by
      rw [chordRadical_sq]
      simpa only [map_neg, map_natCast] using isIntegral_algebraMap (A := ℂ) (x := -(d : ℚ)))⟩

/-- If the total doubled phase is one, each non-Gaussian block of a
distinct squarefree class has a half-angle sum in multiples of π/2. -/
theorem block_angles_of_phase_product {ι : Type*} (d : ι → ℕ) (θ : ι → ℝ)
    (hd : ∀ j, Squarefree (d j)) (hinj : Function.Injective d)
    (a b : ι → ℚ)
    (hpos : ∀ j, Complex.exp (2 * (θ j : ℂ) * Complex.I) =
      (a j : ℂ) + (b j : ℂ) * chordRadical (d j))
    (hneg : ∀ j, Complex.exp (-(2 * (θ j : ℂ) * Complex.I)) =
      (a j : ℂ) - (b j : ℂ) * chordRadical (d j))
    (s : Finset ι) (t : ι) (ht : t ∈ s) (htd : d t ≠ 1)
    (hsum : ∑ j ∈ s, θ j = π) :
    ∃ m : ℤ, θ t = (m : ℝ) * π / 2 := by
  let K := algebraicClosure ℚ ℂ
  let : IsAlgClosure ℚ (algebraicClosure ℚ ℂ) := algebraicClosure.isAlgClosure ℚ ℂ
  let : IsGalois ℚ K := IsAlgClosure.isGalois ℚ (algebraicClosure ℚ ℂ)
  let E := K.val.toRingHom
  have hcomm (q : ℚ) : E (algebraMap ℚ K q) = (q : ℂ) := rfl
  let δ : ι → K := fun j => algebraicRadical (d j)
  let w : ι → K := fun j => algebraMap ℚ K (a j) + algebraMap ℚ K (b j) * δ j
  have hδ (j : ι) : E (δ j) = chordRadical (d j) := rfl
  have hw (j : ι) : E (w j) = Complex.exp (2 * (θ j : ℂ) * Complex.I) := by
    simpa only [w, map_add, map_mul, hcomm, hδ] using (hpos j).symm
  have hw0 (j : ι) : w j ≠ 0 := by
    intro h
    exact Complex.exp_ne_zero _ ((hw j).symm.trans (by rw [h, map_zero]))
  let z : ι → Kˣ := fun j => Units.mk0 (w j) (hw0 j)
  have hs : ∀ j, (δ j)^2 = -(d j : K) := by
    intro j
    apply E.injective
    rw [map_pow, hδ, chordRadical_sq, map_neg, map_natCast]
  have hzi (j : ι) : ((z j)⁻¹ : Kˣ).val =
      algebraMap ℚ K (a j) - algebraMap ℚ K (b j) * δ j := by
    change (w j)⁻¹ = _
    apply E.injective
    rw [map_inv₀, hw, ← Complex.exp_neg, hneg, map_sub, map_mul, hcomm, hcomm, hδ]
  have hp : ∏ j ∈ s, z j = 1 := by
    apply Units.ext
    apply E.injective
    simp only [Units.coe_prod, Units.val_one, map_prod, map_one]
    change ∏ j ∈ s, E (w j) = 1
    simp_rw [hw]
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Complex.ofReal_sum, hsum]
    have he : (2 : ℂ) * (π : ℂ) * Complex.I = (1 : ℤ) * (2 * (π : ℂ) * Complex.I) := by simp
    rw [he, Complex.exp_int_mul_two_pi_mul_I]
  obtain ⟨n, hn⟩ := quadratic_phase_two_power δ (fun j => -(d j : ℚ)) a b z
    (fun j => by simpa only [map_neg, map_natCast] using hs j)
    (fun _ => rfl) hzi t
    (fun j hj => squarefree_radical_product_not_rational (hd t) (hd j)
      (fun he => hj (hinj he).symm) (hs t) (hs j)) s ht hp
  have hpow : (w t) ^ (2 ^ n : ℕ) = 1 := by
    simpa only [Units.val_pow_eq_pow_val, Units.val_one, z, Units.val_mk0] using congrArg Units.val hn
  have htrace : ∃ q : ℚ, w t + (w t)⁻¹ = algebraMap ℚ K q := by
    refine ⟨a t + a t, ?_⟩
    have hi := hzi t
    change (w t)⁻¹ = _ at hi
    rw [hi, map_add]
    dsimp [w]
    ring
  have htwo := phase_square_of_non_gaussian (hd t) htd (hs t) (a t) (b t)
    (by rfl) (hzi t) (phase_fourth_of_rational_trace hpow htrace)
  apply angle_of_phase_square
  rw [← hw, ← map_pow, htwo, map_one]

/-- The non-Gaussian constraints and the total angle also force
the Gaussian block, when present, to be a multiple of π/2. -/
theorem all_block_angles {ι : Type*} (d : ι → ℕ) (θ : ι → ℝ)
    (hd : ∀ j, Squarefree (d j)) (hinj : Function.Injective d)
    (a b : ι → ℚ)
    (hpos : ∀ j, Complex.exp (2 * (θ j : ℂ) * Complex.I) =
      (a j : ℂ) + (b j : ℂ) * chordRadical (d j))
    (hneg : ∀ j, Complex.exp (-(2 * (θ j : ℂ) * Complex.I)) =
      (a j : ℂ) - (b j : ℂ) * chordRadical (d j))
    (s : Finset ι) (hsum : ∑ j ∈ s, θ j = π) (t : ι) (ht : t ∈ s) :
    ∃ m : ℤ, θ t = (m : ℝ) * π / 2 := by
  classical
  have hnon j (hj : j ∈ s) (hjd : d j ≠ 1) :=
    block_angles_of_phase_product d θ hd hinj a b hpos hneg s j hj hjd hsum
  by_cases h : d t = 1
  · have hrest : ∀ j ∈ s.erase t, ∃ m : ℤ, θ j = (m : ℝ) * π / 2 := by
      intro j hj
      obtain ⟨hjt, hjs⟩ := Finset.mem_erase.mp hj
      exact hnon j hjs (fun he => hjt (hinj (he.trans h.symm)))
    choose m hm using hrest
    let f : ι → ℤ := fun j => if hj : j ∈ s.erase t then m j hj else 0
    have hsum' : ∑ j ∈ s.erase t, θ j = ((∑ j ∈ s.erase t, f j : ℤ) : ℝ) * π / 2 := by
      push_cast
      rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj => by simpa only [f, dif_pos hj] using hm j hj
    have ht' := Finset.sum_erase_add s θ ht
    rw [hsum', hsum] at ht'
    refine ⟨2 - ∑ j ∈ s.erase t, f j, ?_⟩
    push_cast only [Int.cast_sub, Int.cast_ofNat]
    linarith
  · exact hnon t ht h

end A398490

namespace A398490

open scoped Real
open OMA.S_oeis_a398490

/-- Group the primitive chords by squarefree class and apply the phase
relation to the resulting block half-angle sums. -/
theorem chord_partition_quadrants {k : ℕ} (d a b M : Fin k → ℕ) (θ : Fin k → ℝ)
    (hd : ∀ j, Squarefree (d j)) (hM : ∀ j, 0 < M j)
    (hnorm : ∀ j, (a j)^2 + d j * (b j)^2 = (M j)^2)
    (hθ : ∀ j, 0 ≤ θ j) (hsum : ∑ j, θ j = π)
    (hsin : ∀ j, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    ∀ t : Fin k, ∃ m : ℤ, (∑ j with d j = d t, θ j) = (m : ℝ) * π / 2 := by
  classical
  let cls : Fin k → {n : ℕ // Squarefree n} := fun j => ⟨d j, hd j⟩
  let s := Finset.univ.image cls
  let A : {n : ℕ // Squarefree n} → ℝ := fun n => ∑ j with cls j = n, θ j
  have hbound j : θ j ≤ π := by
    rw [← hsum]
    exact Finset.single_le_sum (fun l _ => hθ l) (Finset.mem_univ j)
  have hp (n : {n : ℕ // Squarefree n}) : ∃ x y : ℚ,
      Complex.exp (2 * (A n : ℂ) * Complex.I) =
        (x : ℂ) + (y : ℂ) * chordRadical (n : ℕ) ∧
      Complex.exp (-(2 * (A n : ℂ) * Complex.I)) =
        (x : ℂ) - (y : ℂ) * chordRadical (n : ℕ) := by
    apply block_phase_pair
    intro j hj
    have he : d j = (n : ℕ) := congrArg Subtype.val (Finset.mem_filter.mp hj).2
    rw [← he]
    exact chord_phase_pair (hM j) (hθ j) (hbound j) (hnorm j) (hsin j)
  choose x y hpos hneg using hp
  have htotal : ∑ n ∈ s, A n = π := by
    rw [← hsum]
    exact Finset.sum_fiberwise_of_maps_to
      (fun j hj => Finset.mem_image_of_mem cls hj) θ
  intro t
  obtain ⟨m, hm⟩ := all_block_angles Subtype.val A Subtype.property Subtype.val_injective
    x y hpos hneg s htotal (cls t) (Finset.mem_image_of_mem cls (Finset.mem_univ t))
  refine ⟨m, ?_⟩
  simpa only [A, Subtype.ext_iff] using hm

/-- Every inscribed polygon admits primitive chord coordinates and its
squarefree classes have half-angle sums in multiples of π/2. A diameter
is represented by the rational phase in the Gaussian class. -/
theorem inscribable_quadrant_partition {r k : ℕ} (hr : 0 < r) (h : Inscribable r k) :
    ∃ (d a b M : Fin k → ℕ) (θ : Fin k → ℝ),
      (∀ j, Squarefree (d j) ∧ 0 < a j ∧ 0 < M j ∧ M j ∣ 2 * r ∧
        (a j).Coprime (b j) ∧ (a j)^2 + d j * (b j)^2 = (M j)^2 ∧
        Real.sin (θ j) = (a j : ℝ) / (M j : ℝ) ∧
        (b j = 0 → d j = 1 ∧ a j = 1 ∧ M j = 1)) ∧
      (∀ j, 0 < θ j) ∧ (∑ j, θ j) = π ∧
      ∀ t, ∃ m : ℤ, (∑ j with d j = d t, θ j) = (m : ℝ) * π / 2 := by
  obtain ⟨side, θ, hside, hθ, hsum, hchord⟩ := half_angles_of_inscribable h
  have hcoords (j : Fin k) : ∃ d a b M : ℕ,
      Squarefree d ∧ 0 < a ∧ 0 < M ∧ M ∣ 2 * r ∧ a.Coprime b ∧
        a^2 + d * b^2 = M^2 ∧ Real.sin (θ j) = (a : ℝ) / (M : ℝ) ∧
          (b = 0 → d = 1 ∧ a = 1 ∧ M = 1) := by
    by_cases he : side j = 2 * r
    · have hreal : (side j : ℝ) = 2 * (r : ℝ) := by exact_mod_cast he
      have hr' : 2 * (r : ℝ) ≠ 0 := by positivity
      have hs : Real.sin (θ j) = 1 :=
        mul_left_cancel₀ hr' ((hchord j).symm.trans (by simpa using hreal))
      exact ⟨1, 1, 0, 1, by simp [hs]⟩
    · obtain ⟨d, a, b, M, hd, ha, hb, hM, hdiv, hc, hn, hs⟩ :=
        primitive_data_of_chord (hside j).1 (lt_of_le_of_ne (hside j).2 he) (hchord j)
      exact ⟨d, a, b, M, hd, ha, hM, hdiv, hc, hn, hs, fun hz => (hb.ne' hz).elim⟩
  choose d a b M hdata using hcoords
  refine ⟨d, a, b, M, θ, hdata, hθ, hsum, ?_⟩
  simp only [forall_and] at hdata
  obtain ⟨hd, _, hM, _, _, hnorm, hsin, _⟩ := hdata
  exact chord_partition_quadrants d a b M θ hd hM hnorm (fun j => (hθ j).le) hsum hsin

/-- A nonempty block takes either half or all of the polygon's half-angle sum. -/
theorem block_angle_half_or_full {k : ℕ} (d : Fin k → ℕ) (θ : Fin k → ℝ)
    (hp : ∀ j, 0 < θ j) (htotal : ∑ j, θ j = π) (t : Fin k)
    (hquad : ∃ m : ℤ, (∑ j with d j = d t, θ j) = (m : ℝ) * π / 2) :
    (∑ j with d j = d t, θ j) = π / 2 ∨ (∑ j with d j = d t, θ j) = π := by
  let s := Finset.univ.filter fun j => d j = d t
  have ht : t ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩
  have hpos : 0 < ∑ j ∈ s, θ j :=
    (hp t).trans_le (Finset.single_le_sum (fun j _ => (hp j).le) ht)
  have hle : ∑ j ∈ s, θ j ≤ π := by
    rw [← htotal]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => (hp j).le)
  obtain ⟨m, hm⟩ := hquad
  change (∑ j ∈ s, θ j) = _ at hm
  rw [hm] at hpos hle
  have hm0 : 0 < m := by
    exact_mod_cast (pos_of_mul_pos_left (by linarith : 0 < (m : ℝ) * π) Real.pi_pos.le)
  have hm2 : m ≤ 2 := by
    exact_mod_cast (le_of_mul_le_mul_right (by linarith : (m : ℝ) * π ≤ 2 * π) Real.pi_pos)
  obtain rfl | rfl : m = 1 ∨ m = 2 := by omega
  · left
    simpa using hm
  · right
    norm_num at hm
    linarith

/-- Apply the field certificate to an actual block of chord indices. -/
theorem certified_block_density {ι : Type*} (s : Finset ι) (i : Fin 8)
    (a b M : ι → ℕ) (θ : ι → ℝ) (q : ℤ)
    (hM : ∀ j ∈ s, 0 < M j) (hdiv : ∀ j ∈ s, M j ∣ 2 * 20119349125)
    (ha : ∀ j ∈ s, 0 < a j) (hcop : ∀ j ∈ s, (a j).Coprime (b j))
    (hnorm : ∀ j ∈ s, (a j)^2 + scoreField i * (b j)^2 = (M j)^2)
    (hθ : ∀ j ∈ s, 0 < θ j) (hle : ∑ j ∈ s, θ j ≤ π)
    (hquad : ∑ j ∈ s, θ j = (q : ℝ) * π / 2)
    (hsin : ∀ j ∈ s, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    (s.card : ℝ) ≤ 49 * ∑ j ∈ s, θ j := by
  classical
  let e := (Fintype.equivFin (↥s)).symm
  have he : (∑ j, θ (e j)) = ∑ j ∈ s, θ j :=
    (e.sum_comp (fun j => θ j)).trans (Finset.sum_coe_sort s θ)
  have h := certified_field_bound i (fun j => a (e j)) (fun j => b (e j)) (fun j => M (e j))
    (fun j => θ (e j)) q (fun j => hM _ (e j).property) (fun j => hdiv _ (e j).property)
    (fun j => ha _ (e j).property) (fun j => hcop _ (e j).property)
    (fun j => hnorm _ (e j).property) (fun j => hθ _ (e j).property)
    (he.trans_le hle) (he.trans hquad) (fun j => hsin _ (e j).property)
  simpa only [he, Fintype.card_coe] using h

/-- A common side-count bound per unit of half-angle adds over the partition. -/
theorem polygon_bound_of_block_density {k : ℕ} (d : Fin k → ℕ) (θ : Fin k → ℝ)
    (hangle : ∑ j, θ j = π)
    (hdensity : ∀ t : Fin k, ((Finset.univ.filter fun j => d j = d t).card : ℝ) ≤
      49 * ∑ j with d j = d t, θ j) :
    k < 154 := by
  classical
  let s := Finset.univ.image d
  let block (n : ℕ) := Finset.univ.filter fun j => d j = n
  have hmaps (j : Fin k) (hj : j ∈ Finset.univ) : d j ∈ s :=
    Finset.mem_image_of_mem d hj
  have hsum : (∑ n ∈ s, ∑ j ∈ block n, θ j) = π :=
    (Finset.sum_fiberwise_of_maps_to hmaps θ).trans hangle
  have hcard : (∑ n ∈ s, ((block n).card : ℝ)) = (k : ℝ) := by
    simpa only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin]
      using Finset.sum_fiberwise_of_maps_to hmaps (fun _ => (1 : ℝ))
  have hbound (n : ℕ) (hn : n ∈ s) :
      ((block n).card : ℝ) ≤ 49 * ∑ j ∈ block n, θ j := by
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hn
    exact hdensity t
  have h := Finset.sum_le_sum hbound
  rw [hcard, ← Finset.mul_sum, hsum] at h
  have hπ : π < (22 / 7 : ℝ) := by linarith [Real.pi_lt_d20]
  have hk : (k : ℝ) < 154 := by linarith
  exact_mod_cast hk

end A398490

namespace A398490

open scoped Real

private theorem exists_family {ι : Type*} {d : ℕ} (hd : Squarefree d)
    (a b M : ι → ℕ) (θ : ι → ℝ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (hcop : ∀ j, (a j).Coprime (b j)) (hnorm : ∀ j, (a j)^2+d*(b j)^2=(M j)^2)
    (hθ : ∀ j, 0 < θ j) (hle : ∀ j, θ j ≤ π)
    (hsin : ∀ j, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    ∃ P : ChordFamily ι d, P.angle = θ ∧
      ∀ j (i : Fin 3), |P.charge j i.succ| ≤ chargeLimit i := by
  classical
  choose e₂ e₅ e₁₇ e₁₈₁ h₂ h₅ h₁₇ h₁₈₁ hf using
    (fun j => denominator_powers (hdiv j))
  let e (j : ι) : Fin 4 → ℕ := ![e₂ j, e₅ j, e₁₇ j, e₁₈₁ j]
  have hfactor (j : ι) : (M j : ℤ) = ∏ i, cancellationPrime i ^ e j i := by
    have hh : (M j : ℤ) = 2^(e₂ j) * 5^(e₅ j) * 17^(e₁₇ j) * 181^(e₁₈₁ j) := by
      exact_mod_cast hf j
    simpa [cancellationPrime, e, Fin.prod_univ_succ, mul_assoc] using hh
  have chooseRoot (i : Fin 4) : ∃ r : ℤ, i ≠ 0 → (∃ j, 0 < e j i) →
      cancellationPrime i ∣ r^2+d ∧ ¬ cancellationPrime i ∣ 2*r := by
    by_cases h : i ≠ 0 ∧ ∃ j, 0 < e j i
    · obtain ⟨hi, j, hj⟩ := h
      have hp : cancellationPrime i ∣ (M j : ℤ) := by
        rw [hfactor]
        exact (dvd_pow_self _ hj.ne').trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
      have hp' : denominatorPrime i ∣ M j := by
        rw [← prime_cast] at hp
        exact_mod_cast hp
      have hs := splitTest_of_primitive_denominator hd (denominator_prime i)
        (hM j) hp' (hcop j) (hnorm j)
      obtain ⟨r, hr, hcheck⟩ := List.any_eq_true.mp hs
      have hlt := List.mem_range.mp hr
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at hcheck
      refine ⟨r, fun _ _ => ⟨?_, ?_⟩⟩
      · rw [← prime_cast]
        rw [pow_two]
        exact_mod_cast (Nat.dvd_of_mod_eq_zero hcheck.2 : denominatorPrime i ∣ r*r+d)
      · intro hbad
        rw [← prime_cast] at hbad
        have hbad' : denominatorPrime i ∣ 2*r := by exact_mod_cast hbad
        have hp2 : ¬ denominatorPrime i ∣ 2 := by
          fin_cases i <;> first | exact (hi rfl).elim | decide
        exact (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hcheck.1) hlt)
          (((denominator_prime i).dvd_mul.mp hbad').resolve_left hp2)
    · exact ⟨0, fun hi hj => (h ⟨hi, hj⟩).elim⟩
  choose root hr using chooseRoot
  let P : ChordFamily ι d :=
    ⟨a, b, M, θ, e, root, hM, hcop, hnorm, hfactor, h₂, hr, hθ, hle, hsin⟩
  refine ⟨P, rfl, fun j i => ?_⟩
  rw [P.abs_charge j i.succ (Fin.succ_ne_zero _)]
  fin_cases i
  · change (e₅ j : ℤ) ≤ 3
    exact_mod_cast h₅ j
  · change (e₁₇ j : ℤ) ≤ 3
    exact_mod_cast h₁₇ j
  · change (e₁₈₁ j : ℤ) ≤ 2
    exact_mod_cast h₁₈₁ j

private theorem score_fields_image : Finset.univ.image scoreField = candidateFields := by decide

/-- Every primitive squarefree block at the counterexample radius satisfies
the common side-count bound. -/
theorem primitive_block_density {d k : ℕ} (hd : Squarefree d)
    (a b M : Fin k → ℕ) (θ : Fin k → ℝ) (q : ℤ)
    (hM : ∀ j, 0 < M j) (hdiv : ∀ j, M j ∣ 2 * 20119349125)
    (ha : ∀ j, 0 < a j) (hcop : ∀ j, (a j).Coprime (b j))
    (hnorm : ∀ j, (a j)^2+d*(b j)^2=(M j)^2)
    (hθ : ∀ j, 0 < θ j) (hle : ∑ j, θ j ≤ π)
    (hquad : ∑ j, θ j = (q : ℝ)*π/2)
    (hsin : ∀ j, Real.sin (θ j) = (a j : ℝ) / (M j : ℝ)) :
    (k : ℝ) ≤ 49 * ∑ j, θ j := by
  by_cases hc : d ∈ candidateFields
  · rw [← score_fields_image] at hc
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc
    exact certified_field_bound i a b M θ q hM hdiv ha hcop hnorm hθ hle hquad hsin
  have hd1 : d ≠ 1 := by
    rintro rfl
    exact hc (by decide)
  have hj (j : Fin k) : θ j ≤ π :=
    (Finset.single_le_sum (fun i _ => (hθ i).le) (Finset.mem_univ j)).trans hle
  obtain ⟨P, hP, hb⟩ := exists_family hd a b M θ hM hdiv hcop hnorm hθ hj hsin
  subst θ
  by_cases h3 : d = 3
  · subst d
    exact P.eisenstein_block_density (fun j => (hb j 2).trans (by decide)) q hquad
  · by_contra! h
    exact hc (P.ordinary_dense_mem_candidates hd hd1 h3 hb q hquad h)

end A398490

namespace A398490

open OMA.S_oeis_a398490
open scoped Real

def radius : ℕ := 20119349125

/-- Once the upper bound is proved, the exact witness refutes the merged statement. -/
theorem disproof_of_bounds (witness : Inscribable radius 153)
    (upper : ∀ k, Inscribable radius k → k ≤ 153) :
    ¬ (type_of% @OMA.S_oeis_a398490.main) := by
  have hb : BddAbove {k | Inscribable radius k} := ⟨153, fun _ hk => upper _ hk⟩
  have hmax : a radius = 153 :=
    le_antisymm (csSup_le ⟨153, witness⟩ fun _ hk => upper _ hk) (le_csSup hb witness)
  intro h
  have he := h radius (by decide)
  rw [hmax] at he
  exact (by decide : ¬ Even (153 : ℕ)) he

/-- The four chord rotations have product −1 after their multiplicities. -/
theorem gaussian_product :
    (⟨889245, 3772⟩ : GaussianInt)^50 *
      (⟨4022352543, 110491576⟩ : GaussianInt)^39 *
      (⟨1183234076, 24665043⟩ : GaussianInt)^45 *
      (⟨20095739244, 974409283⟩ : GaussianInt)^19 =
    -(⟨889253^50 * 4023869825^39 * 1183491125^45 * 20119349125^19, 0⟩ :
      GaussianInt) := by
  decide +kernel

/-- The positive argument from primitive Pythagorean data has the required sine and cosine. -/
theorem arctan_rotation (x y r : ℝ) (hx : 0 < x) (hr : 0 < r)
    (hn : x ^ 2 + y ^ 2 = r ^ 2) :
    Real.cos (Real.arctan (y / x)) = x / r ∧
      Real.sin (Real.arctan (y / x)) = y / r := by
  have hs : Real.sqrt (1 + (y / x)^2) = r / x := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by positivity)]
    field_simp
    nlinarith
  rw [Real.cos_arctan, Real.sin_arctan, hs]
  constructor <;> field_simp

private noncomputable def angle1 : ℝ := Real.arctan (3772 / 889245)
private noncomputable def angle2 : ℝ := Real.arctan (110491576 / 4022352543)
private noncomputable def angle3 : ℝ := Real.arctan (24665043 / 1183234076)
private noncomputable def angle4 : ℝ := Real.arctan (974409283 / 20095739244)

private noncomputable def rotation (x y r : ℤ) : ℂ :=
  GaussianInt.toComplex ⟨x, y⟩ / (r : ℂ)

private theorem exp_of_arctan (x y r : ℤ) (hx : 0 < x) (hr : 0 < r)
    (hn : x ^ 2 + y ^ 2 = r ^ 2) :
    Complex.exp ((Real.arctan ((y : ℝ) / (x : ℝ)) : ℂ) * Complex.I) =
      rotation x y r := by
  obtain ⟨hc, hs⟩ := arctan_rotation x y r (by exact_mod_cast hx) (by exact_mod_cast hr)
    (by exact_mod_cast hn)
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, hc, hs, rotation,
    GaussianInt.toComplex_def']
  push_cast
  ring

private theorem normalized_product :
    rotation 889245 3772 889253 ^ 50 *
      rotation 4022352543 110491576 4023869825 ^ 39 *
      rotation 1183234076 24665043 1183491125 ^ 45 *
      rotation 20095739244 974409283 20119349125 ^ 19 = -1 := by
  have hp := congrArg GaussianInt.toComplex gaussian_product
  simp only [map_mul, map_pow, map_neg] at hp
  unfold rotation
  norm_num only [Int.cast_ofNat] at *
  simp only [div_pow]
  rw [div_mul_div_comm, div_mul_div_comm, div_mul_div_comm, hp]
  change -(GaussianInt.toComplex ⟨_, 0⟩) / _ = _
  rw [GaussianInt.toComplex_def']
  push_cast
  simp only [zero_mul, add_zero]
  norm_num

private theorem angle_sum : 50 * angle1 + 39 * angle2 + 45 * angle3 + 19 * angle4 = π := by
  let total := 50 * angle1 + 39 * angle2 + 45 * angle3 + 19 * angle4
  have he : Complex.exp ((total : ℂ) * Complex.I) = -1 := by
    change Complex.exp (((50 * angle1 + 39 * angle2 + 45 * angle3 + 19 * angle4 : ℝ) : ℂ) *
      Complex.I) = -1
    push_cast
    simp only [add_mul, mul_assoc, Complex.exp_add]
    norm_cast
    rw [show (50 : ℂ) = (50 : ℕ) by norm_num, show (39 : ℂ) = (39 : ℕ) by norm_num,
      show (45 : ℂ) = (45 : ℕ) by norm_num, show (19 : ℂ) = (19 : ℕ) by norm_num]
    simp only [Complex.exp_nat_mul]
    dsimp [angle1, angle2, angle3, angle4]
    have e1 := exp_of_arctan 889245 3772 889253 (by decide) (by decide) (by decide)
    have e2 := exp_of_arctan 4022352543 110491576 4023869825 (by decide) (by decide) (by decide)
    have e3 := exp_of_arctan 1183234076 24665043 1183491125 (by decide) (by decide) (by decide)
    have e4 := exp_of_arctan 20095739244 974409283 20119349125 (by decide) (by decide) (by decide)
    norm_num only [Int.cast_ofNat] at e1 e2 e3 e4
    rw [e1, e2, e3, e4]
    simpa [mul_assoc] using normalized_product
  have angle_bound (x y r : ℝ) (hx : 0 < x) (hy : 0 < y) (hr : 0 < r)
      (hn : x^2 + y^2 = r^2) :
      0 < Real.arctan (y / x) ∧ 2 / π * Real.arctan (y / x) ≤ y / r := by
    have h := Real.arctan_pos.mpr (div_pos hy hx)
    exact ⟨h, (Real.mul_le_sin h.le (Real.arctan_lt_pi_div_two _).le).trans_eq
      (arctan_rotation x y r hx hr hn).2⟩
  obtain ⟨ha, hA⟩ := angle_bound 889245 3772 889253 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hb, hB⟩ := angle_bound 4022352543 110491576 4023869825 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hc, hC⟩ := angle_bound 1183234076 24665043 1183491125 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨hd, hD⟩ := angle_bound 20095739244 974409283 20119349125 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have hlo : 0 < total := by dsimp [total, angle1, angle2, angle3, angle4]; linarith
  have hhi : total < 3 * π := by
    have ht : 2 / π * total < 6 := by
      dsimp [total, angle1, angle2, angle3, angle4]
      linarith [show (50 : ℝ) * (3772 / 889253) + 39 * (110491576 / 4023869825) +
        45 * (24665043 / 1183491125) + 19 * (974409283 / 20119349125) < 6 by norm_num]
    have hu := (div_lt_iff₀ Real.pi_pos).1 (show 2 * total / π < 6 by
      simpa [div_mul_eq_mul_div] using ht)
    linarith
  rw [← Complex.exp_pi_mul_I] at he
  obtain ⟨z, hz⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hreal : total = π + (z : ℝ) * (2 * π) := by
    simpa using congrArg Complex.im hz
  have hz0 : z = 0 := by
    by_contra h
    rcases lt_or_gt_of_ne h with hzneg | hzpos
    · have hz' : (z : ℝ) ≤ -1 := by exact_mod_cast (show z ≤ -1 by omega)
      have hm := mul_le_mul_of_nonneg_right hz' (show 0 ≤ 2 * π by positivity)
      linarith
    · have hz' : 1 ≤ (z : ℝ) := by exact_mod_cast (show 1 ≤ z by omega)
      have hm := mul_le_mul_of_nonneg_right hz' (show 0 ≤ 2 * π by positivity)
      linarith
  simpa [hz0] using hreal

private def fourBlocks {α : Type} (u v w z : α) : Fin 153 → α :=
  Fin.append (fun _ : Fin 50 => u)
    (Fin.append (fun _ : Fin 39 => v)
      (Fin.append (fun _ : Fin 45 => w) (fun _ : Fin 19 => z)))

private theorem fourBlocks_all {α : Type} {p : α → Prop} {u v w z : α}
    (hu : p u) (hv : p v) (hw : p w) (hz : p z) :
    ∀ i, p (fourBlocks u v w z i) := by
  unfold fourBlocks
  intro i
  refine Fin.addCases (m := 50) (n := 103) ?_
      (Fin.addCases (m := 39) (n := 64) ?_ (Fin.addCases (m := 45) (n := 19) ?_ ?_)) i
  · intro j; simpa using hu
  · intro j; simpa using hv
  · intro j; simpa using hw
  · intro j; simpa using hz

private theorem sum_append {m n : ℕ} (f : Fin m → ℝ) (g : Fin n → ℝ) :
    (∑ i, Fin.append f g i) = (∑ i, f i) + ∑ i, g i := by
  rw [Fin.sum_univ_add]
  simp

theorem polygon_153 : Inscribable radius 153 := by
  refine ⟨by decide, fourBlocks 170683000 1104915760 838611462 1948818566,
    fourBlocks (2 * angle1) (2 * angle2) (2 * angle3) (2 * angle4), ?_, ?_, ?_, ?_⟩
  · apply fourBlocks_all <;> decide
  · apply fourBlocks_all <;> apply mul_pos (by norm_num) <;>
      apply Real.arctan_pos.mpr <;> norm_num
  · have h1 := sum_append (fun _ : Fin 50 => 2 * angle1)
        (Fin.append (fun _ : Fin 39 => 2 * angle2)
          (Fin.append (fun _ : Fin 45 => 2 * angle3) (fun _ : Fin 19 => 2 * angle4)))
    have h2 := sum_append (fun _ : Fin 39 => 2 * angle2)
        (Fin.append (fun _ : Fin 45 => 2 * angle3) (fun _ : Fin 19 => 2 * angle4))
    have h3 := sum_append (fun _ : Fin 45 => 2 * angle3) (fun _ : Fin 19 => 2 * angle4)
    calc
      _ = _ := h1
      _ = _ := congrArg (fun t : ℝ => (∑ _ : Fin 50, 2 * angle1) + t) h2
      _ = _ := congrArg (fun t : ℝ => (∑ _ : Fin 50, 2 * angle1) + ((∑ _ : Fin 39, 2 * angle2) + t)) h3
      _ = _ := by
        simp [nsmul_eq_mul]
        linarith [angle_sum]
  · intro i
    unfold fourBlocks
    refine Fin.addCases (m := 50) (n := 103) ?_
      (Fin.addCases (m := 39) (n := 64) ?_ (Fin.addCases (m := 45) (n := 19) ?_ ?_)) i
    all_goals
      intro j
      simp [angle1, angle2, angle3, angle4, radius]
    · rw [(arctan_rotation 889245 3772 889253 (by norm_num) (by norm_num) (by norm_num)).2]
      norm_num
    · rw [(arctan_rotation 4022352543 110491576 4023869825
        (by norm_num) (by norm_num) (by norm_num)).2]
      norm_num
    · rw [(arctan_rotation 1183234076 24665043 1183491125
        (by norm_num) (by norm_num) (by norm_num)).2]
      norm_num
    · rw [(arctan_rotation 20095739244 974409283 20119349125
        (by norm_num) (by norm_num) (by norm_num)).2]
      norm_num

end A398490

namespace A398490

open OMA.S_oeis_a398490
open scoped Real

/-- The counterexample radius has no integer polygon with more than 153 sides. -/
theorem polygon_upper_bound (k : ℕ) (h : Inscribable radius k) : k ≤ 153 := by
  obtain ⟨d, a, b, M, θ, hdata, hθ, hsum, hpartition⟩ :=
    inscribable_quadrant_partition (by decide : 0 < radius) h
  suffices hlt : k < 154 by omega
  apply polygon_bound_of_block_density d θ hsum
  intro t
  classical
  let s := Finset.univ.filter fun j => d j = d t
  let e := (Fintype.equivFin (↥s)).symm
  have hclass (j : ↥s) : d j = d t := (Finset.mem_filter.mp j.property).2
  have he : (∑ j, θ (e j)) = ∑ j ∈ s, θ j :=
    (e.sum_comp (fun j => θ j)).trans (Finset.sum_coe_sort s θ)
  have hle : ∑ j ∈ s, θ j ≤ π := by
    rw [← hsum]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) (fun j _ _ => (hθ j).le)
  obtain ⟨q, hq⟩ := hpartition t
  change (∑ j ∈ s, θ j) = _ at hq
  have hbound := primitive_block_density (hdata t).1
    (fun j => a (e j)) (fun j => b (e j)) (fun j => M (e j)) (fun j => θ (e j)) q
    (fun j => (hdata (e j)).2.2.1) (fun j => (hdata (e j)).2.2.2.1)
    (fun j => (hdata (e j)).2.1) (fun j => (hdata (e j)).2.2.2.2.1)
    (fun j => by rw [← hclass (e j)]; exact (hdata (e j)).2.2.2.2.2.1)
    (fun j => hθ (e j)) (he.trans_le hle) (he.trans hq)
    (fun j => (hdata (e j)).2.2.2.2.2.2.1)
  simpa only [he, Fintype.card_coe] using hbound

/-- The verified 153-sided polygon refutes the conjecture at an odd radius. -/
theorem counterexample : ¬ (type_of% @OMA.S_oeis_a398490.main) :=
  disproof_of_bounds polygon_153 polygon_upper_bound

end A398490

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a398490.main) :=
  A398490.counterexample
