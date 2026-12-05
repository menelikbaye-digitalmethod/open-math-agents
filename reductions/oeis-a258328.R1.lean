import OMAStatements.S_oeis_a258328
namespace OMA.ThetaResidues
open OMA.S_oeis_a258328 Nat Finset

private lemma one_le_oddSum {n : ℕ} (hn : 0<n) : 1≤((∑ d ∈ (n : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ) := by
  apply Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _)
  exact Finset.mem_filter.mpr ⟨Nat.one_mem_divisors.mpr hn.ne',by decide⟩

private lemma bad_class {p : ℕ} (odd : Odd p) (h : ¬(p%12=1 ∨ p%12=3 ∨ p%12=9 ∨ p%12=11)) : p%12=5 ∨ p%12=7 := by
  obtain ⟨k,hk⟩ := odd
  omega

/-- The product of any two excluded prime residues is again favourable. -/
private lemma good_mul {p q : ℕ} (hp : p%12=5 ∨ p%12=7) (hq : q%12=5 ∨ q%12=7) : ((p*q)%12=1 ∨ (p*q)%12=3 ∨ (p*q)%12=9 ∨ (p*q)%12=11) := by
  rcases hp with hp|hp <;> rcases hq with hq|hq <;> simp [Nat.mul_mod p q 12,hp,hq]

private lemma oddSum_one {n : ℕ} (hn : 1<n) (ho : Odd n) :
    ((∑ d ∈ (n : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ)=1 ↔ n.Prime ∧ (n%12=5 ∨ n%12=7) := by
  constructor
  · intro h
    have exclude (d : ℕ) (dv : d∣n) (dl : 1<d) : ¬(d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11) := by
      intro hd
      have mem : d∈n.divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)) := Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dv,by omega⟩,hd⟩
      have w := Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) mem
      change d≤((∑ d ∈ (n : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ) at w
      omega
    refine ⟨?_,bad_class ho (exclude n (dvd_refl n) hn)⟩
    by_contra np
    let p := n.minFac
    let r := n/p
    have pp : p.Prime := Nat.minFac_prime (by omega)
    have dv : p∣n := Nat.minFac_dvd _
    have fac : p*r=n := Nat.mul_div_cancel' dv
    have rpos : 0<r := Nat.div_pos (Nat.le_of_dvd (by omega) dv) pp.pos
    have r_ne : r≠1 := by intro one;exact np (by simpa [←fac,one] using pp)
    let q := r.minFac
    have qp : q.Prime := Nat.minFac_prime r_ne
    have qd : q∣r := Nat.minFac_dvd _
    have rd : r∣n := fac ▸ dvd_mul_left r p
    have pn := bad_class (ho.of_dvd_nat dv) (exclude p dv pp.one_lt)
    have qn := bad_class (ho.of_dvd_nat (qd.trans rd)) (exclude q (qd.trans rd) qp.one_lt)
    have pqd : p*q ∣ n := fac ▸ Nat.mul_dvd_mul_left p qd
    exact exclude (p*q) pqd (Nat.one_lt_mul_iff.mpr ⟨pp.pos,qp.pos,Or.inl pp.one_lt⟩) (good_mul pn qn)
  · rintro ⟨hp,hres⟩
    have bad : ¬(n%12=1 ∨ n%12=3 ∨ n%12=9 ∨ n%12=11) := by omega
    simp [Nat.Prime.divisors hp,Finset.filter_insert,Finset.filter_singleton,bad,show (1%12=1 ∨ 1%12=3 ∨ 1%12=9 ∨ 1%12=11) by decide]

private lemma three_square {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    ¬ IsSquare (3 : ZMod p) ↔ p%12=5 ∨ p%12=7 := by
  have : Fact p.Prime := ⟨hp⟩
  by_cases eq : p=3
  · subst p;decide
  have hp3 : ¬3∣p := by
    intro dv
    exact eq ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp dv).symm
  have z3 : IsSquare (p : ZMod 3) ↔ p%3≠2 := by
    have pv : (p : ZMod 3)=((p%3 : ℕ):ZMod 3) := (ZMod.natCast_mod p 3).symm
    rw [pv]
    have bound := Nat.mod_lt p (by decide : 0<3)
    interval_cases h : p%3 <;> decide
  have oddval := Nat.odd_iff.mp ho
  by_cases four : p%4=1
  · have w := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (p:=p) (q:=3) four (by decide)
    rw [show (3:ZMod p)=((3:ℕ):ZMod p) by norm_num,w,z3]
    omega
  · have w := ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_three (p:=p) (q:=3) (by omega) (by decide) eq
    rw [show (3:ZMod p)=((3:ℕ):ZMod p) by norm_num,w,z3]
    omega


private lemma dsum_bounds {m : ℕ} (hm : 0 < m) : ((∑ d ∈ (m : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ) ≤ ((∑ d ∈ (m : ℕ).divisors, d) : ℕ) ∧ m ≤ ((∑ d ∈ (m : ℕ).divisors, d) : ℕ) := by
  constructor
  · exact Finset.sum_le_sum_of_subset (f:=id) (Finset.filter_subset _ _)
  · exact Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩)

private lemma unit_sums : ((∑ d ∈ (1 : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ)=1 ∧ ((∑ d ∈ (1 : ℕ).divisors, d) : ℕ)=1 ∧ ((∑ d ∈ (1 : ℕ).divisors.filter (fun d => 3∣d), d) : ℕ)=0 := by decide

theorem classify
    (oddCoeff : ∀ m : ℕ, Odd m → a m=((∑ d ∈ (m : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ))
    (evenCoeff : ∀ e m : ℕ, Odd m → a (2^(e+1)*m) =
      (((∑ d ∈ (m : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ) : ℚ)-2*(((∑ d ∈ (m : ℕ).divisors, d) : ℕ) : ℚ)-((2:ℚ)^(e+2)-4)*(((∑ d ∈ (m : ℕ).divisors.filter (fun d => 3∣d), d) : ℕ) : ℚ)) :
    type_of% @OMA.S_oeis_a258328.main := by
  have power (e : ℕ) : a (2^(e+1)) = -1 := by
    have eq := evenCoeff e 1 (by decide)
    rw [unit_sums.1,unit_sums.2.1,unit_sums.2.2] at eq
    norm_num at eq
    exact eq
  have low (e m : ℕ) (ho : Odd m) (hm : 1 < m) : a (2^(e+1)*m) < -1 := by
    rw [evenCoeff e m ho]
    obtain ⟨le,ge⟩ := dsum_bounds (show 0 < m by omega)
    have le' : (((∑ d ∈ (m : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ) : ℚ) ≤ ((∑ d ∈ (m : ℕ).divisors, d) : ℕ) := by exact_mod_cast le
    have ge' : (1:ℚ) < ((∑ d ∈ (m : ℕ).divisors, d) : ℕ) := by exact_mod_cast (lt_of_lt_of_le hm ge)
    have hp : (4:ℚ) ≤ 2^(e+2) := by
      rw [pow_add];have := one_le_pow₀ (show (1:ℚ) ≤ 2 by norm_num) (n:=e);nlinarith
    have pos := mul_nonneg (sub_nonneg.mpr hp) (show 0 ≤ (((∑ d ∈ (m : ℕ).divisors.filter (fun d => 3∣d), d) : ℕ):ℚ) by positivity)
    linarith
  constructor
  · intro n hn
    constructor
    · intro h
      obtain ⟨e,m,om,rfl⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
      cases e with
      | zero =>
        simp only [pow_zero,one_mul] at h
        rw [oddCoeff m om] at h
        have w : 0 ≤ (((∑ d ∈ (m : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ) : ℚ) := by positivity
        linarith
      | succ e =>
        by_cases m1 : m=1
        · exact ⟨e+1,by omega,by simp [m1]⟩
        · have mp := om.pos
          exact False.elim ((low e m om (by omega)).ne h)
    · rintro ⟨k,positive,rfl⟩
      obtain ⟨e,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      exact power e
  · intro n hn
    by_cases ho : Odd n
    · rw [oddCoeff n ho,show (((∑ d ∈ (n : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ):ℚ)=1 ↔ ((∑ d ∈ (n : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ)=1 by exact_mod_cast Iff.rfl,oddSum_one (by omega) ho]
      exact and_congr_right (fun hp => (three_square hp ho).symm)
    · obtain ⟨e,m,om,rep⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n≠0)
      have en : e≠0 := by rintro rfl; apply ho;simpa [rep] using om
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero en
      have neq : a n ≠ 1 := by
        rw [rep]
        by_cases m1 : m=1
        · rw [m1,mul_one,power];norm_num
        · have mp := om.pos; linarith [low j m om (by omega)]
      have other : ¬(n.Prime ∧ ¬ IsSquare (3:ZMod n)) := by
        rintro ⟨np,ns⟩
        have n2 := np.eq_two_or_odd.resolve_right (fun h => ho (Nat.odd_iff.mpr h))
        rw [n2] at ns
        exact ns (by decide)
      simp [neq,other]

end OMA.ThetaResidues

namespace OMA.ThetaResidues
open PowerSeries Finset
private lemma inv_prefix {f g : ℚ⟦X⟧} {N : ℕ} (h : ∀ j≤N, coeff j f=coeff j g) :
    ∀ j≤N,coeff j f⁻¹=coeff j g⁻¹ := by
  have constants : constantCoeff f=constantCoeff g := by simpa using h 0 (Nat.zero_le N)
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro le
    rw [coeff_inv j f,coeff_inv j g,constants]
    split
    · rfl
    · congr 1
      apply Finset.sum_congr rfl
      intro x mem
      have sum := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
      split
      next lt => rw [h x.1 (by omega),ih x.2 lt (by omega)]
      next => rfl

theorem logCoeff_prefix {f g : ℚ⟦X⟧} {n : ℕ} (h : ∀ j≤n,coeff j f=coeff j g) :
    coeff n (X * derivative ℚ f * f⁻¹)=coeff n (X * derivative ℚ g * g⁻¹) := by
  rw [coeff_mul,coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i,j⟩ mem
  have bound : i+j=n := Finset.HasAntidiagonal.mem_antidiagonal.mp mem
  have inv := inv_prefix h j (by omega)
  change coeff i (X*derivative ℚ f) * coeff j f⁻¹=coeff i (X*derivative ℚ g)*coeff j g⁻¹
  rw [inv]
  cases i with
  | zero => simp
  | succ i =>
    rw [mul_comm X (derivative ℚ f),mul_comm X (derivative ℚ g)]
    simp [coeff_derivative,h (i+1) (by omega)]

end OMA.ThetaResidues

namespace OMA.R_oeis_a258328_R1
open PowerSeries OMA.S_oeis_a258328 OMA.ThetaResidues

/-- The degree-N form of Theorem 3, Cooper and Hirschhorn (2001).
Its numerator factors have residues 0,2,6,10 modulo 12 and its denominator
factors have residues 1,3,9,11. -/
def H1 : Prop :=
  let P : ℕ → ℚ⟦X⟧ := fun N => ∏ d ∈ Finset.Icc 1 N,
    if d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11 then (1-PowerSeries.X^d : ℚ⟦X⟧)⁻¹
    else if d%4=2 ∨ d%12=0 then 1-PowerSeries.X^d else 1
  ∀ N j : ℕ, j≤N → coeff j F=coeff j (P N)

/-- Arithmetic form of the logarithmic derivative of the finite Euler product.
It contains neither the theta series nor its sequence of coefficients. -/
def H2 : Prop :=
  let P : ℕ → ℚ⟦X⟧ := fun N => ∏ d ∈ Finset.Icc 1 N,
    if d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11 then (1-PowerSeries.X^d : ℚ⟦X⟧)⁻¹
    else if d%4=2 ∨ d%12=0 then 1-PowerSeries.X^d else 1
  let L : ℕ → ℚ := fun n => coeff n ((X : ℚ⟦X⟧) * derivative ℚ (P n) * (P n)⁻¹)
  (∀ m : ℕ, Odd m → L m=((∑ d ∈ (m : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ)) ∧
  (∀ e m : ℕ, Odd m → let n := 2^(e+1)*m
    L n=(((∑ d ∈ (m : ℕ).divisors.filter (fun d => (d%12=1 ∨ d%12=3 ∨ d%12=9 ∨ d%12=11)), d) : ℕ):ℚ)-2*(((∑ d ∈ (m : ℕ).divisors, d) : ℕ):ℚ)-
      ((2:ℚ)^(e+2)-4)*(((∑ d ∈ (m : ℕ).divisors.filter (fun d => 3∣d), d) : ℕ):ℚ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258328.main := by
  intro prodIdent coeffs
  exact classify (fun m om => (logCoeff_prefix (prodIdent m)).trans (coeffs.1 m om))
    (fun e m om => (logCoeff_prefix (prodIdent _)).trans (coeffs.2 e m om))
end OMA.R_oeis_a258328_R1
