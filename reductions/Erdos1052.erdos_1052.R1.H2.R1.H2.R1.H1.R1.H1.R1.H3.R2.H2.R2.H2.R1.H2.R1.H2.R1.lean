import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1_H2_R1

/-!
The negative Pell equation `x² + 1 = D y²` has a common divisor of all
positive first coordinates when `D > 2`. We descend by the inverse square
of a least solution. Absorbing a fixed prime square into `D` makes this
divisor nontrivial, so only finitely many prime bases can occur for each
remaining squarefree part.

The descent uses the elementary fundamental-solution argument for the
negative Pell equation. See Keith Conrad, *Pell's Equation, I*. A related
contraction for binary powers and the square-part extraction below are due
to @Aryan-Poonacha (PR #58763).
The even half-order problem and its hypotheses are due to @proxical (PR #73555).
The saturated 3-component is also used in PR #89242.
-/

-- Credit: @UlteriorAI

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1

/-- Multiplication by the inverse square of `a + b√D` preserves the negative
Pell equation and the first coordinate modulo `a`. -/
private theorem pellStep {D a b x y : ℤ} (hD : 0 < D) (ha : 0 < a)
    (hb : 0 < b) (hy : 0 ≤ y) (hax : a < x)
    (hab : D * b ^ 2 = a ^ 2 + 1) (hxy : D * y ^ 2 = x ^ 2 + 1) :
    ∃ X Y : ℤ, |X| < x ∧ X ^ 2 + 1 = D * Y ^ 2 ∧ a ∣ X - x := by
  have hx : 0 < x := ha.trans hax
  have hprod : (D*b*y)^2 = (a^2+1)*(x^2+1) := by
    calc
      _ = (D*b^2)*(D*y^2) := by ring
      _ = _ := by rw [hab, hxy]
  have hleft : a*x < D*b*y := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    nlinarith only [hprod, sq_nonneg a, sq_nonneg x]
  have hdiff : D*(b*x)^2 - D*(a*y)^2 = x^2 - a^2 := by
    linear_combination x^2 * hab - a^2 * hxy
  have hright : a*y < b*x := by
    apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
    apply (mul_lt_mul_iff_right₀ hD).mp
    linarith [(sq_lt_sq₀ ha.le hx.le).mpr hax]
  let A := 2*a^2 + 1
  let B := 2*a*b
  let X := A*x - D*B*y
  let Y := A*y - B*x
  have hunit : A^2 - D*B^2 = 1 := by
    dsimp [A, B]
    linear_combination -4*a^2 * hab
  have hnorm : X^2 - D*Y^2 = -1 := by
    calc
      _ = (A^2-D*B^2)*(x^2-D*y^2) := by dsimp [X,Y]; ring
      _ = -1 := by rw [hunit, one_mul]; linarith
  have hplus : X+x = 2*D*b*(b*x-a*y) := by
    dsimp [X, A, B]
    linear_combination -2*x * hab
  have hminus : x-X = 2*a*(D*b*y-a*x) := by dsimp [X,A,B]; ring
  have hlo : 0 < X+x := hplus ▸ mul_pos (by positivity) (sub_pos.mpr hright)
  have hhi : 0 < x-X := hminus ▸ mul_pos (by positivity) (sub_pos.mpr hleft)
  exact ⟨X, Y, abs_lt.mpr ⟨by omega, by omega⟩, by linarith,
    2*(a*x-D*b*y), by dsimp [X,A,B]; ring⟩

private theorem pellDivisor (D : ℕ) (hD : 2 < D)
    (hex : ∃ a b : ℕ, a^2+1 = D*b^2) :
    ∃ a : ℕ, 1 < a ∧ ∀ x y : ℕ, x^2+1 = D*y^2 → a ∣ x := by
  classical
  let a := Nat.find hex
  obtain ⟨b, hab⟩ := Nat.find_spec hex
  change a^2 + 1 = D*b^2 at hab
  have hb : 0 < b := by
    by_contra! hz
    simp [show b = 0 by omega] at hab
  have ha : 1 < a := by
    have hb₂ : 1 ≤ b^2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hb.ne')
    have hle : D ≤ a^2+1 := hab ▸ (by simpa using Nat.mul_le_mul_left D hb₂)
    by_contra! h
    have hsq : a^2 ≤ 1 := by simpa only [one_pow] using Nat.pow_le_pow_left h 2
    exact (not_le_of_gt hD) (hle.trans (Nat.add_le_add_right hsq 1))
  refine ⟨a, ha, ?_⟩
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro y hxy
    have hmin : a ≤ x := Nat.find_min' hex ⟨y, hxy⟩
    rcases hmin.eq_or_lt with eq | hlt
    · exact eq ▸ dvd_refl a
    obtain ⟨X,Y,hsmall,heq,hcong⟩ := pellStep (D := (D : ℤ)) (a := a)
      (b := b) (x := x) (y := y) (by positivity) (by positivity)
      (by positivity) (by positivity) (by exact_mod_cast hlt)
      (by exact_mod_cast hab.symm) (by exact_mod_cast hxy.symm)
    have hlt' : X.natAbs < x := by
      exact_mod_cast (show (X.natAbs : ℤ) < x by simpa only [Int.natCast_natAbs] using hsmall)
    have hsol : X.natAbs^2 + 1 = D*Y.natAbs^2 := by
      zify
      simpa only [Int.natCast_natAbs, sq_abs] using heq
    have hdX : (a : ℤ) ∣ X := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (ih _ hlt' _ hsol))
    exact Int.natCast_dvd_natCast.mp (by simpa only [sub_sub_cancel] using dvd_sub hdX hcong)

/-- For fixed coefficient above two, a prime-power first coordinate has a
prime base dividing a single integer depending only on the coefficient. -/
private theorem pellPrimeBound (D : ℕ) (hD : 2 < D) :
    ∃ B : ℕ, ∀ p k y : ℕ, p.Prime → (p^k)^2+1 = D*y^2 → p ≤ B := by
  classical
  by_cases hex : ∃ x y : ℕ, x^2+1 = D*y^2
  · obtain ⟨a, ha, hdiv⟩ := pellDivisor D hD hex
    refine ⟨a, ?_⟩
    intro p k y hp heq
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp (hdiv _ y heq)
    have hj0 : j ≠ 0 := by rintro rfl; simp_all
    rw [hj]
    exact Nat.le_self_pow hj0 p
  · exact ⟨0, fun p k y _ heq => (hex ⟨p^k, y, heq⟩).elim⟩

private theorem split_square (s B : ℕ) (hs : s ≠ 0)
    (good : ∀ q ∈ s.primeFactors, s.factorization q % 2 = 1 → q ≤ B) :
    ∃ D ≤ B.factorial, ∃ y : ℕ, D*y^2 = s := by
  classical
  let P := s.primeFactors
  let O := P.filter (fun q => s.factorization q % 2 = 1)
  let D := ∏ q ∈ O, q
  let y := ∏ q ∈ P, q^(s.factorization q/2)
  have hsO : O ⊆ Finset.Ico 1 (B+1) := by
    intro q hq
    obtain ⟨hq1,ho⟩ := Finset.mem_filter.mp hq
    have hp := (Nat.prime_of_mem_primeFactors hq1).pos
    exact Finset.mem_Ico.mpr ⟨hp, by have := good q hq1 ho; omega⟩
  have fac : (∏ q ∈ Finset.Ico 1 (B+1), q) = B.factorial := by
    exact Finset.prod_Ico_id_eq_factorial B
  have hd : D ∣ B.factorial := by
    rw [← fac]
    exact Finset.prod_dvd_prod_of_subset O _ id hsO
  refine ⟨D, Nat.le_of_dvd (Nat.factorial_pos _) hd, y, ?_⟩
  have rep : (∏ q ∈ P, q^s.factorization q) = s := Nat.prod_factorization_pow_eq_self hs
  have hprod : D = ∏ q ∈ P, (if s.factorization q % 2 = 1 then q else 1) := by
    dsimp [D,O]
    rw [Finset.prod_filter]
  rw [hprod]
  dsimp [y]
  rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Eq.trans ?_ rep
  apply Finset.prod_congr rfl
  intro q _
  rw [← pow_mul]
  split_ifs with ho
  · rw [← pow_succ']
    congr 1
    omega
  · rw [one_mul]
    congr 1
    omega

/-- Once a square of `r` has been removed, bounded primes of odd valuation
leave finitely many Pell coefficients. -/
private theorem boundedSquareSupport (r d B : ℕ) :
    ∃ M : ℕ, ∀ p t : ℕ, 2 ≤ r → Even d → p.Prime → p^d+1 = r^2*t →
      (∀ q ∈ t.primeFactors, t.factorization q % 2 = 1 → q ≤ B) → p ≤ M := by
  classical
  by_cases hr : 2 ≤ r
  · have hcoeff (j : ℕ) : 2 < r^2*(j+1) := by
      have hi : 4 ≤ r^2 := by simpa using Nat.pow_le_pow_left hr 2
      have hmul : r^2 ≤ r^2*(j+1) := by
        simpa using Nat.mul_le_mul_left (r^2) (show 1 ≤ j+1 by omega)
      omega
    choose f hf using fun j => pellPrimeBound _ (hcoeff j)
    refine ⟨(Finset.range (B.factorial+1)).sup f, ?_⟩
    intro p t _ hd hp heq hsmall
    have ht : t ≠ 0 := by rintro rfl; simp at heq
    obtain ⟨c, hcb, y, hcy⟩ := split_square t B ht hsmall
    cases c with
    | zero => simp at hcy; omega
    | succ c =>
      obtain ⟨k, hk⟩ := hd
      have hcurve : (p^k)^2+1 = (r^2*(c+1))*y^2 := by
        rw [pow_two, ← pow_add, ← hk, heq, ← hcy]
        ring
      exact (hf c p k y hp hcurve).trans
        (Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega)))
  · exact ⟨0, fun _ _ hr' => (hr hr').elim⟩

/-- The exponent congruence makes `p^d+1` an entire divisor of the shifted
component at `p`. Its odd prime factors therefore divide `n`. -/
private theorem shiftedComponent {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) (hres : n.factorization p % (2*d) = d) :
    p^d+1 ∣ 2*n := by
  have he : n.factorization p = d*(2*(n.factorization p / (2*d))+1) := by
    have heq := Nat.mod_add_div (n.factorization p) (2*d)
    rw [hres] at heq
    calc
      _ = d + 2*d*(n.factorization p / (2*d)) := heq.symm
      _ = _ := by ring
  have hodd : Odd (2*(n.factorization p / (2*d))+1) := ⟨_, rfl⟩
  have hdiv : p^d+1 ∣ p^n.factorization p+1 := by
    rw [he, pow_mul]
    simpa using hodd.nat_add_dvd_pow_add_pow (p^d) 1
  apply hdiv.trans
  rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn, Nat.add_comm (p^_) 1]
  exact Finset.dvd_prod_of_mem _ hp

private theorem witnessModFour {p d q : ℕ} (hq : q.Prime) (hq2 : 2 < q)
    (hd : Even d) (hdvd : q ∣ p^d+1) : q % 4 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨k, rfl⟩ := hd
  have hz := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
  push_cast at hz
  have hs : ((p : ZMod q)^k)^2 = -1 := by
    rw [pow_add] at hz
    rw [pow_two]
    exact eq_neg_of_add_eq_zero_left hz
  have h4 := ZMod.mod_four_ne_three_of_sq_eq_neg_one hs
  have ho := hq.odd_of_ne_two (by omega)
  rw [Nat.odd_iff] at ho
  omega

/-- A prime outside the repeated support occurs to the first power. -/
private theorem simpleExponent {n q : ℕ} (hn : n ≠ 0) (hq : q.Prime)
    (hdvd : q ∣ n) (hns : ¬ q^2 ∣ n) : n.factorization q = 1 := by
  have h1 : 1 ≤ n.factorization q :=
    (hq.pow_dvd_iff_le_factorization hn).mp (by simpa using hdvd)
  have h2 : ¬ 2 ≤ n.factorization q := fun h => hns ((hq.pow_dvd_iff_le_factorization hn).mpr h)
  omega

/-- The simple component at 5 already supplies the full 3-part of `2*n`. -/
private theorem simpleModThree {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (h5 : 5 ∣ n) (h3sq : ¬ 3^2 ∣ n) (h5sq : ¬ 5^2 ∣ n)
    (hq : q ∈ n.primeFactors) (hq5 : 5 < q) (he : n.factorization q = 1) :
    q % 3 = 1 := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hq3 : q % 3 ≠ 0 := by
    intro hz
    have heq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp
      (Nat.dvd_of_mod_eq_zero hz)
    omega
  by_contra hmod
  have hd : 3 ∣ 1+q := by omega
  have h5mem := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 5), h5, hn.2.ne'⟩
  have h5e := simpleExponent hn.2.ne' (by decide : Nat.Prime 5) h5 h5sq
  have hsub : ({5,q} : Finset ℕ) ⊆ n.primeFactors := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hpair := Finset.prod_dvd_prod_of_subset _ _ (fun z => 1+z^n.factorization z) hsub
  rw [Finset.prod_pair (by omega : 5 ≠ q), OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul hn] at hpair
  simp only [h5e, he, pow_one] at hpair
  have hboth : 3*3 ∣ 2*n := (Nat.mul_dvd_mul (by decide : 3 ∣ 1+5) hd).trans hpair
  exact h3sq ((by decide : Nat.Coprime (3*3) 2).dvd_of_dvd_mul_left hboth)

private theorem modTwelve {q : ℕ} (h3 : q % 3 = 1) (h4 : q % 4 = 1) : q % 12 = 1 := by
  have e3 := Nat.mod_mod_of_dvd q (by decide : 3 ∣ 12)
  have e4 := Nat.mod_mod_of_dvd q (by decide : 4 ∣ 12)
  have hlt := Nat.mod_lt q (by decide : 0 < 12)
  generalize q % 12 = s at *
  interval_cases s <;> omega

/-- A large prime of odd valuation in the shift is itself a repeated divisor of the unitary perfect number. -/
def H1 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ U : Finset ℕ, ∀ d : ℕ, ∃ B K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    U ⊆ S → r ∈ U → 2501/2500 < ∏ z ∈ U, (1 + 5 / (z : ℚ)) →
    ∀ p ∈ S, (∀ z ∈ U, z < p) → r^2 < p →
      1 < d → Even d → 4 ∣ r - 1 →
      orderOf (p : ZMod r) = 2 * d → n.factorization p % (2 * d) = d →
      (∃ q ∈ S, max (max B 250100) (U.sup id) < q ∧ q % 4 = 1 ∧
        (p^d+1).factorization q % 2 = 1) →
      ¬ r ^ (K + 1) ∣ p ^ d + 1

/-- A large simple divisor of the shift is congruent to one modulo twelve. -/
def H2 : Prop :=
  ∀ r : ℕ, r < 250100 → ∀ U : Finset ℕ, ∀ d : ℕ, ∃ B K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 1899 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 991 ∨ q = 1783) →
    223 ∣ n → 991 ∣ n → 1783 ∣ n → 48 ≤ padicValNat 2 n →
    2501 / 2500 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    S.card ≤ 20 → r ∈ S →
    (¬ r ∣ 2 ^ padicValNat 2 n + 1) →
    ((∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ r ∧ r ^ 2 ∣ p ^ n.factorization p + 1) ∨
      (∃ p ∈ n.primeFactors, ∃ q ∈ n.primeFactors, p ≠ q ∧ p ≠ 2 ∧ p ≠ r ∧ q ≠ 2 ∧ q ≠ r ∧
        r ∣ p ^ n.factorization p + 1 ∧ r ∣ q ^ n.factorization q + 1)) →
    U ⊆ S → r ∈ U → 2501/2500 < ∏ z ∈ U, (1 + 5 / (z : ℚ)) →
    ∀ p ∈ S, (∀ z ∈ U, z < p) → r^2 < p →
      1 < d → Even d → 4 ∣ r - 1 →
      orderOf (p : ZMod r) = 2 * d → n.factorization p % (2 * d) = d →
      (∃ q ∈ n.primeFactors, max (max B 250100) (U.sup id) < q ∧ q % 12 = 1 ∧
        n.factorization q = 1 ∧ q ∣ p^d+1) →
      ¬ r ^ (K + 1) ∣ p ^ d + 1

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1_H2_R1.H2 := by
  classical
  intro hrepeated hsimple r hr U d
  obtain ⟨B₁, K₁, h₁⟩ := hrepeated r hr U d
  obtain ⟨B₂, K₂, h₂⟩ := hsimple r hr U d
  let B := max (max (max B₁ B₂) 250100) (U.sup id)
  obtain ⟨M, hM⟩ := boundedSquareSupport r d B
  let K := max (max K₁ K₂) (M^d+1) + 1
  have hK₁ : K₁ ≤ K := (le_max_left K₁ K₂).trans ((le_max_left _ _).trans (Nat.le_succ _))
  have hK₂ : K₂ ≤ K := (le_max_right K₁ K₂).trans ((le_max_left _ _).trans (Nat.le_succ _))
  have hKM : M^d+1 ≤ K := (le_max_right _ _).trans (Nat.le_succ _)
  refine ⟨K, ?_⟩
  intro n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48
    ht hc hrS hno hs hUS hrU hU p hp hbig hp2 hd hev hfour hord hres hdeep
  obtain ⟨pp, hpne, hpsq⟩ := (hS p).mp hp
  have hrlarge := (hadm r hrS).1
  have hr2 : 2 ≤ r := (by decide : 2 ≤ 128).trans hrlarge
  have hrpos : 0 < r := (by decide : 0 < 2).trans_le hr2
  have hpMem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨pp, (dvd_pow_self p (by decide : 2 ≠ 0)).trans hpsq, hn.2.ne'⟩
  have hsmall i (hi : i ≤ K) : r^(i+1) ∣ p^d+1 :=
    (pow_dvd_pow r (Nat.add_le_add_right hi 1)).trans hdeep
  obtain ⟨t, heq⟩ := hsmall 1 (Nat.succ_le_succ (Nat.zero_le _))
  change p^d+1 = r^2*t at heq
  by_cases fresh : ∃ q ∈ t.primeFactors, B < q ∧ t.factorization q % 2 = 1
  · obtain ⟨q, hqt, hqB, hodd⟩ := fresh
    have qp := Nat.prime_of_mem_primeFactors hqt
    have hbig₁ : max (max B₁ 250100) (U.sup id) < q :=
      (max_le_max (max_le_max (le_max_left B₁ B₂) le_rfl) le_rfl).trans_lt hqB
    have hbig₂ : max (max B₂ 250100) (U.sup id) < q :=
      (max_le_max (max_le_max (le_max_right B₁ B₂) le_rfl) le_rfl).trans_lt hqB
    have hcut : 250100 < q := (le_max_right B₁ 250100).trans_lt ((le_max_left _ _).trans_lt hbig₁)
    have hq5 : 5 < q := (by decide : 5 < 250100).trans hcut
    have hq2 : 2 < q := (by decide : 2 < 5).trans hq5
    have hqr : r < q := hr.trans hcut
    have hdiv : q ∣ p^d+1 := heq ▸ dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hqt) _
    have hq4 := witnessModFour qp hq2 hev hdiv
    have hqn : q ∣ n :=
      ((Nat.coprime_primes qp Nat.prime_two).mpr hq2.ne').dvd_of_dvd_mul_left
        (hdiv.trans (shiftedComponent hn hpMem hres))
    have hqmem := Nat.mem_primeFactors.mpr ⟨qp,hqn,hn.2.ne'⟩
    by_cases hqS : q ∈ S
    · have hnot : ¬ q ∣ r^2 := fun h => (Nat.not_le_of_gt hqr)
          (Nat.le_of_dvd hrpos (qp.dvd_of_dvd_pow h))
      have hval : (p^d+1).factorization q = t.factorization q := by
        rw [heq, Nat.factorization_mul (pow_ne_zero _ hrpos.ne') (Nat.mem_primeFactors.mp hqt).2.2,
          Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hnot, zero_add]
      exact h₁ n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48
        ht hc hrS hno hs hUS hrU hU p hp hbig hp2 hd hev hfour hord hres
        ⟨q,hqS,hbig₁,hq4,hval ▸ hodd⟩ (hsmall K₁ hK₁)
    · have hsimpleq := simpleExponent hn.2.ne' qp hqn
          (fun hdvd => hqS ((hS q).mpr ⟨qp,hq2.ne',hdvd⟩))
      have hexclude (z : ℕ) (zp : z.Prime) (z2 : z ≠ 2) (hsmallz : z < 128) : ¬ z^2 ∣ n :=
        fun hz => (Nat.not_le_of_gt hsmallz) (hadm z ((hS z).mpr ⟨zp,z2,hz⟩)).1
      have hq3 := simpleModThree hn h5 (hexclude 3 (by decide) (by decide) (by decide))
        (hexclude 5 (by decide) (by decide) (by decide)) hqmem hq5 hsimpleq
      exact h₂ n hn hns S hS hadm hu h4 h3 h5 h7 h19 hN h16 h64 h31 hlo h223 h991 h1783 h48
        ht hc hrS hno hs hUS hrU hU p hp hbig hp2 hd hev hfour hord hres
        ⟨q,hqmem,hbig₂,modTwelve hq3 hq4,hsimpleq,hdiv⟩ (hsmall K₂ hK₂)
  · have hpb : p ≤ M := hM p t hr2 hev pp heq
        (fun q hqt hodd => le_of_not_gt (fun hq => fresh ⟨q,hqt,hq,hodd⟩))
    have hv := Nat.le_of_dvd (by positivity : 0 < p^d+1) hdeep
    have hpow : K+1 < r^(K+1) :=
      (K+1).lt_two_pow_self.trans_le (Nat.pow_le_pow_left hr2 _)
    have hcmp := Nat.add_le_add_right (Nat.pow_le_pow_left hpb d) 1
    exact hpow.not_ge (hv.trans (hcmp.trans (hKM.trans (Nat.le_succ K))))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R2_H2_R1_H2_R1_H2_R1


