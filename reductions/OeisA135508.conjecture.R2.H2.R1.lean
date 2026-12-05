import OMAReductions.R_OeisA135508_conjecture_R2

/-!
# The square-divisor case of McEachen's prime recurrence

MattGaiser's reduction R2 supplies the balanced-semiprime step and its
recurrence and persistence lemmas. MacChan1203 observed in root desk note
145944 that when q is absent just before q², the multiplier is q²+2.

If r divides q²+2, that multiplier supplies r. Thus q or r divides every
term from q² onward. For primes 5 ≤ q ≤ r with p−2 = qr this gives
McEachen's original equality at p−1 when p is prime. The proof below
discharges H1. The remaining H2 has r ∤ q²+2.
-/

-- uses note #145944

namespace OeisA135508.SquareIndex

open OMA.R_OeisA135508_conjecture_R2 (x_succ_fact divides_later target_of_noncoprime)

/-- At the square of a prime, the term is divisible by the prime or by its square plus two. -/
theorem at_square {q : ℕ} (hq : q.Prime) :
    q ∣ x (q^2) ∨ q^2 + 2 ∣ x (q^2) := by
  have hsq : 2 ≤ q^2 := (by decide : 2 ≤ 2^2).trans (Nat.pow_le_pow_left hq.two_le 2)
  by_cases present : q ∣ x (q^2 - 1)
  · exact Or.inl (divides_later (by omega : 1 ≤ q^2 - 1) (Nat.sub_le _ _) present)
  · right
    have cop : Nat.Coprime (x (q^2 - 1)) (q^2) := hq.coprime_pow_of_not_dvd present
    have step := x_succ_fact (q^2 - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ q^2), cop.gcd_eq_one, Nat.div_one,
      Nat.add_comm 2 (q^2)] at step
    rw [step]
    exact dvd_mul_left _ _

/-- Any divisor of q²+2 gives the same alternative at every index from q² onwards. -/
theorem factor_by {q r n : ℕ} (hq : q.Prime) (square : r ∣ q^2 + 2) (bound : q^2 ≤ n) :
    q ∣ x n ∨ r ∣ x n := by
  have positive : 1 ≤ q^2 := pow_pos hq.pos 2
  obtain left | right := at_square hq
  · exact Or.inl (divides_later positive bound left)
  · exact Or.inr (divides_later positive bound (square.trans right))

/-- In the original sequence a, a prime p with the indicated factorization occurs at p−1. -/
theorem mceachen_of_factorization {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (h5 : 5 ≤ q) (order : q ≤ r) (factor : p - 2 = q*r) (square : r ∣ q^2 + 2) :
    a (p - 1) = p := by
  have different : q ≠ r := by
    rintro rfl
    have htwo : q ∣ 2 := (Nat.dvd_add_iff_right (dvd_pow_self q (by decide : 2 ≠ 0))).mpr square
    have := Nat.le_of_dvd (by decide : 0 < 2) htwo
    omega
  have before : q^2 < q*r := by
    simpa only [pow_two] using Nat.mul_lt_mul_of_pos_left (lt_of_le_of_ne order different) hq.pos
  have qle : q ≤ q*r := by simpa using Nat.mul_le_mul_left q hr.one_le
  apply target_of_noncoprime hp (by omega)
  rw [show p - 3 = q*r - 1 by omega, factor]
  obtain left | right := factor_by hq square (show q^2 ≤ q*r - 1 by omega)
  · exact Nat.not_coprime_of_dvd_of_dvd hq.one_lt left (dvd_mul_right q r)
  · exact Nat.not_coprime_of_dvd_of_dvd hr.one_lt right (dvd_mul_left r q)

end OeisA135508.SquareIndex

namespace OMA.R_OeisA135508_conjecture_R2_H2_R1

open OeisA135508

/-- The larger prime divides the square of the smaller prime plus two. -/
def H1 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → 5 ≤ q → q ≤ r → r < q^2 →
    (q*r+2).Prime → r ∣ q^2+2 → q ∣ x (q*r) ∨ r ∣ x (q*r)

/-- The complementary balanced semiprimes. -/
def H2 : Prop :=
  ∀ q r : ℕ, q.Prime → r.Prime → 5 ≤ q → q ≤ r → r < q^2 →
    (q*r+2).Prime → ¬ r ∣ q^2+2 → q ∣ x (q*r) ∨ r ∣ x (q*r)

/-- The square-divisor branch of the balanced-semiprime step. -/
theorem square_case : H1 := by
  intro q r hq _ _ order _ _ square
  exact OeisA135508.SquareIndex.factor_by hq square (by
    simpa only [pow_two] using Nat.mul_le_mul_left q order)

/-- The square case is already proved, so the complementary case suffices for the parent. -/
theorem remaining_iff_parent : H2 ↔ OMA.R_OeisA135508_conjecture_R2.H2 := by
  constructor
  · intro other q r hq hr h5 order upper hp
    by_cases divides : r ∣ q^2 + 2
    · exact square_case q r hq hr h5 order upper hp divides
    · exact other q r hq hr h5 order upper hp divides
  · intro parent q r hq hr h5 order upper hp _
    exact parent q r hq hr h5 order upper hp

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R2.H2 :=
  fun _ other => remaining_iff_parent.mp other

end OMA.R_OeisA135508_conjecture_R2_H2_R1
