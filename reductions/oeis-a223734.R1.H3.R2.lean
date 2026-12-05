import OMAReductions.R_oeis_a223734_R1
import Mathlib

/-!
# A finite cutoff for Heinz's three-square problem from class numbers

The class number of the order of discriminant -D counts primitive reduced
positive binary quadratic forms. The tie rule on the middle coefficient
counts each proper class once, also for nonfundamental discriminants.

Gauss's formula counts signed, ordered primitive ternary representations.
When all coordinates are nonzero at most 48 signed triples correspond to
one positive sorted triple. For n>3 the coordinate planes are disjoint
on primitive triples, with one copy of the primitive binary representations
on each plane. The binary count is zero when n=3 mod 4.

For n=1 or 2 mod 4 the number of genera of discriminant -4n is 2^k,
where k counts distinct odd primes dividing n. The genera have equal size.
When n has a primitive representation by two squares, the count with
order and signs is 4 times this same power of two. Thus if there are
three positive sorted triples, h(-4n) exceeds the genus number by at
most 12 in the binary-representable case. Divisibility then forces the
genus number to be at most 8, and the class number at most 20. In the
other binary case the class number is at most 12. For n=3 mod 8
the analogous bound on h(-n) is 6. The order table cuts the finite
verification off at floor(58843/4)=14710.

The genus comparison for the one-representation sibling A223732 appears
in desk note 1051382 by @loisperrigon and our earlier A223732 reduction
in PR 187689. Its bound h(-4n)≤8p gives 24 for three representations.
Here the power of two yields 20 and hence the finite cutoff 14710.

Gauss's formula: Paul Pollack, Not Always Buried Deep, (4.37),
https://www.pollack-math.net/NABDofficial.pdf .
Primitive binary count: J. Müller, Elementary Number Theory, Theorem 6.5,
https://www.math.rwth-aachen.de/homes/Juergen.Mueller/preprints/jm121.pdf .
Genus numbers for arbitrary discriminants: W. Kohnen, On the growth of
Fourier coefficients of Siegel cusp forms of degree two, section 3,
https://doi.org/10.1007/s40687-022-00348-w .
Order table: Janis Klaise, Orders in quadratic imaginary fields of small
class number, p. 19, https://warwick.ac.uk/fac/cross_fac/complexity/people/students/dtc/students2013/klaise/janis_klaise_ug_report.pdf .
Sequence: https://oeis.org/A223734 .
Credit: @i-qedaudit
-/

namespace OMA.R_oeis_a223734_R1_H3_R2
open OMA.S_oeis_a223734

/-- Gauss's primitive three-square formula, with the sign and permutation
bounds for positive sorted triples and the exact contribution of zeros. -/
def H1 : Prop := ∀ n : ℕ, 3<n →
  let h := fun D : ℕ ↦ {t : ℕ × ℤ × ℕ |
      0<t.1 ∧ t.1≤t.2.2 ∧ t.2.1.natAbs≤t.1 ∧
      ((t.2.1.natAbs=t.1 ∨ t.1=t.2.2) → 0≤t.2.1) ∧
      t.1.gcd (t.2.1.natAbs.gcd t.2.2)=1 ∧
      t.2.1.natAbs^2+D=4*t.1*t.2.2}.ncard
  let b := {u : ℤ × ℤ | u.1.natAbs^2+u.2.natAbs^2=n ∧ u.1.natAbs.gcd u.2.natAbs=1}.ncard
  let p := (reps n).ncard
  let r := if n%4=1 ∨ n%4=2 then 12*h (4*n) else if n%8=3 then 24*h n else 0
  (0<p → 3*b<r) ∧ r≤48*p+3*b ∧ (n%8=3 → b=0)

/-- Primitive sums of two squares and the genus divisor of h(-4n). -/
def H2 : Prop := ∀ n : ℕ, 3<n → (n%4=1 ∨ n%4=2) →
  let h := fun D : ℕ ↦ {t : ℕ × ℤ × ℕ |
      0<t.1 ∧ t.1≤t.2.2 ∧ t.2.1.natAbs≤t.1 ∧
      ((t.2.1.natAbs=t.1 ∨ t.1=t.2.2) → 0≤t.2.1) ∧
      t.1.gcd (t.2.1.natAbs.gcd t.2.2)=1 ∧
      t.2.1.natAbs^2+D=4*t.1*t.2.2}.ncard
  let b := {u : ℤ × ℤ | u.1.natAbs^2+u.2.natAbs^2=n ∧ u.1.natAbs.gcd u.2.natAbs=1}.ncard
  let g := 2^((n.primeFactors.erase 2).card)
  b=0 ∨ (b=4*g ∧ g ∣ h (4*n))

/-- Two bounds from the complete table of imaginary quadratic *orders*. -/
def H3 : Prop := ∀ D : ℕ, 0<D →
  let h := fun D : ℕ ↦ {t : ℕ × ℤ × ℕ |
      0<t.1 ∧ t.1≤t.2.2 ∧ t.2.1.natAbs≤t.1 ∧
      ((t.2.1.natAbs=t.1 ∨ t.1=t.2.2) → 0≤t.2.1) ∧
      t.1.gcd (t.2.1.natAbs.gcd t.2.2)=1 ∧
      t.2.1.natAbs^2+D=4*t.1*t.2.2}.ncard
  (0<h D ∧ h D≤6 → D≤4075) ∧
  (0<h D ∧ h D≤20 → D≤58843)

/-- The remaining bounded enumeration, in the original representation convention. -/
def H4 : Prop := ∀ n : ℕ, 6000<n → n≤14710 → ¬IsTerm n

private theorem small_order {h k : ℕ} (div : 2^k ∣ h) (lo : 2^k<h)
    (hi : h≤2^k+12) : h≤20 := by
  have dt : 2^k ∣ h-2^k := Nat.dvd_sub div dvd_rfl
  have lb := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) dt
  have p12 : 2^k≤12 := by omega
  have k3 : k≤3 := by
    by_contra! big
    have p16 := Nat.pow_le_pow_right (by decide : 0<2) big
    omega
  have p8 := Nat.pow_le_pow_right (by decide : 0<2) k3
  omega

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a223734_R1.H3 := by
  intro gauss genera table check n large term
  let h := fun D : ℕ ↦ {t : ℕ × ℤ × ℕ |
      0<t.1 ∧ t.1≤t.2.2 ∧ t.2.1.natAbs≤t.1 ∧
      ((t.2.1.natAbs=t.1 ∨ t.1=t.2.2) → 0≤t.2.1) ∧
      t.1.gcd (t.2.1.natAbs.gcd t.2.2)=1 ∧
      t.2.1.natAbs^2+D=4*t.1*t.2.2}.ncard
  let b := {u : ℤ × ℤ | u.1.natAbs^2+u.2.natAbs^2=n ∧ u.1.natAbs.gcd u.2.natAbs=1}.ncard
  let p := (reps n).ncard
  let r := if n%4=1 ∨ n%4=2 then 12*h (4*n) else if n%8=3 then 24*h n else 0
  have pk : p=3 := congrArg ENat.toNat term.2
  have info : (0<p → 3*b<r) ∧ r≤48*p+3*b ∧ (n%8=3 → b=0) :=
    gauss n (by omega)
  obtain ⟨lower,upper,bin3⟩ := info
  have low := lower (by omega)
  by_cases mod4 : n%4=1 ∨ n%4=2
  · have formula : r=12*h (4*n) := if_pos mod4
    rw [formula] at low upper
    have gen : b=0 ∨ (b=4*(2^((n.primeFactors.erase 2).card)) ∧
        2^((n.primeFactors.erase 2).card) ∣ h (4*n)) := genera n (by omega) mod4
    have lim : h (4*n) ≤ 20 := by
      rcases gen with zero | ⟨size,div⟩
      · omega
      · apply small_order div <;> omega
    have pos : 0<h (4*n) := by omega
    have cut := (table (4*n) (by omega)).2 ⟨pos,lim⟩
    exact check n large (by omega) term
  · by_cases mod8 : n%8=3
    · have formula : r=24*h n := by simp [r,mod4,mod8]
      have zero := bin3 mod8
      rw [formula] at low upper
      have pos : 0<h n := by omega
      have lim : h n≤6 := by omega
      have cut := (table n (by omega)).1 ⟨pos,lim⟩
      omega
    · have zero : r=0 := by simp [r,mod4,mod8]
      omega

end OMA.R_oeis_a223734_R1_H3_R2
