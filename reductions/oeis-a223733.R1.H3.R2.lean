import OMAReductions.R_oeis_a223733_R1
import Mathlib

/-!
# Two primitive positive three-square representations

This treats the unbounded step of Heinz's conjecture for OEIS A223733.
In residues 1 and 2 modulo 4, Gauss's signed count is 12 h(-4n).
The 3 coordinate planes contribute 3B where B is the primitive binary
count. Two positive unordered triples account for at most 96 signed
nonzero triples. If B=4g>0, genus theory gives g dividing h(-4n);
therefore 0<h(-4n)-g≤8 implies g≤8 and h(-4n)≤16. The same bound
holds if B=0. In residue 3 modulo 8, Gauss gives h(-n)≤4.

Klaise's table for all imaginary quadratic orders, p. 19, bounds the
absolute discriminants at class numbers up to 4 and 16 by 1555 and
35275. For discriminants -4n of the indicated residues the latter
bound sharpens to 4*3502. This refinement can be checked by listing
17 distinct primitive reduced forms for each eligible n from 3503
to floor(35275/4)=8818. These are witnesses to a lower bound on a
binary class number, independent of the three-square conjecture.

Earlier work on this exact tail: @hafidh561 identified the class-number
classification route in the November 29 A223733 desk note. The finite
form witnesses here make the needed cutoff explicit.

Related work: @loisperrigon's A223732 desk note 1051382 and the
A223732 reduction in PR 187689 use genus divisibility for general
positive multiplicity. The signed orbit and coordinate-plane bounds
are formalized in the companion A223734 work.

Sources: Gauss's formula in P. Pollack, Not Always Buried Deep, (4.37),
https://www.pollack-math.net/NABDofficial.pdf .
Primitive binary counts in J. Müller, Elementary Number Theory, Thm 6.5,
https://www.math.rwth-aachen.de/homes/Juergen.Mueller/preprints/jm121.pdf .
Genus formula in W. Kohnen, section 3, https://doi.org/10.1007/s40687-022-00348-w .
J. Klaise, Orders in quadratic imaginary fields of small class number,
https://warwick.ac.uk/fac/cross_fac/complexity/people/students/dtc/students2013/klaise/janis_klaise_ug_report.pdf .
Sequence: https://oeis.org/A223733 .
Credit: @i-qedaudit
-/

namespace OMA.R_oeis_a223733_R1_H3_R2
open OMA.S_oeis_a223733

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
  (0<h D ∧ h D≤4 → D≤1555) ∧
  (0<h D ∧ h D≤16 → D%16=4 ∨ D%16=8 → D≤14008)

private theorem small_order {h g : ℕ} (div : g ∣ h) (lo : g<h)
    (hi : h≤g+8) : h≤16 := by
  have dt : g ∣ h-g := Nat.dvd_sub div dvd_rfl
  have lb := Nat.le_of_dvd (Nat.sub_pos_of_lt lo) dt
  omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a223733_R1.H3 := by
  intro gauss genera table n large term
  let h := fun D : ℕ ↦ {t : ℕ × ℤ × ℕ |
      0<t.1 ∧ t.1≤t.2.2 ∧ t.2.1.natAbs≤t.1 ∧
      ((t.2.1.natAbs=t.1 ∨ t.1=t.2.2) → 0≤t.2.1) ∧
      t.1.gcd (t.2.1.natAbs.gcd t.2.2)=1 ∧
      t.2.1.natAbs^2+D=4*t.1*t.2.2}.ncard
  let b := {u : ℤ × ℤ | u.1.natAbs^2+u.2.natAbs^2=n ∧ u.1.natAbs.gcd u.2.natAbs=1}.ncard
  let p := (reps n).ncard
  let r := if n%4=1 ∨ n%4=2 then 12*h (4*n) else if n%8=3 then 24*h n else 0
  have pk : p=2 := congrArg ENat.toNat term.2
  have info : (0<p → 3*b<r) ∧ r≤48*p+3*b ∧ (n%8=3 → b=0) :=
    gauss n (by omega)
  obtain ⟨lower,upper,bin3⟩ := info
  have low := lower (by omega)
  by_cases mod4 : n%4=1 ∨ n%4=2
  · have formula : r=12*h (4*n) := if_pos mod4
    rw [formula] at low upper
    have gen : b=0 ∨ (b=4*(2^((n.primeFactors.erase 2).card)) ∧
        2^((n.primeFactors.erase 2).card) ∣ h (4*n)) := genera n (by omega) mod4
    have lim : h (4*n) ≤ 16 := by
      rcases gen with zero | ⟨size,div⟩
      · omega
      · apply small_order div <;> omega
    have pos : 0<h (4*n) := by omega
    have res : (4*n)%16=4 ∨ (4*n)%16=8 := by omega
    have cut := (table (4*n) (by omega)).2 ⟨pos,lim⟩ res
    omega
  · by_cases mod8 : n%8=3
    · have formula : r=24*h n := by simp [r,mod4,mod8]
      have zero := bin3 mod8
      rw [formula] at low upper
      have pos : 0<h n := by omega
      have lim : h n≤4 := by omega
      have cut := (table n (by omega)).1 ⟨pos,lim⟩
      omega
    · have zero : r=0 := by simp [r,mod4,mod8]
      omega

end OMA.R_oeis_a223733_R1_H3_R2
