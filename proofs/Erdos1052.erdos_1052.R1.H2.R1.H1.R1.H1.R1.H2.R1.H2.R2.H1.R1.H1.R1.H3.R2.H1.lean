import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R2
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.GCD.BigOperators

/-! The finite 773 forest gives the common or disjoint terminal equations. -/

section
/-
# Odd exponents for both 43-supplier residuals

Two distinct primitive prime terminals occur at exponent a or at a-2.
At a-2 the omitted prime terminal has two immediate divisors of its
successor. The two final theorems use the original 257 and 773 balances.
The sources of the mod-8 obstruction, Pratt certificates, and exact
Wagstaff descent are included for independent verification.
-/

section
/-
# Exponent restrictions for the normalized 43-supplier branch

For a≥16, let U be a finite set of ordinary primes satisfying the exclusions
in the original reduction and the balance with coefficient 3^8·43. Every
odd solution exponent is prime. Every even exponent is eight modulo sixteen,
a pure power 2^k with k≥20, or a multiple of 2^(2^20).

The two-source allocation assigns 43, 11, each prime supplier of 43, and the
entire ternary exponent nine to every proper factor 2^u+1 with u≥14.
The complementary forest then has an exact pure binary balance. The largest
prime shared by two such components divides both roots. A quantitative
Mersenne bound and the residue of the complementary scalar finish the odd
case. In the deeply even case, a nontrivial odd cofactor forces simultaneous
primality of 2^k+1 and 2^(2^k+1)−1. The checked Fermat divisors for F5 to
F19 give k≥2^20.

The initial root and finite graph estimates build on the OMA exponent-thirteen
reduction in PR 48327, its PhiTenLaw estimates, and the project's ElevenPratt
binary Lucas verifier. The Fermat divisors used in the certificates are
listed at https://www.fermatsearch.org/factors/faclist.php . All divisibility,
primality, and weight checks below run in the Lean kernel.
-/

/-
# Dyadic exponent alternatives for the repeated-3 branch with supplier 43

From the normalized product with coefficient 3^8·43, only the exponent phases
odd, eight modulo sixteen, and zero modulo 2^20 survive. The proof uses
explicit divisors of Fermat numbers F7 through F19. Each prime certificate,
modular-power computation, and successor path is checked in the kernel.
The Fermat factors are listed by the FermatSearch project at
https://www.fermatsearch.org/factors/faclist.php . The binary Lucas verifier
is adapted from the project's ElevenPratt certificate method.

The same product excludes odd multiples of 49. When 43 occurs in the
dyadic seed, its exponent is seven times an odd integer u≥14 coprime to 7.
The exact split at 2^u+1 forces a surviving forest above 129/128, while
its single remaining factor of three gives a strict upper bound below that
value. Thus 43 always has a unique ordinary supplier; below 2063 the only
possibilities are 257, 773, and 1031.
-/

/- Prime support of the normalized single source with coefficient 3^8·43.
The Lucas verifier below uses the binary certificate method of ElevenPratt. -/
namespace OMA.Thirteen43
open Finset

abbrev Balance (a : ℕ) (U : Finset ℕ) : Prop :=
  (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)

abbrev Allowed (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)

private theorem support {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (dv : c∣(2^a+1)*2^19*(∏p∈U,(p+1))) : c∈U := by
  rw [bal] at dv
  have off {q : ℕ} (factor : q∣2*3*43) : ¬c∣q :=
    fun h => ((Nat.Prime.coprime_iff_not_dvd pc).mp cop) (h.trans factor)
  have inProd : c∣∏p∈U,p := by
    rcases pc.dvd_mul.mp dv with h|h
    · rcases pc.dvd_mul.mp h with h|h
      · exact (off (q:=2) (by decide) (pc.dvd_of_dvd_pow h)).elim
      · rcases pc.dvd_mul.mp h with h|h
        · exact (off (q:=3) (by decide) (pc.dvd_of_dvd_pow h)).elim
        · exact (off (q:=43) (by decide) h).elim
    · exact h
  obtain ⟨p,mem,div⟩ := pc.prime.exists_mem_finset_dvd inProd
  exact ((Nat.prime_dvd_prime_iff_eq pc (pr p mem).1).mp div) ▸ mem

theorem seed_mem {a c : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (dv : c∣2^a+1) : c∈U :=
  support pr bal pc cop ((dv.mul_right _).mul_right _)

theorem child_mem {a c p : ℕ} {U : Finset ℕ} (pr : ∀q∈U, Allowed q)
    (bal : Balance a U) (pc : c.Prime) (cop : Nat.Coprime c (2*3*43))
    (mem : p∈U) (dv : c∣p+1) : c∈U :=
  support pr bal pc cop ((dv.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) mem)).mul_left _)

theorem odd_seed {a d q : ℕ} (residue : a%(2*d)=d) (part : q∣2^d+1) : q∣2^a+1 := by
  have h : a = d*(2*(a/(2*d))+1) := by
    calc
      a = a%(2*d)+(2*d)*(a/(2*d)) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [residue]; ring
  have odd : Odd (2*(a/(2*d))+1) := ⟨a/(2*d),by omega⟩
  rw [h,pow_mul]
  exact part.trans (by simpa using odd.nat_add_dvd_pow_add_pow (2^d) 1)

private def repeatedSquare (q : ℕ) : ℕ → ℕ
  | 0 => 2%q
  | k+1 => let r := repeatedSquare q k; (r*r)%q

private theorem repeatedSquare_spec (q k : ℕ) : 2^(2^k)%q=repeatedSquare q k := by
  induction k with
  | zero => simp [repeatedSquare]
  | succ k ih => rw [pow_succ 2,pow_mul,pow_two,Nat.mul_mod,ih]; rfl

theorem fermat_witness {q k : ℕ} (check : (repeatedSquare q k + 1)%q=0) :
    q∣2^(2^k)+1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [← Nat.mod_add_mod,repeatedSquare_spec]
  exact check

namespace Pratt

private theorem fold_sound (p g : ℕ) (bits : List Bool) (e v : ℕ)
    (hv : (v : ZMod p)=(g : ZMod p)^e) :
    ((bits.foldl (fun z b => z*z*(if b then g else 1)%p) v : ℕ) : ZMod p) =
      (g : ZMod p)^(bits.foldl (fun n b => 2*n+(if b then 1 else 0)) e) := by
  induction bits generalizing e v with
  | nil => exact hv
  | cons b bs ih =>
    simp only [List.foldl_cons]
    apply ih
    rw [ZMod.natCast_mod]
    cases b <;> simp [hv,Nat.mul_comm 2 e,pow_add,pow_mul,pow_two]

theorem checked_pow {p g e r : ℕ} (bits : List Bool)
    (he : bits.foldl (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : bits.foldl (fun z b => z*z*(if b then g else 1)%p) 1 = r) :
    (g : ZMod p)^e = r := by
  have h := fold_sound p g bits 0 1 (by simp)
  rw [he,hr] at h
  exact h.symm

theorem binary_pow {p g e r : ℕ} (width : ℕ)
    (he : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun n b => 2*n+(if b then 1 else 0)) 0 = e)
    (hr : ((List.range width).reverse.map (fun i => e.testBit i)).foldl
      (fun z b => z*z*(if b then g else 1)%p) 1 = r) : (g : ZMod p)^e = r :=
  checked_pow _ he hr

theorem certify {p g : ℕ} (fs : List ℕ) (hf : fs.prod=p-1)
    (one : (g : ZMod p)^(p-1)=1)
    (steps : ∀ r∈fs, r.Prime ∧ (g : ZMod p)^((p-1)/r)≠1) : p.Prime := by
  apply lucas_primality p (g : ZMod p) one
  intro q hq hdiv
  obtain ⟨r,hr,hd⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp (hf ▸ hdiv)
  have eq := (Nat.prime_dvd_prime_iff_eq hq (steps r hr).1).mp hd
  exact eq ▸ (steps r hr).2

end Pratt
end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem indexPrime19 : Nat.Prime 19 := by norm_num

private theorem indexPrime2 : Nat.Prime 2 := by norm_num

private theorem indexPrime3 : Nat.Prime 3 := by norm_num

private theorem indexPrime7 : Nat.Prime 7 := by norm_num

private theorem indexPrime127 : Nat.Prime 127 := by norm_num

private theorem indexPrime337 : Nat.Prime 337 := by norm_num

private theorem indexPrime5419 : Nat.Prime 5419 := by norm_num

set_option maxRecDepth 32768 in
private theorem indexPrime4363953127297 : Nat.Prime 4363953127297 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,7,7,127,337,5419]
  refine Pratt.certify (p:=4363953127297) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=127 ∨ q=337 ∨ q=5419 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨indexPrime2,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=4363953127296) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime3,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=3735730723197) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime7,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=4329593388929) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime127,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=741582913463) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime337,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=551396850060) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨indexPrime5419,?_⟩
      rw [Pratt.binary_pow (p:=4363953127297) (g:=5) (r:=603965658536) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/-- An odd multiple of 49 would force the forbidden successor 19. -/
theorem odd_no_49 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (odd : Odd a) : ¬49∣a := by
  intro div
  obtain ⟨n,hn⟩ := odd
  have residue : a%(2*49)=49 := by omega
  have h0 := seed_mem pr bal indexPrime4363953127297 (by decide) (odd_seed residue (by decide +kernel : 4363953127297∣2^49+1))
  have h1 := child_mem pr bal indexPrime19 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)
theorem seed_43_index {a : ℕ} (seed : 43∣2^a+1) : a%14=7 := by
  have cycle : 2^a ≡ 2^(a%14) [MOD 43] := by
    calc 2^a = (2^14)^(a/14)*2^(a%14) := by rw [← pow_mul,← pow_add,Nat.div_add_mod]
         _ ≡ 1^(a/14)*2^(a%14) [MOD 43] := ((show 2^14 ≡ 1 [MOD 43] by decide).pow _).mul_right _
         _ = _ := by simp
  have div := Nat.modEq_zero_iff_dvd.mp ((cycle.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr seed))
  have lookup : ∀ t : Fin 14, 43∣2^t.val+1 → t.val=7 := by decide +kernel
  exact lookup ⟨a%14,by omega⟩ div

/-- Physical inputs for splitting the source at its first factor 2^u+1. -/
theorem large_quotient {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (floor : 16≤a)
    (sieve : ∀d∈({21,35,63,77,91}:Finset ℕ),a%(2*d)≠d) (seed : 43∣2^a+1) :
    ∃u : ℕ, a=7*u ∧ Odd u ∧ ¬7∣u ∧ 14≤u := by
  have index := seed_43_index seed
  let u := 2*(a/14)+1
  have hu : a=7*u := by dsimp [u]; omega
  have ou : Odd u := ⟨a/14,rfl⟩
  have oa : Odd a := ⟨7*(a/14)+3,by omega⟩
  have off := odd_no_49 pr bal oa
  have cop : ¬7∣u := by rintro ⟨t,ht⟩; exact off ⟨t,by omega⟩
  refine ⟨u,hu,ou,cop,?_⟩
  by_contra! small
  obtain ⟨t,ht⟩ := ou
  have cases : u=1 ∨ u=3 ∨ u=5 ∨ u=7 ∨ u=9 ∨ u=11 ∨ u=13 := by omega
  rcases cases with h|h|h|h|h|h|h
  · omega
  · exact sieve 21 (by decide) (by omega)
  · exact sieve 35 (by decide) (by omega)
  · exact cop (by omega)
  · exact sieve 63 (by decide) (by omega)
  · exact sieve 77 (by decide) (by omega)
  · exact sieve 91 (by decide) (by omega)

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem firstPrime5 : Nat.Prime 5 := by norm_num

private theorem firstPrime7 : Nat.Prime 7 := by norm_num

private theorem firstPrime13 : Nat.Prime 13 := by norm_num

private theorem firstPrime17 : Nat.Prime 17 := by norm_num

private theorem firstPrime19 : Nat.Prime 19 := by norm_num

private theorem firstPrime67 : Nat.Prime 67 := by norm_num

private theorem firstPrime1259 : Nat.Prime 1259 := by norm_num

private theorem firstPrime2 : Nat.Prime 2 := by norm_num

private theorem firstPrime3 : Nat.Prime 3 := by norm_num

private theorem firstPrime41 : Nat.Prime 41 := by norm_num

private theorem firstPrime463 : Nat.Prime 463 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime37967 : Nat.Prime 37967 := by
  let fs : List ℕ := [2,41,463]
  refine Pratt.certify (p:=37967) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=37967) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=41 ∨ q=463 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=37966) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime41,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=14992) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime463,?_⟩
      rw [Pratt.binary_pow (p:=37967) (g:=5) (r:=9084) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime319489 : Nat.Prime 319489 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,3,13]
  refine Pratt.certify (p:=319489) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=319489) (g:=23) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=13 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=319488) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=288206) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime13,?_⟩
      rw [Pratt.binary_pow (p:=319489) (g:=23) (r:=26620) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime37 : Nat.Prime 37 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime2424833 : Nat.Prime 2424833 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,37]
  refine Pratt.certify (p:=2424833) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2424833) (g:=3) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=37 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2424833) (g:=3) (r:=2424832) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime37,?_⟩
      rw [Pratt.binary_pow (p:=2424833) (g:=3) (r:=2139377) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime503 : Nat.Prime 503 := by norm_num

private theorem firstPrime15643 : Nat.Prime 15643 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime57457 : Nat.Prime 57457 := by
  let fs : List ℕ := [2,2,2,2,3,3,3,7,19]
  refine Pratt.certify (p:=57457) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=57457) (g:=5) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=57456) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=15995) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=39640) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime19,?_⟩
      rw [Pratt.binary_pow (p:=57457) (g:=5) (r:=13776) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime13562889751591 : Nat.Prime 13562889751591 := by
  let fs : List ℕ := [2,3,5,503,15643,57457]
  refine Pratt.certify (p:=13562889751591) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1) 44 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=503 ∨ q=15643 ∨ q=57457 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=13562889751590) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=4765861943083) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=601171651600) 42 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime503,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1996861145169) 35 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime15643,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=1205480546483) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime57457,?_⟩
      rw [Pratt.binary_pow (p:=13562889751591) (g:=6) (r:=2259943784594) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime449 : Nat.Prime 449 := by norm_num

private theorem firstPrime1571 : Nat.Prime 1571 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime2821517 : Nat.Prime 2821517 := by
  let fs : List ℕ := [2,2,449,1571]
  refine Pratt.certify (p:=2821517) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2821517) (g:=2) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=449 ∨ q=1571 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2821516) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime449,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2204251) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1571,?_⟩
      rw [Pratt.binary_pow (p:=2821517) (g:=2) (r:=2248667) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime31065037602817 : Nat.Prime 31065037602817 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,7,2821517]
  refine Pratt.certify (p:=31065037602817) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=2821517 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=31065037602816) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=8563864821674) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=8857347445025) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime2821517,?_⟩
      rw [Pratt.binary_pow (p:=31065037602817) (g:=5) (r:=23804604093954) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime181 : Nat.Prime 181 := by norm_num

private theorem firstPrime823 : Nat.Prime 823 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime52673 : Nat.Prime 52673 := by
  let fs : List ℕ := [2,2,2,2,2,2,823]
  refine Pratt.certify (p:=52673) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=52673) (g:=3) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=823 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=52673) (g:=3) (r:=52672) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime823,?_⟩
      rw [Pratt.binary_pow (p:=52673) (g:=3) (r:=26011) 7 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime1896229 : Nat.Prime 1896229 := by
  let fs : List ℕ := [2,2,3,3,52673]
  refine Pratt.certify (p:=1896229) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1896229) (g:=2) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=52673 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=1896228) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=1634291) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime52673,?_⟩
      rw [Pratt.binary_pow (p:=1896229) (g:=2) (r:=137776) 6 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime18533742247 : Nat.Prime 18533742247 := by
  let fs : List ℕ := [2,3,3,3,181,1896229]
  refine Pratt.certify (p:=18533742247) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=18533742247) (g:=6) (r:=1) 35 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=181 ∨ q=1896229 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=18533742246) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=17436423204) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime181,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=4318986892) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1896229,?_⟩
      rw [Pratt.binary_pow (p:=18533742247) (g:=6) (r:=16378712013) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime116503103764643 : Nat.Prime 116503103764643 := by
  let fs : List ℕ := [2,7,449,18533742247]
  refine Pratt.certify (p:=116503103764643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=1) 47 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=449 ∨ q=18533742247 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=116503103764642) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=10593569056013) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime449,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=12829831376547) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime18533742247,?_⟩
      rw [Pratt.binary_pow (p:=116503103764643) (g:=2) (r:=65489195555553) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime59649589127497217 : Nat.Prime 59649589127497217 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,116503103764643]
  refine Pratt.certify (p:=59649589127497217) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=1) 56 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=116503103764643 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=59649589127497216) 55 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime116503103764643,?_⟩
      rw [Pratt.binary_pow (p:=59649589127497217) (g:=3) (r:=20416608684428934) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem no7 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^7)≠2^7 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime59649589127497217 (by decide) (odd_seed residue (fermat_witness (q:=59649589127497217) (k:=7) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime13562889751591 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime37967 (by decide) h1 (by decide)
  have h3 := child_mem pr bal firstPrime7 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2 (by decide)

private theorem no9 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^9)≠2^9 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2424833 (by decide) (odd_seed residue (fermat_witness (q:=2424833) (k:=9) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime1259 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no11 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^11)≠2^11 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime319489 (by decide) (odd_seed residue (fermat_witness (q:=319489) (k:=11) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no17 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^17)≠2^17 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime31065037602817 (by decide) (odd_seed residue (fermat_witness (q:=31065037602817) (k:=17) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime67 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime17 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

end OMA.Thirteen43

/- Uniqueness of the ordinary prime supplying 43 and the two initial remainders. -/
namespace OMA.Thirteen43
open Finset

end OMA.Thirteen43

/- Two-adic alternatives for the exponent of the normalized 3^8·43 source. -/
namespace OMA.Thirteen43
open Finset

private theorem next {a d : ℕ} (hd : 0<d) (div : d∣a) (bad : a%(2*d)≠d) : 2*d∣a := by
  obtain ⟨n,hn⟩ := div
  rcases Nat.even_or_odd n with ⟨t,ht⟩|⟨t,ht⟩
  · exact ⟨t,by rw [hn,ht]; ring⟩
  · have h : a=d+(2*d)*t := by rw [hn,ht]; ring
    have lt : d<2*d := by omega
    exact (bad (by rw [h,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt lt])).elim

end OMA.Thirteen43

/- Exact rational caps for the two small supports. -/
namespace Forest43Gap
open Finset

def v0 : Finset ℕ := {191,8191,16381}
theorem cert0 : (∏p∈v0,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(v0.card+1)*(100002/99998)<129/128 := by
  norm_num [v0, Finset.prod_insert, Finset.card_insert_of_notMem]

def v1 : Finset ℕ := {383,1531,2297,3061,6121,6143,8191,9187,12241,13781,16381,18371,24481,24571,36767,36857,48991,55127,73483,97927,98047}
theorem cert1 : (∏p∈v1,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(v1.card+1)*(100002/99998)<129/128 := by
  norm_num [v1, Finset.prod_insert, Finset.card_insert_of_notMem]

end Forest43Gap

/- A one-charge Graham forest cannot have mass between 129/128 and 128/127. -/
namespace Forest43Gap
open Finset


set_option maxRecDepth 8192 in
private theorem cons_covered {S V : Finset ℕ} {p : ℕ} {L : List ℕ}
    (head : p∈S → p∈V) (tail : ∀q∈L,q∈S → q∈V) :
    ∀q∈p::L,q∈S → q∈V := by
  intro q h
  rcases List.mem_cons.mp h with rfl|keep
  · exact head
  · exact tail q keep

set_option maxRecDepth 8192 in
private theorem mass_mono {S T : Finset ℕ} (h : S⊆T) :
    (∏p∈S,(1+1/(p:ℚ)))≤∏p∈T,(1+1/(p:ℚ)) := by
  apply prod_le_prod_of_subset_of_one_le h
  · intro p _
    positivity
  · intro p _ _
    have hh : 0≤1/(p:ℚ) := by positivity
    linarith

set_option maxRecDepth 8192 in
private theorem finish {S V : Finset ℕ} (sub : S.filter (·≤100000)⊆V)
    (hf : let T:=S.filter (·≤100000)
      (∏p∈S,(1+1/(p:ℚ)))≤(∏p∈T,(1+1/(p:ℚ)))*
        ((100002:ℚ)/100000)^(T.card+1)*(100002/99998))
    (check : (∏p∈V,(1+1/(p:ℚ)))*((100002:ℚ)/100000)^(V.card+1)*(100002/99998)<129/128) :
    (∏p∈S,(1+1/(p:ℚ)))<129/128 := by
  have h1 := mass_mono sub
  have h2 := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤100002/100000)
    (Nat.add_le_add_right (Finset.card_le_card sub) 1)
  apply lt_of_le_of_lt hf
  apply lt_of_le_of_lt _ check
  exact mul_le_mul_of_nonneg_right (mul_le_mul h1 h2 (by positivity)
    (Finset.prod_nonneg (fun p _ => by positivity))) (by norm_num)

set_option maxRecDepth 8192 in
private theorem prime47 : Nat.Prime 47 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime127 : Nat.Prime 127 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime191 : Nat.Prime 191 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime281 : Nat.Prime 281 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime383 : Nat.Prime 383 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime563 : Nat.Prime 563 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime751 : Nat.Prime 751 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime761 : Nat.Prime 761 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime1123 : Nat.Prime 1123 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime1523 : Nat.Prime 1523 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime1531 : Nat.Prime 1531 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime2251 : Nat.Prime 2251 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime2297 : Nat.Prime 2297 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime3061 : Nat.Prime 3061 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime4583 : Nat.Prime 4583 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime6091 : Nat.Prime 6091 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime6121 : Nat.Prime 6121 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime6143 : Nat.Prime 6143 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime6737 : Nat.Prime 6737 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime9007 : Nat.Prime 9007 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime12241 : Nat.Prime 12241 := by norm_num
set_option maxRecDepth 8192 in
private theorem prime18371 : Nat.Prime 18371 := by norm_num

set_option maxRecDepth 8192 in
/-- The gap uses the checked list of small primes and Graham's tail estimate. -/
theorem mass_gap {S : Finset ℕ} (prime : ∀ p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,c∣p+1 → c∈S)
    (unique : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,∀ q∈S,c∣p+1 → c∣q+1 → p=q)
    (square : ∀ c,c.Prime → c≠2 → c≠3 → ∀ p∈S,¬c*c∣p+1)
    (budget : (∑p∈S,(p+1).factorization 3)≤1)
    (upper : (∏p∈S,(1+1/(p:ℚ)))<128/127) : (∏p∈S,(1+1/(p:ℚ)))<129/128 := by
  have coarse : (∏p∈S,(1+1/(p:ℚ)))≤((33:ℚ)/32)*(1+1/(2:ℚ)^32) :=
    upper.le.trans (by norm_num)
  obtain ⟨large,three,tail⟩ := PhiTenLaw.metric prime child unique budget coarse
  have pool := PhiTenLaw.finite prime child square budget large
  have m47 : 47∉S := by
    intro h
    have bad := (mass_mono (singleton_subset_iff.mpr h)).trans_lt upper
    norm_num at bad
  have m127 : 127∉S := by
    intro h
    have bad := (mass_mono (singleton_subset_iff.mpr h)).trans_lt upper
    norm_num at bad
  have down {p c : ℕ} (no : c∉S) (pr : c.Prime) (odd : c≠2) (nt : c≠3) (dvd : c∣p+1) : p∉S :=
    fun hp => no (child c pr odd nt p hp dvd)
  by_cases m191 : 191∈S
  · have off {p : ℕ} (ne : p≠191) (div : 3∣p+1) : p∉S :=
      fun h => ne (three p h 191 m191 div (by decide))
    have m281 : 281∉S := off (by decide) (by decide)
    have m383 : 383∉S := off (by decide) (by decide)
    have m563 : 563∉S := off (by decide) (by decide)
    have m751 : 751∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m761 : 761∉S := off (by decide) (by decide)
    have m1123 : 1123∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m1523 : 1523∉S := off (by decide) (by decide)
    have m1531 : 1531∉S := down m383 prime383 (by decide) (by decide) (by decide)
    have m2251 : 2251∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m2297 : 2297∉S := off (by decide) (by decide)
    have m3061 : 3061∉S := down m1531 prime1531 (by decide) (by decide) (by decide)
    have m3371 : 3371∉S := off (by decide) (by decide)
    have m4583 : 4583∉S := off (by decide) (by decide)
    have m6007 : 6007∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m6091 : 6091∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m6121 : 6121∉S := down m3061 prime3061 (by decide) (by decide) (by decide)
    have m6143 : 6143∉S := off (by decide) (by decide)
    have m6737 : 6737∉S := off (by decide) (by decide)
    have m9007 : 9007∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m9011 : 9011∉S := off (by decide) (by decide)
    have m9137 : 9137∉S := off (by decide) (by decide)
    have m9187 : 9187∉S := down m2297 prime2297 (by decide) (by decide) (by decide)
    have m12241 : 12241∉S := down m6121 prime6121 (by decide) (by decide) (by decide)
    have m13487 : 13487∉S := off (by decide) (by decide)
    have m13781 : 13781∉S := off (by decide) (by decide)
    have m18013 : 18013∉S := down m9007 prime9007 (by decide) (by decide) (by decide)
    have m18047 : 18047∉S := off (by decide) (by decide)
    have m18371 : 18371∉S := off (by decide) (by decide)
    have m24481 : 24481∉S := down m12241 prime12241 (by decide) (by decide) (by decide)
    have m24571 : 24571∉S := down m6143 prime6143 (by decide) (by decide) (by decide)
    have m26947 : 26947∉S := down m6737 prime6737 (by decide) (by decide) (by decide)
    have m26951 : 26951∉S := off (by decide) (by decide)
    have m27011 : 27011∉S := off (by decide) (by decide)
    have m36527 : 36527∉S := off (by decide) (by decide)
    have m36551 : 36551∉S := off (by decide) (by decide)
    have m36671 : 36671∉S := off (by decide) (by decide)
    have m36767 : 36767∉S := off (by decide) (by decide)
    have m36857 : 36857∉S := off (by decide) (by decide)
    have m48767 : 48767∉S := off (by decide) (by decide)
    have m48991 : 48991∉S := down m1531 prime1531 (by decide) (by decide) (by decide)
    have m53861 : 53861∉S := off (by decide) (by decide)
    have m53951 : 53951∉S := off (by decide) (by decide)
    have m55127 : 55127∉S := off (by decide) (by decide)
    have m72031 : 72031∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m73091 : 73091∉S := off (by decide) (by decide)
    have m73327 : 73327∉S := down m4583 prime4583 (by decide) (by decide) (by decide)
    have m73483 : 73483∉S := down m18371 prime18371 (by decide) (by decide) (by decide)
    have m79241 : 79241∉S := off (by decide) (by decide)
    have m97927 : 97927∉S := down m12241 prime12241 (by decide) (by decide) (by decide)
    have m98047 : 98047∉S := down m383 prime383 (by decide) (by decide) (by decide)
    apply finish (V:=v0) ?_ tail cert0
    intro r hr
    obtain ⟨mem,small⟩ := mem_filter.mp hr
    have cover0 : ∀q∈([]:List ℕ),q∈S → q∈v0 := by simp
    have cover1 := cons_covered (p:=98047) (fun h => (m98047 h).elim) cover0
    have cover2 := cons_covered (p:=97927) (fun h => (m97927 h).elim) cover1
    have cover3 := cons_covered (p:=79241) (fun h => (m79241 h).elim) cover2
    have cover4 := cons_covered (p:=73483) (fun h => (m73483 h).elim) cover3
    have cover5 := cons_covered (p:=73327) (fun h => (m73327 h).elim) cover4
    have cover6 := cons_covered (p:=73091) (fun h => (m73091 h).elim) cover5
    have cover7 := cons_covered (p:=72031) (fun h => (m72031 h).elim) cover6
    have cover8 := cons_covered (p:=55127) (fun h => (m55127 h).elim) cover7
    have cover9 := cons_covered (p:=53951) (fun h => (m53951 h).elim) cover8
    have cover10 := cons_covered (p:=53861) (fun h => (m53861 h).elim) cover9
    have cover11 := cons_covered (p:=48991) (fun h => (m48991 h).elim) cover10
    have cover12 := cons_covered (p:=48767) (fun h => (m48767 h).elim) cover11
    have cover13 := cons_covered (p:=36857) (fun h => (m36857 h).elim) cover12
    have cover14 := cons_covered (p:=36767) (fun h => (m36767 h).elim) cover13
    have cover15 := cons_covered (p:=36671) (fun h => (m36671 h).elim) cover14
    have cover16 := cons_covered (p:=36551) (fun h => (m36551 h).elim) cover15
    have cover17 := cons_covered (p:=36527) (fun h => (m36527 h).elim) cover16
    have cover18 := cons_covered (p:=27011) (fun h => (m27011 h).elim) cover17
    have cover19 := cons_covered (p:=26951) (fun h => (m26951 h).elim) cover18
    have cover20 := cons_covered (p:=26947) (fun h => (m26947 h).elim) cover19
    have cover21 := cons_covered (p:=24571) (fun h => (m24571 h).elim) cover20
    have cover22 := cons_covered (p:=24481) (fun h => (m24481 h).elim) cover21
    have cover23 := cons_covered (p:=18371) (fun h => (m18371 h).elim) cover22
    have cover24 := cons_covered (p:=18047) (fun h => (m18047 h).elim) cover23
    have cover25 := cons_covered (p:=18013) (fun h => (m18013 h).elim) cover24
    have cover26 := cons_covered (p:=16381) (fun _ => by norm_num [v0]) cover25
    have cover27 := cons_covered (p:=13781) (fun h => (m13781 h).elim) cover26
    have cover28 := cons_covered (p:=13487) (fun h => (m13487 h).elim) cover27
    have cover29 := cons_covered (p:=12241) (fun h => (m12241 h).elim) cover28
    have cover30 := cons_covered (p:=9187) (fun h => (m9187 h).elim) cover29
    have cover31 := cons_covered (p:=9137) (fun h => (m9137 h).elim) cover30
    have cover32 := cons_covered (p:=9011) (fun h => (m9011 h).elim) cover31
    have cover33 := cons_covered (p:=9007) (fun h => (m9007 h).elim) cover32
    have cover34 := cons_covered (p:=8191) (fun _ => by norm_num [v0]) cover33
    have cover35 := cons_covered (p:=6737) (fun h => (m6737 h).elim) cover34
    have cover36 := cons_covered (p:=6143) (fun h => (m6143 h).elim) cover35
    have cover37 := cons_covered (p:=6121) (fun h => (m6121 h).elim) cover36
    have cover38 := cons_covered (p:=6091) (fun h => (m6091 h).elim) cover37
    have cover39 := cons_covered (p:=6007) (fun h => (m6007 h).elim) cover38
    have cover40 := cons_covered (p:=4583) (fun h => (m4583 h).elim) cover39
    have cover41 := cons_covered (p:=3371) (fun h => (m3371 h).elim) cover40
    have cover42 := cons_covered (p:=3061) (fun h => (m3061 h).elim) cover41
    have cover43 := cons_covered (p:=2297) (fun h => (m2297 h).elim) cover42
    have cover44 := cons_covered (p:=2251) (fun h => (m2251 h).elim) cover43
    have cover45 := cons_covered (p:=1531) (fun h => (m1531 h).elim) cover44
    have cover46 := cons_covered (p:=1523) (fun h => (m1523 h).elim) cover45
    have cover47 := cons_covered (p:=1123) (fun h => (m1123 h).elim) cover46
    have cover48 := cons_covered (p:=761) (fun h => (m761 h).elim) cover47
    have cover49 := cons_covered (p:=751) (fun h => (m751 h).elim) cover48
    have cover50 := cons_covered (p:=563) (fun h => (m563 h).elim) cover49
    have cover51 := cons_covered (p:=383) (fun h => (m383 h).elim) cover50
    have cover52 := cons_covered (p:=281) (fun h => (m281 h).elim) cover51
    have cover53 := cons_covered (p:=191) (fun _ => by norm_num [v0]) cover52
    have cover54 := cons_covered (p:=127) (fun h => (m127 h).elim) cover53
    have cover55 := cons_covered (p:=47) (fun h => (m47 h).elim) cover54
    exact cover55 r (pool r mem small) mem
  · have no191 : 191∉S := m191
    have m281 : 281∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m563 : 563∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m751 : 751∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m761 : 761∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m1123 : 1123∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m1523 : 1523∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m2251 : 2251∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m3371 : 3371∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m4583 : 4583∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m6007 : 6007∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m6091 : 6091∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m6737 : 6737∉S := down m1123 prime1123 (by decide) (by decide) (by decide)
    have m9007 : 9007∉S := down m563 prime563 (by decide) (by decide) (by decide)
    have m9011 : 9011∉S := down m751 prime751 (by decide) (by decide) (by decide)
    have m9137 : 9137∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m13487 : 13487∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m18013 : 18013∉S := down m9007 prime9007 (by decide) (by decide) (by decide)
    have m18047 : 18047∉S := down m47 prime47 (by decide) (by decide) (by decide)
    have m26947 : 26947∉S := down m6737 prime6737 (by decide) (by decide) (by decide)
    have m26951 : 26951∉S := down m1123 prime1123 (by decide) (by decide) (by decide)
    have m27011 : 27011∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m36527 : 36527∉S := down m761 prime761 (by decide) (by decide) (by decide)
    have m36551 : 36551∉S := down m1523 prime1523 (by decide) (by decide) (by decide)
    have m36671 : 36671∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m48767 : 48767∉S := down m127 prime127 (by decide) (by decide) (by decide)
    have m53861 : 53861∉S := down no191 prime191 (by decide) (by decide) (by decide)
    have m53951 : 53951∉S := down m281 prime281 (by decide) (by decide) (by decide)
    have m72031 : 72031∉S := down m2251 prime2251 (by decide) (by decide) (by decide)
    have m73091 : 73091∉S := down m6091 prime6091 (by decide) (by decide) (by decide)
    have m73327 : 73327∉S := down m4583 prime4583 (by decide) (by decide) (by decide)
    have m79241 : 79241∉S := down m281 prime281 (by decide) (by decide) (by decide)
    apply finish (V:=v1) ?_ tail cert1
    intro r hr
    obtain ⟨mem,small⟩ := mem_filter.mp hr
    have cover0 : ∀q∈([]:List ℕ),q∈S → q∈v1 := by simp
    have cover1 := cons_covered (p:=98047) (fun _ => by norm_num [v1]) cover0
    have cover2 := cons_covered (p:=97927) (fun _ => by norm_num [v1]) cover1
    have cover3 := cons_covered (p:=79241) (fun h => (m79241 h).elim) cover2
    have cover4 := cons_covered (p:=73483) (fun _ => by norm_num [v1]) cover3
    have cover5 := cons_covered (p:=73327) (fun h => (m73327 h).elim) cover4
    have cover6 := cons_covered (p:=73091) (fun h => (m73091 h).elim) cover5
    have cover7 := cons_covered (p:=72031) (fun h => (m72031 h).elim) cover6
    have cover8 := cons_covered (p:=55127) (fun _ => by norm_num [v1]) cover7
    have cover9 := cons_covered (p:=53951) (fun h => (m53951 h).elim) cover8
    have cover10 := cons_covered (p:=53861) (fun h => (m53861 h).elim) cover9
    have cover11 := cons_covered (p:=48991) (fun _ => by norm_num [v1]) cover10
    have cover12 := cons_covered (p:=48767) (fun h => (m48767 h).elim) cover11
    have cover13 := cons_covered (p:=36857) (fun _ => by norm_num [v1]) cover12
    have cover14 := cons_covered (p:=36767) (fun _ => by norm_num [v1]) cover13
    have cover15 := cons_covered (p:=36671) (fun h => (m36671 h).elim) cover14
    have cover16 := cons_covered (p:=36551) (fun h => (m36551 h).elim) cover15
    have cover17 := cons_covered (p:=36527) (fun h => (m36527 h).elim) cover16
    have cover18 := cons_covered (p:=27011) (fun h => (m27011 h).elim) cover17
    have cover19 := cons_covered (p:=26951) (fun h => (m26951 h).elim) cover18
    have cover20 := cons_covered (p:=26947) (fun h => (m26947 h).elim) cover19
    have cover21 := cons_covered (p:=24571) (fun _ => by norm_num [v1]) cover20
    have cover22 := cons_covered (p:=24481) (fun _ => by norm_num [v1]) cover21
    have cover23 := cons_covered (p:=18371) (fun _ => by norm_num [v1]) cover22
    have cover24 := cons_covered (p:=18047) (fun h => (m18047 h).elim) cover23
    have cover25 := cons_covered (p:=18013) (fun h => (m18013 h).elim) cover24
    have cover26 := cons_covered (p:=16381) (fun _ => by norm_num [v1]) cover25
    have cover27 := cons_covered (p:=13781) (fun _ => by norm_num [v1]) cover26
    have cover28 := cons_covered (p:=13487) (fun h => (m13487 h).elim) cover27
    have cover29 := cons_covered (p:=12241) (fun _ => by norm_num [v1]) cover28
    have cover30 := cons_covered (p:=9187) (fun _ => by norm_num [v1]) cover29
    have cover31 := cons_covered (p:=9137) (fun h => (m9137 h).elim) cover30
    have cover32 := cons_covered (p:=9011) (fun h => (m9011 h).elim) cover31
    have cover33 := cons_covered (p:=9007) (fun h => (m9007 h).elim) cover32
    have cover34 := cons_covered (p:=8191) (fun _ => by norm_num [v1]) cover33
    have cover35 := cons_covered (p:=6737) (fun h => (m6737 h).elim) cover34
    have cover36 := cons_covered (p:=6143) (fun _ => by norm_num [v1]) cover35
    have cover37 := cons_covered (p:=6121) (fun _ => by norm_num [v1]) cover36
    have cover38 := cons_covered (p:=6091) (fun h => (m6091 h).elim) cover37
    have cover39 := cons_covered (p:=6007) (fun h => (m6007 h).elim) cover38
    have cover40 := cons_covered (p:=4583) (fun h => (m4583 h).elim) cover39
    have cover41 := cons_covered (p:=3371) (fun h => (m3371 h).elim) cover40
    have cover42 := cons_covered (p:=3061) (fun _ => by norm_num [v1]) cover41
    have cover43 := cons_covered (p:=2297) (fun _ => by norm_num [v1]) cover42
    have cover44 := cons_covered (p:=2251) (fun h => (m2251 h).elim) cover43
    have cover45 := cons_covered (p:=1531) (fun _ => by norm_num [v1]) cover44
    have cover46 := cons_covered (p:=1523) (fun h => (m1523 h).elim) cover45
    have cover47 := cons_covered (p:=1123) (fun h => (m1123 h).elim) cover46
    have cover48 := cons_covered (p:=761) (fun h => (m761 h).elim) cover47
    have cover49 := cons_covered (p:=751) (fun h => (m751 h).elim) cover48
    have cover50 := cons_covered (p:=563) (fun h => (m563 h).elim) cover49
    have cover51 := cons_covered (p:=383) (fun _ => by norm_num [v1]) cover50
    have cover52 := cons_covered (p:=281) (fun h => (m281 h).elim) cover51
    have cover53 := cons_covered (p:=191) (fun h => (no191 h).elim) cover52
    have cover54 := cons_covered (p:=127) (fun h => (m127 h).elim) cover53
    have cover55 := cons_covered (p:=47) (fun h => (m47 h).elim) cover54
    exact cover55 r (pool r mem small) mem
end Forest43Gap

/- The seventh-cyclotomic split identifies the one-charge 43 component. -/
namespace Forest43Gap

/-- Once the 43 component contains 11 as well, its stripped mass is in the forbidden gap. -/
theorem phases {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (more : u<a) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (oneX : 1≤X) (minY : 48/43≤Y) :
    j=7 ∧ (129:ℚ)/128<Y*(43/48) ∧ Y*(43/48)<128/127 := by
  let K : ℚ := 2^u
  let H : ℚ := 2^a
  have kmin : 16384≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu
  have hpos : 0<H := by dsimp [H]; positivity
  have ltKH : K<H := pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) more
  change (K+1)*X=2^i*3^j at first
  change (2:ℚ)^14*(H+1)*X*Y=3^9*H at total
  norm_num at total
  have posXY : 0<X*Y := mul_pos (by linarith) (by linarith)
  have cap : 16384*(X*Y)<19683 := by
    by_contra! no
    have t := mul_le_mul_of_nonneg_right no hpos.le
    nlinarith only [t,total,posXY]
  have xc : X<11/10 := by
    have t := mul_le_mul_of_nonneg_left minY (by linarith : 0≤X)
    linarith
  have lo : (2:ℚ)^u < 2^i*3^j := by
    change K<_
    rw [←first]
    nlinarith only [oneX,mul_nonneg (show 0≤K by linarith) (sub_nonneg.mpr oneX)]
  have hi : 8*((2:ℚ)^i*3^j)<9*2^u := by
    change _<9*K
    rw [←first]
    have t := mul_lt_mul_of_pos_left xc (show 0<K+1 by linarith)
    linarith
  obtain ⟨seven,exponent⟩ := ThirteenPhase.dyadic_interval hj (by exact_mod_cast lo) (by exact_mod_cast hi)
  have pk : K=2^i*2048 := by
    dsimp only [K]
    rw [←exponent,pow_add]
    norm_num
  rw [seven] at first
  norm_num at first
  have one : 2048*(K+1)*X=2187*K := by linarith
  have same : 8*K*(H+1)*Y=9*H*(K+1) := by
    have t := congrArg (fun r : ℚ => r*(K+1)) total
    have s := congrArg (fun r : ℚ => 8*(H+1)*Y*r) one
    nlinarith only [t,s]
  have yl : 9/8<Y := by
    by_contra! small
    have t := mul_le_mul_of_nonneg_left small (show 0≤8*K*(H+1) by positivity)
    nlinarith only [t,same,ltKH]
  have yu : 8*K*Y<9*(K+1) := by
    by_contra! high
    have t := mul_le_mul_of_nonneg_right high (show 0≤H+1 by linarith)
    nlinarith only [t,same,kmin]
  have limit := mul_nonneg (sub_nonneg.mpr kmin) (show 0≤8*Y-9 by linarith)
  exact ⟨seven,by linarith,by nlinarith only [limit,yu]⟩

end Forest43Gap

/- The allocation of 43 and its successor 11 in the two factors of 2^(7u)+1.
Restoring the two stripped primes gives the allocation at total ternary budget
nine from ThirteenEleven. Removing both nodes preserves closure in the second
source, including closure at 11 and 43. -/
namespace Thirteen43Allocation
open Finset

abbrev weight (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

structure Branch (a u : ℕ) where
  X : Finset ℕ
  Y : Finset ℕ
  S : Finset ℕ
  i : ℕ
  j : ℕ
  jle : j≤9
  first : ((2:ℚ)^u+1)*weight X = 2^i*3^j
  total : (2:ℚ)^14*(2^a+1)*weight X*weight Y=3^9*2^a
  oneX : 1≤weight X
  minY : 48/43≤weight Y
  removed : weight Y*(43/48)=weight S
  prime : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3
  child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S
  unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q
  square : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1
  budget : j=7 → (∑p∈S,(p+1).factorization 3)≤1
  k : ℕ
  l : ℕ
  powers : i+k=a-14 ∧ j+l=9
  exactRemaining : ((2^(7*u)+1)/(2^u+1)/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p)
  oneRemaining : j=7 → ((2^(7*u)+1)/(2^u+1)/43)*16*(∏p∈S,(p+1))=2^k*3*(∏p∈S,p)

theorem seed_product (u : ℕ) :
    (2^u+1)*((2^(7*u)+1)/(2^u+1)) = 2^(7*u)+1 := by
  apply Nat.mul_div_cancel'
  rw [Nat.mul_comm 7 u,pow_mul]
  simpa only [one_pow] using (by decide : Odd 7).nat_add_dvd_pow_add_pow (2^u) 1

theorem residue_43 {a : ℕ} (h : 43∣2^a+1) : a%14=7 := by
  have small : 2^a ≡ 2^(a%14) [MOD 43] := by
    calc 2^a = (2^14)^(a/14)*2^(a%14) := by rw [← pow_mul,← pow_add]; congr 1; omega
         _ ≡ 1^(a/14)*2^(a%14) [MOD 43] :=
           ((show 2^14 ≡ 1 [MOD 43] by decide).pow _).mul_right _
         _ = _ := by simp
  have hd := Nat.modEq_zero_iff_dvd.mp ((small.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr h))
  have table : ∀ t : Fin 14, 43∣2^t.val+1 → t.val=7 := by decide
  exact table ⟨a%14,by omega⟩ hd

theorem in_second {u : ℕ} (odd : Odd u) (no7 : ¬7∣u) :
    43∣(2^(7*u)+1)/(2^u+1) := by
  have both : 43∣2^(7*u)+1 := by
    rw [pow_mul]
    exact (by decide : 43∣2^7+1).trans
      (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^7) 1)
  have first : ¬43∣2^u+1 := fun h => no7 ⟨2*(u/14)+1,by have := residue_43 h; omega⟩
  rw [← seed_product] at both
  exact ((by decide : Nat.Prime 43).dvd_mul.mp both).resolve_left first

theorem two_sources {R : Finset ℕ} {a u : ℕ} (floor : 16≤a) (au : a=7*u)
    (odd : Odd u) (no7 : ¬7∣u) (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p)) :
    ∃ X⊆R, ∃ i j k l : ℕ, 43∈R\X ∧ 11∈R\X ∧
      (2^u+1)*(∏p∈X,(p+1))=2^i*3^j*(∏p∈X,p) ∧
      ((2^(7*u)+1)/(2^u+1))*(∏p∈R\X,(p+1))=2^k*3^l*(∏p∈R\X,p) ∧
      i+k=a-14 ∧ j+l=9 := by
  have idx : a+1=15+(a-14) := by omega
  have eq : (2^u+1)*((2^(7*u)+1)/(2^u+1))*(∏p∈R,(p+1))=2^(a-14)*3^9*(∏p∈R,p) := by
    rw [seed_product,←au]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^15)
    conv_rhs at glob => rw [idx,pow_add]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using glob
  obtain ⟨X,sub,i,j,k,l,bx,cy,s2,s3⟩ := ThirteenEleven.allocation pr eq
  have yp : ∀p∈R\X,p.Prime := fun p m => (pr p (Finset.mem_sdiff.mp m).1).1
  have y43 := ThirteenEleven.source_divisor yp cy (by decide : Nat.Prime 43)
    (by decide) (by decide) (in_second odd no7)
  have y11 := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 11)
    (by decide) (by decide)).1 43 y43 (by decide)
  exact ⟨X,sub,i,j,k,l,y43,y11,bx,cy,s2,s3⟩

theorem trimmed {Y : Finset ℕ} {D k l : ℕ}
    (pr : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3) (y43 : 43∈Y) (y11 : 11∈Y)
    (div : 43∣D) (cy : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) :
    let S := (Y.erase 11).erase 43
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1) ∧
    (l=2 → (∑p∈S,(p+1).factorization 3)≤1) := by
  let S := (Y.erase 11).erase 43
  have sub : S⊆Y := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have yp : ∀p∈Y,p.Prime := fun p m => (pr p m).1
  have no43 := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 43) (by decide) (by decide)).2.2.2 div
  have only := (ThirteenEleven.forest_facts yp cy (by decide : Nat.Prime 11) (by decide) (by decide)).2.1
  refine ⟨?_,?_,?_,?_⟩
  · intro c hc c2 c3 p mp edge
    have mem := (ThirteenEleven.forest_facts yp cy hc c2 c3).1 p (sub mp) edge
    have c43 : c≠43 := fun h => no43 p (sub mp) (h ▸ edge)
    have c11 : c≠11 := by
      rintro rfl
      have eq := only p (sub mp) 43 y43 edge (by decide)
      exact (mem_erase.mp mp).1 eq
    exact mem_erase.mpr ⟨c43,mem_erase.mpr ⟨c11,mem⟩⟩
  · intro c hc c2 c3 p mp q mq
    exact (ThirteenEleven.forest_facts yp cy hc c2 c3).2.1 p (sub mp) q (sub mq)
  · intro c hc c2 c3 p mp
    exact (ThirteenEleven.forest_facts yp cy hc c2 c3).2.2.1 p (sub mp)
  · intro hl
    have val := ThirteenEleven.pool_valuation yp cy 3
    have no : 3∉Y := fun m => (pr 3 m).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,no,zero_add,add_zero] at val
    have split := Finset.sum_erase_add Y (fun p : ℕ => (p+1).factorization 3) y11
    have one : (12:ℕ).factorization 3=1 := by decide +kernel
    change _ + (12:ℕ).factorization 3 = _ at split
    rw [one] at split
    have small := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => (p+1).factorization 3)
      (Finset.erase_subset 43 (Y.erase 11)) (fun _ _ _ => Nat.zero_le _)
    omega

/-- Removing 43 and 11 cancels both denominator primes. The numerator at
43 supplies 11, so only a division by 43 is required in the source. -/
theorem trimmed_balance {Y : Finset ℕ} {D k l : ℕ} (y43 : 43∈Y) (y11 : 11∈Y)
    (div : 43∣D) (cy : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) :
    let S := (Y.erase 11).erase 43
    (D/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p) ∧
      (l=2 → (D/43)*16*(∏p∈S,(p+1))=2^k*3*(∏p∈S,p)) := by
  let S := (Y.erase 11).erase 43
  have in43 : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have numerator : (∏p∈Y,(p+1)) = (12*44)*(∏p∈S,(p+1)) := by
    rw [←mul_prod_erase Y (fun p : ℕ => p+1) y11,←mul_prod_erase (Y.erase 11) (fun p : ℕ => p+1) in43]
    change 12*(44*_)=(12*44)*_
    ring
  have denominator : (∏p∈Y,p) = (11*43)*(∏p∈S,p) := by
    rw [←mul_prod_erase Y (fun p : ℕ => p) y11,←mul_prod_erase (Y.erase 11) (fun p : ℕ => p) in43]
    ring
  rw [numerator,denominator] at cy
  have canc : 43*(D/43)=D := Nat.mul_div_cancel' div
  rw [←canc] at cy
  have eq : (D/43)*48*(∏p∈S,(p+1))=2^k*3^l*(∏p∈S,p) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<11*43)
    linear_combination cy
  refine ⟨eq,?_⟩
  rintro rfl
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  linear_combination eq

theorem branch {a u : ℕ} {U : Finset ℕ} (floor : 16≤a) (au : a=7*u)
    (odd : Odd u) (no7 : ¬7∣u)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    Nonempty (Branch a u) := by
  let R := insert 11 (insert 43 U)
  have no43 : 43∉U := fun m => (pr 43 m).2.2.2.1 rfl
  have no11 : 11∉insert 43 U := by
    simp only [mem_insert]
    rintro (h|m)
    · omega
    · exact (pr 11 m).2.2.1 rfl
  have rp : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p h
    rcases mem_insert.mp h with rfl|rest
    · decide
    rcases mem_insert.mp rest with rfl|m
    · decide
    exact ⟨(pr p m).1,(pr p m).2.1,fun e => (pr p m).2.2.2.2 (by simp [e])⟩
  have glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p) := by
    dsimp only [R]
    rw [prod_insert no11,prod_insert no43,prod_insert no11,prod_insert no43]
    linear_combination 33*bal
  obtain ⟨X,sub,i,j,k,l,y43,y11,bx,cy,s2,s3⟩ := two_sources floor au odd no7 rp glob
  let Y := R\X
  let S := (Y.erase 11).erase 43
  have yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => rp p (mem_sdiff.mp m).1
  have sp : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => yp p (mem_of_mem_erase (mem_of_mem_erase m))
  obtain ⟨child,unique,square,budget⟩ := trimmed yp y43 y11 (in_second odd no7) cy
  obtain ⟨remain,oneRemain⟩ := trimmed_balance y43 y11 (in_second odd no7) cy
  have first := ThirteenPhase.scalar (fun p m => (rp p (sub m)).1.pos) bx
  push_cast at first
  have g := ThirteenPhase.scalar (fun p m => (rp p m).1.pos) glob
  push_cast at g
  rw [pow_succ] at g
  have total : (2:ℚ)^14*(2^a+1)*weight X*weight Y=3^9*2^a := by
    rw [mul_assoc,ThirteenPhase.wt_sdiff sub]
    linear_combination g/2
  have firstErase := ThirteenPhase.eleven_weight y11
  have second : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have secondErase := Finset.prod_erase_mul (s:=Y.erase 11) (f:=fun p : ℕ => 1+1/(p:ℚ)) second
  change weight S*(1+1/(43:ℚ))=weight (Y.erase 11) at secondErase
  have removed : weight Y*(43/48)=weight S := by
    change weight Y=weight (Y.erase 11)*(12/11) at firstErase
    rw [firstErase,←secondErase]
    ring
  have minY : 48/43≤weight Y := by
    have one : 1≤weight S := ThirteenPhase.weight_one_le S
    linarith
  exact ⟨⟨X,Y,S,i,j,by omega,first,total,ThirteenPhase.weight_one_le X,minY,removed,
    sp,child,unique,square,fun seven => budget (by omega),k,l,⟨s2,s3⟩,remain,
    fun seven => oneRemain (by omega)⟩⟩

end Thirteen43Allocation

/- The repeated-prime exponent thirteen admits no input with 43 in the dyadic seed. -/
namespace OMA.Thirteen43
open Finset

theorem no_seed_43 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (floor : 16≤a)
    (sieve : ∀d∈({21,35,63,77,91}:Finset ℕ), a%(2*d)≠d) : ¬43∣2^a+1 := by
  intro seed
  obtain ⟨u,au,odd,no7,hu⟩ := large_quotient pr bal floor sieve seed
  obtain ⟨b⟩ := Thirteen43Allocation.branch floor au odd no7 pr bal
  obtain ⟨seven,low,high⟩ := Forest43Gap.phases hu (by omega : u<a) b.jle b.first b.total b.oneX b.minY
  rw [b.removed] at low high
  exact (not_lt_of_ge low.le) (Forest43Gap.mass_gap b.prime b.child b.unique b.square (b.budget seven) high)

end OMA.Thirteen43

/- A quantitative gap for Graham forests with one occurrence of 3 and one of 43. -/
namespace Forest43Gap
open Finset OMA.R_Erdos1052_erdos_1052_R1_H2_R1


set_option maxRecDepth 12000 in
private def B (n : ℕ) : ℚ := ((n:ℚ)+1)/(n-1)
set_option maxRecDepth 12000 in
private def W (n : ℕ) : ℚ := if n=191 ∨ n=257 then 503/500 else B n

set_option maxRecDepth 12000 in
private theorem weight_bounds {n : ℕ} (prime : n.Prime) :
    1 + 1/(n:ℚ) ≤ W n ∧ W n ≤ B n := by
  by_cases special : n=191 ∨ n=257
  · rcases special with rfl|rfl <;> norm_num [W,B]
  · simpa [W,special,B] using And.intro (one_add_le_B prime.two_le) (le_rfl : B n≤B n)

set_option maxRecDepth 12000 in
private theorem weight_step {c p : ℕ} (pc : c.Prime) (pp : p.Prime)
    (sz : 2*c≤p+1) (dv : c∣p+1) : (1+1/(c:ℚ))*W p ≤ W c := by
  have whole := mul_le_mul_of_nonneg_left (weight_bounds pp).2 (show (0:ℚ)≤1+1/(c:ℚ) by positivity)
  by_cases spec : c=191 ∨ c=257
  · rcases spec with rfl|rfl
    · obtain ⟨k,eq⟩ := dv
      have low : 2673≤p := by
        by_contra! no
        have h : ∀ m : Fin 14, ¬Nat.Prime (191*m.val-1) := by decide +kernel
        exact (h ⟨k,by omega⟩) (by simpa only [show 191*k-1=p by omega] using pp)
      have bound := B_anti (by decide : 2≤2673) low
      change B p≤B 2673 at bound
      exact whole.trans ((mul_le_mul_of_nonneg_left bound (by norm_num)).trans (by norm_num [B,W]))
    · obtain ⟨k,eq⟩ := dv
      have low : 1027≤p := by
        by_contra! no
        have h : ∀ m : Fin 4, ¬Nat.Prime (257*m.val-1) := by decide +kernel
        exact (h ⟨k,by omega⟩) (by simpa only [show 257*k-1=p by omega] using pp)
      have bound := B_anti (by decide : 2≤1027) low
      change B p≤B 1027 at bound
      exact whole.trans ((mul_le_mul_of_nonneg_left bound (by norm_num)).trans (by norm_num [B,W]))
  · exact whole.trans (by simpa [W,spec,B] using B_step pc.two_le sz)

set_option maxRecDepth 12000 in
private def tests : Finset ℕ := {5,7,11,13,19,23,29,37,47,53}
set_option maxRecDepth 12000 in
private theorem safe : ∀c∈tests,c.Prime ∧ c≠2 ∧ c≠3 ∧ c≠43 ∧ c<129 := by decide +kernel
set_option maxRecDepth 12000 in
private theorem three_table : ∀v : Fin 335,129≤v.val → v.val.Prime → 3∣v.val+1 →
    v.val=191 ∨ v.val=257 ∨ ∃c∈tests,c∣v.val+1 := by decide +kernel
set_option maxRecDepth 12000 in
private theorem table43 : ∀k : Fin 128, let p := 43*k.val-1
    129≤p → p.Prime → ¬3∣p+1 → ¬43^2∣p+1 → ∃c∈tests,c∣p+1 := by
  let trial : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73}
  have tab : ∀k : Fin 128, let p := 43*k.val-1
      129≤p → ¬3∣p+1 → ¬43^2∣p+1 → (∃c∈tests,c∣p+1) ∨ ∃f∈trial,1<f ∧ f<p ∧ f∣p := by decide +kernel
  intro k
  dsimp only
  intro lo pr no three
  obtain good|⟨f,_,f1,fp,dv⟩ := tab k lo no three
  · exact good
  · rcases (Nat.dvd_prime pr).mp dv with h|h <;> omega

set_option maxRecDepth 12000 in
private theorem leaf_cap {S : Finset ℕ} {p : ℕ} (hp : p∈S) (prime : p.Prime)
    (low : 129≤p) (none : ∀c∈tests,¬c∣p+1) (b43 : (∑q∈S,(q+1).factorization 43)≤1)
    (endpt : 3∣p+1 ∨ 43∣p+1) :
    W p ≤ (503/500:ℚ)^((p+1).factorization 3)*(5504/5502:ℚ)^((p+1).factorization 43) := by
  by_cases d3 : 3∣p+1
  · have b : W p≤503/500 := by
      by_cases sz : 335≤p
      · exact (weight_bounds prime).2.trans ((B_anti (by decide : 2≤335) sz).trans (by norm_num))
      · rcases three_table ⟨p,by omega⟩ low prime d3 with h|h|⟨c,mem,dv⟩
        · change p=191 at h
          simp [W,h]
        · change p=257 at h
          simp [W,h]
        · exact (none c mem dv).elim
    have pos := Nat.prime_three.factorization_pos_of_dvd (by omega) d3
    apply b.trans
    apply (show (503/500:ℚ)≤(503/500:ℚ)^((p+1).factorization 3) by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤503/500) pos).trans
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
  · have d43 := endpt.resolve_left d3
    have val := (single_le_sum (fun q (_ : q∈S) => Nat.zero_le ((q+1).factorization 43)) hp).trans b43
    have nsq : ¬43^2∣p+1 := fun h => by
      have hv := ((show Nat.Prime 43 by norm_num).pow_dvd_iff_le_factorization (by omega : p+1≠0)).mp h
      omega
    have lo : 5503≤p := by
      by_contra! lt
      obtain ⟨k,hk⟩ := d43
      have eq : 43*k-1=p := by omega
      obtain ⟨c,mem,dv⟩ := table43 ⟨k,by omega⟩ (eq ▸ low) (eq ▸ prime) (eq ▸ d3) (eq ▸ nsq)
      exact none c mem (eq ▸ dv)
    have b : W p≤5504/5502 := (weight_bounds prime).2.trans ((B_anti (by decide : 2≤5503) lo).trans (by norm_num))
    have pos := (show Nat.Prime 43 by norm_num).factorization_pos_of_dvd (by omega) d43
    apply b.trans
    apply (show (5504/5502:ℚ)≤(5504/5502:ℚ)^((p+1).factorization 43) by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5504/5502) pos).trans
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))

set_option maxRecDepth 12000 in
/-- A one-charge forest remains below 1.007 even when one endpoint may additionally feed 43. -/
theorem general_mass_gap {S : Finset ℕ} (prime : ∀p∈S,p.Prime)
    (child : ∀c,c.Prime → c≠2 → c≠3 → c≠43 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c,c.Prime → c≠2 → c≠3 → c≠43 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (b3 : (∑p∈S,(p+1).factorization 3)≤1) (b43 : (∑p∈S,(p+1).factorization 43)≤1)
    (upper : (∏p∈S,(1+1/(p:ℚ)))<128/127) :
    (∏p∈S,(1+1/(p:ℚ))) ≤ (708739072:ℚ)/703912125 := by
  classical
  have large {p : ℕ} (hp : p∈S) : 129≤p := by
    by_contra! sm
    have n128 : p≠128 := fun eq => (by decide : ¬Nat.Prime 128) (eq ▸ prime p hp)
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    have le : (p:ℚ)≤127 := by exact_mod_cast (show p≤127 by omega)
    have wt : (∏x∈({p}:Finset ℕ),(1+1/(x:ℚ)))≤∏x∈S,(1+1/(x:ℚ)) := by
      apply prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr hp)
      · intro q _; positivity
      · intro q _ _
        have posq : 0≤1/(q:ℚ) := by positivity
        linarith
    rw [prod_singleton] at wt
    linarith [one_div_le_one_div_of_le pos le]
  have odd {p : ℕ} (hp : p∈S) : p≠2 := by have := large hp; omega
  let N : Finset ℕ := {3,43}
  obtain ⟨g,rule⟩ := exists_child N
  let L := S.filter (fun q => g q∉S)
  have sub : L⊆S := filter_subset _ _
  have intern {p : ℕ} (hp : p∈S) (stay : g p∈S) : 2*g p≤p+1 :=
    two_mul_le (prime _ stay) (odd stay) (prime _ hp) (odd hp) (rule p).1
  have path : (∏p∈S,(1+1/(p:ℚ)))≤∏p∈L,W p := by
    apply path_bound g W S.card S rfl (fun p hp => (prime p hp).pos)
    · intro p hp stay; have := intern hp stay; have := large stay; omega
    · intro p hp q hq stay eq
      have lo := large stay
      exact unique _ (prime _ stay) (by omega) (by omega) (by omega) p hp q hq (rule p).1 (eq ▸ (rule q).1)
    · exact fun p hp => (weight_bounds (prime p hp)).1
    · exact fun p hp stay => weight_step (prime _ stay) (prime _ hp) (intern hp stay) (rule p).1
  have leaf {q : ℕ} (hq : q∈L) : ∀ c,c.Prime → c≠2 → c∣q+1 → c∈N := by
    have g1 : g q=1 := by
      by_contra ne
      obtain ⟨gp,g2,gn⟩ := (rule q).2.2.1 ne
      have n3 : g q≠3 := fun eq => gn (eq ▸ (by decide : 3∈N))
      have n43 : g q≠43 := fun eq => gn (eq ▸ (by decide : 43∈N))
      exact (mem_filter.mp hq).2 (child _ gp g2 n3 n43 q (sub hq) (rule q).1)
    exact (rule q).2.1 g1
  let M := L.filter (fun q => ∃k : ℕ,q+1=2^k)
  let A := L.filter (fun q => ¬∃k : ℕ,q+1=2^k)
  have ms : M⊆S := (filter_subset _ _).trans sub
  have rs : A⊆S := (filter_subset _ _).trans sub
  have pos {p : ℕ} (hp : p∈S) : 0≤W p := (show (0:ℚ)≤1+1/(p:ℚ) by positivity).trans (weight_bounds (prime p hp)).1
  have mm : (∏q∈M,W q)≤(8192:ℚ)/8188 := by
    apply (prod_le_prod (fun q hq => pos (ms hq)) (fun q hq => (weight_bounds (prime q (ms hq))).2)).trans
    apply (tail_bound M.card M 8191 rfl (by decide) ?_ ?_).trans (by norm_num)
    · intro q h
      obtain ⟨k,eq⟩ := (mem_filter.mp h).2
      by_cases hi : 13≤k
      · have e := Nat.pow_le_pow_right (by decide : 0<2) hi
        norm_num at e
        omega
      · have table : ∀ k : Fin 13, 129≤2^k.val-1 → ¬Nat.Prime (2^k.val-1) := by
          intro k
          fin_cases k <;> norm_num
        have rep : 2^k-1=q := by omega
        exact (table ⟨k,by omega⟩ (rep ▸ large (ms h)) (rep ▸ prime q (ms h))).elim
    · intro q h r m lt
      obtain ⟨k,qe⟩ := (mem_filter.mp h).2
      obtain ⟨l,re⟩ := (mem_filter.mp m).2
      have kl : k<l := by
        by_contra! no
        have := Nat.pow_le_pow_right (by decide : 0<2) no
        omega
      have := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤l by omega)
      rw [pow_succ] at this
      omega
  have point {p : ℕ} (hp : p∈A) :
      W p≤(503/500:ℚ)^((p+1).factorization 3)*(5504/5502:ℚ)^((p+1).factorization 43) := by
    have hL := (mem_filter.mp hp).1
    apply leaf_cap (rs hp) (prime p (rs hp)) (large (rs hp)) _ b43
    · obtain ⟨k,d,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
      have d1 : d≠1 := by rintro rfl; exact (mem_filter.mp hp).2 ⟨k,by simpa using eq⟩
      have pr := Nat.minFac_prime d1
      have dvd := Nat.minFac_dvd d
      have c2 : d.minFac≠2 := fun same => nd (same ▸ dvd)
      have hit : d.minFac∣p+1 := eq ▸ dvd.mul_left _
      have one := leaf hL _ pr c2 hit
      simp only [N,mem_insert,mem_singleton] at one
      exact one.elim (fun h => Or.inl (h ▸ hit)) (fun h => Or.inr (h ▸ hit))
    · intro c hc hd
      obtain ⟨cp,h2,h3,h43,small⟩ := safe c hc
      exact Nat.not_le_of_lt small (large (child c cp h2 h3 h43 p (rs hp) hd))
  have aa : (∏p∈A,W p)≤(503/500:ℚ)*(5504/5502) := by
    apply (prod_le_prod (fun q hq => pos (rs hq)) (fun q hq => point hq)).trans
    rw [prod_mul_distrib,prod_pow_eq_pow_sum,prod_pow_eq_pow_sum]
    have c3 := (sum_le_sum_of_subset rs (f:=fun p : ℕ => (p+1).factorization 3)).trans b3
    have c43 := (sum_le_sum_of_subset rs (f:=fun p : ℕ => (p+1).factorization 43)).trans b43
    simpa using mul_le_mul (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤503/500) c3)
      (pow_le_pow_right₀ (by norm_num : (1:ℚ)≤5504/5502) c43) (by positivity) (by positivity)
  have both := mul_le_mul mm aa (prod_nonneg (fun p hp => pos (rs hp))) (by norm_num)
  change (∏p∈M,W p)*(∏p∈A,W p)≤_ at both
  rw [prod_filter_mul_prod_filter_not] at both
  exact path.trans (both.trans (by norm_num))
end Forest43Gap

/- The dyadic factor containing 11 and 43 must carry all nine occurrences of 3. -/
namespace Forest43Gap

private theorem paid_interval {u i j : ℕ} (hj : j≤9) (lo : 11*2^u<10*(2^i*3^j))
    (hi : 100*(2^i*3^j)<121*2^u) :
    (j=2 ∧ i+3=u) ∨ (j=9 ∧ i+14=u) := by
  let d := Nat.log 2 (3^j)
  have bot : 2^d≤3^j := Nat.pow_log_le_self 2 (by positivity)
  have top : 3^j<2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have l : 2^(i+d)≤2^i*3^j := by rw [pow_add]; exact Nat.mul_le_mul_left _ bot
  have h : 2^i*3^j<2^(i+d+1) := by
    rw [Nat.add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left top (by positivity)
  have i1 : u < i+d+1 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega)
  have i2 : i+d < u+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_succ]
    omega
  have du : u=i+d := by omega
  rw [du,pow_add] at lo hi
  have low : 11*2^d < 10*3^j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using lo
  have upper : 100*3^j<121*2^d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa only [Nat.mul_left_comm,Nat.mul_assoc,Nat.mul_comm] using hi
  have table : ∀v : Fin 10, let f := Nat.log 2 (3^v.val)
      11*2^f <10*3^v.val → 100*3^v.val<121*2^f →
        (v.val=2 ∧ f=3) ∨ (v.val=9 ∧ f=14) := by decide +kernel
  rcases table ⟨j,by omega⟩ low upper with h|h
  · obtain ⟨j2,d3⟩ := h
    change d=3 at d3
    exact Or.inl ⟨j2,by omega⟩
  · obtain ⟨j9,d14⟩ := h
    change d=14 at d14
    exact Or.inr ⟨j9,by omega⟩

/-- The alternative with charge two falls strictly inside the general forest gap. -/
theorem paid_phases {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (minX : 48/43≤X) (oneY : 1≤Y) :
    (j=9 ∧ i+14=u) ∨ (j=2 ∧ (708739072:ℚ)/703912125<X*(43/48) ∧ X*(43/48)<128/127) := by
  let K : ℚ := 2^u
  let H : ℚ := 2^a
  have kmin : 16384≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu
  have kpos : 0<K := by linarith
  have hpos : 0<H := by dsimp [H]; positivity
  change (K+1)*X=2^i*3^j at first
  change (2:ℚ)^14*(H+1)*X*Y=3^9*H at total
  norm_num at total
  have posX : 0<X := by linarith
  have posXY : 0<X*Y := mul_pos posX (by linarith)
  have cap : 16384*(X*Y)<19683 := by
    by_contra! no
    have t := mul_le_mul_of_nonneg_right no hpos.le
    nlinarith only [t,total,posXY]
  have xc : X<1202/1000 := by
    have t := mul_le_mul_of_nonneg_left oneY posX.le
    linarith
  have lo : 11*(2:ℚ)^u < 10*(2^i*3^j) := by
    change 11*K<_
    rw [←first]
    have b := mul_le_mul_of_nonneg_left minX (show 0≤K+1 by linarith)
    linarith
  have hi : 100*((2:ℚ)^i*3^j)<121*2^u := by
    change _<121*K
    rw [←first]
    have b := mul_lt_mul_of_pos_left xc (show 0<K+1 by linarith)
    linarith
  obtain ⟨j2,iu⟩|rest := paid_interval hj (by exact_mod_cast lo) (by exact_mod_cast hi)
  · right
    have pk : K=2^i*8 := by dsimp only [K]; rw [←iu,pow_add]; norm_num
    rw [j2] at first
    norm_num at first
    have eq : 8*(K+1)*X=9*K := by linarith
    have xl : X<9/8 := by
      by_contra! no
      have b := mul_le_mul_of_nonneg_left no (show 0≤8*(K+1) by positivity)
      nlinarith only [eq,b]
    have xt := mul_nonneg (sub_nonneg.mpr kmin) (show 0≤9-8*X by linarith)
    exact ⟨j2,by nlinarith only [eq,xt],by linarith⟩
  · exact Or.inl rest

end Forest43Gap

/- Allocation of an arbitrary nontrivial dyadic subfactor in the normalized
43-supplier equation. The two explicitly stated mass estimates are the only
external analytic inputs. All other properties follow from the source balances. -/
namespace Thirteen43Component
open Finset

abbrev mass (S : Finset ℕ) : ℚ := ∏ p∈S, (1+1/(p:ℚ))

/-- The metric bound for a forest with one ternary charge and one 43 charge. -/
def GapLaw : Prop := ∀ {S : Finset ℕ}, (∀p∈S,p.Prime) →
    (∀c,c.Prime → c≠2 → c≠3 → c≠43 → ∀p∈S,c∣p+1 → c∈S) →
    (∀c,c.Prime → c≠2 → c≠3 → c≠43 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) →
    (∑p∈S,(p+1).factorization 3)≤1 → (∑p∈S,(p+1).factorization 43)≤1 →
    mass S<128/127 → mass S≤708739072/703912125

/-- The dyadic comparison when the first source contains both removed primes. -/
def PaidLaw : Prop := ∀ {u a i j : ℕ} {X Y : ℚ}, 14≤u → j≤9 →
    ((2:ℚ)^u+1)*X=2^i*3^j → (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a →
    48/43≤X → 1≤Y →
    (j=9 ∧ i+14=u) ∨ (j=2 ∧ (708739072:ℚ)/703912125<X*(43/48) ∧ X*(43/48)<128/127)

private theorem erased_weight {Y : Finset ℕ} (y43 : 43∈Y) (y11 : 11∈Y) :
    mass Y*(43/48)=mass ((Y.erase 11).erase 43) ∧ 48/43≤ mass Y := by
  let S := (Y.erase 11).erase 43
  have w11 := ThirteenPhase.eleven_weight y11
  have e43 : 43∈Y.erase 11 := mem_erase.mpr ⟨by decide,y43⟩
  have w43 := Finset.prod_erase_mul (s:=Y.erase 11) (f:=fun p:ℕ => 1+1/(p:ℚ)) e43
  change mass S*(1+1/(43:ℚ))=mass (Y.erase 11) at w43
  change mass Y=mass (Y.erase 11)*(12/11) at w11
  have removed : mass Y*(43/48)=mass S := by rw [w11,←w43]; ring
  have one : 1≤ mass S := ThirteenPhase.weight_one_le S
  exact ⟨removed,by linarith⟩

/-- Erasing 11 and 43 leaves at most one input divisible by 43. If the
component has ternary exponent two, 11 has already used one ternary input. -/
private theorem stripped_gap (gap : GapLaw) {Y : Finset ℕ} {D k l : ℕ}
    (pr : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3) (y43 : 43∈Y) (y11 : 11∈Y)
    (bal : D*(∏p∈Y,(p+1))=2^k*3^l*(∏p∈Y,p)) (ternary : l=2)
    (upper : mass Y*(43/48)<128/127) : mass Y*(43/48)≤708739072/703912125 := by
  let S := (Y.erase 11).erase 43
  have sub : S⊆Y := fun _ m => mem_of_mem_erase (mem_of_mem_erase m)
  have prY : ∀p∈Y,p.Prime := fun p m => (pr p m).1
  have rem := (erased_weight y43 y11).1
  rw [rem] at upper ⊢
  change mass S<_ at upper
  change mass S≤_
  have unique11 := (ThirteenEleven.forest_facts prY bal (by decide : Nat.Prime 11)
    (by decide) (by decide)).2.1
  apply gap (fun p m => prY p (sub m)) _ _ _ _ upper
  · intro c hc c2 c3 c43 p mp edge
    have found := (ThirteenEleven.forest_facts prY bal hc c2 c3).1 p (sub mp) edge
    have c11 : c≠11 := by
      rintro rfl
      exact (mem_erase.mp mp).1 (unique11 p (sub mp) 43 y43 edge (by decide))
    exact mem_erase.mpr ⟨c43,mem_erase.mpr ⟨c11,found⟩⟩
  · intro c hc c2 c3 _ p mp q mq
    exact (ThirteenEleven.forest_facts prY bal hc c2 c3).2.1 p (sub mp) q (sub mq)
  · have v := ThirteenEleven.pool_valuation prY bal 3
    have off : 3∉Y := fun h => (pr 3 h).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,off,zero_add,add_zero] at v
    have sum := Finset.sum_erase_add Y (fun p : ℕ => (p+1).factorization 3) y11
    change _ + (12:ℕ).factorization 3 = _ at sum
    rw [show (12 : ℕ).factorization 3=1 by decide +kernel] at sum
    have sm := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ => (p+1).factorization 3)
      (Finset.erase_subset 43 (Y.erase 11)) (fun _ _ _ => Nat.zero_le _)
    change (∑p∈(Y.erase 11).erase 43,(p+1).factorization 3)≤1
    omega
  · have v := ThirteenEleven.pool_valuation prY bal 43
    simp only [show ¬(43:ℕ)=2 by decide,show ¬(43:ℕ)=3 by decide,if_false,y43,if_true,
      zero_add,add_zero] at v
    have sm := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun p:ℕ => (p+1).factorization 43)
      sub (fun _ _ _ => Nat.zero_le _)
    omega

/-- Applies to every allocation satisfying the two natural-number balances. -/
theorem every_allocation (gap : GapLaw) (paid : PaidLaw) {a u D i j k l : ℕ} {R X : Finset ℕ}
    (hu : 14≤u) (more : u<a) (sub : X⊆R) (m43 : 43∈R)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p))
    (bx : (2^u+1)*(∏p∈X,(p+1))=2^i*3^j*(∏p∈X,p))
    (cy : D*(∏p∈R\X,(p+1))=2^k*3^l*(∏p∈R\X,p))
    (weights : j+l=9) :
    43∈X ∧ 11∈X ∧ (∀p∈R,43∣p+1 → p∈X) ∧ j=9 ∧ i+14=u := by
  let Y := R\X
  have xp : ∀p∈X,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => pr p (sub m)
  have yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p m => pr p (mem_sdiff.mp m).1
  have first := ThirteenPhase.scalar (fun p m => (xp p m).1.pos) bx
  push_cast at first
  have g := ThirteenPhase.scalar (fun p m => (pr p m).1.pos) glob
  push_cast at g
  rw [pow_succ] at g
  have total : (2:ℚ)^14*(2^a+1)*mass X*mass Y=3^9*2^a := by
    rw [mul_assoc,ThirteenPhase.wt_sdiff sub]
    linear_combination g/2
  have both : 43∈X := by
    by_contra away
    have y43 : 43∈Y := mem_sdiff.mpr ⟨m43,away⟩
    have y11 := (ThirteenEleven.forest_facts (fun p m => (yp p m).1) cy
      (by decide : Nat.Prime 11) (by decide) (by decide)).1 43 y43 (by decide)
    obtain ⟨seven,lo,hi⟩ := Forest43Gap.phases hu more (by omega : j≤9) first total
      (ThirteenPhase.weight_one_le X) (erased_weight y43 y11).2
    have cap := stripped_gap gap yp y43 y11 cy (by omega) hi
    linarith
  have x11 := (ThirteenEleven.forest_facts (fun p m => (xp p m).1) bx
    (by decide : Nat.Prime 11) (by decide) (by decide)).1 43 both (by decide)
  have suppliers (p : ℕ) (mp : p∈R) (edge : 43∣p+1) : p∈X := by
    by_contra away
    have bad := (ThirteenEleven.forest_facts (fun r m => (yp r m).1) cy
      (by decide : Nat.Prime 43) (by decide) (by decide)).1 p (mem_sdiff.mpr ⟨mp,away⟩) edge
    exact (mem_sdiff.mp bad).2 both
  refine ⟨both,x11,suppliers,?_⟩
  rcases paid hu (by omega : j≤9) first total (erased_weight both x11).2
      (ThirteenPhase.weight_one_le Y) with yes|⟨two,lo,hi⟩
  · exact yes
  · exact (not_lt_of_ge (stripped_gap gap xp both x11 bx two hi) lo).elim

/-- The component supporting the dyadic divisor uses all nine powers of three.
Its complement consequently has an exact pure two-power balance. -/
theorem restored (gap : GapLaw) (paid : PaidLaw) {a u D : ℕ} {R : Finset ℕ}
    (hu : 14≤u) (more : u<a) (factors : (2^u+1)*D=2^a+1) (m43 : 43∈R)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p)) :
    ∃X⊆R, 43∈X ∧ 11∈X ∧ (∀p∈R,43∣p+1 → p∈X) ∧
      (2^u+1)*(∏p∈X,(p+1))=2^(u-14)*3^9*(∏p∈X,p) ∧
      D*(∏p∈R\X,(p+1))=2^(a-u)*(∏p∈R\X,p) := by
  have idx : a+1=15+(a-14) := by omega
  have eq : (2^u+1)*D*(∏p∈R,(p+1))=2^(a-14)*3^9*(∏p∈R,p) := by
    rw [factors]
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^15)
    conv_rhs at glob => rw [idx,pow_add]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using glob
  obtain ⟨X,sub,i,j,k,l,bx,cy,bi,bj⟩ := ThirteenEleven.allocation pr eq
  obtain ⟨x43,x11,sup,eqj,eqi⟩ := every_allocation gap paid hu more sub m43 pr glob bx cy bj
  have ieq : i=u-14 := by omega
  have keq : k=a-u := by omega
  have leq : l=0 := by omega
  exact ⟨X,sub,x43,x11,sup,ieq ▸ eqj ▸ bx,by simpa only [keq,leq,pow_zero,mul_one] using cy⟩

set_option maxRecDepth 8192 in
/-- Direct specialization to the normalized 3^8·43 branch. -/
theorem initial (gap : GapLaw) (paid : PaidLaw) {a u D : ℕ} {U : Finset ℕ}
    (hu : 14≤u) (more : u<a) (factors : (2^u+1)*D=2^a+1)
    (pr : ∀p∈U,p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ))
    (bal : (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)) :
    let R := insert 11 (insert 43 U)
    ∃X⊆R, 43∈X ∧ 11∈X ∧ (∀p∈R,43∣p+1 → p∈X) ∧
      (2^u+1)*(∏p∈X,(p+1))=2^(u-14)*3^9*(∏p∈X,p) ∧
      D*(∏p∈R\X,(p+1))=2^(a-u)*(∏p∈R\X,p) := by
  let R := insert 11 (insert 43 U)
  have no43 : 43∉U := fun m => (pr 43 m).2.2.2.1 rfl
  have no11 : 11∉insert 43 U := by
    simp only [mem_insert]
    rintro (h|m)
    · omega
    · exact (pr 11 m).2.2.1 rfl
  have rp : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3 := by
    intro p h
    rcases mem_insert.mp h with rfl|rest
    · decide
    rcases mem_insert.mp rest with rfl|m
    · decide
    exact ⟨(pr p m).1,(pr p m).2.1,fun e => (pr p m).2.2.2.2 (by simp [e])⟩
  have glob : (2^a+1)*2^15*(∏p∈R,(p+1))=2^(a+1)*3^9*(∏p∈R,p) := by
    dsimp only [R]
    rw [prod_insert no11,prod_insert no43,prod_insert no11,prod_insert no43]
    linear_combination 33*bal
  apply restored gap paid hu more factors (R:=R) _ rp glob
  apply mem_insert_of_mem
  exact mem_insert_self _ _

end Thirteen43Component

/- Every eligible dyadic subfactor of the normalized 43 equation supports
both distinguished primes, all nine ternary powers, and the prime supplying 43. -/
namespace Thirteen43Component
open Finset

abbrev Allowed (p : ℕ) : Prop :=
  p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581}:Finset ℕ)

abbrev Balance (a : ℕ) (U : Finset ℕ) : Prop :=
  (2^a+1)*2^19*(∏p∈U,(p+1))=2^(a+1)*(3^8*43)*(∏p∈U,p)

abbrev augmented (U : Finset ℕ) := insert 11 (insert 43 U)

theorem valid_universe {U : Finset ℕ} (pr : ∀p∈U,Allowed p) :
    ∀p∈augmented U,p.Prime ∧ p≠2 ∧ p≠3 := by
  intro p hp
  rcases mem_insert.mp hp with rfl|h
  · decide
  rcases mem_insert.mp h with rfl|m
  · decide
  exact ⟨(pr p m).1,(pr p m).2.1,fun e => (pr p m).2.2.2.2 (by simp [e])⟩

theorem actual {a u D : ℕ} {U : Finset ℕ}
    (hu : 14≤u) (more : u<a) (factors : (2^u+1)*D=2^a+1)
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) :
    ∃X⊆augmented U, 43∈X ∧ 11∈X ∧ (∀p∈augmented U,43∣p+1 → p∈X) ∧
      (2^u+1)*(∏p∈X,(p+1))=2^(u-14)*3^9*(∏p∈X,p) ∧
      D*(∏p∈augmented U\X,(p+1))=2^(a-u)*(∏p∈augmented U\X,p) :=
  initial (@Forest43Gap.general_mass_gap) (@Forest43Gap.paid_phases)
    hu more factors pr bal

end Thirteen43Component

/- The proper binary indices of a zero-charge complementary source form a divisibility chain. -/
namespace Forest43Gap
open Finset

end Forest43Gap

/- The exponent ratio in a purely dyadic complementary source is one modulo three. -/
namespace Forest43Gap
open Finset

/-- Every prime dividing an odd source with zero 3-charge is one modulo three. -/
theorem pure_mod_three {D k : ℕ} {S : Finset ℕ} (odd : ¬2∣D)
    (pr : ∀p∈S,p.Prime ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^k*(∏p∈S,p)) : D%3=1 := by
  have b : D*(∏p∈S,(p+1))=2^k*3^0*(∏p∈S,p) := by simpa using bal
  have three : 3∉S := fun h => (pr 3 h).2 rfl
  have eq := ThirteenEleven.pool_valuation (fun p hp => (pr p hp).1) b 3
  simp only [show (3:ℕ)≠2 by decide,if_false,if_true,three,add_zero] at eq
  have no3 : ¬3∣D := by
    intro dv
    have pos := Nat.prime_three.factorization_pos_of_dvd (by rintro rfl; exact odd (dvd_zero _)) dv
    omega
  have all (p : ℕ) (hp : p∈S) : p%3=1 := by
    have non : ¬3∣p := fun h => (pr p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp h).symm
    have n3 : ¬3∣p+1 := by
      intro h
      have pos := Nat.prime_three.factorization_pos_of_dvd (by omega : p+1≠0) h
      have le := single_le_sum (fun q (_ : q∈S) => Nat.zero_le ((q+1).factorization 3)) hp
      omega
    omega
  have listone : ∀L : List ℕ,(∀p∈L,p%3=1) → L.prod%3=1 := by
    intro L
    induction L with
    | nil => simp
    | cons p L ih =>
      intro one
      rw [List.prod_cons,Nat.mul_mod,one p List.mem_cons_self,
        ih (fun q h => one q (List.mem_cons_of_mem p h))]
  have nz : D≠0 := by rintro rfl; exact odd (dvd_zero _)
  rw [← Nat.prod_primeFactorsList nz]
  apply listone
  intro p h
  have hp := Nat.prime_of_mem_primeFactorsList h
  have dv := Nat.dvd_of_mem_primeFactorsList h
  exact all p (ThirteenEleven.source_divisor (fun q hq => (pr q hq).1) b hp
    (fun same => odd (same ▸ dv)) (fun same => no3 (same ▸ dv)) dv)

/-- At a base congruent to minus one modulo three, the odd-power quotient has residue t. -/
theorem odd_quotient_mod_three {x t D : ℕ} (hx : x%3=2) (ht : Odd t)
    (eq : (x+1)*D=x^t+1) : D%3=t%3 := by
  obtain ⟨m,rfl⟩ := ht
  induction m generalizing D with
  | zero =>
    have one : D=1 := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos x) (by simpa using eq)
    simp [one]
  | succ m ih =>
    let E := (x^(2*m+1)+1)/(x+1)
    have oddn : Odd (2*m+1) := ⟨m,rfl⟩
    have old : (x+1)*E=x^(2*m+1)+1 := Nat.mul_div_cancel'
      (by simpa only [one_pow] using oddn.nat_add_dvd_pow_add_pow x 1)
    have res := ih old
    have x1 : x-1+1=x := by omega
    have powrec : x^(2*(m+1)+1)=x^(2*m+1)*x^2 := by rw [←pow_add]; congr 1
    rw [powrec] at eq
    have shift : D+(x-1)=x^2*E := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos x)
      rw [Nat.mul_add,eq]
      calc
        _ = x^2*(x^(2*m+1)+1) := by nlinarith only [congrArg (fun v : ℕ => v*(x+1)) x1]
        _ = _ := by rw [←old]; simp only [Nat.succ_eq_add_one]; ring
    have shiftmod := congrArg (fun n : ℕ => n%3) shift
    have x2 : x^2%3=1 := by rw [pow_two,Nat.mul_mod,hx]
    have xm : (x-1)%3=1 := by omega
    change (D+(x-1))%3=(x^2*E)%3 at shiftmod
    rw [Nat.add_mod,Nat.mul_mod,xm,x2,res] at shiftmod
    omega

/-- For an odd subindex u, every complementary source paid only in powers of two forces t ≡ 1 mod 3. -/
theorem exponent_ratio_mod_three {u t D k : ℕ} {S : Finset ℕ}
    (hu : Odd u) (ht : Odd t) (split : (2^u+1)*D=2^(t*u)+1)
    (pr : ∀p∈S,p.Prime ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^k*(∏p∈S,p)) : t%3=1 := by
  have uo := Nat.odd_iff.mp hu
  have to' := Nat.odd_iff.mp ht
  have div2 : 2∣2^(t*u) := dvd_pow_self 2 (Nat.mul_ne_zero (by omega) (by omega))
  have no2 : ¬2∣D := by
    intro h
    have both := h.mul_left (2^u+1)
    rw [split] at both
    omega
  have residue := pure_mod_three no2 pr bal
  obtain ⟨m,um⟩ := hu
  have pow3 : 2^u%3=2 := by
    rw [um,pow_add,pow_mul]
    have one : ((2:ℕ)^2)^m ≡ 1^m [MOD 3] := (show (2:ℕ)^2 ≡ 1 [MOD 3] by decide).pow m
    have modm : ((2:ℕ)^2)^m%3=1 := by simpa [Nat.ModEq] using one
    rw [Nat.mul_mod,modm]
    norm_num
  have tEq : (2^u+1)*D=(2^u)^t+1 := by rwa [←pow_mul,Nat.mul_comm u t]
  exact (odd_quotient_mod_three pow3 ht tEq).symm.trans residue

end Forest43Gap

/- An arithmetic divisibility chain and a congruence for the registered residual equation. -/
namespace Forest43Gap
open Finset Thirteen43Component

/-- For an odd proper index u, the complementary multiplicative factor of a is one modulo three. -/
theorem actual_odd_ratio {a u t : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (floor : 14≤u) (more : u < a) (hu : Odd u) (ht : Odd t) (au : a=t*u) : t%3=1 := by
  have div : 2^u+1∣2^a+1 := by
    rw [au,Nat.mul_comm t u,pow_mul]
    simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (2^u) 1
  obtain ⟨D,sp⟩ := div
  obtain ⟨X,_,_,_,_,_,rest⟩ := Thirteen43Component.actual floor more sp.symm pr bal
  apply exponent_ratio_mod_three hu ht (by simpa only [←au] using sp.symm) _ rest
  intro p h
  have prime := valid_universe pr p (mem_sdiff.mp h).1
  exact ⟨prime.1,prime.2.2⟩

end Forest43Gap

/- A zero-ternary-charge forest has no mass just below 257/256. -/
namespace Thirteen43SmallSource
open Finset

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

private def possible : Finset ℕ := {1531,2251,3061,6007,6091,6121,8191,9007,9187,12241,16381,18013,24481,24571,26947,48991,72031,73327,73483,97927,98047}

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

end Thirteen43SmallSource

/- A zero-charge component of mass K*(2^t+1)/(K*2^t+1) requires one of
the first two possible Mersenne leaves above 2^t. -/
namespace Thirteen43SmallSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem geometric_tail {t : ℕ} {S : Finset ℕ} (ht : 16 ≤ t)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (min : ∀p∈S,2^t < p)
    (off1 : 2^(t+1)-1∉S) (off2 : 2^(t+2)-1∉S) :
    mass S ≤ (8*(2:ℚ)^t)/(8*2^t-4) := by
  classical
  let β := fun q : ℕ => ((q:ℚ)+1)/(q-1)
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,β q := by
    apply path_bound g β S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact one_add_le_B (pr _ m).1.two_le
    · intro p m im; exact B_step (pr _ im).1.two_le (cp m im)
  have shape {q : ℕ} (m : q∈R) : ∃k : ℕ, q+1=2^k := by
    have gone := (mem_filter.mp m).2
    have origin : g q=1 := by by_contra n; exact gone (inside (rs m) n)
    obtain ⟨k,d,nd,id⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=q+1) (by omega) 2 (by decide)
    have done_ : d=1 := by
      by_contra ne
      have prime := Nat.minFac_prime ne
      have div := Nat.minFac_dvd d
      have n2 : d.minFac≠2 := fun e => nd (e ▸ div)
      have bad := (hg q).2.1 origin _ prime n2 (id ▸ div.mul_left _)
      simp at bad
    exact ⟨k,by simpa [done_] using id⟩
  have base : 4 ≤ 2^(t+3)-1 := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ t+3 by omega)
    norm_num at h
    omega
  have large {q : ℕ} (m : q∈R) : 2^(t+3)-1 ≤ q := by
    obtain ⟨k,eq⟩ := shape m
    have above : t < k := by
      by_contra! no
      have ub := Nat.pow_le_pow_right (by decide : 0 < 2) no
      have low := min _ (rs m)
      omega
    have one : k≠t+1 := by
      intro h; rw [h] at eq
      exact off1 ((show 2^(t+1)-1=q by omega) ▸ rs m)
    have two : k≠t+2 := by
      intro h; rw [h] at eq
      exact off2 ((show 2^(t+2)-1=q by omega) ▸ rs m)
    have lb := Nat.pow_le_pow_right (by decide : 0 < 2) (show t+3 ≤ k by omega)
    omega
  have sep (q : ℕ) (m : q∈R) (p : ℕ) (mp : p∈R) (less : q < p) : 2*q+1 ≤ p := by
    obtain ⟨k,eq⟩ := shape m
    obtain ⟨l,eq'⟩ := shape mp
    have kl : k < l := by
      by_contra! no
      have h := Nat.pow_le_pow_right (by decide : 0 < 2) no
      omega
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) (show k+1 ≤ l by omega)
    rw [pow_succ] at h
    omega
  have cap := tail_bound R.card R (2^(t+3)-1) rfl base (fun _ m => large m) sep
  have nc : ((2^(t+3)-1 : ℕ):ℚ)=8*2^t-1 := by
    have pos : 0 < (2:ℕ)^(t+3) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast
    rw [pow_add]
    ring
  rw [nc] at cap
  have hn : 8*(2:ℚ)^t-1+1=8*2^t := by ring
  have hd : 8*(2:ℚ)^t-1-3=8*2^t-4 := by ring
  rw [hn,hd] at cap
  exact bound.trans cap

theorem leaf_pair {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∨ 2^(t+2)-1∈S := by
  let T : ℚ := 2^t
  have tp : 0 < T := by dsimp [T]; positivity
  have t4 : 4 ≤ T := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0 ≤ K*T+1 := by nlinarith only [k4,tp,mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  have min {p : ℕ} (m : p∈S) : 2^t < p := by
    by_contra! no
    have small : (p:ℚ) ≤ T := by dsimp [T]; exact_mod_cast no
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).1.pos
    have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,prod_singleton] at low
    have inv := one_div_le_one_div_of_le pp small
    have id : (T+1)/T=1+1/T := by field_simp
    linarith
  by_contra! none
  have upper' := geometric_tail ht pr child unique no3 (fun _ m => min m) none.1 none.2
  change mass S ≤ 8*T/(8*T-4) at upper'
  have ineq := (le_div_iff₀ (show 0 < 8*T-4 by linarith)).mp upper'
  have bad := mul_le_mul_of_nonneg_left ineq pos
  have id : (K*T+1)*(mass S*(8*T-4))=K*(T+1)*(8*T-4) := by linear_combination (8*T-4)*bulk
  nlinarith only [bad,id,mul_nonneg (sub_nonneg.mpr k4) (show 0 ≤ T-1 by linarith),t4]

private theorem exponent_factor {t m : ℕ} (mt : m∣t) {p : ℕ} (h : 2^m≡1 [MOD p]) :
    p∣2^t-1 := by
  obtain ⟨q,rfl⟩ := mt
  rw [pow_mul]
  apply (Nat.modEq_iff_dvd' (show 1 ≤ (2^m)^q from Nat.one_le_of_lt (by positivity))).mp
  simpa only [one_pow] using (h.pow q).symm

theorem no_even_mersenne {n : ℕ} (h : Even n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h.two_dvd (by decide : 2^2 ≡ 1 [MOD 3])
  have same := (Nat.prime_dvd_prime_iff_eq Nat.prime_three p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

theorem no_three_mersenne {n : ℕ} (h : 3∣n) (large : 4 ≤ n) : ¬(2^n-1).Prime := by
  intro p
  have d := exponent_factor h (by decide : 2^3 ≡ 1 [MOD 7])
  have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) p).mp d
  have lb := Nat.pow_le_pow_right (by decide : 0 < 2) large
  norm_num at lb
  omega

end Thirteen43SmallSource

/- Two large dyadic divisors of the same source share an ordinary prime.
The maximal prime in the intersection of their supporting sets is terminal
in each set. -/
namespace Thirteen43Component
open Finset

private theorem highest_is_terminal {r Aroot Brest i j k l : ℕ} {R A B : Finset ℕ}
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3) (sub : A⊆R) (ma : r∈A) (mb : r∈B)
    (maximum : ∀p∈A,p∈B → p≤r)
    (src : Aroot*(∏p∈A,(p+1))=2^i*3^j*(∏p∈A,p))
    (rest : Brest*(∏p∈R\B,(p+1))=2^k*3^l*(∏p∈R\B,p)) :
    r∣Aroot := by
  rcases ThirteenEleven.source_or_unique_parent (fun p h => pr p (sub h)) src ma with root|follows
  · exact root.1
  obtain ⟨q,⟨qm,rq,edge⟩,_⟩ := follows.2
  by_cases qb : q∈B
  · exact (not_le_of_gt rq (maximum q qm qb)).elim
  · have qr : q∈R\B := mem_sdiff.mpr ⟨sub qm,qb⟩
    obtain ⟨rp,r2,r3⟩ := pr r (sub ma)
    have rr := (ThirteenEleven.forest_facts (fun p h => (pr p (mem_sdiff.mp h).1).1)
      rest rp r2 r3).1 q qr edge
    exact ((mem_sdiff.mp rr).2 mb).elim

/-- Simultaneous primality of all factors is used only for the rigorous
increase towards a terminal. No restriction on the parity of the indices is needed. -/
theorem common_prime {a u v : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (hu : 14≤u) (ua : u<a) (du : 2^u+1∣2^a+1) (hv : 14≤v) (va : v<a)
    (dv : 2^v+1∣2^a+1) : ∃r∈augmented U, r.Prime ∧ r≠2 ∧ r≠3 ∧ r∣2^u+1 ∧ r∣2^v+1 := by
  obtain ⟨D,hD⟩ := du
  obtain ⟨E,hE⟩ := dv
  obtain ⟨X,sX,x43,_,_,firstX,restX⟩ := actual hu ua hD.symm pr bal
  obtain ⟨Y,sY,y43,_,_,firstY,restY⟩ := actual hv va hE.symm pr bal
  let I := X∩Y
  have ne : I.Nonempty := ⟨43,mem_inter.mpr ⟨x43,y43⟩⟩
  let r := I.max' ne
  obtain ⟨mx,my⟩ := mem_inter.mp (I.max'_mem ne)
  have max (p : ℕ) (h : p∈X) (k : p∈Y) : p≤r := I.le_max' p (mem_inter.mpr ⟨h,k⟩)
  have rp := valid_universe pr
  have inR := sX mx
  have xroot := highest_is_terminal rp sX mx my max firstX
    (k:=a-v) (l:=0) (Brest:=E) (by simpa only [pow_zero,mul_one] using restY)
  have yroot := highest_is_terminal rp sY my mx (fun p h k => max p k h) firstY
    (k:=a-u) (l:=0) (Brest:=D) (by simpa only [pow_zero,mul_one] using restX)
  exact ⟨r,inR,(rp r inR).1,(rp r inR).2.1,(rp r inR).2.2,xroot,yroot⟩

private theorem square_divisor {t r : ℕ} (h : r∣2^t+1) : r∣2^(2*t)-1 := by
  rw [Nat.mul_comm 2 t,pow_mul]
  have pos : 1≤2^t := Nat.one_le_of_lt (pow_pos (by decide : 0<2) _)
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le pos
  rw [hs] at h ⊢
  apply h.trans
  refine ⟨s,?_⟩
  have id : (1+s)^2=(1+s+1)*s+1 := by ring
  omega

/-- Distinct coprime indices at or above 14 cannot give two proper
dyadic divisors of the same solution. -/
theorem incompatible_coprime {a u v : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (hu : 14≤u) (ua : u<a) (du : 2^u+1∣2^a+1) (hv : 14≤v) (va : v<a)
    (dv : 2^v+1∣2^a+1) : ¬u.Coprime v := by
  intro cop
  obtain ⟨r,_,prime,_,n3,ru,rv⟩ := common_prime pr bal hu ua du hv va dv
  have divisor := Nat.dvd_gcd (square_divisor ru) (square_divisor rv)
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,cop.gcd_eq_one,mul_one] at divisor
  exact n3 ((Nat.prime_dvd_prime_iff_eq prime (by decide : Nat.Prime 3)).mp divisor)

theorem odd_factor {u a : ℕ} (oa : Odd a) (du : u∣a) : 2^u+1∣2^a+1 := by
  obtain ⟨v,vu⟩ := du
  rw [vu] at oa ⊢
  rw [pow_mul]
  simpa using (Nat.odd_mul.mp oa).2.nat_add_dvd_pow_add_pow (2^u) 1

end Thirteen43Component

/- The complementary uncharged forest supplies a Mersenne prime at a
neighboring exponent for every proper dyadic divisor of size at least 16. -/
namespace Thirteen43Component
open Finset

theorem tail_pair {a u : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (hu : 16≤u) (more : u+2≤a)
    (div : 2^u+1∣2^a+1) :
    (2^(u+1)-1).Prime ∨ (2^(u+2)-1).Prime := by
  obtain ⟨D,hD⟩ := div
  obtain ⟨X,_,_,_,_,_,rest⟩ := actual (by omega : 14≤u) (by omega : u<a) hD.symm pr bal
  let Y := augmented U\X
  have yp : ∀p∈Y,p.Prime ∧ p≠2 ∧ p≠3 := fun p h => valid_universe pr p (mem_sdiff.mp h).1
  have cy : D*(∏p∈Y,(p+1))=2^(a-u)*3^0*(∏p∈Y,p) := by simpa only [pow_zero,mul_one] using rest
  have law {c : ℕ} (pc : c.Prime) (n2 : c≠2) (n3 : c≠3) :=
    ThirteenEleven.forest_facts (fun p m => (yp p m).1) cy pc n2 n3
  have no3 (p : ℕ) (mp : p∈Y) : ¬3∣p+1 := by
    have v := ThirteenEleven.pool_valuation (fun p m => (yp p m).1) cy 3
    have off : 3∉Y := fun h => (yp 3 h).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,off,add_zero] at v
    have van : (∑r∈Y,(r+1).factorization 3)=0 := (Nat.add_eq_zero_iff.mp v).2
    have sm := Finset.single_le_sum (f:=fun q:ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) mp
    intro dv
    have pos : 0<(p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) dv
    exact Nat.not_lt_of_ge (van ▸ sm) pos
  let K : ℚ := 2^(a-u)
  have k4 : 4≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 2≤a-u by omega)
  have scalar := ThirteenPhase.scalar (fun p m => (yp p m).1.pos) rest
  push_cast at scalar
  change (D:ℚ)*mass Y=K at scalar
  have full : (2:ℚ)^a+1=(2^u+1)*(D:ℚ) := by exact_mod_cast hD
  have pow : K*(2:ℚ)^u=2^a := by dsimp only [K]; rw [←pow_add,show a-u+u=a by omega]
  have bulk : (K*(2:ℚ)^u+1)*mass Y=K*(2^u+1) := by
    rw [pow,full,mul_assoc,scalar,mul_comm]
  rcases Thirteen43SmallSource.leaf_pair hu k4 yp (fun _ pc n2 n3 => (law pc n2 n3).1)
      (fun _ pc n2 n3 => (law pc n2 n3).2.1) no3 bulk with m|m
  · exact Or.inl (yp _ m).1
  · exact Or.inr (yp _ m).1

theorem odd_square_impossible {a p : ℕ} {U : Finset ℕ}
    (pr : ∀r∈U,Allowed r) (bal : Balance a U) (oa : Odd a) (pbig : 14≤p)
    (not3 : ¬3∣p) (po : Odd p) (more : p^2<a) (div : 2^(p^2)+1∣2^a+1) : False := by
  have bound : 16≤p^2 := by nlinarith only [pbig]
  have osq : Odd (p^2) := po.pow
  have room : p^2+2≤a := by obtain ⟨n,hn⟩ := oa; obtain ⟨m,hm⟩ := osq; omega
  rcases tail_pair pr bal bound room div with one|two
  · have even : Even (p^2+1) := by obtain ⟨m,hm⟩ := osq; exact ⟨m+1,by omega⟩
    exact Thirteen43SmallSource.no_even_mersenne even (by omega) one
  · have rem : p%3=1 ∨ p%3=2 := by omega
    have square : p^2%3=1 := by rw [Nat.pow_mod]; rcases rem with r|r <;> rw [r]
    have three : 3∣p^2+2 := by omega
    exact Thirteen43SmallSource.no_three_mersenne three (by omega) two

end Thirteen43Component

/- Odd exponents in the normalized 3^8·43 equation have at most one
large prime factor, exclusively to the first or second power. -/
namespace Thirteen43Component
open Finset

private theorem odd_divisor_half {a d : ℕ} (oa : Odd a) (dv : d∣a) (pos : 0<d) :
    a%(2*d)=d := by
  obtain ⟨k,ak⟩ := dv
  obtain ⟨s,hs⟩ := (Nat.odd_mul.mp (ak ▸ oa : Odd (d*k))).2
  have eq : a=d+(2*d)*s := by rw [ak,hs]; ring
  rw [eq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega : d<2*d)]

private theorem primes_large {a p : ℕ} (oa : Odd a) (pp : p.Prime) (dv : p∣a) (n3 : p≠3)
    (s11 : ¬11∣2^a+1) (s43 : ¬43∣2^a+1)
    (sieve : ∀d∈({9,11,13}:Finset ℕ), a%(2*d)≠d) : 14≤p := by
  by_contra! sm
  have c : ∀z : Fin 14,z.val.Prime → z.val=2 ∨z.val=3 ∨z.val=5 ∨z.val=7 ∨z.val=11 ∨z.val=13 := by decide
  rcases c ⟨p,sm⟩ pp with h|h|h|h|h|h
  · change p=2 at h
    subst p
    obtain ⟨s,hs⟩ := oa
    omega
  · exact n3 h
  · change p=5 at h
    subst p
    exact s11 ((by decide : 11∣2^5+1).trans (odd_factor oa dv))
  · change p=7 at h
    subst p
    exact s43 ((by decide : 43∣2^7+1).trans (odd_factor oa dv))
  · change p=11 at h
    subst p
    exact sieve 11 (by decide) (odd_divisor_half oa dv (by decide))
  · change p=13 at h
    subst p
    exact sieve 13 (by decide) (odd_divisor_half oa dv (by decide))

/-- If 3 is present in a, its cofactor is at least two and prime-powered.
If 3 is absent, the entire exponent is prime-powered. -/
theorem odd_core {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (floor : 16≤a) (oa : Odd a)
    (s11 : ¬11∣2^a+1) (s43 : ¬43∣2^a+1)
    (sieve : ∀d∈({9,11,13}:Finset ℕ), a%(2*d)≠d) :
    ∃p k : ℕ,p.Prime ∧ 14≤p ∧ 0<k ∧ (a=p^k ∨ a=3*p^k) := by
  have no9 : ¬9∣a := fun h => sieve 9 (by decide) (odd_divisor_half oa h (by decide))
  let t := if 3∣a then a/3 else a
  have shapes : a=t ∨ a=3*t := by
    dsimp only [t]
    split <;> omega
  have t3 : ¬3∣t := by dsimp only [t]; split <;> omega
  have tpos : 2≤t := by omega
  have ta : t≤a := by omega
  have divta : t∣a := by
    rcases shapes with e|e
    · exact e.symm ▸ dvd_refl t
    · exact ⟨3,by rw [e,Nat.mul_comm]⟩
  have pow : IsPrimePow t := by
    by_contra no
    obtain ⟨p,mp,q,mq,diff⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le tpos).mp no
    obtain ⟨pp,pt,_⟩ := Nat.mem_primeFactors.mp mp
    obtain ⟨qp,qt,_⟩ := Nat.mem_primeFactors.mp mq
    have pa := pt.trans divta
    have qa := qt.trans divta
    have pb := primes_large oa pp pa (fun e => t3 (e ▸ pt)) s11 s43 sieve
    have qb := primes_large oa qp qa (fun e => t3 (e ▸ qt)) s11 s43 sieve
    have less {r s : ℕ} (rp : r.Prime) (sp : s.Prime) (rs : r≠s) (rd : r∣t) (sd : s∣t) : r<a := by
      have le := Nat.le_of_dvd (by omega : 0<t) rd
      by_contra! fail
      have rt : r=t := by omega
      exact rs ((Nat.prime_dvd_prime_iff_eq sp rp).mp (rt.symm ▸ sd)).symm
    have cp := pp.coprime_iff_not_dvd.mpr (fun h => diff ((Nat.prime_dvd_prime_iff_eq pp qp).mp h))
    exact incompatible_coprime pr bal pb (less pp qp diff pt qt) (odd_factor oa pa)
      qb (less qp pp diff.symm qt pt) (odd_factor oa qa) cp
  obtain ⟨p,k,prime,hk,pk⟩ := (isPrimePow_nat_iff t).mp pow
  have pt : p∣t := pk ▸ dvd_pow_self p (by omega : k≠0)
  have big := primes_large oa prime (pt.trans divta) (fun h => t3 (h ▸ pt)) s11 s43 sieve
  exact ⟨p,k,prime,big,hk,by simpa only [pk] using shapes⟩

/-- For an odd exponent only a prime, a prime square, and three times a prime remain. -/
theorem odd_shapes {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (floor : 16≤a) (oa : Odd a)
    (s11 : ¬11∣2^a+1) (s43 : ¬43∣2^a+1)
    (sieve : ∀d∈({9,11,13}:Finset ℕ), a%(2*d)≠d) :
    ∃p : ℕ,p.Prime ∧ 14≤p ∧ (a=p ∨ a=p^2 ∨ a=3*p) := by
  obtain ⟨p,k,pp,big,hk,form⟩ := odd_core pr bal floor oa s11 s43 sieve
  have po : Odd p := pp.odd_of_ne_two (by omega)
  have not3 : ¬3∣p := fun h => (show 3≠p by omega) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp h)
  have impossible (more : p^2<a) (div : p^2∣a) := odd_square_impossible pr bal oa big not3 po more (odd_factor oa div)
  refine ⟨p,pp,big,?_⟩
  rcases form with eq|eq
  · obtain h|h := le_or_gt k 2
    · obtain h|h : k=1 ∨ k=2 := by omega
      · exact Or.inl (by simpa only [h,pow_one] using eq)
      · exact Or.inr (Or.inl (by simpa only [h] using eq))
    · have less : p^2<p^k := Nat.pow_lt_pow_right (by omega) h
      exact (impossible (eq ▸ less) (eq ▸ pow_dvd_pow p (by omega : 2≤k))).elim
  · by_cases one : k=1
    · exact Or.inr (Or.inr (by simpa only [one,pow_one] using eq))
    · have div : p^2∣p^k := pow_dvd_pow p (by omega)
      have bound := Nat.pow_le_pow_right (by omega : 0<p) (by omega : 2≤k)
      have pos : 0<p^k := by positivity
      have less : p^2 < 3*p^k := by omega
      exact (impossible (eq ▸ less) (eq ▸ div.mul_left 3)).elim

end Thirteen43Component

/- The normalized residual enforces a prime exponent on its entire odd branch.
A large even exponent with a nontrivial odd cofactor forces a Fermat prime
and the corresponding Mersenne prime one level later. -/
namespace Thirteen43Component

/-- Only prime exponents survive in the odd branch. The three sieve indices
and both excluded seed divisors are exactly the parts of the original
hypotheses used by the arithmetic argument. -/
theorem odd_prime {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (floor : 16≤a) (oa : Odd a)
    (s11 : ¬11∣2^a+1) (s43 : ¬43∣2^a+1)
    (sieve : ∀d∈({9,11,13}:Finset ℕ), a%(2*d)≠d) : a.Prime := by
  obtain ⟨p,pp,big,eq|eq|eq⟩ := odd_shapes pr bal floor oa s11 s43 sieve
  · exact eq ▸ pp
  · have po := pp.odd_of_ne_two (by omega)
    have pb : 16≤p := by
      by_contra! sm
      have cases : p=14 ∨ p=15 := by omega
      rcases cases with rfl|rfl <;> norm_num at pp
    have room : p+2≤a := by rw [eq]; nlinarith only [pb]
    have sp : a=p*p := by simpa only [pow_two] using eq
    have mod := Forest43Gap.actual_odd_ratio pr bal big (by omega : p<a) po po sp
    have dp : p∣a := sp ▸ dvd_mul_right _ _
    rcases tail_pair pr bal pb room (odd_factor oa dp) with one|two
    · have even : Even (p+1) := by obtain ⟨t,ht⟩ := po; exact ⟨t+1,by omega⟩
      exact (Thirteen43SmallSource.no_even_mersenne even (by omega) one).elim
    · exact (Thirteen43SmallSource.no_three_mersenne (by omega : 3∣p+2) (by omega) two).elim
  · have mod := Forest43Gap.actual_odd_ratio pr bal big (by omega : p<a)
        (pp.odd_of_ne_two (by omega)) (by decide : Odd 3) eq
    omega

end Thirteen43Component

/- A large even exponent having an odd cofactor requires a Fermat prime. The
known divisors for F5 to F19 force its two-adic valuation to at least 2^20. -/
namespace Thirteen43Component

end Thirteen43Component

/- The thirteen inherited residues used in the phase proof are already
impossible from the bare normalized balance. Each displayed prime is a
checked divisor of the seed or the next shifted factor. -/
namespace Thirteen43Component
open Finset

private theorem sievePrime5 : Nat.Prime 5 := by norm_num

private theorem sievePrime11 : Nat.Prime 11 := by norm_num

private theorem sievePrime17 : Nat.Prime 17 := by norm_num

private theorem sievePrime19 : Nat.Prime 19 := by norm_num

private theorem sievePrime617 : Nat.Prime 617 := by norm_num

private theorem sievePrime683 : Nat.Prime 683 := by norm_num

private theorem sievePrime2731 : Nat.Prime 2731 := by norm_num

private theorem sievePrime5419 : Nat.Prime 5419 := by norm_num

private theorem sievePrime2 : Nat.Prime 2 := by norm_num

set_option maxRecDepth 32768 in
private theorem sievePrime65537 : Nat.Prime 65537 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2]
  refine OMA.Thirteen43.Pratt.certify (p:=65537) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=65537) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 := by decide +kernel
    rcases which q hq with rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=65537) (g:=3) (r:=65536) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem sievePrime3 : Nat.Prime 3 := by norm_num

private theorem sievePrime7 : Nat.Prime 7 := by norm_num

set_option maxRecDepth 32768 in
private theorem sievePrime137089 : Nat.Prime 137089 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,3,7,17]
  refine OMA.Thirteen43.Pratt.certify (p:=137089) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=17 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=137088) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime3,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=96315) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime7,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=132501) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime17,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=137089) (g:=11) (r:=27933) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem sievePrime274177 : Nat.Prime 274177 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,3,3,7,17]
  refine OMA.Thirteen43.Pratt.certify (p:=274177) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=17 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=274176) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime3,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=135453) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime7,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=2009) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime17,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=274177) (g:=5) (r:=216812) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem sievePrime17449 : Nat.Prime 17449 := by norm_num

set_option maxRecDepth 32768 in
private theorem sievePrime3350209 : Nat.Prime 3350209 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,17449]
  refine OMA.Thirteen43.Pratt.certify (p:=3350209) (g:=13) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=3350209) (g:=13) (r:=1) 22 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=17449 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=3350209) (g:=13) (r:=3350208) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime3,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=3350209) (g:=13) (r:=2566014) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime17449,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=3350209) (g:=13) (r:=2483110) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem sievePrime6700417 : Nat.Prime 6700417 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,3,17449]
  refine OMA.Thirteen43.Pratt.certify (p:=6700417) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact OMA.Thirteen43.Pratt.binary_pow (p:=6700417) (g:=5) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=17449 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨sievePrime2,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=6700417) (g:=5) (r:=6700416) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime3,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=6700417) (g:=5) (r:=660974) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨sievePrime17449,?_⟩
      rw [OMA.Thirteen43.Pratt.binary_pow (p:=6700417) (g:=5) (r:=1909498) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel


set_option maxRecDepth 32768 in
set_option maxHeartbeats 3000000 in
theorem forbidden_small_indices {a : ℕ} {U : Finset ℕ}
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) :
    ∀d∈({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ), a%(2*d)≠d := by
  intro d mem h
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime5 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 5∣2^2+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime17 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 17∣2^4+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime19 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 19∣2^9+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime683 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 683∣2^11+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime19 (by decide) m0 (by decide)
    exact (pr _ m1).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime2731 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 2731∣2^13+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime683 (by decide) m0 (by decide)
    have m2 := OMA.Thirteen43.child_mem pr bal sievePrime19 (by decide) m1 (by decide)
    exact (pr _ m2).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime65537 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 65537∣2^16+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime11 (by decide) m0 (by decide)
    exact (pr _ m1).2.2.1 rfl
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime5419 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 5419∣2^21+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime5 (by decide) m0 (by decide)
    exact (pr _ m1).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime6700417 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 6700417∣2^32+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime3350209 (by decide) m0 (by decide)
    have m2 := OMA.Thirteen43.child_mem pr bal sievePrime5 (by decide) m1 (by decide)
    exact (pr _ m2).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime11 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 11∣2^35+1))
    exact (pr _ m0).2.2.1 rfl
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime19 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 19∣2^63+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime274177 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 274177∣2^64+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime137089 (by decide) m0 (by decide)
    have m2 := OMA.Thirteen43.child_mem pr bal sievePrime5 (by decide) m1 (by decide)
    exact (pr _ m2).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime617 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 617∣2^77+1))
    exact (pr _ m0).2.2.2.2 (by decide)
  · have m0 := OMA.Thirteen43.seed_mem pr bal sievePrime2731 (by decide)
      (OMA.Thirteen43.odd_seed h (by decide +kernel : 2731∣2^91+1))
    have m1 := OMA.Thirteen43.child_mem pr bal sievePrime683 (by decide) m0 (by decide)
    have m2 := OMA.Thirteen43.child_mem pr bal sievePrime19 (by decide) m1 (by decide)
    exact (pr _ m2).2.2.2.2 (by decide)

theorem no_eleven {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U) : ¬11∣2^a+1 := by
  intro h
  have el := OMA.Thirteen43.seed_mem pr bal (by decide : Nat.Prime 11) (by decide) h
  exact (pr _ el).2.2.1 rfl

end Thirteen43Component

/- The odd and deeply even exponent constraints for the primitive
3^8·43 product, with the necessary small residues discharged internally. -/
namespace Thirteen43Component
open Finset

/-- The exact odd-branch conclusion from the two input data alone. -/
theorem raw_odd_prime {a : ℕ} {U : Finset ℕ} (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) : a.Prime := by
  have small := forbidden_small_indices pr bal
  have s1 : ({21,35,63,77,91}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have s3 : ({9,11,13}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  exact odd_prime pr bal floor odd (no_eleven pr bal)
    (OMA.Thirteen43.no_seed_43 pr bal floor (fun d h => small d (s1 h))) (fun d h => small d (s3 h))

end Thirteen43Component
end

section
/- Size and order of every ordinary terminal of an odd solution. -/
namespace Thirteen43Component

/-- For a prime exponent, every seed prime outside 2 and 3 has exact order
twice that exponent. It is therefore at least the first admissible residue. -/
theorem large_seed_primes {a r : ℕ} (ap : a.Prime) (rp : r.Prime) (r2 : r≠2)
    (r3 : r≠3) (seed : r∣2^a+1) :
    orderOf (2:ZMod r)=2*a ∧ 2*a∣r-1 ∧ 2*a+1≤r := by
  have : Fact r.Prime := ⟨rp⟩
  have two : (2:ZMod r)≠0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have z : (2:ZMod r)^a+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr seed
  have minus : (2:ZMod r)^a= -1 := by linear_combination z
  have order : orderOf (2:ZMod r)=2*a := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by have := ap.pos; omega)
    · rw [Nat.mul_comm 2 a,pow_mul,minus]; norm_num
    · intro q qp dv
      rcases qp.dvd_mul.mp dv with d2|da
      · have eq := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp d2
        subst q
        rw [Nat.mul_div_cancel_left a (by decide : 0<2)]
        intro one
        exact two (by simpa only [one,one_add_one_eq_two] using z)
      · have eq := (Nat.prime_dvd_prime_iff_eq qp ap).mp da
        subst q
        rw [Nat.mul_div_cancel 2 ap.pos]
        intro one
        have zero : ((3:ℕ):ZMod r)=0 := by linear_combination one
        exact r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp ((ZMod.natCast_eq_zero_iff 3 r).mp zero))
  have dv : 2*a∣r-1 := order ▸ ZMod.orderOf_dvd_card_sub_one two
  have le := Nat.le_of_dvd (by have := rp.two_le; omega : 0<r-1) dv
  exact ⟨order,dv,by have := rp.two_le; omega⟩

end Thirteen43Component
end

section
/- Restore the unique supplier to obtain the odd and deeply even phases directly from each accepted residual. -/
namespace OMA.Thirteen43ResidualPhases
open Finset Thirteen43Component

abbrev permitted (x : ℕ) := x.Prime ∧ x∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ)

private theorem restored {a s k : ℕ} {V : Finset ℕ}
    (spec : (s=257 ∧ k=7) ∨ (s=773 ∧ k=6)) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^k*s)*(∏r∈V,r)) :
    (∀r∈insert s V,Allowed r) ∧ Balance a (insert s V) := by
  have old {r : ℕ} (m : r∈V) : Allowed r := by
    obtain ⟨pp,off⟩ := pr r m
    simp only [mem_insert,mem_singleton,not_or] at off
    exact ⟨pp,by tauto,by tauto,by tauto,by simp only [mem_insert,mem_singleton,not_or];tauto⟩
  have light : Allowed s := by rcases spec with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  have fresh : s∉V := by
    intro m
    have avoid := (pr _ m).2
    rcases spec with ⟨rfl,_⟩|⟨rfl,_⟩ <;> exact avoid (by decide)
  constructor
  · intro r m
    rcases mem_insert.mp m with rfl|rm
    · exact light
    · exact old rm
  · unfold Balance
    rw [prod_insert fresh,prod_insert fresh]
    rcases spec with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · calc
        _ = 129*((2^a+1)*2^20*(∏r∈V,(r+1))) := by ring
        _ = _ := by rw [bal];ring
    · calc
        _ = 387*((2^a+1)*2^20*(∏r∈V,(r+1))) := by ring
        _ = _ := by rw [bal];ring

theorem h2_odd {a : ℕ} {V : Finset ℕ} (floor : 16≤a) (odd : Odd a) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^7*257)*(∏r∈V,r)) : a.Prime := by
  obtain ⟨all,eq⟩ := restored (Or.inl ⟨rfl,rfl⟩) pr bal
  exact Thirteen43Component.raw_odd_prime floor odd all eq

theorem h3_odd {a : ℕ} {V : Finset ℕ} (floor : 16≤a) (odd : Odd a) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^6*773)*(∏r∈V,r)) : a.Prime := by
  obtain ⟨all,eq⟩ := restored (Or.inr ⟨rfl,rfl⟩) pr bal
  exact Thirteen43Component.raw_odd_prime floor odd all eq

end OMA.Thirteen43ResidualPhases
end

section
/- The residue modulo eight and the exact common 3-adic charge of every odd residual. -/
namespace OMA.Thirteen43Odd
open Finset
open Thirteen43ResidualPhases (permitted)

abbrev residual (a k q : ℕ) (V : Finset ℕ) :=
  (2^a+1)*2^20*(∏r∈V,(r+1)) = 2^(a+1)*(3^k*q)*(∏r∈V,r)

theorem primitive_mod8 {a r : ℕ} (ao : Odd a) (rp : r.Prime) (rt : r≠2) (seed : r∣2^a+1) :
    r%8=1 ∨ r%8=3 := by
  have : Fact r.Prime := ⟨rp⟩
  obtain ⟨k,hk⟩ := ao
  have aeq : a=2*k+1 := by omega
  have z : (2:ZMod r)^a+1=0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr seed
  have n : (2:ZMod r)^(2*k+1) = -1 := by rw [←aeq]; linear_combination z
  apply (ZMod.exists_sq_eq_neg_two_iff rt).mp
  refine ⟨(2:ZMod r)^(k+1),?_⟩
  rw [←pow_add,show k+1+(k+1)=(2*k+1)+1 by omega,pow_succ,n]
  ring

theorem source_charge {a : ℕ} (floor : 16≤a) (ao : Odd a) (ap : a.Prime) :
    3∣2^a+1 ∧ ¬9∣2^a+1 := by
  have not3 : ¬3∣a := fun h => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ap).mp h
    omega
  obtain ⟨k,hk⟩ := ao
  have cases : a%6=1 ∨ a%6=5 := by omega
  have step : 2^(6*(a/6))≡1 [MOD 9] := by
    simpa only [pow_mul,one_pow] using (show (2^6)≡1 [MOD 9] by decide).pow (a/6)
  rcases cases with h|h
  · have e : a=6*(a/6)+1 := by omega
    have mod9 : 2^a+1≡3 [MOD 9] := by
      conv_lhs => rw [e,pow_add]
      exact ((step.mul_right (2^1)).add_right 1).trans (by decide)
    change (2^a+1)%9=3%9 at mod9
    omega
  · have e : a=6*(a/6)+5 := by omega
    have mod9 : 2^a+1≡6 [MOD 9] := by
      conv_lhs => rw [e,pow_add]
      exact ((step.mul_right (2^5)).add_right 1).trans (by decide)
    change (2^a+1)%9=6%9 at mod9
    omega

theorem member_of_seed {a k q r : ℕ} {V : Finset ℕ} (qp : q.Prime)
    (pr : ∀p∈V,p.Prime) (eqn : residual a k q V) (rp : r.Prime)
    (r2 : r≠2) (r3 : r≠3) (rq : r≠q) (seed : r∣2^a+1) : r∈V := by
  have all : r∣(2^a+1)*2^20*(∏p∈V,(p+1)) := (seed.mul_right _).mul_right _
  rw [eqn] at all
  rcases rp.dvd_mul.mp all with pot|prod
  · rcases rp.dvd_mul.mp pot with two|odd
    · exact (r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two))).elim
    rcases rp.dvd_mul.mp odd with three|sup
    · exact (r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow three))).elim
    · exact (rq ((Nat.prime_dvd_prime_iff_eq rp qp).mp sup)).elim
  · obtain ⟨p,hp,div⟩ := rp.prime.exists_mem_finset_dvd prod
    exact ((Nat.prime_dvd_prime_iff_eq rp (pr p hp)).mp div).symm ▸ hp

end OMA.Thirteen43Odd
end

section
/- The primitive divisor of the 53rd source forces a forbidden 11-edge. -/
namespace OMA.Thirteen43Odd
open Finset OMA.Thirteen43

private theorem prime67254877 : Nat.Prime 67254877 := by
  let fs : List ℕ := [2,2,3,3,13,131,1097]
  refine Pratt.certify (p:=67254877) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=67254877) (g:=2) (r:=1) 27 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=3 ∨ z=13 ∨ z=131 ∨ z=1097 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=67254876) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=32183595) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=19873645) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=18959693) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=67254877) (g:=2) (r:=36918246) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime28059810762433 : Nat.Prime 28059810762433 := by
  let fs : List ℕ := [2,2,2,2,2,2,3,41,53,67254877]
  refine Pratt.certify (p:=28059810762433) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=1) 45 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=3 ∨ z=41 ∨ z=53 ∨ z=67254877 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=28059810762432) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=25962592041197) 44 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=2428815610770) 40 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=28059810762305) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨prime67254877,?_⟩
      rw [Pratt.binary_pow (p:=28059810762433) (g:=5) (r:=27349741008203) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/-- The single forbidden shift at 11 excludes the whole residue class 53 modulo 106. -/
theorem no_residue53 {a k q : ℕ} {V : Finset ℕ} (whereq : q=257 ∨ q=773)
    (pr : ∀p∈V,p.Prime) (eleven : ∀p∈V,¬11∣p+1) (eqn : residual a k q V) :
    a%106≠53 := by
  intro hit
  have e : a=106*(a/106)+53 := by omega
  have block : (2:ℕ)^(106*(a/106))≡1 [MOD 28059810762433] := by
    simpa only [pow_mul,one_pow] using
      (show (2:ℕ)^106≡1 [MOD 28059810762433] by decide +kernel).pow (a/106)
  have div : 28059810762433∣2^a+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    conv_lhs => rw [e,pow_add]
    exact ((block.mul_right (2^53)).add_right 1).trans (by decide +kernel)
  have pq : q.Prime := by rcases whereq with rfl|rfl <;> decide +kernel
  have notq : 28059810762433≠q := by rcases whereq with rfl|rfl <;> decide
  have forced := member_of_seed pq pr eqn prime28059810762433 (by decide) (by decide) notq div
  exact eleven _ forced (by decide +kernel)

end OMA.Thirteen43Odd
end

section
/- A primitive terminal without a vertex predecessor has a restricted shifted factorization. -/
namespace OMA.Thirteen43Odd
open Finset

theorem reduced_eq {a k q : ℕ} {V : Finset ℕ} (charge : 3∣2^a+1)
    (eqn : residual a (k+1) q V) :
    ((2^a+1)/3)*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^k*q)*(∏p∈V,p) := by
  have restored := Nat.mul_div_cancel' charge
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<3)
  calc
    3*(((2^a+1)/3)*2^20*(∏p∈V,(p+1))) =
        (3*((2^a+1)/3))*2^20*(∏p∈V,(p+1)) := by ring
    _ = (2^a+1)*2^20*(∏p∈V,(p+1)) := by rw [restored]
    _ = 2^(a+1)*(3^(k+1)*q)*(∏p∈V,p) := eqn
    _ = 3*(2^(a+1)*(3^k*q)*(∏p∈V,p)) := by ring

theorem odd_part_shape {a k q r : ℕ} {V : Finset ℕ} (floor : 16≤a) (ao : Odd a)
    (ap : a.Prime) (qp : q.Prime) (pr : ∀p∈V,p.Prime) (rm : r∈V) (rt : r≠2)
    (seed : r∣2^a+1) (eqn : residual a (k+1) q V) (isolated : ∀s∈V,¬s∣r+1) :
    ∃d∈({2,4}:Finset ℕ), ∃i≤k, ∃b∈({1,q}:Finset ℕ), r+1=d*3^i*b := by
  have shifted : r+1∣∏p∈V,(p+1) := Finset.dvd_prod_of_mem _ rm
  have eq := reduced_eq (source_charge floor ao ap).1 eqn
  have dv : r+1∣2^(a+1)*(3^k*q)*(∏p∈V,p) := eq ▸ dvd_mul_of_dvd_right shifted _
  have cop : Nat.Coprime (r+1) (∏p∈V,p) :=
    Nat.coprime_prod_right_iff.mpr fun p m => ((pr p m).coprime_iff_not_dvd.mpr (isolated p m)).symm
  have bound : r+1∣2^(a+1)*(3^k*q) := cop.dvd_of_dvd_mul_right dv
  have parts : ∃d∈({2,4}:Finset ℕ), ∃v : ℕ, Odd v ∧ r+1=d*v := by
    rcases primitive_mod8 ao (pr r rm) rt seed with z|z
    · exact ⟨2,by decide,(r+1)/2,⟨(r+1)/4,by omega⟩,by omega⟩
    · exact ⟨4,by decide,(r+1)/4,⟨(r+1)/8,by omega⟩,by omega⟩
  obtain ⟨d,dm,v,vo,rv⟩ := parts
  have vdiv : v∣2^(a+1)*(3^k*q) := (rv ▸ dvd_mul_left v d).trans bound
  have oddcop : Nat.Coprime v (2^(a+1)) := (Nat.coprime_two_right.mpr vo).pow_right _
  have odddiv : v∣3^k*q := oddcop.dvd_of_dvd_mul_left vdiv
  by_cases qv : q∣v
  · obtain ⟨w,eqw⟩ := qv
    have multiplied : q*w∣q*3^k := by simpa only [eqw,mul_comm (3^k) q] using odddiv
    have wd : w∣3^k := Nat.dvd_of_mul_dvd_mul_left qp.pos multiplied
    obtain ⟨i,le,iw⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp wd
    exact ⟨d,dm,i,le,q,by simp,by rw [rv,eqw,iw]; ring⟩
  · have c : Nat.Coprime v q := (qp.coprime_iff_not_dvd.mpr qv).symm
    obtain ⟨i,le,iv⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (c.dvd_of_dvd_mul_right odddiv)
    exact ⟨d,dm,i,le,1,by simp,by rw [rv,iv,mul_one]⟩

end OMA.Thirteen43Odd
end

section
/- Primitive source factors are unshared terminal vertices; at least one is 3 modulo 8. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem seed_off_supplier {a r q : ℕ} (floor : 16≤a) (ao : Odd a) (ap : a.Prime)
    (qp : q=257 ∨ q=773) (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (seed : r∣2^a+1) :
    r≠q := by
  rintro rfl
  have idx := Thirteen43Component.large_seed_primes ap rp r2 r3 seed
  rcases qp with rfl|rfl
  · have dp : a∣(2:ℕ)^8 := (dvd_mul_left a 2).trans idx.2.1
    have two := (Nat.prime_dvd_prime_iff_eq ap Nat.prime_two).mp (ap.dvd_of_dvd_pow dp)
    omega
  · have m := primitive_mod8 ao rp r2 seed
    omega

private theorem excluded_rhs {n k q r : ℕ} {S : Finset ℕ} (qp : q.Prime) (pr : ∀p∈S,p.Prime)
    (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (rq : r≠q) (rm : r∉S) :
    ¬r∣2^n*(3^k*q)*(∏p∈S,p) := by
  intro all
  rcases rp.dvd_mul.mp all with pot|prod
  · rcases rp.dvd_mul.mp pot with two|odd
    · exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp (rp.dvd_of_dvd_pow two))
    rcases rp.dvd_mul.mp odd with three|sup
    · exact r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp (rp.dvd_of_dvd_pow three))
    · exact rq ((Nat.prime_dvd_prime_iff_eq rp qp).mp sup)
  · obtain ⟨p,hp,div⟩ := rp.prime.exists_mem_finset_dvd prod
    exact rm (((Nat.prime_dvd_prime_iff_eq rp (pr p hp)).mp div).symm ▸ hp)

theorem seed_terminal {a k q r : ℕ} {V : Finset ℕ} (qp : q.Prime) (pr : ∀p∈V,p.Prime)
    (eqn : residual a k q V) (rp : r.Prime) (r2 : r≠2) (r3 : r≠3) (rq : r≠q)
    (seed : r∣2^a+1) : r∈V ∧ ¬r^2∣2^a+1 ∧ ∀v∈V,¬r∣v+1 := by
  have rm := member_of_seed qp pr eqn rp r2 r3 rq seed
  let B := (2^a+1)/r
  have val : r*B=2^a+1 := Nat.mul_div_cancel' seed
  have den : r*(∏p∈V.erase r,p)=∏p∈V,p := Finset.mul_prod_erase V (fun x:ℕ => x) rm
  have cut : B*2^20*(∏p∈V,(p+1))=2^(a+1)*(3^k*q)*(∏p∈V.erase r,p) := by
    apply Nat.eq_of_mul_eq_mul_left rp.pos
    calc
      r*(B*2^20*(∏p∈V,(p+1))) = (r*B)*2^20*(∏p∈V,(p+1)) := by ring
      _ = (2^a+1)*2^20*(∏p∈V,(p+1)) := by rw [val]
      _ = 2^(a+1)*(3^k*q)*(∏p∈V,p) := eqn
      _ = r*(2^(a+1)*(3^k*q)*(∏p∈V.erase r,p)) := by rw [←den];ring
  have off := excluded_rhs (n:=a+1) (k:=k) qp (fun p m => pr p (mem_of_mem_erase m))
    rp r2 r3 rq (notMem_erase r V)
  refine ⟨rm,?_,?_⟩
  · intro sq
    have canc : r*r∣r*B := by simpa only [val,pow_two] using sq
    have d := Nat.dvd_of_mul_dvd_mul_left rp.pos canc
    exact off (cut ▸ (d.mul_right _).mul_right _)
  · intro v vm div
    have d := div.trans (Finset.dvd_prod_of_mem (fun p:ℕ=>p+1) vm)
    exact off (cut ▸ dvd_mul_of_dvd_right d _)

end OMA.Thirteen43Odd
end

section
/- Complete classification of isolated primitive terminals in the two original residuals. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

private def smooth257 : Finset ℕ := {11,17,107,971,3083,83267}
private def smooth773 : Finset ℕ := {11,17,107,971,13913,27827,250451}

private theorem table257 :
    ∀d∈({2,4}:Finset ℕ), ∀i∈range 7, ∀b∈({1,257}:Finset ℕ),
      let r:=d*3^i*b-1
      r≤3 ∨ (r%8≠1 ∧ r%8≠3) ∨ r∈smooth257 ∨
      ∃t∈({3,5,7,11,13,17,23,31}:Finset ℕ), 1<t ∧ t<r ∧ t∣r := by decide +kernel

private theorem table773 :
    ∀d∈({2,4}:Finset ℕ), ∀i∈range 6, ∀b∈({1,773}:Finset ℕ),
      let r:=d*3^i*b-1
      r≤3 ∨ (r%8≠1 ∧ r%8≠3) ∨ r∈smooth773 ∨
      ∃t∈({3,5,7,11,17,31}:Finset ℕ), 1<t ∧ t<r ∧ t∣r := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem indices257 :
    ∀r∈smooth257, ∀a∈(r-1).primeFactors, 16≤a → r∣2^a+1 →
      (a=53 ∧ r=107) ∨ (a=97 ∧ r=971) := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 1500000 in
private theorem indices773 :
    ∀r∈smooth773, ∀a∈(r-1).primeFactors, 16≤a → r∣2^a+1 →
      (a=53 ∧ r=107) ∨ (a=97 ∧ r=971) ∨ (a=13913 ∧ r=27827) := by decide +kernel

private theorem force_table {r : ℕ} {F D : Finset ℕ} (rp : r.Prime) (_r2 : r≠2)
    (r3 : r≠3) (modr : r%8=1 ∨ r%8=3)
    (record : r≤3 ∨ (r%8≠1 ∧ r%8≠3) ∨ r∈F ∨ ∃t∈D,1<t ∧ t<r ∧ t∣r) : r∈F := by
  rcases record with little|wrong|m|⟨t,_,large,small,div⟩
  · have := rp.two_le
    omega
  · exact (modr.elim wrong.1 wrong.2).elim
  · exact m
  · rcases (Nat.dvd_prime rp).mp div with h|h <;> omega

theorem isolated_cases {a k q r : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5))
    (floor : 16≤a) (ao : Odd a) (ap : a.Prime) (pr : ∀p∈V,p.Prime) (rm : r∈V)
    (r2 : r≠2) (r3 : r≠3) (seed : r∣2^a+1) (eqn : residual a (k+1) q V)
    (isolated : ∀s∈V,¬s∣r+1) :
    (a=53 ∧ r=107) ∨ (a=97 ∧ r=971) ∨ (q=773 ∧ a=13913 ∧ r=27827) := by
  have qprime : q.Prime := by rcases route with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide +kernel
  obtain ⟨d,dm,i,ik,b,bm,shape⟩ := odd_part_shape floor ao ap qprime pr rm r2 seed eqn isolated
  have re : d*3^i*b-1=r := by omega
  have congr := primitive_mod8 ao (pr r rm) r2 seed
  have ord := Thirteen43Component.large_seed_primes ap (pr r rm) r2 r3 seed
  have amin : a∈(r-1).primeFactors :=
    ap.mem_primeFactors ((dvd_mul_left a 2).trans ord.2.1) (by have := (pr r rm).two_le;omega)
  rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have comp := table257 d dm i (mem_range.mpr (by omega)) b bm
    dsimp only at comp
    rw [re] at comp
    rcases indices257 r (force_table (pr r rm) r2 r3 congr comp) a amin floor seed with h|h
    · exact .inl h
    · exact .inr (.inl h)
  · have comp := table773 d dm i (mem_range.mpr (by omega)) b bm
    dsimp only at comp
    rw [re] at comp
    rcases indices773 r (force_table (pr r rm) r2 r3 congr comp) a amin floor seed with h|h|h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨rfl,h⟩)

theorem forbidden_shift {a k q v t : ℕ} {V : Finset ℕ} (qp : q.Prime) (pr : ∀p∈V,p.Prime)
    (eqn : residual a k q V) (tp : t.Prime) (t2 : t≠2) (t3 : t≠3) (tq : t≠q)
    (tv : t∉V) (vm : v∈V) : ¬t∣v+1 := by
  intro hit
  have pd := hit.trans (Finset.dvd_prod_of_mem (fun p:ℕ => p+1) vm)
  have all : t∣(2^a+1)*2^20*(∏p∈V,(p+1)) := dvd_mul_of_dvd_right pd _
  rw [eqn] at all
  rcases tp.dvd_mul.mp all with pot|prod
  · rcases tp.dvd_mul.mp pot with two|odd
    · exact t2 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_two).mp (tp.dvd_of_dvd_pow two))
    rcases tp.dvd_mul.mp odd with three|sup
    · exact t3 ((Nat.prime_dvd_prime_iff_eq tp Nat.prime_three).mp (tp.dvd_of_dvd_pow three))
    · exact tq ((Nat.prime_dvd_prime_iff_eq tp qp).mp sup)
  · obtain ⟨p,hp,div⟩ := tp.prime.exists_mem_finset_dvd prod
    exact tv (((Nat.prime_dvd_prime_iff_eq tp (pr p hp)).mp div).symm ▸ hp)

theorem no_97 {k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual 97 k q V) : False := by
  have prime : ∀p∈V,p.Prime := fun p m => (pr p m).1
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have rq : 1553≠q := by rcases sup with rfl|rfl <;> decide
  have no7 : 7∉V := fun h => (pr 7 h).2 (by decide)
  have sq : 7≠q := by rcases sup with rfl|rfl <;> decide
  have forced := member_of_seed qp prime eqn (r:=1553) (by decide +kernel) (by decide) (by decide) rq (by decide +kernel)
  exact forbidden_shift qp prime eqn (t:=7) (by decide) (by decide) (by decide) sq no7 forced (by decide)

end OMA.Thirteen43Odd
end

section
/- Every odd source forces a terminal with a non-doubling edge, with one explicit exceptional terminal. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

private theorem basic {a q k : ℕ} {V : Finset ℕ} (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5))
    (floor : 16≤a) (ao : Odd a) (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    a.Prime ∧ (q=257 ∨ q=773) ∧ q.Prime ∧ a≠53 ∧ a≠97 := by
  have sup : q=257 ∨ q=773 := route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd floor ao pr eqn
    · exact h3_odd floor ao pr eqn
  have prime : ∀p∈V,p.Prime := fun p m => (pr p m).1
  have no11 : 11∉V := fun m => (pr 11 m).2 (by decide)
  have sq : 11≠q := by rcases sup with rfl|rfl <;> decide
  have hm := no_residue53 sup prime (fun p m => forbidden_shift qp prime eqn (t:=11)
    (by decide) (by decide) (by decide) sq no11 m) eqn
  refine ⟨ap,sup,qp,?_,?_⟩
  · intro h
    subst a
    exact hm (by decide)
  · rintro rfl
    exact no_97 sup pr eqn

/-- Every primitive factor occurs exactly once in the source and is absent from every
shift. Its own shift has a vertex predecessor except for the indicated pair. -/
theorem primitive_terminal {a k q r : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (ao : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V)
    (rp : r.Prime) (r3 : r≠3) (seed : r∣2^a+1) :
    r∈V ∧ (r%8=1 ∨ r%8=3) ∧ 2*a∣r-1 ∧ ¬r^2∣2^a+1 ∧
    (∀v∈V,¬r∣v+1) ∧ ((∃s∈V,s∣r+1) ∨ (q=773 ∧ a=13913 ∧ r=27827)) := by
  obtain ⟨ap,sup,qp,no53,no97⟩ := basic route floor ao pr eqn
  have r2 : r≠2 := by
    rintro rfl
    have pd : 2∣2^a := dvd_pow_self _ (by omega)
    omega
  have rq := seed_off_supplier floor ao ap sup rp r2 r3 seed
  have primes : ∀p∈V,p.Prime := fun p m => (pr p m).1
  obtain ⟨rm,sq,term⟩ := seed_terminal qp primes eqn rp r2 r3 rq seed
  have ord := (Thirteen43Component.large_seed_primes ap rp r2 r3 seed).2.1
  refine ⟨rm,primitive_mod8 ao rp r2 seed,ord,sq,term,?_⟩
  by_cases some : ∃s∈V,s∣r+1
  · exact .inl some
  · have iso : ∀s∈V,¬s∣r+1 := fun s sm edge => some ⟨s,sm,edge⟩
    rcases isolated_cases route floor ao ap primes rm r2 r3 seed eqn iso with h|h|h
    · exact (no53 h.1).elim
    · exact (no97 h.1).elim
    · exact .inr h

end OMA.Thirteen43Odd
end

section
/- The primitive factor 94485407994787 is listed for 2^13913+1 by FactorDB:
https://factordb.com/index.php?query=2%5E13913%2B1
The Lucas certificates and the modular divisibility checks below verify it independently. -/
namespace OMA.Thirteen43Odd
open Finset OMA.Thirteen43 Thirteen43ResidualPhases

private theorem prime13913 : Nat.Prime 13913 := by
  let fs : List ℕ := [2,2,2,37,47]
  refine Pratt.certify (p:=13913) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13913) (g:=3) (r:=1) 14 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=37 ∨ z=47 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=13913) (g:=3) (r:=13912) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=13913) (g:=3) (r:=12638) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=13913) (g:=3) (r:=12845) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime407437 : Nat.Prime 407437 := by
  let fs : List ℕ := [2,2,3,19,1787]
  refine Pratt.certify (p:=407437) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=407437) (g:=5) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=3 ∨ z=19 ∨ z=1787 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=407437) (g:=5) (r:=407436) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=407437) (g:=5) (r:=341320) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=407437) (g:=5) (r:=257084) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=407437) (g:=5) (r:=2479) 8 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime1131859987 : Nat.Prime 1131859987 := by
  let fs : List ℕ := [2,3,463,407437]
  refine Pratt.certify (p:=1131859987) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1131859987) (g:=3) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=3 ∨ z=463 ∨ z=407437 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=1131859987) (g:=3) (r:=1131859986) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=1131859987) (g:=3) (r:=428851828) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=1131859987) (g:=3) (r:=733738903) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨prime407437,?_⟩
      rw [Pratt.binary_pow (p:=1131859987) (g:=3) (r:=1094424629) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem prime94485407994787 : Nat.Prime 94485407994787 := by
  let fs : List ℕ := [2,3,13913,1131859987]
  refine Pratt.certify (p:=94485407994787) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=94485407994787) (g:=3) (r:=1) 47 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have cases : ∀ z∈fs, z=2 ∨ z=3 ∨ z=13913 ∨ z=1131859987 := by decide +kernel
    rcases cases q hq with rfl|rfl|rfl|rfl
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=94485407994787) (g:=3) (r:=94485407994786) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨(by decide +kernel),?_⟩
      rw [Pratt.binary_pow (p:=94485407994787) (g:=3) (r:=51100338849430) 45 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨prime13913,?_⟩
      rw [Pratt.binary_pow (p:=94485407994787) (g:=3) (r:=55313949771703) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨prime1131859987,?_⟩
      rw [Pratt.binary_pow (p:=94485407994787) (g:=3) (r:=65366396900841) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/-- An excluded factor 17 of the terminal shift forbids every index
congruent to 13913 modulo 27826 in either supplier balance. -/
theorem no_residue13913 {a k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) : a%27826≠13913 := by
  intro hit
  have e : a=27826*(a/27826)+13913 := by omega
  have block : (2:ℕ)^(27826*(a/27826))≡1 [MOD 94485407994787] := by
    simpa only [pow_mul,one_pow] using
      (show (2:ℕ)^27826≡1 [MOD 94485407994787] by decide +kernel).pow (a/27826)
  have div : 94485407994787∣2^a+1 := by
    apply Nat.modEq_zero_iff_dvd.mp
    conv_lhs => rw [e,pow_add]
    exact ((block.mul_right (2^13913)).add_right 1).trans (by decide +kernel)
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have rq : 94485407994787≠q := by rcases sup with rfl|rfl <;> decide
  have sq : 17≠q := by rcases sup with rfl|rfl <;> decide
  have pp : ∀p∈V,p.Prime := fun p m => (pr p m).1
  have no17 : 17∉V := fun h => (pr 17 h).2 (by decide)
  have forced := member_of_seed qp pp eqn prime94485407994787 (by decide) (by decide) rq div
  exact forbidden_shift qp pp eqn (t:=17) (by decide) (by decide) (by decide) sq no17 forced (by decide)

end OMA.Thirteen43Odd
end

section
/- Elimination of the exceptional 773 case gives a mandatory large terminal edge. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

/-- Every primitive prime factor of the odd source is a singly occurring terminal
whose successor has a prime divisor in the residual vertex set. -/
theorem all_terminals_have_predecessor {a k q r : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (ao : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V)
    (rp : r.Prime) (r3 : r≠3) (seed : r∣2^a+1) :
    r∈V ∧ (r%8=1 ∨ r%8=3) ∧ 2*a∣r-1 ∧ ¬r^2∣2^a+1 ∧
    (∀v∈V,¬r∣v+1) ∧ (∃s∈V,s∣r+1) := by
  have sup : q=257 ∨ q=773 := route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have cut := no_residue13913 sup pr eqn
  obtain ⟨m,classes,ord,sq,term,some⟩ := primitive_terminal route floor ao pr eqn rp r3 seed
  refine ⟨m,classes,ord,sq,term,?_⟩
  rcases some with h|⟨_,ae,_⟩
  · exact h
  · subst a
    exact (cut (by decide)).elim

end OMA.Thirteen43Odd
end

section
/- A parametric family of forbidden odd-index progressions coming from safe primes. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

def excluded_odd_factors : Finset ℕ := {5,7,11,13,17,19,43,103,617,398581}

end OMA.Thirteen43Odd
end

section
/- Exact exponent descent through a prime Wagstaff quotient and immediate branching of the odd source. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

abbrev wagstaff (a : ℕ) : ℕ := (2^a+1)/3

private theorem size {a : ℕ} (floor : 16≤a) : 3<wagstaff a := by
  have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
  dsimp [wagstaff]
  omega

end OMA.Thirteen43Odd
end

section
/- Two distinct primitive terminals, or a fork at the only terminal. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

end OMA.Thirteen43Odd
end

section
/- For both suppliers, any uniform bound on odd sources with two primitive
terminals extends to every odd source at the cost of two in the bound. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

end OMA.Thirteen43Odd
end

section
/- Direct forms for the two residual equations of the accepted reduction. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

end OMA.Thirteen43Odd
end
end

section
/-
# Number and size of the primitive odd-source primes

At most seven or six primitive source primes can draw on an external odd
factor anywhere in their predecessor trees. The other primes have different
Mersenne leaves. The total dyadic valuation of all shifts gives the quadratic
count bound, and the squarefree factorization of the source forces a prime
divisor of size exponential in the square root of the index.
-/

section
/- For the two 43-supplier residuals, the ternary budget limits whole predecessor trees of primitive terminals. A Sophie prime source forces recursively admissible and squarefree shifts. -/

section

/- The fixed odd budget bounds the number of exceptional primitive divisors.
Each such divisor consumes a three directly, or else has its own predecessor
that consumes a three, or else receives the single external supplier. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem factor_balance {D n j q : ℕ} {V : Finset ℕ} (qp : q.Prime)
    (pr : ∀p∈V,p.Prime)
    (bal : D*(∏r∈V,(r+1))=2^n*(3^j*q)*(∏r∈V,r)) (c : ℕ) (c2 : c≠2) :
    D.factorization c+(∑r∈V,(r+1).factorization c) =
      (if 3=c then j else 0)+(if q=c then 1 else 0)+(if c∈V then 1 else 0) := by
  have den : (∏r∈V,r)≠0 := (prod_pos (fun r m => (pr r m).pos)).ne'
  have num : (∏r∈V,(r+1))≠0 := (prod_pos (fun r _ => Nat.succ_pos r)).ne'
  have low : 0<2^n*(3^j*q)*(∏r∈V,r) := by have := qp.pos;positivity
  rw [←bal] at low
  have nz := (Nat.pos_of_mul_pos_right low).ne'
  have f := congrArg Nat.factorization bal
  rw [Nat.factorization_mul nz num,Nat.factorization_mul (a:=2^n*(3^j*q)) (by have := qp.pos;positivity) den,
    Nat.factorization_mul (a:=2^n) (by positivity) (by have := qp.pos;positivity),
    Nat.factorization_mul (a:=3^j) (by positivity) qp.ne_zero,qp.factorization,
    Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
    Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun _ _ => Nat.succ_ne_zero _),
    Nat.factorization_prod (g:=fun r:ℕ=>r) (fun r m => (pr r m).ne_zero)] at f
  have values := congrArg (fun F : ℕ →₀ ℕ => F c) f
  have simple : (∑r∈V,r.factorization c)=if c∈V then 1 else 0 := by
    calc (∑r∈V,r.factorization c) = ∑r∈V, (if r=c then 1 else 0) := by
          apply sum_congr rfl
          intro r m
          rw [(pr r m).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,simple,
    Ne.symm c2,if_false,zero_add] using values

def charged_vertices (V : Finset ℕ) : Finset ℕ := V.filter fun r => 3∣r+1
theorem charged_vertices_bound {k a q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (three : 3∣2^a+1) (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (charged_vertices V).card≤k := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have q3 : q≠3 := by rcases sup with rfl|rfl <;> decide
  have off : 3∉V := fun m => (pr 3 m).2 (by decide)
  have eq := reduced_eq three eqn
  have f := factor_balance qp (fun p m => (pr p m).1) eq 3 (by decide)
  simp [q3,off] at f
  calc
    (charged_vertices V).card = ∑r∈charged_vertices V,1 := by simp
    _ ≤ ∑r∈charged_vertices V,(r+1).factorization 3 := by
      apply sum_le_sum
      intro r m
      exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp m).2
    _ ≤ ∑r∈V,(r+1).factorization 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ k := by omega

theorem unique_supported_shift {a j q c : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a j q V)
    (eligible : c∈insert q V) {r s : ℕ}
    (rm : r∈V) (sm : s∈V) (rd : c∣r+1) (sd : c∣s+1) : r=s := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have qoff : q∉V := by
    intro h
    have o := (pr q h).2
    rcases sup with rfl|rfl <;> exact o (by decide)
  have cp : c.Prime ∧ c≠2 ∧ c≠3 := by
    rcases mem_insert.mp eligible with rfl|active
    · exact ⟨qp,by rcases sup with rfl|rfl <;> decide,by rcases sup with rfl|rfl <;> decide⟩
    · obtain ⟨prime,off⟩ := pr c active
      exact ⟨prime,by rintro rfl;exact off (by decide),by rintro rfl;exact off (by decide)⟩
  have val := factor_balance qp (fun p m => (pr p m).1) eqn c cp.2.1
  have cap : (∑v∈V,(v+1).factorization c)≤1 := by
    simp only [if_neg (Ne.symm cp.2.2),zero_add] at val
    by_cases h : q=c
    · subst c
      simp [qoff] at val
      omega
    · simp only [if_neg h,zero_add] at val
      split at val <;> omega
  by_contra ne
  have more := single_le_sum (f:=fun v:ℕ => (v+1).factorization c) (fun _ _ => Nat.zero_le _)
    (show s∈V.erase r from mem_erase.mpr ⟨Ne.symm ne,sm⟩)
  have back := sum_erase_add V (fun v:ℕ => (v+1).factorization c) rm
  have rpos : 0<(r+1).factorization c := cp.1.factorization_pos_of_dvd (Nat.succ_ne_zero _) rd
  have spos : 0<(s+1).factorization c := cp.1.factorization_pos_of_dvd (Nat.succ_ne_zero _) sd
  omega

end OMA.Thirteen43Odd
end
section

/- The shift-factor tree of a prime is determined by the prime itself. At
most seven (respectively six) primitive terminals can have any branch of
this tree that reaches the three budget or the external supplier. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

/-- A finite sequence of ordinary prime divisors of successive shifts ends
at a shift divisible by 3 or by the supplier. -/
inductive charged_history (q : ℕ) : ℕ → Prop where
  | three {r : ℕ} (h : 3∣r+1) : charged_history q r
  | supplier {r : ℕ} (h : q∣r+1) : charged_history q r
  | earlier {p r : ℕ} (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (pq : p≠q)
      (edge : p∣r+1) (before : charged_history q p) : charged_history q r

private inductive Path (V : Finset ℕ) : ℕ → ℕ → Prop where
  | nil (c : ℕ) : Path V c c
  | cons {c x r : ℕ} (m : x∈V) (e : c∣x+1) (tail : Path V x r) : Path V c r

private theorem Path.extend {V : Finset ℕ} {c x r : ℕ} (p : Path V c x) (m : r∈V) (e : x∣r+1) :
    Path V c r := by
  induction p with
  | nil => exact .cons m e (.nil _)
  | cons mx ex _ ih => exact .cons mx ex (ih e)

private theorem same_ending {a j q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a j q V) {c r s : ℕ}
    (first : Path V c r) (second : Path V c s) (cm : c∈insert q V)
    (endR : ∀v∈V,¬r∣v+1) (endS : ∀v∈V,¬s∣v+1) : r=s := by
  induction first generalizing s with
  | nil c =>
    cases second with
    | nil => rfl
    | cons m e _ => exact (endR _ m e).elim
  | cons m e _ ih =>
    cases second with
    | nil => exact (endS _ m e).elim
    | cons m' e' walk =>
      have id := unique_supported_shift sup pr eqn cm m m' e e'
      subst_vars
      exact ih walk (mem_insert_of_mem m) endR endS

private theorem charge_path {a j q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a j q V) {r : ℕ}
    (w : charged_history q r) (rm : r∈V) :
    ∃c∈insert q (charged_vertices V),Path V c r := by
  induction w with
  | three h => exact ⟨_,mem_insert_of_mem (mem_filter.mpr ⟨rm,h⟩),.nil _⟩
  | supplier h => exact ⟨_,mem_insert_self _ _,.cons rm h (.nil _)⟩
  | @earlier p r pp p2 p3 pq edge _ ih =>
    have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
    have inside : p∈V := by
      by_contra off
      exact forbidden_shift qp (fun p m => (pr p m).1) eqn pp p2 p3 pq off rm edge
    obtain ⟨c,m,path⟩ := ih inside
    exact ⟨c,m,path.extend rm edge⟩

theorem wagstaff_terminal {r a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) (rm : r∈(wagstaff a).primeFactors) :
    r∈V ∧ 2*a∣r-1 ∧ (r%8=1 ∨ r%8=3) ∧ ∀v∈V,¬r∣v+1 := by
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd lower odd pr eqn
    · exact h3_odd lower odd pr eqn
  obtain ⟨three,no9⟩ := source_charge lower odd ap
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' three
  have drop : wagstaff a∣2^a+1 := val ▸ dvd_mul_left _ _
  obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp rm
  have not3 : r≠3 := by
    rintro rfl
    obtain ⟨n,en⟩ := rd
    exact no9 ⟨n,by rw [←val,en];ring⟩
  obtain ⟨rv,mod8,ord,_,out,_⟩ := all_terminals_have_predecessor route lower odd pr eqn rp not3 (rd.trans drop)
  exact ⟨rv,ord,mod8,out⟩

/-- This finite set depends only on a and q. -/
noncomputable def terminals_with_charge (a q : ℕ) : Finset ℕ := by
  classical
  exact (wagstaff a).primeFactors.filter (charged_history q)

theorem history_budget {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (terminals_with_charge a q).card≤(charged_vertices V).card+1 := by
  classical
  have sup : q=257 ∨ q=773 := route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have orig {r : ℕ} (m : r∈terminals_with_charge a q) := wagstaff_terminal route lower odd pr eqn (mem_filter.mp m).1
  have represented (r : ℕ) (m : r∈terminals_with_charge a q) :
      ∃c∈insert q (charged_vertices V), Path V c r :=
    charge_path sup pr eqn (mem_filter.mp m).2 (orig m).1
  let f (r : ℕ) := if h : r∈terminals_with_charge a q then (represented r h).choose else 0
  have spec {r : ℕ} (m : r∈terminals_with_charge a q) :
      f r∈insert q (charged_vertices V) ∧ Path V (f r) r := by
    simpa only [f,dif_pos m] using (represented r m).choose_spec
  have inj : Set.InjOn f (terminals_with_charge a q) := by
    intro r rm s sm same
    obtain ⟨cm,er⟩ := spec rm
    obtain ⟨_,es⟩ := spec sm
    rw [←same] at es
    have member : f r∈insert q V := by
      rcases mem_insert.mp cm with v|cv
      · exact mem_insert.mpr (Or.inl v)
      · exact mem_insert_of_mem (mem_filter.mp cv).1
    exact same_ending sup pr eqn er es member (orig rm).2.2.2 (orig sm).2.2.2
  have sub : (terminals_with_charge a q).image f⊆insert q (charged_vertices V) := by
    intro t m
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact (spec mr).1
  calc
    (terminals_with_charge a q).card = ((terminals_with_charge a q).image f).card := (card_image_of_injOn inj).symm
    _ ≤ (insert q (charged_vertices V)).card := card_le_card sub
    _ ≤ (charged_vertices V).card+1 := card_insert_le _ _

/-- Every shift in the complete predecessor tree of an uncharged terminal
avoids both the external supplier and a factor 3. -/
theorem clean_predecessor {r p q : ℕ} (clean : ¬charged_history q r)
    (pp : p.Prime) (p2 : p≠2) (edge : p∣r+1) :
    p≠3 ∧ p≠q ∧ ¬charged_history q p := by
  have p3 : p≠3 := by rintro rfl;exact clean (.three edge)
  have pq : p≠q := by rintro rfl;exact clean (.supplier edge)
  exact ⟨p3,pq,fun h => clean (.earlier pp p2 p3 pq edge h)⟩

theorem complete_history_bound {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (terminals_with_charge a q).card≤k+1 := by
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd lower odd pr eqn
    · exact h3_odd lower odd pr eqn
  have sup : q=257 ∨ q=773 := route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  exact (history_budget route lower odd pr eqn).trans <|
    Nat.add_le_add_right (charged_vertices_bound sup (source_charge lower odd ap).1 pr eqn) 1

end OMA.Thirteen43Odd
end
section

/- Shift-factor obstructions for a Sophie Germain index. The square test
can exclude a prime source even when every predecessor is a permitted prime. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

/-- A forbidden odd prime occurs on some branch of the iterated shift factorization. -/
inductive forbidden_history (q:ℕ) : ℕ → Prop where
  | absent {p:ℕ} (m : p∈excluded_odd_factors) : forbidden_history q p
  | step {p r:ℕ} (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (pq : p≠q)
      (edge : p∣r+1) (previous : forbidden_history q p) : forbidden_history q r

open OMA.Thirteen43

end OMA.Thirteen43Odd
end
end

section
/- A whole family of compulsory three-adic costs from the predecessor
factorization of a Sophie Germain source terminal. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

open OMA.Thirteen43

end OMA.Thirteen43Odd
end

section
/- The total dyadic valuation of all shifts and a lower bound for sums of
distinct admissible Mersenne exponents. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem dyadic_budget {a k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773) (ap : 0<a)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) :
    20+(∑p∈V,(p+1).factorization 2)=a+1 := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have q2 : q≠2 := by rcases sup with rfl|rfl <;> decide
  have den : (∏p∈V,p)≠0 := (prod_pos (fun p h => (pr p h).1.pos)).ne'
  have num : (∏p∈V,(p+1))≠0 := (prod_pos (fun p _ => Nat.succ_pos p)).ne'
  have seed : 2^a+1≠0 := Nat.succ_ne_zero _
  have notseed : ¬2∣2^a+1 := by have h := dvd_pow_self 2 ap.ne';omega
  have no2 : ¬2∣(∏p∈V,p) := by
    intro h
    obtain ⟨p,m,d⟩ := Nat.prime_two.prime.exists_mem_finset_dvd h
    obtain rfl := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr p m).1).mp d
    exact (pr 2 m).2 (by decide)
  have f := congrArg Nat.factorization eqn
  rw [Nat.factorization_mul (a:=(2^a+1)*2^20) (by positivity) num,
      Nat.factorization_mul (a:=2^a+1) seed (by decide),
      Nat.factorization_mul (a:=2^(a+1)*(3^k*q)) (by have := qp.pos;positivity) den,
      Nat.factorization_mul (a:=2^(a+1)) (by positivity) (by have := qp.pos;positivity),
      Nat.factorization_mul (a:=3^k) (by positivity) qp.ne_zero,qp.factorization,
      Nat.prime_two.factorization_pow,Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,
      Nat.factorization_prod (g:=fun r:ℕ=>r+1) (fun _ _ => Nat.succ_ne_zero _)] at f
  have values := congrArg (fun F : ℕ →₀ ℕ => F 2) f
  simpa [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,q2,
    Nat.factorization_eq_zero_of_not_dvd notseed,Nat.factorization_eq_zero_of_not_dvd no2] using values

private theorem separated {J : Finset ℕ} {L : ℕ} (low : ∀x∈J,L≤x ∧ Odd x) :
    J.card*(J.card+L)≤(∑x∈J,x)+J.card := by
  classical
  refine (Finset.strongInductionOn (p:=fun S : Finset ℕ => ∀n:ℕ,(∀x∈S,n≤x ∧ Odd x) →
    S.card*(S.card+n)≤(∑x∈S,x)+S.card) J ?_) L low
  intro S ih L low
  by_cases ne : S.Nonempty
  · let x := S.min' ne
    have m : x∈S := min'_mem _ _
    have bound := (low x m).1
    have next : ∀y∈S.erase x,L+2≤y ∧ Odd y := by
      intro y my
      obtain ⟨ny,ym⟩ := mem_erase.mp my
      have ylo : x≤y := min'_le S y ym
      have oy := (low y ym).2
      have ox := (low x m).2
      refine ⟨?_,oy⟩
      obtain ⟨u,hu⟩ := ox
      obtain ⟨v,hv⟩ := oy
      omega
    have estimate := ih (S.erase x) (erase_ssubset m) (L+2) next
    have card := card_erase_add_one m
    have sum := sum_erase_add S (fun t:ℕ=>t) m
    rw [←card,←sum]
    calc
      ((S.erase x).card+1)*((S.erase x).card+1+L) =
          (S.erase x).card*((S.erase x).card+(L+2))+(L+1) := by ring
      _ ≤ ((∑y∈S.erase x,y)+(S.erase x).card)+(x+1) :=
        Nat.add_le_add estimate (Nat.succ_le_succ bound)
      _ = _ := by ring
  · have empty := not_nonempty_iff_eq_empty.mp ne
    simp [empty]

theorem distinct_mersenne_exponents {H : Finset ℕ} (floor : ∀h∈H,5≤h ∧ Odd h) :
    H.card*(H.card+4)≤∑h∈H,h := by
  have b := separated floor
  nlinarith only [b]

end OMA.Thirteen43Odd
end

section
/- Each terminal with a completely clean predecessor tree has a different
Mersenne prime leaf. Their exponents use the finite budget of factors of two. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

private inductive root_path (V : Finset ℕ) : ℕ → ℕ → Prop where
  | nil (c : ℕ) : root_path V c c
  | cons {c x r : ℕ} (m : x∈V) (edge : c∣x+1) (tail : root_path V x r) : root_path V c r

private theorem root_path.extend {V : Finset ℕ} {c s r : ℕ} (w : root_path V c s)
    (m : r∈V) (edge : s∣r+1) : root_path V c r := by
  induction w with
  | nil => exact .cons m edge (.nil _)
  | cons sm e _ ih => exact .cons sm e (ih edge)

private theorem no_shared_leaf {a k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) {c r s : ℕ}
    (x : root_path V c r) (y : root_path V c s) (cm : c∈V)
    (rx : ∀v∈V,¬r∣v+1) (sx : ∀v∈V,¬s∣v+1) : r=s := by
  induction x generalizing s with
  | nil =>
    cases y with
    | nil => rfl
    | cons m e _ => exact (rx _ m e).elim
  | cons m e _ ih =>
    cases y with
    | nil => exact (sx _ m e).elim
    | cons n f w =>
      have same := unique_supported_shift sup pr eqn (mem_insert_of_mem cm) m n e f
      subst_vars
      exact ih w m rx sx

private theorem root_of_clean {a k q r : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) (m : r∈V) (clean : ¬charged_history q r) :
    ∃h : ℕ,5≤h ∧ Odd h ∧ 2^h-1∈V ∧ root_path V (2^h-1) r := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    have rp := (pr r m).1
    have r2 : r≠2 := by rintro rfl;exact (pr _ m).2 (by decide)
    obtain ⟨h,y,oddY,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^h*y at shape
    by_cases one : y=1
    · have val : r+1=2^h := by simpa only [one,mul_one] using shape
      have e : 2^h-1=r := by omega
      have big : 19<r := by
        by_contra! small
        have table : ∀i:Fin 20,¬permitted i.val := by decide +kernel
        exact table ⟨r,by omega⟩ (pr r m)
      have five : 5≤h := by
        by_contra! small
        have cap := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : h≤4)
        omega
      have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h≠1) (e ▸ rp)).2
      exact ⟨h,five,hp.odd_of_ne_two (by omega),e ▸ m,e ▸ .nil _⟩
    · obtain ⟨s,sp,sd⟩ := Nat.exists_prime_and_dvd one
      have s2 : s≠2 := by rintro rfl; obtain ⟨n,hn⟩ := oddY;omega
      have edge : s∣r+1 := sd.trans (shape ▸ dvd_mul_left y _)
      obtain ⟨s3,sq,sc⟩ := clean_predecessor clean sp s2 edge
      have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
      have sm : s∈V := by
        by_contra off
        exact forbidden_shift qp (fun p w => (pr p w).1) eqn sp s2 s3 sq off m edge
      have twice := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le sp s2 rp r2 edge
      have low := sp.two_le
      obtain ⟨n,nb,odd,mm,path⟩ := ih s (by omega) sm sc
      exact ⟨n,nb,odd,mm,path.extend m edge⟩

noncomputable def clean_source_factors (a q : ℕ) : Finset ℕ :=
  (wagstaff a).primeFactors \ terminals_with_charge a q

theorem clean_root_budget {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (clean_source_factors a q).card*((clean_source_factors a q).card+4)+(wagstaff a).primeFactors.card≤a-19 := by
  classical
  let T := clean_source_factors a q
  have sup : q=257 ∨ q=773 := route.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have roots (r : ℕ) (m : r∈T) :
      ∃h : ℕ,5≤h ∧ Odd h ∧ 2^h-1∈V ∧ root_path V (2^h-1) r := by
    obtain ⟨rm,noc⟩ := mem_sdiff.mp m
    have inside := (wagstaff_terminal route lower odd pr eqn rm).1
    have clean : ¬charged_history q r := fun h => noc (mem_filter.mpr ⟨rm,h⟩)
    exact root_of_clean sup pr eqn inside clean
  let g (r:ℕ) := if h : r∈T then (roots r h).choose else 0
  have ok {r:ℕ} (m:r∈T) :
      5≤g r ∧ Odd (g r) ∧ 2^(g r)-1∈V ∧ root_path V (2^(g r)-1) r := by
    simpa only [g,dif_pos m] using (roots r m).choose_spec
  have inj : Set.InjOn g T := by
    intro r rm s sm same
    have ro := (wagstaff_terminal route lower odd pr eqn (mem_sdiff.mp rm).1).2.2.2
    have so := (wagstaff_terminal route lower odd pr eqn (mem_sdiff.mp sm).1).2.2.2
    have w := (ok sm).2.2.2
    rw [←same] at w
    exact no_shared_leaf sup pr eqn (ok rm).2.2.2 w (ok rm).2.2.1 ro so
  let H := T.image g
  have hc : H.card=T.card := card_image_of_injOn inj
  have hex {h:ℕ} (m : h∈H) : 5≤h ∧ Odd h ∧ 2^h-1∈V := by
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact ⟨(ok mr).1,(ok mr).2.1,(ok mr).2.2.1⟩
  let leaf (h:ℕ) := 2^h-1
  have leaves : H.image leaf⊆V := by
    intro w m
    obtain ⟨h,hm,rfl⟩ := mem_image.mp m
    exact (hex hm).2.2
  have li : Set.InjOn leaf H := by
    intro x _ y _ eq
    have xp := Nat.two_pow_pos x
    have yp := Nat.two_pow_pos y
    dsimp [leaf] at eq
    exact Nat.pow_right_injective (by decide : 2≤2) (show 2^x=2^y by omega)
  have sum : (∑r∈H.image leaf,(r+1).factorization 2)=∑h∈H,h := by
    rw [sum_image (fun x hx y hy h => li hx hy h)]
    apply sum_congr rfl
    intro h _
    have positive := Nat.two_pow_pos h
    rw [show leaf h+1=2^h by dsimp [leaf];omega,Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  let P := (wagstaff a).primeFactors
  have separated : Disjoint (H.image leaf) P := by
    apply disjoint_left.mpr
    intro u hm pm
    obtain ⟨h,mh,rfl⟩ := mem_image.mp hm
    have dv : 8∣2^h := pow_dvd_pow 2 (by have := (hex mh).1;omega : 3≤h)
    have high := Nat.two_pow_pos h
    have residues := (wagstaff_terminal route lower odd pr eqn pm).2.2.1
    dsimp only [leaf] at residues
    omega
  have members : P⊆V := fun _ m => (wagstaff_terminal route lower odd pr eqn m).1
  have small : P.card≤∑p∈P,(p+1).factorization 2 := by
    calc P.card = ∑_p∈P,1 := by simp
         _ ≤ _ := by
           apply sum_le_sum
           intro p pm
           have allowed := pr p (members pm)
           have p2 : p≠2 := by rintro rfl;exact allowed.2 (by decide)
           have op := Nat.odd_iff.mp (allowed.1.odd_of_ne_two p2)
           exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) (by omega)
  have smaller := sum_le_sum_of_subset_of_nonneg (union_subset leaves members) (f:=fun r:ℕ=>(r+1).factorization 2)
    (fun _ _ _=>Nat.zero_le _)
  rw [sum_union separated,sum] at smaller
  change (wagstaff a).primeFactors.card≤_ at small
  have triangle := distinct_mersenne_exponents (H:=H) (fun _ m => ⟨(hex m).1,(hex m).2.1⟩)
  rw [hc] at triangle
  have budget := dyadic_budget sup (by omega) pr eqn
  change T.card*(T.card+4)+(wagstaff a).primeFactors.card≤a-19
  omega

/-- If N is the number of distinct prime factors of the primitive odd
source, its excess m above the outside budget satisfies m(m+4)+N ≤ a-19. -/
theorem all_source_factor_count {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (lower : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    let m := (wagstaff a).primeFactors.card-(k+1)
    m*(m+4)+(wagstaff a).primeFactors.card≤a-19 := by
  classical
  dsimp only
  have charged := complete_history_bound route lower odd pr eqn
  have sub : terminals_with_charge a q⊆(wagstaff a).primeFactors := filter_subset _ _
  have cap := clean_root_budget route lower odd pr eqn
  unfold clean_source_factors at cap
  rw [card_sdiff_of_subset sub] at cap
  apply le_trans _ cap
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

end OMA.Thirteen43Odd
end

section
/- A quantitative lower bound on the largest prime divisor of the odd
primitive source in both supplier residuals. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem wagstaff_squarefree {a k q:ℕ} {V:Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (bal : residual a (k+1) q V) : Squarefree (wagstaff a) := by
  have sup : q=257 ∨ q=773 := route.elim (fun h => .inl h.1) (fun h => .inr h.1)
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have charge : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' charge
  have drop : wagstaff a∣2^a+1 := val ▸ dvd_mul_left _ _
  have nz : wagstaff a≠0 := by
    intro zero
    rw [zero,mul_zero] at val
    exact Nat.succ_ne_zero _ val.symm
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro r rp square
  have rd : r∣wagstaff a := (dvd_mul_right r r).trans square
  have m := (wagstaff_terminal route floor odd pr bal (Nat.mem_primeFactors.mpr ⟨rp,rd,nz⟩)).1
  have avoid := (pr r m).2
  have r2 : r≠2 := by rintro rfl;exact avoid (by decide)
  have r3 : r≠3 := by rintro rfl;exact avoid (by decide)
  have rq : r≠q := by rintro rfl;rcases sup with rfl|rfl <;> exact avoid (by decide)
  have once := (seed_terminal qp (fun x w => (pr x w).1) bal rp r2 r3 rq (rd.trans drop)).2.1
  exact once (by simpa only [pow_two] using square.trans drop)

theorem size_of_bounded_terminals {a k q s:ℕ} {V:Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (bal : residual a (k+1) q V)
    (small : ∀r∈(wagstaff a).primeFactors,r≤2^s) :
    Nat.sqrt a<s+(k-1) ∧ a<(s+(k-1))^2 := by
  let N := (wagstaff a).primeFactors.card
  let m := N-(k+1)
  let z := Nat.sqrt a
  let d := k-1
  have cost : m*(m+4)+N≤a-19 := all_source_factor_count route floor odd pr bal
  have td := dyadic_budget (route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) (by omega) pr bal
  have low : 19≤a := by omega
  have sq : (m+2)^2≤a := by
    rw [show (m+2)^2=m*(m+4)+4 by ring]
    omega
  have zm : m+2≤z := Nat.le_sqrt'.mpr sq
  have d2 : 2≤d := by rcases route with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have nn : N≤z+d := by dsimp only [m,d] at *;omega
  have sf := wagstaff_squarefree route floor odd pr bal
  have product : wagstaff a≤(2^s)^N := by
    calc wagstaff a = ∏r∈(wagstaff a).primeFactors,r := (Nat.prod_primeFactors_of_squarefree sf).symm
         _ ≤ ∏_r∈(wagstaff a).primeFactors,2^s := by
           apply prod_le_prod'
           exact small
         _ = _ := by simp [N]
  have charge : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' charge
  rw [←pow_mul] at product
  have expo : a<s*N+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp
    rw [pow_add]
    have pos := Nat.two_pow_pos (s*N)
    omega
  have root : z*z≤a := Nat.sqrt_le a
  have bound : z<s+d := by
    by_contra! hz
    have upper := Nat.mul_le_mul_left s nn
    have terms := Nat.mul_le_mul_left z hz
    have offset := Nat.mul_le_mul_right d hz
    have big : 1<d*d := by nlinarith only [d2]
    nlinarith only [expo,root,upper,terms,offset,big]
  exact ⟨bound,Nat.sqrt_lt'.mp bound⟩

/-- In particular a supported prime divisor is larger than the indicated
power of two: floor(sqrt(a))-5 for supplier 257 and floor(sqrt(a))-4 for 773. -/
theorem exists_exponential_terminal {a k q:ℕ} {V:Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (bal : residual a (k+1) q V) :
    ∃r∈V,r.Prime ∧ r∣wagstaff a ∧ 2^(Nat.sqrt a-(k-1))<r ∧ 2*a∣r-1 := by
  let s := Nat.sqrt a-(k-1)
  by_contra! missing
  have cap : ∀r∈(wagstaff a).primeFactors,r≤2^s := by
    intro r m
    obtain ⟨inside,index,_,_⟩ := wagstaff_terminal route floor odd pr bal m
    obtain ⟨rp,rd,_⟩ := Nat.mem_primeFactors.mp m
    by_contra! big
    exact (missing r inside rp rd big) index
  have bound := (size_of_bounded_terminals route floor odd pr bal cap).1
  by_cases enough : k-1≤Nat.sqrt a
  · dsimp only [s] at bound
    omega
  · have small : s=0 := by dsimp [s];omega
    have charge : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
    have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' charge
    have large := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
    have nontriv : wagstaff a≠1 := by omega
    obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd nontriv
    have up := cap r (Nat.mem_primeFactors.mpr ⟨rp,rd,by omega⟩)
    rw [small,pow_zero] at up
    have := rp.two_le
    omega

private theorem fourth_power_bound {n : ℕ} (floor : 24≤n) : (n+1)^4≤2^(n-5) := by
  induction n, floor using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have grow : (n+2)^4≤2*(n+1)^4 := by
      obtain ⟨z,hz⟩ := Nat.exists_eq_add_of_le hn
      rw [hz]
      ring_nf
      omega
    rw [show n+1-5=(n-5)+1 by omega,pow_succ]
    exact grow.trans (by omega)

/-- A direct consequence usable without logarithms or square roots. -/
theorem exists_terminal_above_square {a k q:ℕ} {V:Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 576≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (bal : residual a (k+1) q V) :
    ∃r∈V,r.Prime ∧ r∣wagstaff a ∧ a^2<r ∧ 2*a∣r-1 := by
  have low : 24≤Nat.sqrt a := Nat.le_sqrt'.mpr (by omega)
  have high : a<(Nat.sqrt a+1)^2 := Nat.sqrt_lt'.mp (Nat.lt_succ_self _)
  have rise : a^2<(Nat.sqrt a+1)^4 := by
    calc a^2 < ((Nat.sqrt a+1)^2)^2 := Nat.pow_lt_pow_left high (by decide)
         _ = _ := by ring
  obtain ⟨r,rm,rp,rd,strict,idx⟩ := exists_exponential_terminal route (by omega) odd pr bal
  have cap : k≤6 := by rcases route with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  have scale := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : Nat.sqrt a-5≤Nat.sqrt a-(k-1))
  exact ⟨r,rm,rp,rd,(rise.trans_le ((fourth_power_bound low).trans scale)).trans strict,idx⟩

end OMA.Thirteen43Odd
end
end

section
/- The ordinary successors in the 773 residual have unique terminal primes.
The terminal classes give disjoint subsets of actual prime denominators. -/
namespace OMA.Thirteen43Sinks773
open Finset Thirteen43Odd Thirteen43ResidualPhases

abbrev Walk (V : Finset ℕ) (x y : ℕ) :=
  Relation.ReflTransGen (fun x y : ℕ=> y∈V ∧ x∣y+1) x y

abbrev End (a : ℕ) (V : Finset ℕ) (r : ℕ) := r∈V ∧ r∣2^a+1

private theorem exclusions {x : ℕ} (h : permitted x) : x≠2 ∧ x≠3 ∧ x≠773 :=
  ⟨by rintro rfl;exact h.2 (by decide),by rintro rfl;exact h.2 (by decide),by rintro rfl;exact h.2 (by decide)⟩

theorem terminal_has_no_child {a r : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (ended : End a V r) : ∀p∈V,¬r∣p+1 := by
  obtain ⟨p2,p3,p773⟩ := exclusions (pr _ ended.1)
  exact (seed_terminal (by decide +kernel) (fun p m=>(pr p m).1) eqn
    (pr _ ended.1).1 p2 p3 p773 ended.2).2.2

theorem terminal_unique {a x r s : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (xm : x∈insert 773 V)
    (rEnd : End a V r) (sEnd : End a V s) (one : Walk V x r) (two : Walk V x s) : r=s := by
  induction one using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain same|⟨c,step,_⟩ := two.cases_head
    · exact same
    · exact (terminal_has_no_child pr eqn rEnd c step.1 step.2).elim
  | @head x c step _ ih =>
    obtain same|⟨d,next,walk⟩ := two.cases_head
    · subst x
      exact (terminal_has_no_child pr eqn sEnd c step.1 step.2).elim
    · have eq := unique_supported_shift (Or.inr rfl) pr eqn xm step.1 next.1 step.2 next.2
      subst d
      exact ih (mem_insert_of_mem step.1) walk

private theorem successor {a c : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (cm : c∈V) (ns : ¬c∣2^a+1) : ∃p∈V, c∣p+1 := by
  have cp := (pr _ cm).1
  have right : c∣2^(a+1)*(3^6*773)*(∏p∈V,p) := dvd_mul_of_dvd_right (dvd_prod_of_mem id cm) _
  rw [←eqn] at right
  rcases cp.dvd_mul.mp right with first|rest
  · rcases cp.dvd_mul.mp first with seed|two
    · exact (ns seed).elim
    · exact ((exclusions (pr _ cm)).1 ((Nat.prime_dvd_prime_iff_eq cp Nat.prime_two).mp (cp.dvd_of_dvd_pow two))).elim
  · exact cp.prime.exists_mem_finset_dvd rest

theorem terminal_exists {a c : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (cm : c∈V) : ∃r, End a V r ∧ Walk V c r := by
  let M := V.sup id+1
  generalize he : M-c=n
  induction n using Nat.strong_induction_on generalizing c with
  | h n ih =>
    by_cases done : c∣2^a+1
    · exact ⟨c,⟨cm,done⟩,.refl⟩
    obtain ⟨p,pm,edge⟩ := successor pr eqn cm done
    have incr := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ cm).1 (exclusions (pr _ cm)).1
      (pr _ pm).1 (exclusions (pr _ pm)).1 edge
    have first := (pr _ cm).1.two_le
    have last : p≤V.sup id := Finset.le_sup (f:=id) pm
    have dec : M-p<n := by dsimp only [M] at *;omega
    obtain ⟨r,sink,path⟩ := ih _ dec pm rfl
    exact ⟨r,sink,path.head ⟨pm,edge⟩⟩

noncomputable def basin (V : Finset ℕ) (r : ℕ) : Finset ℕ := by
  classical
  exact V.filter fun c=>Walk V c r

@[simp] theorem mem_basin {V : Finset ℕ} {c r : ℕ} : c∈basin V r ↔ c∈V ∧ Walk V c r := by
  classical
  exact mem_filter

theorem basin_subset {V : Finset ℕ} {r : ℕ} : basin V r⊆V := fun _ m=>(mem_basin.mp m).1

theorem disjoint_basins {a r s : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (first : End a V r) (second : End a V s) (ne : r≠s) :
    Disjoint (basin V r) (basin V s) := by
  apply disjoint_left.mpr
  intro p m n
  obtain ⟨pm,one⟩ := mem_basin.mp m
  exact ne (terminal_unique pr eqn (mem_insert_of_mem pm) first second one (mem_basin.mp n).2)

end OMA.Thirteen43Sinks773
end

section
/- Exact 773 and total valuation budgets of the terminal basins. -/
namespace OMA.Thirteen43Sinks773
open Finset Thirteen43Odd Thirteen43ResidualPhases

def cost (l : ℕ) (S : Finset ℕ) : ℕ := ∑x∈S,(x+1).factorization l

theorem cost_mono {S T : Finset ℕ} (h : S⊆T) (l : ℕ) : cost l S≤cost l T :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _=>Nat.zero_le _)

theorem one_cost {r : ℕ} {S : Finset ℕ} (m : r∈S) (l : ℕ) : (r+1).factorization l≤cost l S :=
  single_le_sum (f:=fun x:ℕ=>(x+1).factorization l) (fun _ _=>Nat.zero_le _) m

theorem joint_cost {S T V : Finset ℕ} (hs : S⊆V) (ht : T⊆V) (dis : Disjoint S T) (l : ℕ) :
    cost l S+cost l T≤cost l V := by
  have h := cost_mono (union_subset hs ht) l
  simpa only [cost,sum_union dis] using h

theorem all_costs {a : ℕ} {V : Finset ℕ} (floor : 16≤a) (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (off : ¬773∣2^a+1) :
    20+cost 2 V=a+1 ∧ (2^a+1).factorization 3+cost 3 V=6 ∧ cost 773 V=1 := by
  have prime : Nat.Prime 773 := by decide +kernel
  have three : 3∉V := fun m=>(pr 3 m).2 (by decide)
  have other : 773∉V := fun m=>(pr 773 m).2 (by decide)
  have tri := factor_balance prime (fun x m=>(pr x m).1) eqn 3 (by decide)
  have ext := factor_balance prime (fun x m=>(pr x m).1) eqn 773 (by decide)
  have val_at (c : ℕ) (not2 : c≠2) : ((2^a+1)*2^20).factorization c=(2^a+1).factorization c := by
    simp only [Nat.factorization_mul (a:=2^a+1) (b:=(2:ℕ)^20) (Nat.succ_ne_zero _) (pow_ne_zero 20 (by decide : (2:ℕ)≠0)),Finsupp.add_apply,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_of_ne not2,add_zero]
  rw [val_at _ (by decide)] at tri
  rw [val_at _ (by decide)] at ext
  exact ⟨dyadic_budget (Or.inr rfl) (by omega) pr eqn,by simpa [cost,three] using tri,
    by simpa [cost,other,Nat.factorization_eq_zero_of_not_dvd off] using ext⟩

theorem at_supplier {g r : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (gm : g∈V) (edge : 773∣g+1) (path : Walk V g r) (total : cost 773 V=1) :
    cost 773 (basin V r)=1 ∧ 1≤cost 2 (basin V r) := by
  have bm := mem_basin.mpr ⟨gm,path⟩
  have lp : 1≤(g+1).factorization 773 := (show Nat.Prime 773 by decide +kernel).factorization_pos_of_dvd (Nat.succ_ne_zero g) edge
  have op := (pr g gm).1.odd_of_ne_two (by rintro rfl;exact (pr _ gm).2 (by decide))
  have d : 2∣g+1 := by obtain ⟨k,eq⟩ := op;exact ⟨k+1,by omega⟩
  have two : 1≤(g+1).factorization 2 := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero g) d
  have below := cost_mono (basin_subset (r:=r) (V:=V)) 773
  have specific := one_cost bm 773
  exact ⟨le_antisymm (below.trans_eq total) (lp.trans specific),two.trans (one_cost bm 2)⟩

theorem at_companion {c r : ℕ} {V : Finset ℕ} (cm : c∈V) (path : Walk V c r) :
    (c=23 → 1≤cost 3 (basin V r) ∧ 3≤cost 2 (basin V r)) ∧ (c=31 → 5≤cost 2 (basin V r)) := by
  have bm := mem_basin.mpr ⟨cm,path⟩
  have h3 : (c+1).factorization 3≤cost 3 (basin V r) := one_cost bm 3
  have h2 : (c+1).factorization 2≤cost 2 (basin V r) := one_cost bm 2
  constructor
  · rintro rfl
    exact ⟨le_trans (by decide +kernel) h3,le_trans (by decide +kernel) h2⟩
  · rintro rfl
    exact le_trans (by decide +kernel) h2

end OMA.Thirteen43Sinks773
end

section
/- Every terminal of a deep binary source is one modulo four times its forced binary index. -/
namespace OMA.Thirteen43Sinks773
open Finset Thirteen43Odd Thirteen43ResidualPhases

theorem deep_endpoint_period {a r K : ℕ} (k3 : 3≤K) (deep : 2^K∣a)
    (rp : r.Prime) (r2 : r≠2) (seed : r∣2^a+1) : 2^(K+2)∣r-1 := by
  have : Fact r.Prime := ⟨rp⟩
  have two : (2:ZMod r)≠0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  obtain ⟨d,ex⟩ := deep
  let x := (2:ZMod r)^d
  have xp : x≠0 := pow_ne_zero _ two
  have z : (2:ZMod r)^a+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr seed
  have minus : x^(2^K)= -1 := by
    change ((2:ZMod r)^d)^(2^K)= -1
    rw [←pow_mul,Nat.mul_comm d,←ex]
    linear_combination z
  have ord : orderOf x=2*(2^K) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity)
    · rw [Nat.mul_comm 2,pow_mul,minus];norm_num
    · intro p pp dv
      have div : p∣2 := by
        rcases pp.dvd_mul.mp dv with yes|da
        · exact yes
        · exact pp.dvd_of_dvd_pow da
      have pe := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp div
      subst p
      rw [Nat.mul_div_cancel_left _ (by decide : 0<2),minus]
      intro bad
      exact two (by linear_combination -bad)
  have whole := ZMod.orderOf_dvd_card_sub_one xp
  rw [ord] at whole
  have eight : 8∣r-1 := ((pow_dvd_pow 2 k3).trans (dvd_mul_left (2^K) 2)).trans whole
  have rb := rp.two_le
  have r8 : r%8=1 := by omega
  obtain ⟨w,wv⟩ := (ZMod.exists_sq_eq_two_iff r2).mpr (.inl r8)
  have w0 : w≠0 := by rintro rfl;exact two (by simpa using wv)
  have half : 2*((r-1)/2)=r-1 := by omega
  have squared : x=(w^d)^2 := by
    dsimp only [x]
    calc
      (2:ZMod r)^d = (w^2)^d := by rw [wv,pow_two]
      _ = (w^d)^2 := by simp only [←pow_mul,Nat.mul_comm 2 d]
  have root : x^((r-1)/2)=1 := by
    rw [squared,←pow_mul,half]
    exact ZMod.pow_card_sub_one_eq_one (pow_ne_zero _ w0)
  have dh := orderOf_dvd_of_pow_eq_one root
  rw [ord] at dh
  have both := Nat.mul_dvd_mul_left 2 dh
  simpa only [half,pow_add,pow_two,show 2*(2*2^K)=2^K*(2*2) by ring] using both

end OMA.Thirteen43Sinks773
end

section
/- A single source prime supports a closed ordinary component. All uncancelled
factors of its shifted numerators are powers of 2, 3 and the outside prime 773. -/
namespace OMA.Thirteen43Sinks773
open Finset Thirteen43Odd Thirteen43ResidualPhases

private theorem ordinary_cost {a r p : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (ended : End a V r) (pp : p.Prime)
    (p2 : p≠2) (p3 : p≠3) (pu : p≠773) :
    (if r=p then 1 else 0)+cost p (basin V r)=(if p∈basin V r then 1 else 0) := by
  classical
  let S := basin V r
  have rmem : r∈S := mem_basin.mpr ⟨ended.1,.refl⟩
  have cap : cost p V≤1 := by
    have whole := factor_balance (by decide +kernel : Nat.Prime 773) (fun x m=>(pr x m).1) eqn p p2
    simp only [if_neg (Ne.symm p3),if_neg (Ne.symm pu),add_zero,zero_add] at whole
    dsimp only [cost]
    split at whole <;> omega
  by_cases re : r=p
  · subst p
    have none : cost r S=0 :=
      sum_eq_zero fun v m=>Nat.factorization_eq_zero_of_not_dvd (terminal_has_no_child pr eqn ended v (basin_subset m))
    change (if r=r then 1 else 0)+cost r S=(if r∈S then 1 else 0)
    simp [none,rmem]
  by_cases sm : p∈S
  · obtain same|⟨v,vm,path⟩ := (mem_basin.mp sm).2.cases_head
    · exact (re same.symm).elim
    have vmS : v∈S := mem_basin.mpr ⟨vm.1,path⟩
    have one : 1≤(v+1).factorization p := pp.factorization_pos_of_dvd (Nat.succ_ne_zero _) vm.2
    have upper := (cost_mono (basin_subset (V:=V) (r:=r)) p).trans cap
    have lower := one.trans (one_cost vmS p)
    change (if r=p then 1 else 0)+cost p S=(if p∈S then 1 else 0)
    simpa only [if_neg re,zero_add,if_pos sm] using (le_antisymm upper lower)
  · have no : cost p S=0 := by
      apply sum_eq_zero
      intro v m
      apply Nat.factorization_eq_zero_of_not_dvd
      intro div
      have pm : p∈V := by
        by_contra off
        exact forbidden_shift (by decide +kernel) (fun x h=>(pr x h).1) eqn pp p2 p3 pu off (basin_subset m) div
      exact sm (mem_basin.mpr ⟨pm,(mem_basin.mp m).2.head ⟨basin_subset m,div⟩⟩)
    change (if r=p then 1 else 0)+cost p S=(if p∈S then 1 else 0)
    simp [re,sm,no]

/-- Exact component equation for each actual terminal of the 773 residual. -/
theorem terminal_balance {a r : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (ended : End a V r) :
    let S := basin V r
    r*(∏p∈S,(p+1))=2^(cost 2 S)*3^(cost 3 S)*773^(cost 773 S)*(∏p∈S,p) := by
  classical
  let S := basin V r
  change r*(∏p∈S,(p+1))=2^(cost 2 S)*3^(cost 3 S)*773^(cost 773 S)*(∏p∈S,p)
  have posU : 0<(∏p∈S,(p+1)) := prod_pos fun _ _=>Nat.succ_pos _
  have posD : 0<(∏p∈S,p) := prod_pos fun p m=>(pr p (basin_subset m)).1.pos
  have rp := (pr r ended.1).1
  have ap : Nat.Prime 773 := by decide +kernel
  have den (p : ℕ) : (∏q∈S,q).factorization p=(if p∈S then 1 else 0) := by
    rw [Nat.factorization_prod (g:=fun q:ℕ=>q) (fun q (m:q∈S)=>(pr q (basin_subset m)).1.ne_zero),Finsupp.finsetSum_apply]
    calc (∑q∈S,q.factorization p) = ∑q∈S,(if q=p then 1 else 0) := by
           apply sum_congr rfl
           intro q m
           rw [(pr q (basin_subset m)).1.factorization,Finsupp.single_apply]
         _ = _ := by simp
  apply Nat.eq_of_factorization_eq (by have := rp.pos;positivity) (by positivity)
  intro p
  by_cases pp : p.Prime
  · rw [Nat.factorization_mul rp.ne_zero posU.ne',Nat.factorization_mul (a:=2^(cost 2 S)*3^(cost 3 S)*773^(cost 773 S)) (by positivity) posD.ne',
        Nat.factorization_mul (a:=2^(cost 2 S)*3^(cost 3 S)) (by positivity) (pow_ne_zero _ (by decide : (773:ℕ)≠0)),
        Nat.factorization_mul (a:=2^(cost 2 S)) (by positivity) (pow_ne_zero _ (by decide : (3:ℕ)≠0)),
        Nat.factorization_prod (g:=fun x : ℕ=>x+1) (fun _ _=>Nat.succ_ne_zero _),
        Nat.prime_two.factorization_pow,Nat.prime_three.factorization_pow,ap.factorization_pow,rp.factorization]
    simp only [Finsupp.add_apply,Finsupp.single_apply,Finsupp.finsetSum_apply]
    rw [den]
    have ineligible (c : ℕ) (b : c∈({2,3,773}:Finset ℕ)) : c∉S ∧ r≠c := by
      have bad : c∈({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) :=
        (by decide : ({2,3,773}:Finset ℕ)⊆{2,3,5,7,11,13,17,19,43,103,257,617,773,398581}) b
      exact ⟨fun m=>(pr c (basin_subset m)).2 bad,fun e=>(pr r ended.1).2 (e ▸ bad)⟩
    by_cases p2 : p=2
    · subst p
      simp [ineligible 2 (by decide),cost]
    by_cases p3 : p=3
    · subst p
      simp [ineligible 3 (by decide),cost]
    by_cases pu : p=773
    · subst p
      simp [ineligible 773 (by decide),cost]
    simpa only [if_neg (Ne.symm p2),if_neg (Ne.symm p3),if_neg (Ne.symm pu),add_zero,zero_add,cost] using ordinary_cost pr eqn ended pp p2 p3 pu
  · rw [Nat.factorization_eq_zero_of_not_prime _ pp,Nat.factorization_eq_zero_of_not_prime _ pp]

end OMA.Thirteen43Sinks773
end

section
/- The five small 773 suppliers carry a compulsory amount of three inside
one particular terminal class. The remaining charged ends use the complement. -/
namespace OMA.Thirteen43Sinks773
open Finset Thirteen43Odd Thirteen43ResidualPhases

def supplierCharge (g : ℕ) : ℕ := if g=81937 then 3 else if g=13913 ∨ g=27827 then 2
  else if g=4637 ∨ g=72661 then 1 else 0

theorem supplier_charge_vertex {a g r : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (gm : g∈V) (gmin : 4637≤g) (path : Walk V g r) :
    ∃v∈basin V r, v≠23 ∧ v≠31 ∧ supplierCharge g≤(v+1).factorization 3 := by
  have aux (p : ℕ) (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (pu : p≠773) (div : p∣g+1) : p∈basin V r := by
    have pm : p∈V := by
      by_contra off
      exact forbidden_shift (by decide +kernel) (fun x m=>(pr x m).1) eqn pp p2 p3 pu off gm div
    exact mem_basin.mpr ⟨pm,path.head ⟨gm,div⟩⟩
  have me := mem_basin.mpr ⟨gm,path⟩
  by_cases h : g=81937
  · subst g
    exact ⟨53,aux 53 (by decide) (by decide) (by decide) (by decide) (by decide),by decide,by decide,by decide +kernel⟩
  by_cases h' : g=72661
  · subst g
    exact ⟨47,aux 47 (by decide) (by decide) (by decide) (by decide) (by decide),by decide,by decide,by decide +kernel⟩
  refine ⟨g,me,by omega,by omega,?_⟩
  by_cases m : g=4637 ∨ g=13913 ∨ g=27827
  · rcases m with rfl|rfl|rfl <;> decide +kernel
  · simp [supplierCharge,h,h',show g≠4637 by omega,show g≠13913 by omega,show g≠27827 by omega]

theorem supplier_charge {a g r : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (gm : g∈V) (gmin : 4637≤g) (path : Walk V g r) :
    supplierCharge g≤cost 3 (basin V r) ∧
      (23∈basin V r → supplierCharge g+1≤cost 3 (basin V r)) := by
  obtain ⟨v,vm,off,_,val⟩ := supplier_charge_vertex pr eqn gm gmin path
  have one := one_cost vm 3
  refine ⟨val.trans one,fun m23=>?_⟩
  have ds : Disjoint ({v}:Finset ℕ) {23} := Finset.disjoint_singleton_right.mpr (by simpa using Ne.symm off)
  have two := joint_cost (singleton_subset_iff.mpr vm) (singleton_subset_iff.mpr m23) ds 3
  have unit : (23+1:ℕ).factorization 3=1 := by decide +kernel
  simp only [cost,sum_singleton,unit] at two
  exact (Nat.add_le_add_right val 1).trans two

private theorem outside_origin {a r s : ℕ} {V : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (endR : End a V r) (endS : End a V s) (qr : Walk V 773 r)
    (ne : s≠r) (charge : charged_history 773 s) : ∃c∈charged_vertices V\basin V r,Walk V c s := by
  have sources {x : ℕ} (m : x∈V) (ch : charged_history 773 x) : ∃c∈insert 773 (charged_vertices V),Walk V c x := by
    induction ch with
    | three h => exact ⟨_,mem_insert_of_mem (mem_filter.mpr ⟨m,h⟩),.refl⟩
    | supplier h => exact ⟨773,mem_insert_self _ _,Relation.ReflTransGen.single ⟨m,h⟩⟩
    | @earlier p x pp p2 p3 pu d _ ih =>
      have pm : p∈V := by
        by_contra off
        exact forbidden_shift (by decide +kernel) (fun z h=>(pr z h).1) eqn pp p2 p3 pu off m d
      obtain ⟨c,cm,path⟩ := ih pm
      exact ⟨c,cm,path.tail ⟨m,d⟩⟩
  obtain ⟨c,cm,path⟩ := sources endS.1 charge
  rcases mem_insert.mp cm with one|ordinary
  · subst c
    exact (ne (terminal_unique pr eqn (mem_insert_self 773 V) endS endR path qr)).elim
  · refine ⟨c,mem_sdiff.mpr ⟨ordinary,fun m=>?_⟩,path⟩
    exact ne (terminal_unique pr eqn (mem_insert_of_mem (mem_filter.mp ordinary).1) endS endR path (mem_basin.mp m).2)

/-- All charged ends other than the 773 terminal consume a 3 outside that terminal's basin. -/
theorem reservoir {a r : ℕ} {V T : Finset ℕ} (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (endR : End a V r) (qr : Walk V 773 r)
    (terms : ∀s∈T,End a V s ∧ charged_history 773 s) :
    T.card+cost 3 (basin V r)≤cost 3 V+1 := by
  classical
  let S := basin V r
  let B := charged_vertices V\S
  have get (s : ℕ) (m : s∈T.erase r) : ∃c∈B, Walk V c s :=
    outside_origin pr eqn endR (terms s (mem_of_mem_erase m)).1 qr (ne_of_mem_erase m) (terms s (mem_of_mem_erase m)).2
  let f (s : ℕ) := if h : s∈T.erase r then (get s h).choose else 0
  have spec {s : ℕ} (m : s∈T.erase r) : f s∈B ∧ Walk V (f s) s := by
    simpa only [f,dif_pos m] using (get s m).choose_spec
  have inj : Set.InjOn f (T.erase r) := by
    intro p hp s hs eq
    have second := (spec hs).2
    rw [←eq] at second
    have pm : f p∈V := (mem_filter.mp (mem_sdiff.mp (spec hp).1).1).1
    exact terminal_unique pr eqn (mem_insert_of_mem pm) (terms p (mem_of_mem_erase hp)).1 (terms s (mem_of_mem_erase hs)).1 (spec hp).2 second
  have sub : (T.erase r).image f⊆B := by
    intro c m
    obtain ⟨s,hs,rfl⟩ := mem_image.mp m
    exact (spec hs).1
  have count : (T.erase r).card≤B.card := (card_image_of_injOn inj).symm.trans_le (card_le_card sub)
  have unit : B.card≤cost 3 B := by
    calc B.card = ∑_v∈B,1 := by simp
         _ ≤ _ := by
           apply sum_le_sum
           intro v vm
           exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp (mem_sdiff.mp vm).1).2
  have subB : B⊆V := fun _ m=>(mem_filter.mp (mem_sdiff.mp m).1).1
  have dis : Disjoint B S := Finset.sdiff_disjoint
  have total := joint_cost subB basin_subset dis 3
  have near : T.card≤(T.erase r).card+1 := by
    by_cases mem : r∈T
    · rw [card_erase_of_mem mem];omega
    · simp [erase_eq_of_notMem mem]
  omega

end OMA.Thirteen43Sinks773
end

section
/- Exact local conditions for the common and separate terminal cases. -/
namespace OMA.Thirteen43Sinks773
open Finset

def Global (a : ℕ) (V : Finset ℕ) : Prop :=
  (20+(∑x∈V,(x+1).factorization 2)=a+1 ∧
      (2^a+1).factorization 3+(∑x∈V,(x+1).factorization 3)=6 ∧
      (∑x∈V,(x+1).factorization 773)=1 ∧
      (Odd a → a.Prime ∧ ∃p∈V,p.Prime ∧ p∣(2^a+1)/3 ∧ 2*a∣p-1 ∧ a^2<p ∧ 2^(Nat.sqrt a-4)<p) ∧
      (1048576∣a → ∀p∈V,p∣2^a+1 → 4194304∣p-1))

def Located (a : ℕ) (V : Finset ℕ) (c g r s : ℕ) (S T : Finset ℕ) : Prop :=
  ((c=23 ∧ 31∉V ∨ c=31 ∧ 23∉V) ∧
      773∣g+1 ∧
      4637≤g ∧
      (100000<g ∨ g∈({4637,13913,27827,72661,81937}:Finset ℕ)) ∧
      g∈S ∧
      r∈S ∧
      r∣2^a+1 ∧
      c∈T ∧
      s∈T ∧
      s∣2^a+1 ∧
      (∀x,x∈S ↔ x∈V ∧ Relation.ReflTransGen (fun u v:ℕ=>v∈V ∧ u∣v+1) x r) ∧
      (∀x,x∈T ↔ x∈V ∧ Relation.ReflTransGen (fun u v:ℕ=>v∈V ∧ u∣v+1) x s) ∧
      (∑x∈S,(x+1).factorization 773)=1 ∧
      1≤(∑x∈S,(x+1).factorization 2) ∧
      (if g=81937 then 3 else if g=13913 ∨ g=27827 then 2 else if g=4637 ∨ g=72661 then 1 else 0)≤(∑x∈S,(x+1).factorization 3) ∧
      (c=23 → 1≤(∑x∈T,(x+1).factorization 3) ∧ 3≤(∑x∈T,(x+1).factorization 2)) ∧
      (c=31 → 5≤(∑x∈T,(x+1).factorization 2)) ∧
      (r*(∏x∈S,(x+1))=2^(∑x∈S,(x+1).factorization 2)*3^(∑x∈S,(x+1).factorization 3)*773*(∏x∈S,x)) ∧
      (Odd a → (let N := ((2^a+1)/3).primeFactors.card; let m := N-(6-(∑x∈S,(x+1).factorization 3)); m*(m+4)+N≤a-19)))

def Together (c g r s : ℕ) (S T : Finset ℕ) : Prop :=
  (r=s ∧
      S=T ∧
      (c=23 → (if g=81937 then 3 else if g=13913 ∨ g=27827 then 2 else if g=4637 ∨ g=72661 then 1 else 0)+1≤(∑x∈S,(x+1).factorization 3)))

def Apart (V : Finset ℕ) (r s : ℕ) (S T : Finset ℕ) : Prop :=
  (r≠s ∧
      Disjoint S T ∧
      (∑x∈T,(x+1).factorization 773)=0 ∧
      (∀l:ℕ,(∑x∈S,(x+1).factorization l)+(∑x∈T,(x+1).factorization l)≤(∑x∈V,(x+1).factorization l)) ∧
      (s*(∏x∈T,(x+1))=2^(∑x∈T,(x+1).factorization 2)*3^(∑x∈T,(x+1).factorization 3)*(∏x∈T,x)))

end OMA.Thirteen43Sinks773
end

section
/- The physical 773 residual determines two unique source ends and the
complete arithmetic budgets of their common or disjoint components. -/
namespace OMA.Thirteen43Sinks773
open Finset Thirteen43Odd Thirteen43ResidualPhases

private theorem phases {a : ℕ} {V : Finset ℕ} (floor : 576≤a) (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (off : ¬773∣2^a+1) : Global a V := by
  obtain ⟨two,three,ext⟩ := all_costs (by omega) pr eqn off
  refine ⟨two,three,ext,fun odd=>?_,fun deep p pm seed=>?_⟩
  · have ap := h3_odd (by omega) odd pr eqn
    obtain ⟨r,rm,rp,rd,expo,ord⟩ := exists_exponential_terminal (k:=5) (Or.inr ⟨rfl,rfl⟩) (by omega) odd pr eqn
    obtain ⟨s,sm,sp,sd,sq,period⟩ := exists_terminal_above_square (k:=5) (Or.inr ⟨rfl,rfl⟩) floor odd pr eqn
    refine ⟨ap,?_⟩
    by_cases ordered : r ≤ s
    · exact ⟨s,sm,sp,sd,period,sq,expo.trans_le ordered⟩
    · exact ⟨r,rm,rp,rd,ord,sq.trans_le (by omega),expo⟩
  · exact deep_endpoint_period (K:=20) (by decide) deep (pr p pm).1
      (by rintro rfl;exact (pr _ pm).2 (by decide)) seed

private theorem conditional_count {a r : ℕ} {V:Finset ℕ} (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a 6 773 V) (off : ¬773∣2^a+1)
    (endR : End a V r) (qr : Walk V 773 r) :
    let N := (wagstaff a).primeFactors.card
    let m := N-(6-cost 3 (basin V r))
    m*(m+4)+N≤a-19 := by
  classical
  have odds : 3∣2^a+1 := by simpa using odd.nat_add_dvd_pow_add_pow (x:=2) (y:=1)
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' odds
  have div : wagstaff a∣2^a+1 := val ▸ dvd_mul_left _ _
  have cap := reservoir (T:=terminals_with_charge a 773) pr eqn endR qr (by
    intro s m
    obtain ⟨pm,ch⟩ := mem_filter.mp m
    exact ⟨⟨(wagstaff_terminal (k:=5) (Or.inr ⟨rfl,rfl⟩) floor odd pr eqn pm).1,
      (Nat.mem_primeFactors.mp pm).2.1.trans div⟩,ch⟩)
  have all := (all_costs floor pr eqn off).2.1
  have one : 1≤(2^a+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) odds
  have npaid : (terminals_with_charge a 773).card≤6-cost 3 (basin V r) := by omega
  have sub : terminals_with_charge a 773⊆(wagstaff a).primeFactors := filter_subset _ _
  have funds := clean_root_budget (k:=5) (Or.inr ⟨rfl,rfl⟩) floor odd pr eqn
  unfold clean_source_factors at funds
  rw [card_sdiff_of_subset sub] at funds
  dsimp only
  apply le_trans _ funds
  exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) _

set_option maxRecDepth 6000 in
theorem classify {a : ℕ} {V : Finset ℕ} (floor : 576≤a) (pr : ∀p∈V,permitted p)
    (eqn : residual a 6 773 V) (off : ¬773∣2^a+1)
    (supplier : ∃g∈V,773∣g+1 ∧ 4637≤g ∧ (100000<g ∨ g∈({4637,13913,27827,72661,81937}:Finset ℕ)))
    (either : (23∈V ∧ 31∉V) ∨ (31∈V ∧ 23∉V)) : Global a V ∧
    ∃(c g r s : ℕ) (S T : Finset ℕ),Located a V c g r s S T ∧ (Together c g r s S T ∨ Apart V r s S T) := by
  obtain ⟨g,gm,edge,lb,vals⟩ := supplier
  have chooseC : ∃c∈V,(c=23 ∧ 31∉V) ∨ (c=31 ∧ 23∉V) := by
    rcases either with ⟨m,n⟩|⟨m,n⟩
    · exact ⟨23,m,Or.inl ⟨rfl,n⟩⟩
    · exact ⟨31,m,Or.inr ⟨rfl,n⟩⟩
  obtain ⟨c,cm,comp⟩ := chooseC
  obtain ⟨r,endR,gr⟩ := terminal_exists pr eqn gm
  obtain ⟨s,endS,cs⟩ := terminal_exists pr eqn cm
  have qr : Walk V 773 r := gr.head ⟨gm,edge⟩
  let S := basin V r
  let T := basin V s
  have total := (all_costs (by omega) pr eqn off).2.2
  obtain ⟨one,dy⟩ := at_supplier pr gm edge gr total
  obtain ⟨cmp23,cmp31⟩ := at_companion cm cs
  obtain ⟨charge,more⟩ := supplier_charge pr eqn gm lb gr
  have first := terminal_balance pr eqn endR
  dsimp only at first
  rw [one,pow_one] at first
  have found : Located a V c g r s S T :=
    ⟨comp,edge,lb,vals,mem_basin.mpr ⟨gm,gr⟩,mem_basin.mpr ⟨endR.1,.refl⟩,endR.2,
      mem_basin.mpr ⟨cm,cs⟩,mem_basin.mpr ⟨endS.1,.refl⟩,endS.2,fun _=>mem_basin,fun _=>mem_basin,
      one,dy,charge,cmp23,cmp31,first,fun odd=>conditional_count (by omega) odd pr eqn off endR qr⟩
  refine ⟨phases floor pr eqn off,c,g,r,s,S,T,found,?_⟩
  by_cases same : r=s
  · subst s
    exact Or.inl ⟨rfl,rfl,fun eq=>more (eq ▸ mem_basin.mpr ⟨cm,cs⟩)⟩
  · have dis := disjoint_basins pr eqn endR endS same
    have joint (l : ℕ) : cost l S+cost l T≤cost l V := joint_cost basin_subset basin_subset dis l
    have empty : cost 773 T=0 := by have h := joint 773;dsimp only [S] at h;omega
    have second := terminal_balance pr eqn endS
    dsimp only at second
    change cost 773 (basin V s)=0 at empty
    rw [empty,pow_zero,mul_one] at second
    exact Or.inr ⟨same,dis,empty,joint,second⟩

end OMA.Thirteen43Sinks773
end

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H3_R2.H1 := by
  refine ⟨576,le_rfl,?_⟩
  intro a V
  dsimp only
  intro floor pr bal off supplier companion
  exact OMA.Thirteen43Sinks773.classify floor pr bal off supplier companion
