import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.GCD.BigOperators

/-! Physical proof of the direct and indirect supplier restrictions. -/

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

private theorem firstPrime19 : Nat.Prime 19 := by norm_num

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

end OMA.Thirteen43ResidualPhases
end

section
/- The residue modulo eight and the exact common 3-adic charge of every odd residual. -/
namespace OMA.Thirteen43Odd
open Finset
open Thirteen43ResidualPhases (permitted)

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

end OMA.Thirteen43Odd
end

section
/- The primitive divisor of the 53rd source forces a forbidden 11-edge. -/
namespace OMA.Thirteen43Odd
open Finset OMA.Thirteen43

end OMA.Thirteen43Odd
end

section
/- A primitive terminal without a vertex predecessor has a restricted shifted factorization. -/
namespace OMA.Thirteen43Odd
open Finset

end OMA.Thirteen43Odd
end

section
/- Primitive source factors are unshared terminal vertices; at least one is 3 modulo 8. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

end OMA.Thirteen43Odd
end

section
/- Complete classification of isolated primitive terminals in the two original residuals. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

end OMA.Thirteen43Odd
end

section
/- Every odd source forces a terminal with a non-doubling edge, with one explicit exceptional terminal. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

end OMA.Thirteen43Odd
end

section
/- The primitive factor 94485407994787 is listed for 2^13913+1 by FactorDB:
https://factordb.com/index.php?query=2%5E13913%2B1
The Lucas certificates and the modular divisibility checks below verify it independently. -/
namespace OMA.Thirteen43Odd
open Finset OMA.Thirteen43 Thirteen43ResidualPhases

end OMA.Thirteen43Odd
end

section
/- Elimination of the exceptional 773 case gives a mandatory large terminal edge. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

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

end OMA.Thirteen43Odd
end

section
/- A quantitative lower bound on the largest prime divisor of the odd
primitive source in both supplier residuals. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

end OMA.Thirteen43Odd
end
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
/- Restoration of the variable 43 supplier and descent when its prime is the full primitive source. -/
namespace OMA.Thirteen43Other
open Finset

abbrev allowed (q p : ℕ) := p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q
abbrev balance (a q : ℕ) (V : Finset ℕ) := (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))=2^(a+1)*(3^8*q)*(∏p∈V,p)

theorem previous_allowed {q p : ℕ} (ok : allowed q p) : Thirteen43Component.Allowed p := by
  obtain ⟨prime,off,_⟩ := ok
  simp only [mem_insert,mem_singleton,not_or] at off
  exact ⟨prime,by tauto,by tauto,by tauto,by simp only [mem_insert,mem_singleton,not_or];tauto⟩

theorem restored {a q : ℕ} {V : Finset ℕ} (qprime : q.Prime) (qsize : 1031≤q) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    (∀p∈insert q V,Thirteen43Component.Allowed p) ∧ Thirteen43Component.Balance a (insert q V) := by
  have fresh : q∉V := fun m=>(pr _ m).2.2 rfl
  have restore : 43*((q+1)/43)=q+1 := Nat.mul_div_cancel' edge
  constructor
  · intro p m
    rcases mem_insert.mp m with rfl|pm
    · exact ⟨qprime,by omega,by omega,by omega,by simp only [mem_insert,mem_singleton];omega⟩
    · exact previous_allowed (pr p pm)
  · unfold Thirteen43Component.Balance
    rw [prod_insert fresh,prod_insert fresh]
    calc
      _ = 43*((2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))) := by calc
        _ = (2^a+1)*2^19*(q+1)*(∏p∈V,(p+1)) := by ring
        _ = (2^a+1)*2^19*(43*((q+1)/43))*(∏p∈V,(p+1)) := by rw [restore]
        _ = _ := by ring
      _ = _ := by rw [eqn];ring

theorem descent {a q m D : ℕ} {V : Finset ℕ} (positive : 0<q) (mle : m≤a) (edge : 43∣q+1)
    (value : D*q=2^a+1) (shape : D*(q+1)=2^m*(2^(a-m)+1)) (eqn : balance a q V) :
    Thirteen43Component.Balance (a-m) V ∧ 43∣2^(a-m)+1 := by
  have restore : 43*((q+1)/43)=q+1 := Nat.mul_div_cancel' edge
  have shift : 2^m*2^((a-m)+1)=2^(a+1) := by rw [←pow_add];congr 1;omega
  constructor
  · apply Nat.eq_of_mul_eq_mul_left (show 0<q*2^m by positivity)
    calc
      _ = q*(D*(q+1))*2^19*(∏p∈V,(p+1)) := by rw [shape];ring
      _ = (D*q)*(43*((q+1)/43))*2^19*(∏p∈V,(p+1)) := by rw [restore];ring
      _ = 43*((2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))) := by rw [value];ring
      _ = q*(2^m*2^((a-m)+1))*(3^8*43)*(∏p∈V,p) := by rw [shift,eqn];ring
      _ = _ := by ring
  · have dvd : 43∣2^m*(2^(a-m)+1) := shape ▸ dvd_mul_of_dvd_right edge _
    rcases (show Nat.Prime 43 by decide).dvd_mul.mp dvd with two|yes
    · have d := (show Nat.Prime 43 by decide).dvd_of_dvd_pow two
      exact ((by decide : ¬43∣2) d).elim
    · exact yes

theorem lowered_impossible {a q m D : ℕ} {V : Finset ℕ} (positive : 0<q) (lower : 16≤a-m) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (value : D*q=2^a+1)
    (shape : D*(q+1)=2^m*(2^(a-m)+1)) : False := by
  obtain ⟨bal,forbidden⟩ := descent positive (by omega) edge value shape eqn
  have old := fun p m=>previous_allowed (pr p m)
  have sieve := Thirteen43Component.forbidden_small_indices old bal
  exact Thirteen43.no_seed_43 old bal lower (fun d m=>sieve d ((by decide : ({21,35,63,77,91}:Finset ℕ)⊆{2,4,9,11,13,16,21,32,35,63,64,77,91}) m)) forbidden

/-- The supplying prime is never the entire binary source or the entire odd primitive quotient. -/
theorem proper_supplier {a q : ℕ} {V : Finset ℕ} (floor : 18≤a) (qsize : 1031≤q) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) : q≠2^a+1 ∧ 3*q≠2^a+1 := by
  have A : 2^a=2*2^(a-1) := by rw [←pow_succ'];congr 1;omega
  have B : 2^a=4*2^(a-2) := by rw [show (4:ℕ)=2^2 by decide,←pow_add];congr 1;omega
  constructor
  · intro v
    exact lowered_impossible (D:=1) (m:=1) (by omega) (by omega) edge pr eqn (by omega) (by omega)
  · intro v
    exact lowered_impossible (D:=3) (m:=2) (by omega) (by omega) edge pr eqn v (by omega)

end OMA.Thirteen43Other
end

section
/- Every fully charged proper binary source inherits the original 43 supplier itself. -/
namespace OMA.Thirteen43Other
open Finset

private theorem remove_fixed {u : ℕ} {X : Finset ℕ} (low : 14≤u) (m11 : 11∈X) (m43 : 43∈X)
    (paid : (2^u+1)*(∏p∈X,(p+1))=2^(u-14)*3^9*(∏p∈X,p)) :
    Thirteen43Component.Balance u ((X.erase 11).erase 43) := by
  let W := (X.erase 11).erase 43
  have in43 : 43∈X.erase 11 := mem_erase.mpr ⟨by decide,m43⟩
  have numerator : (∏p∈X,(p+1))=12*44*(∏p∈W,(p+1)) := by
    rw [←mul_prod_erase X (fun p : ℕ=>p+1) m11,←mul_prod_erase (X.erase 11) (fun p : ℕ=>p+1) in43]
    dsimp only [W];ring
  have denominator : (∏p∈X,p)=11*43*(∏p∈W,p) := by
    rw [←mul_prod_erase X (fun p : ℕ=>p) m11,←mul_prod_erase (X.erase 11) (fun p : ℕ=>p) in43]
    dsimp only [W];ring
  rw [numerator,denominator] at paid
  have dyad : 2^(u+1)=2^15*2^(u-14) := by rw [←pow_add];congr 1;omega
  change (2^u+1)*2^19*(∏p∈W,(p+1))=2^(u+1)*(3^8*43)*(∏p∈W,p)
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<33)
  calc
    _ = 2^15*((2^u+1)*(12*44*(∏p∈W,(p+1)))) := by ring
    _ = _ := by rw [paid,dyad];ring

private theorem erase_variable {a q : ℕ} {W:Finset ℕ} (qm : q∈W) (edge : 43∣q+1)
    (bal : Thirteen43Component.Balance a W) : balance a q (W.erase q) := by
  have erased := ThirteenEleven.erase_member_balance qm bal
  have restore : 43*((q+1)/43)=q+1 := Nat.mul_div_cancel' edge
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0<43)
  calc
    _ = (2^a+1)*2^19*(43*((q+1)/43))*(∏p∈W.erase q,(p+1)) := by ring
    _ = (2^a+1)*2^19*(q+1)*(∏p∈W.erase q,(p+1)) := by rw [restore]
    _ = 2^(a+1)*(3^8*43)*q*(∏p∈W.erase q,p) := erased
    _ = _ := by ring

/-- The same supplying prime occurs at every admissible proper source, and it does not divide the complementary factor. -/
theorem inherited_source {a u q D : ℕ} {V : Finset ℕ} (qp : q.Prime) (qmin : 1031≤q) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (low : 14≤u) (more : u<a)
    (factors : (2^u+1)*D=2^a+1) :
    (∃T⊆V,balance u q T) ∧ ¬q∣D ∧ (q∣2^a+1 ↔ q∣2^u+1) := by
  let U := insert q V
  let R := Thirteen43Component.augmented U
  obtain ⟨ok,original⟩ := restored qp qmin edge pr eqn
  obtain ⟨X,sub,x43,x11,keep,paid,complement⟩ := Thirteen43Component.actual low more factors ok original
  have qr : q∈R := mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
  have qx := keep q qr edge
  let W := (X.erase 11).erase 43
  have qw : q∈W := mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,qx⟩⟩
  have smallBal := remove_fixed low x11 x43 paid
  have subset : W.erase q⊆V := by
    intro p pm
    obtain ⟨pnot,mW⟩ := mem_erase.mp pm
    obtain ⟨p43,px⟩ := mem_erase.mp mW
    obtain ⟨p11,inX⟩ := mem_erase.mp px
    have uni := sub inX
    simp only [Thirteen43Component.augmented,mem_insert] at uni
    tauto
  have notD : ¬q∣D := by
    intro d
    have imp : q∣(2^(a-u))*(∏p∈R\X,p) := by
      rw [←complement]
      exact d.mul_right _
    rcases qp.dvd_mul.mp imp with two|rest
    · have eq := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow two)
      omega
    · obtain ⟨p,pU,pd⟩ := qp.prime.exists_mem_finset_dvd rest
      have eq := (Nat.prime_dvd_prime_iff_eq qp (Thirteen43Component.valid_universe ok p (mem_sdiff.mp pU).1).1).mp pd
      subst p
      exact (mem_sdiff.mp pU).2 qx
  refine ⟨⟨W.erase q,subset,erase_variable qw edge smallBal⟩,notD,?_⟩
  rw [←factors]
  exact ⟨fun h=>(qp.dvd_mul.mp h).resolve_right notD,fun h=>h.mul_right _⟩

/-- Each odd cofactor of the exponent can be removed while retaining an actual residual at the smaller index. -/
theorem inherited_odd_index {a u t q : ℕ} {V : Finset ℕ} (qp : q.Prime) (qmin : 1031≤q) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (low : 14≤u) (more : u<a)
    (shape : a=u*t) (odd : Odd t) :
    (∃T⊆V,balance u q T) ∧ (q∣2^a+1 ↔ q∣2^u+1) := by
  have dv : 2^u+1∣2^a+1 := by rw [shape,pow_mul];simpa using odd.nat_add_dvd_pow_add_pow (2^u) 1
  obtain ⟨D,hD⟩ := dv
  have h := inherited_source qp qmin edge pr eqn low more hD.symm
  exact ⟨h.1,h.2.2⟩

end OMA.Thirteen43Other
end

section
/- A deep direct 43 supplier is in a single congruence progression. Its first
113 entries are composite or have a forbidden prime in their shifted numerator. -/
namespace OMA.Thirteen43Other
open Finset

private def candidate (j:ℕ) := (1+43*j)*4194304+1
private def witness : List ℕ := [5,3,7,20771,3,5,251,3,227,7,3,167,0,3,29,5,3,4021,67,3,5,701,3,7,17,3,11,11491,3,19,5,3,0,0,3,5,47,3,31,23,3,13,13177,3,7,5,3,0,11,3,5,7,3,79,13,3,199,61,3,11,5,3,23,5419,3,5,41,3,13693,31,3,331,7,3,577,5,3,101,53,3,5,11,3,47,0,3,7,2351,3,503,5,3,11,7,3,5,73,3,54449,59,3,29,76103,3,223,5,3,7,23,3,5,383,3]
set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem grid : ∀ j : Fin 113,
    (1<witness[j.val]! ∧ witness[j.val]!<candidate j.val ∧ witness[j.val]!∣candidate j.val) ∨
    5∣candidate j.val+1 ∨ 7∣candidate j.val+1 ∨ 11∣candidate j.val+1 := by decide +kernel

set_option maxHeartbeats 2000000 in
/-- In the deeply even H4 branch, every original 43 supplier dividing the source is at least 20,384,317,441. -/
theorem direct_deep_lower {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (qmin : 1031≤q) (edge : 43∣q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (deep : 1048576∣a) (seed : q∣2^a+1) : 20384317441≤q := by
  have period := Thirteen43Sinks773.deep_endpoint_period (K:=20) (by decide) deep qp (by omega) seed
  change 4194304∣q-1 at period
  obtain ⟨k,hk⟩ := period
  have qval : q=4194304*k+1 := by omega
  have modk : k%43=1 := by omega
  let j := k/43
  have decomp := Nat.mod_add_div k 43
  rw [modk] at decomp
  have form : q=candidate j := by
    unfold candidate
    change q=(1+43*(k/43))*4194304+1
    rw [decomp,Nat.mul_comm k]
    exact qval
  obtain ⟨ok,bal⟩ := restored qp qmin edge pr eqn
  have ban (p : ℕ) (pm : p∈({5,7,11}:Finset ℕ)) : ¬p∣q+1 := by
    intro dv
    have spec : ∀p∈({5,7,11}:Finset ℕ),p.Prime ∧ Nat.Coprime p (2*3*43) ∧ p<1031 ∧ p∈({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) := by
      intro t m
      simp only [mem_insert,mem_singleton] at m
      rcases m with rfl|rfl|rfl <;> decide +kernel
    obtain ⟨pp,cp,pl,off⟩ := spec p pm
    have havep := Thirteen43.child_mem ok bal pp cp (mem_insert_self q V) dv
    rcases mem_insert.mp havep with e|active
    · omega
    · exact (pr p active).2.1 off
  by_contra! small
  have sj : j<113 := by
    by_contra! n
    have big : 20384317441≤q := by
      rw [form]
      change (1+43*113)*4194304+1≤(1+43*j)*4194304+1
      exact Nat.add_le_add_right (Nat.mul_le_mul_right 4194304 (Nat.add_le_add_left (Nat.mul_le_mul_left 43 n) 1)) 1
    exact (not_le.mpr small) big
  obtain factor|d5|d7|d11 := grid ⟨j,sj⟩
  · obtain ⟨one,lt,dv⟩ := factor
    change 1<witness[j]! at one
    change witness[j]!<candidate j at lt
    change witness[j]!∣candidate j at dv
    rw [←form] at lt dv
    rcases (Nat.dvd_prime qp).mp dv with h|h
    · exact (ne_of_gt one) h
    · exact (ne_of_lt lt) h
  · exact ban 5 (by decide) (form ▸ d5)
  · exact ban 7 (by decide) (form ▸ d7)
  · exact ban 11 (by decide) (form ▸ d11)

end OMA.Thirteen43Other
end

section
/- The residue 103 modulo 120 is closed under every prime dyadic successor.
The 1031 supplier enters that residue on its first pure edge. -/
namespace OMA.Thirteen43Other

private theorem period (n : ℕ) : 2^(n+3)≡2^(n%4+3) [MOD 120] := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<4
    · rw [Nat.mod_eq_of_lt small]
    have four := ih (n-4) (by omega)
    calc 2^(n+3) = 2^(n-4)*2^7 := by rw [←pow_add];congr 1;omega
         _ ≡ 2^(n-4)*2^3 [MOD 120] := (show 2^7≡2^3 [MOD 120] by decide).mul_left _
         _ = 2^((n-4)+3) := (pow_add _ _ _).symm
         _ ≡ 2^((n-4)%4+3) [MOD 120] := four
         _ = _ := by
           have eq : (n-4)%4=n%4 := by omega
           rw [eq]

private theorem high_table : ∀j:Fin 4,∀v:Fin 120,
    ((v.val+1)%120=(2^(j.val+3)*71)%120 ∨ (v.val+1)%120=(2^(j.val+3)*103)%120) →
    ¬3∣v.val → ¬5∣v.val → v.val=103 := by decide +kernel

private theorem low_table : ∀j:Fin 3,∀v:Fin 120,(v.val+1)%120=(2^j.val*103)%120 →
    ¬2∣v.val → ¬3∣v.val → ¬5∣v.val → False := by decide +kernel

theorem dyadic_trap_class {q x y h : ℕ} (qclass : q%840=191) (start : x=q ∨ x%120=103) (yp : y.Prime)
    (yl : 7<y) (step : y+1=2^h*x) : y%120=103 := by
  have d (p : ℕ) (pp : p.Prime) (pl : p≤7) : ¬p∣y := by
    intro div
    have eq := (Nat.prime_dvd_prime_iff_eq pp yp).mp div
    omega
  have no2 := d 2 (by decide) (by decide)
  have no3 := d 3 (by decide) (by decide)
  have no5 := d 5 (by decide) (by decide)
  have q2 : ¬2∣y%120 := by omega
  have q3 : ¬3∣y%120 := by omega
  have q5 : ¬5∣y%120 := by omega
  let v : Fin 120 := ⟨y%120,Nat.mod_lt _ (by decide)⟩
  have right : (v.val+1)%120=(y+1)%120 := by dsimp only [v];omega
  by_cases low : h<3
  · rcases start with rfl|s
    · have no7 := d 7 (by decide) (by decide)
      interval_cases h <;> norm_num at step <;> omega
    · have xt : x≡103 [MOD 120] := s
      have reduced : (v.val+1)%120=(2^h*103)%120 := right.trans (step ▸ xt.mul_left (2^h))
      exact (low_table ⟨h,low⟩ v reduced q2 q3 q5).elim
  · let j : Fin 4 := ⟨(h-3)%4,Nat.mod_lt _ (by decide)⟩
    have per : 2^h≡2^(j.val+3) [MOD 120] := by
      have p := period (h-3)
      rw [show h-3+3=h by omega] at p
      exact p
    apply high_table j v _ q3 q5
    rcases start with eq|s
    · exact Or.inl (right.trans (step ▸ per.mul (show x≡71 [MOD 120] by change x%120=71;omega)))
    · exact Or.inr (right.trans (step ▸ per.mul (show x≡103 [MOD 120] from s)))

theorem seven_never_seed {a r : ℕ} (rp : r.Prime) (seven : r%8=7) : ¬r∣2^a+1 := by
  have : Fact r.Prime := ⟨rp⟩
  have square := (ZMod.exists_sq_eq_two_iff (p:=r) (by omega)).mpr (Or.inr seven)
  intro seed
  have z : (2:ZMod r)^a+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr seed
  have minus : (2:ZMod r)^a= -1 := by linear_combination z
  have neg : IsSquare (-1:ZMod r) := minus ▸ square.pow a
  exact (ZMod.exists_sq_eq_neg_one_iff.mp neg) (by omega)

end OMA.Thirteen43Other
end

section
/- The physical 1031 branch must spend an additional odd factor after a finite initial pure dyadic path. -/
namespace OMA.Thirteen43Other
open Finset

abbrev PureWalk (U : Finset ℕ) (x y : ℕ) :=
  Relation.ReflTransGen (fun x y : ℕ=>y∈U ∧ ∃h:ℕ,y+1=2^h*x) x y

theorem next {a p : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Thirteen43Component.Allowed p)
    (eqn : Thirteen43Component.Balance a U) (pm : p∈U) (off : ¬p∣2^a+1) : ∃y∈U,p∣y+1 := by
  have pp := (pr p pm).1
  have right : p∣2^(a+1)*(3^8*43)*(∏v∈U,v) := dvd_mul_of_dvd_right (dvd_prod_of_mem id pm) _
  rw [←eqn] at right
  rcases pp.dvd_mul.mp right with left|siblings
  · rcases pp.dvd_mul.mp left with yes|two
    · exact (off yes).elim
    · exact ((pr p pm).2.1 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow two))).elim
  · exact pp.prime.exists_mem_finset_dvd siblings

private theorem ascending {x y : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Thirteen43Component.Allowed p)
    (xm : x∈U) (ym : y∈U) (edge : x∣y+1) : x<y := by
  have lower := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ xm).1 (pr _ xm).2.1 (pr _ ym).1 (pr _ ym).2.1 edge
  have two := (pr _ xm).1.two_le
  omega

private theorem pure_monotone {x y : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Thirteen43Component.Allowed p)
    (xm : x∈U) (path : PureWalk U x y) : x≤y ∧ y∈U := by
  induction path with
  | refl => exact ⟨le_rfl,xm⟩
  | @tail t v _ step ih =>
    obtain ⟨vm,h,eq⟩ := step
    have ed : t∣v+1 := eq ▸ dvd_mul_left _ _
    exact ⟨ih.1.trans (ascending pr ih.2 vm ed).le,vm⟩

private theorem pure_invariant_class {q x : ℕ} (qmin : 1031≤q) (qclass : q%840=191) {U : Finset ℕ} (pr : ∀p∈U,Thirteen43Component.Allowed p)
    (m : q∈U) (path : PureWalk U q x) : x=q ∨ x%120=103 := by
  induction path with
  | refl => exact Or.inl rfl
  | @tail t v prev step ih =>
    obtain ⟨vm,h,eq⟩ := step
    obtain ⟨large,tm⟩ := pure_monotone pr m prev
    have d : t∣v+1 := eq ▸ dvd_mul_left _ _
    have bigger := ascending pr tm vm d
    exact Or.inr (dyadic_trap_class qclass ih (pr _ vm).1 (by omega) eq)

/-- There is a first non-pure edge on a real 1031 trajectory. Every noninitial
vertex before this edge lies in the residue 103 modulo 120. -/
theorem forced_nonpure_class {a q : ℕ} (qp : q.Prime) (qmin : 1031≤q) (edge : 43∣q+1) (qclass : q%840=191) {V : Finset ℕ} (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    ∃x∈insert q V,∃y∈V,PureWalk (insert q V) q x ∧ (x=q ∨ x%120=103) ∧ x<y ∧ x∣y+1 ∧
      ∀h:ℕ,y+1≠2^h*x := by
  classical
  let U := insert q V
  obtain ⟨support,original⟩ := restored qp qmin edge pr eqn
  let P := U.filter fun x=>PureWalk U q x
  have start : q∈U := mem_insert_self _ _
  have initial : q∈P := mem_filter.mpr ⟨start,.refl⟩
  have nonempty : P.Nonempty := ⟨_,initial⟩
  let x := P.max' nonempty
  have xp : x∈P := max'_mem _ nonempty
  obtain ⟨xm,path⟩ := mem_filter.mp xp
  have large := le_max' P q initial
  have form := pure_invariant_class qmin qclass support start path
  have seven : x%8=7 := by rcases form with eq|d <;> omega
  obtain ⟨y,ym,div⟩ := next support original xm (seven_never_seed (support x xm).1 seven)
  have up := ascending support xm ym div
  have yv : y∈V := (mem_insert.mp ym).resolve_left (by change q≤x at large;omega)
  refine ⟨x,xm,y,yv,path,form,up,div,fun h e=>?_⟩
  have yp : y∈P := mem_filter.mpr ⟨ym,path.tail ⟨ym,h,e⟩⟩
  exact (not_le.mpr up) (le_max' P y yp)

end OMA.Thirteen43Other
end

section
/- A second ordinary predecessor must enter the first nondyadic edge unless that edge uses a three. -/
namespace OMA.Thirteen43Other
open Finset Thirteen43Odd

private theorem cap {a x : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Thirteen43Component.Allowed p)
    (eqn : Thirteen43Component.Balance a U) (xm : x∈U) : (∑v∈U,(v+1).factorization x)≤1 := by
  have p := pr x xm
  have no3 : x≠3 := by rintro rfl;exact p.2.2.2.2 (by decide)
  have global := factor_balance (by decide : Nat.Prime 43) (fun u m=>(pr u m).1) eqn x p.2.1
  simp only [if_neg (Ne.symm no3),if_neg (Ne.symm p.2.2.2.1),if_pos xm,zero_add] at global
  omega

private theorem no_square {a x y : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Thirteen43Component.Allowed p)
    (eqn : Thirteen43Component.Balance a U) (xm : x∈U) (ym : y∈U) : ¬x^2∣y+1 := by
  intro twice
  have low := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 (pr x xm).1.ne_zero) (Nat.succ_ne_zero y)).mpr twice x
  rw [(pr x xm).1.factorization_pow,Finsupp.single_eq_same] at low
  change 2≤(y+1).factorization x at low
  have le := Finset.single_le_sum (f:=fun v:ℕ=>(v+1).factorization x) (fun _ _=>Nat.zero_le _) ym
  have bound := cap pr eqn xm
  omega

private theorem unique {a x y z : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Thirteen43Component.Allowed p)
    (eqn : Thirteen43Component.Balance a U) (xm : x∈U) (ym : y∈U) (zm : z∈U) (dy : x∣y+1) (dz : x∣z+1) : y=z := by
  by_contra ne
  have sub : ({y,z}:Finset ℕ)⊆U := insert_subset_iff.mpr ⟨ym,singleton_subset_iff.mpr zm⟩
  have both := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun v:ℕ=>(v+1).factorization x) sub (fun _ _ _=>Nat.zero_le _)
  rw [sum_pair ne] at both
  have one : 1≤(y+1).factorization x := (pr x xm).1.factorization_pos_of_dvd (Nat.succ_ne_zero y) dy
  have two : 1≤(z+1).factorization x := (pr x xm).1.factorization_pos_of_dvd (Nat.succ_ne_zero z) dz
  have bound := cap pr eqn xm
  omega

private theorem walk_non_decreasing {x y : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Thirteen43Component.Allowed p)
    (xm : x∈U) (path : PureWalk U x y) : x≤y ∧ y∈U := by
  induction path with
  | refl => exact ⟨le_rfl,xm⟩
  | @tail t y _ st ih =>
    obtain ⟨ym,h,v⟩ := st
    have d : t∣y+1 := v ▸ dvd_mul_left _ _
    have incr := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ ih.2).1 (pr _ ih.2).2.1 (pr _ ym).1 (pr _ ym).2.1 d
    have min := (pr t ih.2).1.two_le
    exact ⟨by omega,ym⟩

/-- Before the 1031 branch can reach the binary source, one of its successors must
pay for a three or take an additional distinct odd prime from the actual set V. -/
theorem forced_fork_class {a q : ℕ} (qp : q.Prime) (qmin : 1031≤q) (edge : 43∣q+1) (qclass : q%840=191) {V : Finset ℕ} (pr : ∀p∈V,allowed q p) (eqn : balance a q V)
    (no43 : ∀v∈V,¬43∣v+1) : ∃x∈insert q V,∃y∈V,
    PureWalk (insert q V) q x ∧ (x=q ∨ x%120=103) ∧ x<y ∧
      (3*x∣y+1 ∨ ∃p∈V,p≠x ∧ p*x∣y+1) := by
  let U := insert q V
  obtain ⟨x,xm,y,ym,path,form,more,dv,mixed⟩ := forced_nonpure_class qp qmin edge qclass pr eqn
  obtain ⟨support,old⟩ := restored qp qmin edge pr eqn
  have yU : y∈U := mem_insert_of_mem ym
  obtain ⟨d,cut⟩ := dv
  have dn : d≠0 := by rintro rfl;rw [mul_zero] at cut;exact Nat.succ_ne_zero _ cut
  obtain ⟨h,w,ow,hv⟩ := Nat.exists_eq_two_pow_mul_odd dn
  have wn : w≠1 := by
    rintro rfl
    apply mixed h
    rw [cut,hv,mul_one,mul_comm]
  obtain ⟨p,pp,pw⟩ := Nat.exists_prime_and_dvd wn
  have p2 : p≠2 := by rintro rfl;obtain ⟨m,mv⟩ := ow;omega
  have pd := pw.trans (hv ▸ dvd_mul_left w (2^h))
  have product : p*x∣y+1 := by rw [cut,Nat.mul_comm x d];exact Nat.mul_dvd_mul_right pd x
  have atY : p∣y+1 := (dvd_mul_right p x).trans product
  refine ⟨x,xm,y,ym,path,form,more,?_⟩
  by_cases p3 : p=3
  · exact Or.inl (p3 ▸ product)
  have p43 : p≠43 := fun e=>no43 y ym (e ▸ atY)
  have ordinary : Nat.Coprime p (2*3*43) := pp.coprime_iff_not_dvd.mpr (by
    intro div
    rcases pp.dvd_mul.mp div with ds|ds
    · rcases pp.dvd_mul.mp ds with d2|d3
      · exact p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp d2)
      · exact p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp d3)
    · exact p43 ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp ds))
  have pU := Thirteen43.child_mem support old pp ordinary yU atY
  have px : p≠x := by
    rintro rfl
    exact no_square support old xm yU (by simpa only [pow_two] using product)
  have pV : p∈V := by
    rcases mem_insert.mp pU with eq|done
    · subst p
      obtain st|⟨z,⟨zm,h,dz⟩,tail⟩ := path.cases_head
      · exact (px st).elim
      · have first : q∣z+1 := dz ▸ dvd_mul_left _ _
        have same := unique support old (mem_insert_self q V) zm yU first atY
        have lo := (walk_non_decreasing support zm tail).1
        omega
    · exact done
  exact Or.inr ⟨p,pV,px,product⟩

end OMA.Thirteen43Other
end

section
/- A direct variable supplier needs a second primitive source prime when the exponent is odd. -/
namespace OMA.Thirteen43Other
open Finset Thirteen43Odd

private theorem squarefree_at_q {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (size : 1031≤q)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) : ¬q^2∣2^a+1 := by
  intro sq
  have left : q^2∣(2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1)) := ((sq.mul_right _).mul_right _).mul_right _
  rw [eqn,show 2^(a+1)*(3^8*q)*(∏p∈V,p)=q*(2^(a+1)*3^8*(∏p∈V,p)) by ring,pow_two] at left
  have rest := Nat.dvd_of_mul_dvd_mul_left qp.pos left
  rcases qp.dvd_mul.mp rest with factors|denom
  · rcases qp.dvd_mul.mp factors with two|three
    · have e := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp (qp.dvd_of_dvd_pow two);omega
    · have e := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp (qp.dvd_of_dvd_pow three);omega
  · obtain ⟨p,m,div⟩ := qp.prime.exists_mem_finset_dvd denom
    exact (pr p m).2.2 ((Nat.prime_dvd_prime_iff_eq qp (pr p m).1).mp div).symm

theorem direct_odd_pair {a q : ℕ} {V : Finset ℕ} (floor : 18≤a) (odd : Odd a) (qp : q.Prime) (size : 1031≤q)
    (edge : 43∣q+1) (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (no43 : ¬43∣2^a+1) (direct : q∣2^a+1) :
    a.Prime ∧ 2*a∣q-1 ∧ ∃r∈V,r≠q ∧ (q*r)∣(2^a+1)/3 ∧ 2*a∣r-1 := by
  obtain ⟨ok,original⟩ := restored qp size edge pr eqn
  have ap := Thirteen43Component.raw_odd_prime (by omega) odd ok original
  have qord := (Thirteen43Component.large_seed_primes ap qp (by omega) (by omega) direct).2.1
  obtain ⟨three,no9⟩ := source_charge (by omega) odd ap
  let W := (2^a+1)/3
  have val : 3*W=2^a+1 := Nat.mul_div_cancel' three
  have inW : q∣W := by
    rw [←val] at direct
    exact (qp.dvd_mul.mp direct).resolve_left (fun d=>by have e := (Nat.prime_dvd_prime_iff_eq qp Nat.prime_three).mp d;omega)
  obtain ⟨d,split⟩ := inW
  have nontrivial : d≠1 := by
    rintro rfl
    rw [mul_one] at split
    exact (proper_supplier floor size edge pr eqn).2 (split ▸ val)
  obtain ⟨r,rp,rdiv⟩ := Nat.exists_prime_and_dvd nontrivial
  have both : q*r∣W := split ▸ Nat.mul_dvd_mul_left q rdiv
  have full : W∣2^a+1 := val ▸ dvd_mul_left _ _
  have sd : r∣2^a+1 := (dvd_mul_left r q).trans (both.trans full)
  have rne : r≠q := by
    rintro rfl
    exact squarefree_at_q qp size pr eqn (by simpa only [pow_two] using both.trans full)
  have r2 : r≠2 := by
    rintro rfl
    have two := dvd_pow_self 2 (by omega : a≠0)
    omega
  have r3 : r≠3 := by
    rintro rfl
    obtain ⟨t,st⟩ := (dvd_mul_left 3 q).trans both
    exact no9 ⟨t,by rw [←val,st];ring⟩
  have r43 : r≠43 := fun e=>no43 (e ▸ sd)
  have cop : Nat.Coprime r (2*3*43) := rp.coprime_iff_not_dvd.mpr (by
    intro dvd
    rcases rp.dvd_mul.mp dvd with tw|forty
    · rcases rp.dvd_mul.mp tw with t|t
      · exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp t)
      · exact r3 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_three).mp t)
    · exact r43 ((Nat.prime_dvd_prime_iff_eq rp (by decide)).mp forty))
  have rU := Thirteen43.seed_mem ok original rp cop sd
  have rV := (mem_insert.mp rU).resolve_left rne
  exact ⟨ap,qord,r,rV,rne,both,(Thirteen43Component.large_seed_primes ap rp r2 r3 sd).2.1⟩

end OMA.Thirteen43Other
end

section
/- The ordinary prime divisors of the variable supplier's quotient are
distinct and already spent on that supplier. -/
namespace OMA.SupplierQuotient43
open Finset Thirteen43Other Thirteen43Odd

abbrev share (q : ℕ) := (q+1)/43
def ordinary (q : ℕ) := (((share q).primeFactors).erase 2).erase 3

private theorem share_pos {q : ℕ} (edge : 43 ∣ q+1) : 0 < share q := by
  have exactShare := Nat.mul_div_cancel' edge
  change 0 < (q+1)/43
  omega

/-- Factor-by-factor accounting for the binary seed, quotient and shifts. -/
theorem ledger {a q r : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (r2 : r≠2) :
    (2^a+1).factorization r+(share q).factorization r+(∑p∈V,(p+1).factorization r) =
      (if 3=r then 8 else 0)+(if q=r then 1 else 0)+(if r∈V then 1 else 0) := by
  have w := factor_balance qp (fun p m => (pr p m).1) eqn r r2
  have nz := (share_pos edge).ne'
  change (((2^a+1)*2^19*(share q)).factorization r)+(∑p∈V,(p+1).factorization r)=_ at w
  simpa only [Nat.factorization_mul (a:=(2^a+1)*2^19) (by positivity) nz,
      Nat.factorization_mul (a:=2^a+1) (b:=(2:ℕ)^19) (Nat.succ_ne_zero _) (pow_ne_zero _ (by decide)),
      Nat.prime_two.factorization_pow,Finsupp.add_apply,Finsupp.single_apply,
      if_neg (Ne.symm r2),add_zero] using w

private theorem share_avoids_q {q : ℕ} (qp : q.Prime) (edge : 43 ∣ q+1) :
    ¬q ∣ share q := by
  intro h
  have whole := h.trans (Nat.div_dvd_of_dvd edge)
  exact qp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_refl q)).mpr whole)

/-- Every ordinary prime in the quotient occurs once in V. It divides
neither the binary source nor any of the remaining ordinary shifts. -/
theorem allocated {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (r : ℕ) (m : r∈ordinary q) :
    r∈V ∧ (share q).factorization r=1 ∧ ¬r ∣ 2^a+1 ∧ ∀p∈V,¬r ∣ p+1 := by
  obtain ⟨r3,other⟩ := mem_erase.mp m
  obtain ⟨r2,factor⟩ := mem_erase.mp other
  obtain ⟨rp,div,nz⟩ := Nat.mem_primeFactors.mp factor
  have rq : r≠q := fun same => share_avoids_q qp edge (same ▸ div)
  have val := ledger qp edge pr eqn r2
  simp only [if_neg r3.symm,if_neg rq.symm,zero_add] at val
  have paid := rp.factorization_pos_of_dvd nz div
  have active : r∈V := by
    by_contra missing
    rw [if_neg missing] at val
    omega
  rw [if_pos active] at val
  refine ⟨active,by omega,?_,?_⟩
  · intro hit
    have pos : 0 < (2^a+1).factorization r := rp.factorization_pos_of_dvd (n:=2^a+1) (Nat.succ_ne_zero _) hit
    omega
  · intro p pm hit
    have pos : 0 < (p+1).factorization r := rp.factorization_pos_of_dvd (n:=p+1) (Nat.succ_ne_zero _) hit
    have inc := single_le_sum (f:=fun j : ℕ => (j+1).factorization r) (fun _ _ => Nat.zero_le _) pm
    omega

private theorem split_factor (T : Finset ℕ) (f : ℕ → ℕ) (p : ℕ) (off : p∉T → f p=1) :
    (∏r∈T,f r)=f p*(∏r∈T.erase p,f r) := by
  by_cases m : p∈T
  · exact (mul_prod_erase T f m).symm
  · rw [erase_eq_of_notMem m,off m,one_mul]

/-- The exact ordinary cofactor is a product over distinct, unshared
ordinary predecessors, with the full powers of two and three exposed. -/
theorem quotient_product {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    q+1 = 43*2^((share q).factorization 2)*3^((share q).factorization 3)*(∏p∈ordinary q,p) := by
  let f := fun p : ℕ => p^(share q).factorization p
  have off (p : ℕ) (m : p∉(share q).primeFactors) : f p=1 := by
    have zero : (share q).factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa only [Nat.support_factorization] using m)
    simp [f,zero]
  have part2 := split_factor (share q).primeFactors f 2 (off 2)
  have part3 := split_factor ((share q).primeFactors.erase 2) f 3 (fun absent => off 3
    (fun present => absent (mem_erase.mpr ⟨by decide,present⟩)))
  have plain : (∏p∈ordinary q,f p)=(∏p∈ordinary q,p) :=
    prod_congr rfl (fun p m => by rw [show f p=p^(share q).factorization p from rfl,(allocated qp edge pr eqn p m).2.1,pow_one])
  have all := Nat.prod_primeFactors_pow_factorization (share_pos edge).ne'
  change share q=∏p∈(share q).primeFactors,f p at all
  rw [part2,part3] at all
  change share q=f 2*(f 3*(∏p∈ordinary q,f p)) at all
  rw [plain] at all
  have exactShare : 43 * share q=q+1 := Nat.mul_div_cancel' edge
  calc
    q+1=43*(share q) := exactShare.symm
    _=43*(f 2*(f 3*(∏p∈ordinary q,p))) := by rw [←all]
    _=_ := by dsimp [f];ring

/-- The ternary valuation left over for all V-shifts after removing the
binary seed and the actual quotient is exact. -/
theorem three_budget {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (size : 1031 ≤ q)
    (edge : 43 ∣ q+1) (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    (2^a+1).factorization 3 + (share q).factorization 3 + (∑v∈V,(v+1).factorization 3) = 8 := by
  have absent : 3∉V := fun m => (pr 3 m).2.1 (by decide)
  simpa only [if_pos rfl,if_true,if_neg (show q≠3 by omega),if_neg absent,add_zero] using
    (ledger qp edge pr eqn (by decide : 3≠2))

end OMA.SupplierQuotient43
end

section
/- Distinct incoming branches of the variable 43 supplier. -/
namespace OMA.SupplierQuotient43
open Finset Thirteen43Other Thirteen43Odd

abbrev trail (V : Finset ℕ) (u v : ℕ) :=
  Relation.ReflTransGen (fun x y : ℕ => y∈V ∧ x ∣ y+1) u v

private theorem excluded_small {q r : ℕ} (ok : allowed q r) : r≠2 ∧ r≠3 ∧ 19 < r := by
  have small : ∀i:Fin 20,¬Thirteen43ResidualPhases.permitted i.val := by decide +kernel
  have low : 19<r := by
    by_contra! bad
    exact small ⟨r,by omega⟩ ⟨ok.1,ok.2.1⟩
  exact ⟨by omega,by omega,low⟩

private theorem supported {a q r v : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (rp : r.Prime) (r2 : r≠2)
    (r3 : r≠3) (rq : r≠q) (vm : v∈V) (rd : r ∣ v+1) : r∈V := by
  by_contra off
  have val := ledger qp edge pr eqn r2
  simp only [if_neg r3.symm,if_neg rq.symm,if_neg off,add_zero] at val
  have pos : 0 < (v+1).factorization r := rp.factorization_pos_of_dvd (n:=v+1) (Nat.succ_ne_zero _) rd
  have cap := single_le_sum (f:=fun j : ℕ => (j+1).factorization r) (fun _ _ => Nat.zero_le _) vm
  omega

private theorem unique_next {a q x u v : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (xm : x∈V) (um : u∈V) (vm : v∈V)
    (xu : x ∣ u+1) (xv : x ∣ v+1) : u=v := by
  by_contra ne
  obtain ⟨x2,x3,_⟩ := excluded_small (pr _ xm)
  have val := ledger qp edge pr eqn x2
  simp only [if_neg x3.symm,if_neg (pr _ xm).2.2.symm,if_pos xm,zero_add] at val
  have one : 0 < (u+1).factorization x := (pr _ xm).1.factorization_pos_of_dvd (n:=u+1) (Nat.succ_ne_zero _) xu
  have two : 0 < (v+1).factorization x := (pr _ xm).1.factorization_pos_of_dvd (n:=v+1) (Nat.succ_ne_zero _) xv
  have cap := single_le_sum (f:=fun j : ℕ => (j+1).factorization x) (fun _ _ => Nat.zero_le _)
    (show v∈V.erase u from mem_erase.mpr ⟨Ne.symm ne,vm⟩)
  have sum := sum_erase_add V (fun j : ℕ => (j+1).factorization x) um
  omega

private theorem common_start {a q x r s : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (xm : x∈V) (rm : r∈ordinary q)
    (sm : s∈ordinary q) (one : trail V x r) (two : trail V x s) : r=s := by
  induction one using Relation.ReflTransGen.head_induction_on with
  | refl =>
    obtain same|⟨c,step,_⟩ := two.cases_head
    · exact same
    · exact ((allocated qp edge pr eqn _ rm).2.2.2 c step.1 step.2).elim
  | @head x c step _ ih =>
    obtain same|⟨d,next,walk⟩ := two.cases_head
    · subst x
      exact ((allocated qp edge pr eqn _ sm).2.2.2 c step.1 step.2).elim
    · have same := unique_next qp edge pr eqn xm step.1 next.1 step.2 next.2
      subst d
      exact ih step.1 walk

private theorem leaf_exists {a q r : ℕ} {V : Finset ℕ} (qp : q.Prime) (edge : 43 ∣ q+1)
    (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (rm : r∈V) (rq : r < q) :
    ∃x∈V,trail V x r ∧ x ≤ r ∧ (3 ∣ x+1 ∨ ∃h : ℕ,5 ≤ h ∧ Odd h ∧ x+1=2^h) := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    obtain ⟨r2,_,low⟩ := excluded_small (pr _ rm)
    have rp := (pr _ rm).1
    by_cases paid : 3 ∣ r+1
    · exact ⟨r,rm,.refl,le_rfl,Or.inl paid⟩
    obtain ⟨h,y,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero r)
    change r+1=2^h*y at shape
    by_cases pure : y=1
    · have val : r+1=2^h := by simpa [pure] using shape
      have high : 5 ≤ h := by
        by_contra! narrow
        have e := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (by omega : h ≤ 4)
        omega
      have re : 2^h-1=r := by omega
      have hp := (Nat.prime_of_pow_sub_one_prime (by omega : h≠1) (re ▸ rp)).2
      exact ⟨r,rm,.refl,le_rfl,Or.inr ⟨h,high,hp.odd_of_ne_two (by omega),val⟩⟩
    · obtain ⟨p,pp,div⟩ := Nat.exists_prime_and_dvd pure
      have p2 : p≠2 := by rintro rfl;obtain ⟨k,hk⟩ := odd;omega
      have rd : p ∣ r+1 := div.trans (shape ▸ dvd_mul_left y _)
      have p3 : p≠3 := fun same => paid (same ▸ rd)
      have dbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le pp p2 rp r2 rd
      have smaller : p < r := by have := pp.two_le;omega
      have pq : p < q := smaller.trans rq
      have pm := supported qp edge pr eqn pp p2 p3 pq.ne rm rd
      obtain ⟨x,m,w,le,alt⟩ := ih p smaller pm pq
      exact ⟨x,m,w.tail ⟨rm,rd⟩,le.trans smaller.le,alt⟩

/-- The distinct quotient primes have different ordinary predecessors.
Each predecessor either consumes a factor of three, or is a Mersenne prime. -/
theorem quotient_ancestors {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (size : 1031 ≤ q)
    (edge : 43 ∣ q+1) (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    ∃f : ℕ → ℕ, Set.InjOn f (ordinary q) ∧ ∀r∈ordinary q,
      f r∈V ∧ trail V (f r) r ∧ f r ≤ r ∧
      (3 ∣ f r+1 ∨ ∃h : ℕ,5 ≤ h ∧ Odd h ∧ f r+1=2^h) := by
  classical
  have find (r : ℕ) (m : r∈ordinary q) := by
    have val := (Nat.mem_primeFactors.mp (mem_erase.mp (mem_erase.mp m).2).2).2
    have le := Nat.le_of_dvd (Nat.pos_of_ne_zero val.2) val.1
    have rq : r < q := by change r ≤ (q+1)/43 at le;omega
    exact leaf_exists qp edge pr eqn (allocated qp edge pr eqn r m).1 rq
  let f (r : ℕ) := if m : r∈ordinary q then (find r m).choose else 0
  have ok (r : ℕ) (m : r∈ordinary q) : f r∈V ∧ trail V (f r) r ∧ f r ≤ r ∧
      (3 ∣ f r+1 ∨ ∃h : ℕ,5 ≤ h ∧ Odd h ∧ f r+1=2^h) := by
    simpa only [f,dif_pos m] using (find r m).choose_spec
  refine ⟨f,?_,ok⟩
  intro x mx y my same
  have wy := (ok y my).2.1
  rw [←same] at wy
  exact common_start qp edge pr eqn (ok x mx).1 mx my (ok x mx).2.1 wy

/-- After charging each non-Mersenne predecessor to a real factor of three,
the remaining m quotient branches require a product of size at least
2^(m(m+3)). The bound uses the actual ternary costs of q and of the seed. -/
theorem quotient_branch_mass {a q : ℕ} {V : Finset ℕ} (qp : q.Prime) (size : 1031 ≤ q)
    (edge : 43 ∣ q+1) (pr : ∀p∈V,allowed q p) (eqn : balance a q V) :
    let m := (ordinary q).card - (8-(share q).factorization 3-(2^a+1).factorization 3)
    2^(m*(m+3)) ≤ ∏r∈ordinary q,r := by
  classical
  let P := ordinary q
  obtain ⟨f,inj,ok⟩ := quotient_ancestors qp size edge pr eqn
  let B := P.filter fun r => 3 ∣ f r+1
  let C := P\B
  let F := V.filter fun x => 3 ∣ x+1
  have bs : B⊆P := filter_subset _ _
  have cs : C⊆P := sdiff_subset
  have im : B.image f ⊆ F := by
    intro x xm
    obtain ⟨r,rm,rfl⟩ := mem_image.mp xm
    exact mem_filter.mpr ⟨(ok _ (bs rm)).1,(mem_filter.mp rm).2⟩
  have countB : (B.image f).card=B.card :=
    card_image_of_injOn (fun _ m _ n same => inj (bs m) (bs n) same)
  have budget : F.card ≤ ∑v∈V,(v+1).factorization 3 := by
    calc
      F.card = ∑x∈F,1 := by simp
      _ ≤ ∑x∈F,(x+1).factorization 3 := by
        apply sum_le_sum; intro x xm
        exact Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) (mem_filter.mp xm).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
  have used := three_budget qp size edge pr eqn
  have bcap : B.card ≤ 8-(share q).factorization 3-(2^a+1).factorization 3 := by
    have less := card_le_card im
    omega
  have ex (r : ℕ) (m : r∈C) : ∃j : ℕ,5 ≤ j ∧ Odd j ∧ f r+1=2^j := by
    rcases (ok r (cs m)).2.2.2 with pay|pure
    · exact False.elim ((mem_sdiff.mp m).2 (mem_filter.mpr ⟨cs m,pay⟩))
    · exact pure
  let h (r : ℕ) := if m : r∈C then (ex r m).choose else 0
  have spec (r : ℕ) (m : r∈C) : 5 ≤ h r ∧ Odd (h r) ∧ f r+1=2^(h r) := by
    simpa only [h,dif_pos m] using (ex r m).choose_spec
  have hinj : Set.InjOn h C := by
    intro x mx y my eq
    apply inj (cs mx) (cs my)
    have equal : f x+1=f y+1 := (spec x mx).2.2.trans (eq ▸ (spec y my).2.2.symm)
    omega
  let H := C.image h
  have hcount : H.card=C.card := card_image_of_injOn hinj
  have separated := distinct_mersenne_exponents (H:=H) (fun j m => by
    obtain ⟨r,mr,rfl⟩ := mem_image.mp m
    exact ⟨(spec r mr).1,(spec r mr).2.1⟩)
  have hsum : (∑j∈H,j)=∑r∈C,h r := sum_image (fun _ mx _ my e => hinj mx my e)
  have sh : (∑r∈C,(h r-1))+C.card = ∑r∈C,h r := by
    calc
      (∑r∈C,(h r-1))+C.card = (∑r∈C,(h r-1))+(∑r∈C,1) := by simp
      _ = ∑r∈C,(h r-1+1) := sum_add_distrib.symm
      _ = _ := sum_congr rfl (fun r m => by have := (spec r m).1;omega)
  rw [hcount,hsum] at separated
  have exponent : C.card*(C.card+3) ≤ ∑r∈C,(h r-1) := by nlinarith only [sh,separated]
  have cardC : C.card=P.card-B.card := card_sdiff_of_subset bs
  let m := P.card-(8-(share q).factorization 3-(2^a+1).factorization 3)
  have inc : m ≤ C.card := by dsimp [m];omega
  change 2^(m*(m+3)) ≤ ∏r∈P,r
  calc
    2^(m*(m+3)) ≤ 2^(∑r∈C,(h r-1)) := Nat.pow_le_pow_right (by decide)
      ((Nat.mul_le_mul inc (Nat.add_le_add_right inc 3)).trans exponent)
    _ = ∏r∈C,2^(h r-1) := (prod_pow_eq_pow_sum C (fun r => h r-1) 2).symm
    _ ≤ ∏r∈C,r := by
      apply prod_le_prod (fun _ _ => Nat.zero_le _)
      intro r mr
      have step := (spec r mr).2.2
      have floor := (spec r mr).1
      have comp : h r=h r-1+1 := by omega
      have double : 2^(h r)=2^(h r-1)*2 := by
        calc
          2^(h r)=2^(h r-1+1) := congrArg (fun j : ℕ => (2:ℕ)^j) comp
          _=_ := pow_succ _ _
      have pos : 0 < (2:ℕ)^(h r-1) := by positivity
      have le := (ok r (cs mr)).2.2.1
      omega
    _ ≤ _ := prod_le_prod_of_subset_of_one_le cs (fun _ _ => Nat.zero_le _)
      (fun r mr _ => (pr r (allocated qp edge pr eqn r mr).1).1.pos)

end OMA.SupplierQuotient43
end

section
/- Direct and indirect routes of the variable 43 supplier, with its ordinary
input primes and its inherited lower source balances. -/
namespace OMA.Thirteen43Other
open Finset

abbrev Inputs (a q : ℕ) (V : Finset ℕ) :=
  q+1=43*2^(((q+1)/43).factorization 2)*3^(((q+1)/43).factorization 3)*(∏r∈SupplierQuotient43.ordinary q,r) ∧
  (∀r∈SupplierQuotient43.ordinary q,r∈V ∧ ((q+1)/43).factorization r=1 ∧ ¬r∣2^a+1 ∧ ∀p∈V,¬r∣p+1) ∧
  (let P := SupplierQuotient43.ordinary q; let m := P.card-(8-((q+1)/43).factorization 3-(2^a+1).factorization 3); 2^(m*(m+3))≤∏r∈P,r) ∧
  (∀u t:ℕ,14≤u → u<a → a=u*t → Odd t → (∃W⊆V,balance u q W) ∧ (q∣2^a+1 ↔ q∣2^u+1))

abbrev Direct (a q : ℕ) (V : Finset ℕ) := q∣2^a+1 ∧ q%8≠7 ∧ q≠2^a+1 ∧ 3*q≠2^a+1 ∧
  (Odd a → a.Prime ∧ 2*a∣q-1 ∧ ∃r∈V,r≠q ∧ q*r∣(2^a+1)/3 ∧ 2*a∣r-1) ∧
  (∀h:ℕ,3≤h → 2^h∣a → 2^(h+2)∣q-1) ∧ (1048576∣a → 20384317441≤q)

abbrev Indirect (a q : ℕ) (V : Finset ℕ) := ¬q∣2^a+1 ∧ (∃g∈V,q∣g+1 ∧ 2*q≤g+1) ∧
  (q%840=191 → ∃x∈insert q V,∃y∈V,PureWalk (insert q V) q x ∧ (x=q ∨ x%120=103) ∧ x<y ∧
    (3*x∣y+1 ∨ ∃p∈V,p≠x ∧ p*x∣y+1))

/-- The registered quotient balance has one of two arithmetically restricted supplier routes. -/
theorem classify {a q : ℕ} {V : Finset ℕ} (floor : 18≤a) (qp : q.Prime) (size : 1031≤q)
    (edge : 43∣q+1) (pr : ∀p∈V,allowed q p) (eqn : balance a q V) (no43 : ¬43∣2^a+1)
    (clean : ∀v∈V,¬43∣v+1) : Inputs a q V ∧ (Direct a q V ∨ Indirect a q V) := by
  refine ⟨⟨SupplierQuotient43.quotient_product qp edge pr eqn,SupplierQuotient43.allocated qp edge pr eqn,SupplierQuotient43.quotient_branch_mass qp size edge pr eqn,
    fun _ _ low more eq od=>inherited_odd_index qp size edge pr eqn low more eq od⟩,?_⟩
  by_cases seed : q∣2^a+1
  · obtain ⟨off,three⟩ := proper_supplier floor size edge pr eqn
    exact Or.inl ⟨seed,fun res=>seven_never_seed qp res seed,off,three,fun od=>direct_odd_pair floor od qp size edge pr eqn no43 seed,
      fun _ low divides=>Thirteen43Sinks773.deep_endpoint_period low divides qp (by omega) seed,
      fun deep=>direct_deep_lower qp size edge pr eqn deep seed⟩
  · obtain ⟨ok,original⟩ := restored qp size edge pr eqn
    obtain ⟨g,gm,succ⟩ := next ok original (mem_insert_self q V) seed
    have large := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le qp (by omega) (ok g gm).1 (ok g gm).2.1 succ
    have mV := (mem_insert.mp gm).resolve_left (by omega)
    exact Or.inr ⟨seed,⟨g,mV,succ,large⟩,fun cls=>forced_fork_class qp size edge cls pr eqn clean⟩

end OMA.Thirteen43Other
end

set_option maxRecDepth 8192 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R1.H1 := by
  refine ⟨18,le_rfl,?_⟩
  intro a q V
  dsimp only
  intro prime range edge _ _ _ _ _ pr seed bal shifts _ large
  have size : 1031≤q := by rcases range with eq|big <;> omega
  exact OMA.Thirteen43Other.classify large prime size edge pr bal seed.2 (fun p m=>(shifts p m).2)
