import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Fermat
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.LucasLehmer

/-! A witness to the four shapes within three exponent steps. -/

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

private theorem firstPrime59 : Nat.Prime 59 := by norm_num

private theorem firstPrime67 : Nat.Prime 67 := by norm_num

private theorem firstPrime113 : Nat.Prime 113 := by norm_num

private theorem firstPrime1259 : Nat.Prime 1259 := by norm_num

private theorem firstPrime11621 : Nat.Prime 11621 := by norm_num

private theorem firstPrime2 : Nat.Prime 2 := by norm_num

private theorem firstPrime3 : Nat.Prime 3 := by norm_num

private theorem firstPrime23 : Nat.Prime 23 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime36709 : Nat.Prime 36709 := by
  let fs : List ℕ := [2,2,3,7,19,23]
  refine Pratt.certify (p:=36709) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=36709) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=19 ∨ q=23 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=36708) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=31437) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=2697) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime19,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=6879) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime23,?_⟩
      rw [Pratt.binary_pow (p:=36709) (g:=2) (r:=34566) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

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
private theorem firstPrime114689 : Nat.Prime 114689 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,7]
  refine Pratt.certify (p:=114689) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=114689) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=114689) (g:=3) (r:=114688) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=114689) (g:=3) (r:=72185) 15 (by decide +kernel) (by decide +kernel)]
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

set_option maxRecDepth 32768 in
private theorem firstPrime13631489 : Nat.Prime 13631489 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,13]
  refine Pratt.certify (p:=13631489) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=13631489) (g:=15) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=13631489) (g:=15) (r:=13631488) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime13,?_⟩
      rw [Pratt.binary_pow (p:=13631489) (g:=15) (r:=5216385) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime11131 : Nat.Prime 11131 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime45592577 : Nat.Prime 45592577 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,11131]
  refine Pratt.certify (p:=45592577) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=45592577) (g:=3) (r:=1) 26 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11131 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=45592577) (g:=3) (r:=45592576) 25 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime11131,?_⟩
      rw [Pratt.binary_pow (p:=45592577) (g:=3) (r:=6181419) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime825753601 : Nat.Prime 825753601 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,5,7]
  refine Pratt.certify (p:=825753601) (g:=23) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=825753601) (g:=23) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=7 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=825753600) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=769286199) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=50952529) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=825753601) (g:=23) (r:=709772069) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime193 : Nat.Prime 193 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime1214251009 : Nat.Prime 1214251009 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,193]
  refine Pratt.certify (p:=1214251009) (g:=7) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1) 31 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=193 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1214251008) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=1178454085) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime193,?_⟩
      rw [Pratt.binary_pow (p:=1214251009) (g:=7) (r:=566651089) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime1201 : Nat.Prime 1201 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime33629 : Nat.Prime 33629 := by
  let fs : List ℕ := [2,2,7,1201]
  refine Pratt.certify (p:=33629) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=33629) (g:=2) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=7 ∨ q=1201 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=33628) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime7,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=22631) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1201,?_⟩
      rw [Pratt.binary_pow (p:=33629) (g:=2) (r:=8778) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime70525124609 : Nat.Prime 70525124609 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,33629]
  refine Pratt.certify (p:=70525124609) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=70525124609) (g:=3) (r:=1) 37 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=33629 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=70525124609) (g:=3) (r:=70525124608) 36 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime33629,?_⟩
      rw [Pratt.binary_pow (p:=70525124609) (g:=3) (r:=41758406289) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime11 : Nat.Prime 11 := by norm_num

private theorem firstPrime103 : Nat.Prime 103 := by norm_num

private theorem firstPrime1217 : Nat.Prime 1217 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime752107 : Nat.Prime 752107 := by
  let fs : List ℕ := [2,3,103,1217]
  refine Pratt.certify (p:=752107) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=752107) (g:=2) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=103 ∨ q=1217 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=752106) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=602144) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime103,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=10481) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1217,?_⟩
      rw [Pratt.binary_pow (p:=752107) (g:=2) (r:=746396) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime2710954639361 : Nat.Prime 2710954639361 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,5,11,752107]
  refine Pratt.certify (p:=2710954639361) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=1) 42 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=11 ∨ q=752107 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=2710954639360) 41 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=578004030706) 39 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime11,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=1306675758872) 38 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime752107,?_⟩
      rw [Pratt.binary_pow (p:=2710954639361) (g:=3) (r:=213065350207) 22 (by decide +kernel) (by decide +kernel)]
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

private theorem firstPrime18773 : Nat.Prime 18773 := by norm_num

private theorem firstPrime1013 : Nat.Prime 1013 := by norm_num

private theorem firstPrime71 : Nat.Prime 71 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime75403 : Nat.Prime 75403 := by
  let fs : List ℕ := [2,3,3,59,71]
  refine Pratt.certify (p:=75403) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=75403) (g:=3) (r:=1) 17 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=59 ∨ q=71 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=75402) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=45096) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime59,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=31449) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime71,?_⟩
      rw [Pratt.binary_pow (p:=75403) (g:=3) (r:=6569) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime611065913 : Nat.Prime 611065913 := by
  let fs : List ℕ := [2,2,2,1013,75403]
  refine Pratt.certify (p:=611065913) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=611065913) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=1013 ∨ q=75403 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=611065912) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime1013,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=340408484) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime75403,?_⟩
      rw [Pratt.binary_pow (p:=611065913) (g:=3) (r:=306963438) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime206487726925483 : Nat.Prime 206487726925483 := by
  let fs : List ℕ := [2,3,3,18773,611065913]
  refine Pratt.certify (p:=206487726925483) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=1) 48 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=18773 ∨ q=611065913 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=206487726925482) 47 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=2152959480421) 46 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime18773,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=204828111120102) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime611065913,?_⟩
      rw [Pratt.binary_pow (p:=206487726925483) (g:=2) (r:=51630314293860) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem firstPrime157 : Nat.Prime 157 := by norm_num

private theorem firstPrime719 : Nat.Prime 719 := by norm_num

private theorem firstPrime16747 : Nat.Prime 16747 := by norm_num

set_option maxRecDepth 32768 in
private theorem firstPrime3853149761 : Nat.Prime 3853149761 := by
  let fs : List ℕ := [2,2,2,2,2,2,5,719,16747]
  refine Pratt.certify (p:=3853149761) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=3853149761) (g:=6) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=719 ∨ q=16747 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3853149760) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime5,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=2694843562) 30 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime719,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=803003822) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime16747,?_⟩
      rw [Pratt.binary_pow (p:=3853149761) (g:=6) (r:=3140195378) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem firstPrime1238926361552897 : Nat.Prime 1238926361552897 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,157,3853149761]
  refine Pratt.certify (p:=1238926361552897) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1) 51 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=157 ∨ q=3853149761 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨firstPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=1238926361552896) 50 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime157,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=196133765836405) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨firstPrime3853149761,?_⟩
      rw [Pratt.binary_pow (p:=1238926361552897) (g:=3) (r:=437771075092802) 19 (by decide +kernel) (by decide +kernel)]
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

private theorem no8 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^8)≠2^8 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime1238926361552897 (by decide) (odd_seed residue (fermat_witness (q:=1238926361552897) (k:=8) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime206487726925483 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime11621 (by decide) h1 (by decide)
  have h3 := child_mem pr bal firstPrime13 (by decide) h2 (by decide)
  exact (pr _ h3).2.2.2.2 (by decide)

private theorem no9 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^9)≠2^9 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2424833 (by decide) (odd_seed residue (fermat_witness (q:=2424833) (k:=9) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime1259 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no10 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^10)≠2^10 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime45592577 (by decide) (odd_seed residue (fermat_witness (q:=45592577) (k:=10) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime36709 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no11 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^11)≠2^11 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime319489 (by decide) (odd_seed residue (fermat_witness (q:=319489) (k:=11) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no12 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^12)≠2^12 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime114689 (by decide) (odd_seed residue (fermat_witness (q:=114689) (k:=12) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no13 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^13)≠2^13 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime2710954639361 (by decide) (odd_seed residue (fermat_witness (q:=2710954639361) (k:=13) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime59 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime5 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no15 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^15)≠2^15 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime1214251009 (by decide) (odd_seed residue (fermat_witness (q:=1214251009) (k:=15) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no16 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^16)≠2^16 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime825753601 (by decide) (odd_seed residue (fermat_witness (q:=825753601) (k:=16) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime113 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime19 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no17 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^17)≠2^17 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime31065037602817 (by decide) (odd_seed residue (fermat_witness (q:=31065037602817) (k:=17) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime67 (by decide) h0 (by decide)
  have h2 := child_mem pr bal firstPrime17 (by decide) h1 (by decide)
  exact (pr _ h2).2.2.2.2 (by decide)

private theorem no18 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^18)≠2^18 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime13631489 (by decide) (odd_seed residue (fermat_witness (q:=13631489) (k:=18) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

private theorem no19 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) : a%(2*2^19)≠2^19 := by
  intro residue
  have h0 := seed_mem pr bal firstPrime70525124609 (by decide) (odd_seed residue (fermat_witness (q:=70525124609) (k:=19) (by decide +kernel)))
  have h1 := child_mem pr bal firstPrime5 (by decide) h0 (by decide)
  exact (pr _ h1).2.2.2.2 (by decide)

theorem excluded_fermat_indices {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) (bal : Balance a U) :
    ∀k∈({7,8,9,10,11,12,13,15,16,17,18,19} : Finset ℕ), a%(2*2^k)≠2^k := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact no7 pr bal
  · exact no8 pr bal
  · exact no9 pr bal
  · exact no10 pr bal
  · exact no11 pr bal
  · exact no12 pr bal
  · exact no13 pr bal
  · exact no15 pr bal
  · exact no16 pr bal
  · exact no17 pr bal
  · exact no18 pr bal
  · exact no19 pr bal

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem fourteenPrime11 : Nat.Prime 11 := by norm_num

private theorem fourteenPrime2551 : Nat.Prime 2551 := by norm_num

private theorem fourteenPrime2 : Nat.Prime 2 := by norm_num

private theorem fourteenPrime3 : Nat.Prime 3 := by norm_num

private theorem fourteenPrime7 : Nat.Prime 7 := by norm_num

private theorem fourteenPrime13 : Nat.Prime 13 := by norm_num

private theorem fourteenPrime1571 : Nat.Prime 1571 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime1715533 : Nat.Prime 1715533 := by
  let fs : List ℕ := [2,2,3,7,13,1571]
  refine Pratt.certify (p:=1715533) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=1715533) (g:=11) (r:=1) 21 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=13 ∨ q=1571 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1715532) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1062699) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime7,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=506062) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime13,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=1443714) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1571,?_⟩
      rw [Pratt.binary_pow (p:=1715533) (g:=11) (r:=497554) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime603867617 : Nat.Prime 603867617 := by
  let fs : List ℕ := [2,2,2,2,2,11,1715533]
  refine Pratt.certify (p:=603867617) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=603867617) (g:=3) (r:=1) 30 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=11 ∨ q=1715533 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=603867616) 29 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime11,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=218029995) 26 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1715533,?_⟩
      rw [Pratt.binary_pow (p:=603867617) (g:=3) (r:=321754386) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime5 : Nat.Prime 5 := by norm_num

private theorem fourteenPrime127 : Nat.Prime 127 := by norm_num

private theorem fourteenPrime17 : Nat.Prime 17 := by norm_num

private theorem fourteenPrime31 : Nat.Prime 31 := by norm_num

private theorem fourteenPrime401 : Nat.Prime 401 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime845309 : Nat.Prime 845309 := by
  let fs : List ℕ := [2,2,17,31,401]
  refine Pratt.certify (p:=845309) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=845309) (g:=2) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=17 ∨ q=31 ∨ q=401 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=845308) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime17,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=439700) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime31,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=408541) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime401,?_⟩
      rw [Pratt.binary_pow (p:=845309) (g:=2) (r:=843811) 12 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime9661881871 : Nat.Prime 9661881871 := by
  let fs : List ℕ := [2,3,3,5,127,845309]
  refine Pratt.certify (p:=9661881871) (g:=11) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9661881871) (g:=11) (r:=1) 34 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=5 ∨ q=127 ∨ q=845309 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=9661881870) 33 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=3357650980) 32 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=4559789779) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime127,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=3475361764) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime845309,?_⟩
      rw [Pratt.binary_pow (p:=9661881871) (g:=11) (r:=41311167) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime941 : Nat.Prime 941 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime553309 : Nat.Prime 553309 := by
  let fs : List ℕ := [2,2,3,7,7,941]
  refine Pratt.certify (p:=553309) (g:=6) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=553309) (g:=6) (r:=1) 20 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=7 ∨ q=941 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=553308) 19 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=521952) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime7,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=178345) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime941,?_⟩
      rw [Pratt.binary_pow (p:=553309) (g:=6) (r:=162011) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime9959563 : Nat.Prime 9959563 := by
  let fs : List ℕ := [2,3,3,553309]
  refine Pratt.certify (p:=9959563) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=9959563) (g:=2) (r:=1) 24 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=553309 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=9959562) 23 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=9143068) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime553309,?_⟩
      rw [Pratt.binary_pow (p:=9959563) (g:=2) (r:=262144) 5 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime1439 : Nat.Prime 1439 := by norm_num

private theorem fourteenPrime3463 : Nat.Prime 3463 := by norm_num

private theorem fourteenPrime2833 : Nat.Prime 2833 := by norm_num

private theorem fourteenPrime47 : Nat.Prime 47 := by norm_num

private theorem fourteenPrime1103 : Nat.Prime 1103 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime518411 : Nat.Prime 518411 := by
  let fs : List ℕ := [2,5,47,1103]
  refine Pratt.certify (p:=518411) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=518411) (g:=2) (r:=1) 19 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=5 ∨ q=47 ∨ q=1103 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=518410) 18 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=19049) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime47,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=124301) 14 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1103,?_⟩
      rw [Pratt.binary_pow (p:=518411) (g:=2) (r:=282182) 9 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime2937316727 : Nat.Prime 2937316727 := by
  let fs : List ℕ := [2,2833,518411]
  refine Pratt.certify (p:=2937316727) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=2937316727) (g:=5) (r:=1) 32 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=2833 ∨ q=518411 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=2937316726) 31 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime2833,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=559649464) 20 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime518411,?_⟩
      rw [Pratt.binary_pow (p:=2937316727) (g:=5) (r:=1096917264) 13 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime761145015334071629 : Nat.Prime 761145015334071629 := by
  let fs : List ℕ := [2,2,13,1439,3463,2937316727]
  refine Pratt.certify (p:=761145015334071629) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=1) 60 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=13 ∨ q=1439 ∨ q=3463 ∨ q=2937316727 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=761145015334071628) 59 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime13,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=338322455532595746) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime1439,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=329189789386551514) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3463,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=294223303145502828) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime2937316727,?_⟩
      rw [Pratt.binary_pow (p:=761145015334071629) (g:=2) (r:=48063209786497848) 28 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime107 : Nat.Prime 107 := by norm_num

private theorem fourteenPrime293 : Nat.Prime 293 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime188107 : Nat.Prime 188107 := by
  let fs : List ℕ := [2,3,107,293]
  refine Pratt.certify (p:=188107) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=188107) (g:=3) (r:=1) 18 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=107 ∨ q=293 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=188106) 17 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=85322) 16 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime107,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=279) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime293,?_⟩
      rw [Pratt.binary_pow (p:=188107) (g:=3) (r:=51751) 10 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime6269 : Nat.Prime 6269 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime50153 : Nat.Prime 50153 := by
  let fs : List ℕ := [2,2,2,6269]
  refine Pratt.certify (p:=50153) (g:=3) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=50153) (g:=3) (r:=1) 16 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=6269 := by decide +kernel
    rcases which q hq with rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=50153) (g:=3) (r:=50152) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime6269,?_⟩
      rw [Pratt.binary_pow (p:=50153) (g:=3) (r:=6561) 4 (by decide +kernel) (by decide +kernel)]
      decide +kernel

private theorem fourteenPrime179 : Nat.Prime 179 := by norm_num

private theorem fourteenPrime5227 : Nat.Prime 5227 := by norm_num

set_option maxRecDepth 32768 in
private theorem fourteenPrime5613799 : Nat.Prime 5613799 := by
  let fs : List ℕ := [2,3,179,5227]
  refine Pratt.certify (p:=5613799) (g:=15) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=5613799) (g:=15) (r:=1) 23 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=179 ∨ q=5227 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=5613798) 22 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=3315339) 21 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime179,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=34794) 15 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5227,?_⟩
      rw [Pratt.binary_pow (p:=5613799) (g:=15) (r:=3424730) 11 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime643620696810643 : Nat.Prime 643620696810643 := by
  let fs : List ℕ := [2,3,3,127,50153,5613799]
  refine Pratt.certify (p:=643620696810643) (g:=2) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=1) 50 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=127 ∨ q=50153 ∨ q=5613799 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=643620696810642) 49 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=11262356464105) 48 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime127,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=371599021910739) 43 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime50153,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=250277297141578) 34 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime5613799,?_⟩
      rw [Pratt.binary_pow (p:=643620696810643) (g:=2) (r:=497809978569278) 27 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime8717008205877092841673 : Nat.Prime 8717008205877092841673 := by
  let fs : List ℕ := [2,2,2,3,3,188107,643620696810643]
  refine Pratt.certify (p:=8717008205877092841673) (g:=10) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=1) 73 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=188107 ∨ q=643620696810643 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=8717008205877092841672) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=7343390186032111538464) 72 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime188107,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=2202464808706072287353) 56 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime643620696810643,?_⟩
      rw [Pratt.binary_pow (p:=8717008205877092841673) (g:=10) (r:=7313602266967842624858) 24 (by decide +kernel) (by decide +kernel)]
      decide +kernel

set_option maxRecDepth 32768 in
private theorem fourteenPrime116928085873074369829035993834596371340386703423373313 : Nat.Prime 116928085873074369829035993834596371340386703423373313 := by
  let fs : List ℕ := [2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,3,9959563,761145015334071629,8717008205877092841673]
  refine Pratt.certify (p:=116928085873074369829035993834596371340386703423373313) (g:=5) fs (by decide +kernel) ?_ ?_
  · exact Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=1) 177 (by decide +kernel) (by decide +kernel)
  · intro q hq
    have which : ∀ q∈fs, q=2 ∨ q=3 ∨ q=9959563 ∨ q=761145015334071629 ∨ q=8717008205877092841673 := by decide +kernel
    rcases which q hq with rfl|rfl|rfl|rfl|rfl
    · refine ⟨fourteenPrime2,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=116928085873074369829035993834596371340386703423373312) 176 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime3,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=49067573676489472842253551286141007228252506114172807) 175 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime9959563,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=42667818912291893027423909550891575419819132189033998) 154 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime761145015334071629,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=113675781698961535315298001192578299458232658608361774) 117 (by decide +kernel) (by decide +kernel)]
      decide +kernel
    · refine ⟨fourteenPrime8717008205877092841673,?_⟩
      rw [Pratt.binary_pow (p:=116928085873074369829035993834596371340386703423373313) (g:=5) (r:=88896328563985109771361010271091762988159944350705466) 104 (by decide +kernel) (by decide +kernel)]
      decide +kernel

/-- The known prime factor of the fourteenth Fermat number forces 11. -/
theorem no_fermat_14 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) : a%(2*2^14)≠2^14 := by
  intro residue
  have h0 := seed_mem pr bal fourteenPrime116928085873074369829035993834596371340386703423373313 (by decide) (odd_seed residue (fermat_witness (q:=116928085873074369829035993834596371340386703423373313) (k:=14) (by decide +kernel)))
  have h1 := child_mem pr bal fourteenPrime9661881871 (by decide) h0 (by decide)
  have h2 := child_mem pr bal fourteenPrime603867617 (by decide) h1 (by decide)
  have h3 := child_mem pr bal fourteenPrime2551 (by decide) h2 (by decide)
  have h4 := child_mem pr bal fourteenPrime11 (by decide) h3 (by decide)
  exact (pr _ h4).2.2.1 rfl
end OMA.Thirteen43

/- Uniqueness of the ordinary prime supplying 43 and the two initial remainders. -/
namespace OMA.Thirteen43
open Finset

private theorem rhs_free {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p) :
    ¬43∣2^(a+1)*3^8*(∏p∈U,p) := by
  have hp : Nat.Prime 43 := by decide
  intro h
  rcases hp.dvd_mul.mp h with scal|den
  · rcases hp.dvd_mul.mp scal with two|three
    · exact (by decide : ¬43∣2) (hp.dvd_of_dvd_pow two)
    · exact (by decide : ¬43∣3) (hp.dvd_of_dvd_pow three)
  · obtain ⟨p,mem,hit⟩ := hp.prime.exists_mem_finset_dvd den
    exact (pr p mem).2.2.2.1 ((Nat.prime_dvd_prime_iff_eq hp (pr p mem).1).mp hit).symm

theorem single_supplier {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U, Allowed p)
    (bal : Balance a U) (seed : ¬43∣2^a+1) : ∃!q : ℕ,q∈U ∧ 43∣q+1 := by
  have hp : Nat.Prime 43 := by decide
  have scaled : (2^a+1)*2^19*(∏p∈U,(p+1))=43*(2^(a+1)*3^8*(∏p∈U,p)) := by rw [bal]; ring
  have one : 43∣(2^a+1)*2^19*(∏p∈U,(p+1)) := scaled ▸ dvd_mul_right _ _
  have two : ¬43*43∣(2^a+1)*2^19*(∏p∈U,(p+1)) := by
    rw [scaled]
    exact fun h => rhs_free pr (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<43) h)
  have right := (hp.dvd_mul.mp one).resolve_left (fun h => (hp.dvd_mul.mp h).elim seed (by decide : ¬43∣2^19))
  obtain ⟨q,mq,qd⟩ := hp.prime.exists_mem_finset_dvd right
  refine ⟨q,⟨mq,qd⟩,?_⟩
  rintro p ⟨mp,pd⟩
  by_contra neq
  have sub : ({p,q}:Finset ℕ)⊆U := Finset.insert_subset_iff.mpr ⟨mp,Finset.singleton_subset_iff.mpr mq⟩
  have both := Finset.prod_dvd_prod_of_subset _ _ (fun r : ℕ => r+1) sub
  rw [Finset.prod_pair neq] at both
  exact two (((mul_dvd_mul pd qd).trans both).mul_left _)

private theorem no_child {a q c : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (mem : q∈U) (off : c∈({5,7,11,13,17,19}:Finset ℕ)) : ¬c∣q+1 := by
  intro edge
  simp only [Finset.mem_insert,Finset.mem_singleton] at off
  rcases off with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals have m := child_mem pr bal (by decide) (by decide) mem edge
  all_goals first | exact (pr _ m).2.2.2.2 (by decide) | exact (pr _ m).2.2.1 rfl

theorem small_suppliers {a q : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (mem : q∈U) (edge : 43∣q+1) :
    q=257 ∨ q=773 ∨ q=1031 ∨ 2063≤q := by
  by_cases big : 2063≤q
  · exact Or.inr (Or.inr (Or.inr big))
  have check : ∀ t : Fin 2063, 43∣t.val+1 → t.val.Prime →
      (∀c∈({5,7,11,13,17,19}:Finset ℕ),¬c∣t.val+1) → t.val=257 ∨ t.val=773 ∨ t.val=1031 := by decide +kernel
  rcases check ⟨q,by omega⟩ edge (pr q mem).1 (fun c h => no_child pr bal mem h) with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))

theorem erase257 {a : ℕ} {U : Finset ℕ} (mem : 257∈U) (bal : Balance a U) :
    (2^a+1)*2^20*(∏p∈U.erase 257,(p+1))=2^(a+1)*(3^7*257)*(∏p∈U.erase 257,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  nlinarith only [erased]

theorem erase773 {a : ℕ} {U : Finset ℕ} (mem : 773∈U) (bal : Balance a U) :
    (2^a+1)*2^20*(∏p∈U.erase 773,(p+1))=2^(a+1)*(3^6*773)*(∏p∈U.erase 773,p) := by
  have erased := ThirteenEleven.erase_member_balance mem bal
  nlinarith only [erased]

theorem forced257 {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (idx : a%16=8) : 257∈U :=
  seed_mem pr bal (by norm_num) (by decide) (odd_seed (d:=8) idx (by decide))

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

/-- Every even exponent allowed by the original reduction is eight modulo
sixteen or a multiple of 2^20. Each intermediate Fermat factor has a
successor path ending at a prime prohibited by the original equation. -/
theorem exponent_phases {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (base : ∀d∈({2,4,16,32,64}:Finset ℕ), a%(2*d)≠d) :
    Odd a ∨ a%16=8 ∨ 1048576∣a := by
  rcases Nat.even_or_odd a with even|odd
  swap
  · exact Or.inl odd
  by_cases eight : a%16=8
  · exact Or.inr (Or.inl eight)
  apply Or.inr
  apply Or.inr
  have d2 : 2∣a := even.two_dvd
  have d4 : 4∣a := by
    have off : a%4≠2 := base 2 (by decide)
    exact next (d:=2) (by decide) d2 off
  have d8 : 8∣a := by
    have off : a%8≠4 := base 4 (by decide)
    exact next (d:=4) (by decide) d4 off
  have d16 : 16∣a := by
    have off : a%16≠8 := eight
    exact next (d:=8) (by decide) d8 off
  have d32 : 32∣a := by
    have off : a%32≠16 := base 16 (by decide)
    exact next (d:=16) (by decide) d16 off
  have d64 : 64∣a := by
    have off : a%64≠32 := base 32 (by decide)
    exact next (d:=32) (by decide) d32 off
  have d128 : 128∣a := by
    have off : a%128≠64 := base 64 (by decide)
    exact next (d:=64) (by decide) d64 off
  have d256 : 256∣a := by
    have off : a%256≠128 := excluded_fermat_indices pr bal 7 (by decide)
    exact next (d:=128) (by decide) d128 off
  have d512 : 512∣a := by
    have off : a%512≠256 := excluded_fermat_indices pr bal 8 (by decide)
    exact next (d:=256) (by decide) d256 off
  have d1024 : 1024∣a := by
    have off : a%1024≠512 := excluded_fermat_indices pr bal 9 (by decide)
    exact next (d:=512) (by decide) d512 off
  have d2048 : 2048∣a := by
    have off : a%2048≠1024 := excluded_fermat_indices pr bal 10 (by decide)
    exact next (d:=1024) (by decide) d1024 off
  have d4096 : 4096∣a := by
    have off : a%4096≠2048 := excluded_fermat_indices pr bal 11 (by decide)
    exact next (d:=2048) (by decide) d2048 off
  have d8192 : 8192∣a := by
    have off : a%8192≠4096 := excluded_fermat_indices pr bal 12 (by decide)
    exact next (d:=4096) (by decide) d4096 off
  have d16384 : 16384∣a := by
    have off : a%16384≠8192 := excluded_fermat_indices pr bal 13 (by decide)
    exact next (d:=8192) (by decide) d8192 off
  have d32768 : 32768∣a := by
    have off : a%32768≠16384 := no_fermat_14 pr bal
    exact next (d:=16384) (by decide) d16384 off
  have d65536 : 65536∣a := by
    have off : a%65536≠32768 := excluded_fermat_indices pr bal 15 (by decide)
    exact next (d:=32768) (by decide) d32768 off
  have d131072 : 131072∣a := by
    have off : a%131072≠65536 := excluded_fermat_indices pr bal 16 (by decide)
    exact next (d:=65536) (by decide) d65536 off
  have d262144 : 262144∣a := by
    have off : a%262144≠131072 := excluded_fermat_indices pr bal 17 (by decide)
    exact next (d:=131072) (by decide) d131072 off
  have d524288 : 524288∣a := by
    have off : a%524288≠262144 := excluded_fermat_indices pr bal 18 (by decide)
    exact next (d:=262144) (by decide) d262144 off
  have d1048576 : 1048576∣a := by
    have off : a%1048576≠524288 := excluded_fermat_indices pr bal 19 (by decide)
    exact next (d:=524288) (by decide) d524288 off
  exact d1048576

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

theorem trimmed_subset {U X : Finset ℕ} :
    (((insert 11 (insert 43 U) \ X).erase 11).erase 43)⊆U := by
  intro p m
  obtain ⟨n43,m⟩ := mem_erase.mp m
  obtain ⟨n11,m⟩ := mem_erase.mp m
  rcases mem_insert.mp (mem_sdiff.mp m).1 with h|m
  · exact (n11 h).elim
  · exact (mem_insert.mp m).resolve_left n43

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

/-- Divisibility of two binary numbers of the form 2^m+1 implies divisibility of the exponents. -/
theorem index_of_seed_divisor {m n : ℕ} (hm : 0 < m) (dvd : 2^m+1∣2^n+1) : m∣n := by
  let r := n%(2*m)
  let K := 2^m
  have posK : 0 < K := by dsimp [K]; positivity
  have prev : K-1+1=K := by omega
  have wrap : 2^(2*m) ≡ 1 [MOD K+1] := by
    have eq : 2^(2*m)=(K+1)*(K-1)+1 := by
      rw [Nat.mul_comm 2 m,pow_mul]
      change K^2=(K+1)*(K-1)+1
      nlinarith only [congrArg (fun z : ℕ => z*(K+1)) prev]
    rw [eq]
    simp [Nat.ModEq]
  have full : 2*m*(n/(2*m))+r=n := Nat.div_add_mod n (2*m)
  have red : 2^n ≡ 2^r [MOD K+1] := calc
    2^n = (2^(2*m))^(n/(2*m))*2^r := by rw [←pow_mul,←pow_add,full]
    _ ≡ 1^(n/(2*m))*2^r [MOD K+1] := (wrap.pow _).mul_right _
    _ = _ := by simp
  have hit : K+1∣2^r+1 :=
    Nat.modEq_zero_iff_dvd.mp ((red.add_right 1).symm.trans (Nat.modEq_zero_iff_dvd.mpr dvd))
  have bound := Nat.le_of_dvd (Nat.succ_pos _) hit
  have upper : r < 2*m := Nat.mod_lt _ (by omega)
  have lower : m≤r := by
    by_contra! sm
    have t : 2^r < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr sm
    omega
  have exactR : r=m := by
    by_contra no
    let t := r-m
    have st : t < m := by dsimp [t]; omega
    have pt : 0 < t := by dsimp [t]; omega
    have ps : 1 < 2^t := Nat.one_lt_pow (by omega) (by decide)
    have lt : 2^t < K := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr st
    have eq : (2^r+1)+(2^t-1)=(K+1)*2^t := by
      have ex : r=m+t := by dsimp [t]; omega
      rw [ex,pow_add]
      change (K*2^t+1)+(2^t-1)=(K+1)*2^t
      rw [Nat.add_mul,one_mul]
      omega
    have other : K+1∣2^t-1 := (Nat.dvd_add_right hit).mp (eq ▸ dvd_mul_right _ _)
    have := Nat.le_of_dvd (by omega : 0 < 2^t-1) other
    omega
  refine ⟨2*(n/(2*m))+1,?_⟩
  calc n = 2*m*(n/(2*m))+m := by simpa only [exactR] using full.symm
       _ = _ := by ring

/-- All prime divisors of the complementary odd source exceed 2^u. -/
theorem pure_primes_large {a u D : ℕ} {S : Finset ℕ} (ha : 0 < a) (hu : u≤a)
    (split : (2^u+1)*D=2^a+1) (pr : ∀p∈S,p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^(a-u)*(∏p∈S,p)) :
    ∀p : ℕ,p.Prime → p∣D → 2^u < p := by
  let K : ℚ := 2^u
  let Z : ℚ := 2^(a-u)
  let W : ℚ := ∏p∈S,(1+1/(p:ℚ))
  have posD : (0:ℚ) < D := by
    exact_mod_cast (show 0 < D by by_contra! h; have := Nat.eq_zero_of_le_zero h; simp [this] at split)
  have scalar : (D:ℚ)*W=Z := by
    have z := ThirteenPhase.scalar (fun p hp => (pr p hp).pos) bal
    push_cast at z
    exact z
  have scales : K*Z=(2:ℚ)^a := by dsimp [K,Z]; rw [←pow_add]; congr 1; omega
  have sp : (K+1)*(D:ℚ)=2^a+1 := by dsimp [K]; exact_mod_cast split
  have cap : K*(W-1) < 1 := by
    apply (mul_lt_mul_iff_of_pos_right posD).mp
    nlinarith only [sp,scales,congrArg (fun z : ℚ => K*z) scalar]
  have outside2 : ¬2∣D := by
    intro h
    have both := h.mul_left (2^u+1)
    rw [split] at both
    have t := dvd_pow_self 2 ha.ne'
    omega
  intro p hp dv
  have md := dv.mul_right (∏p∈S,(p+1))
  rw [bal] at md
  have mem : p∈S := by
    rcases hp.dvd_mul.mp md with powd|prod
    · have t := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow powd)
      exact (outside2 (t ▸ dv)).elim
    · obtain ⟨q,m,d⟩ := hp.prime.exists_mem_finset_dvd prod
      exact ((Nat.prime_dvd_prime_iff_eq hp (pr q m)).mp d).symm ▸ m
  have mono : (∏q∈({p}:Finset ℕ),(1+1/(q:ℚ)))≤W := by
    apply prod_le_prod_of_subset_of_one_le (singleton_subset_iff.mpr mem)
    · intro q _; positivity
    · intro q _ _
      have qt : 0≤1/(q:ℚ) := by positivity
      linarith
  rw [prod_singleton] at mono
  by_contra! no
  have kr : (p:ℚ)≤K := by dsimp [K]; exact_mod_cast no
  have pp : (0:ℚ) < p := by exact_mod_cast hp.pos
  have term := mul_le_mul_of_nonneg_left mono (show 0≤K by dsimp [K]; positivity)
  have den : K*(1/(p:ℚ))≥1 := by rw [mul_one_div]; exact (one_le_div pp).mpr kr
  nlinarith only [term,den,cap]

/-- Any shorter dyadic source must divide the exponent of a split with a pure complement. -/
theorem nested_index {a m n D : ℕ} {S : Finset ℕ} (hm : 0 < m) (mn : m < n) (na : n≤a)
    (small : 2^m+1∣2^a+1) (split : (2^n+1)*D=2^a+1) (pr : ∀p∈S,p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^(a-n)*(∏p∈S,p)) : m∣n := by
  have large := pure_primes_large (by omega) na split pr bal
  have cop : Nat.Coprime (2^m+1) D := Nat.coprime_of_dvd (fun p hp hs big => by
    have lo := large p hp big
    have hi := Nat.le_of_dvd (Nat.succ_pos _) hs
    have sep : 2^m < 2^n := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr mn
    omega)
  rw [←split] at small
  exact index_of_seed_divisor hm (cop.dvd_of_dvd_mul_right small)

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

private theorem odd_right_seed {a m : ℕ} (dm : m∣a) (o : Odd (a/m)) :
    2^m+1∣2^a+1 := by
  have e : m*(a/m)=a := Nat.mul_div_cancel' dm
  conv_rhs => rw [←e,pow_mul]
  simpa only [one_pow] using o.nat_add_dvd_pow_add_pow (2^m) 1

/-- Every two source indices compare by divisibility whenever the larger is at least fourteen. -/
theorem actual_divisor_chain {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (apos : 0<a) :
    ∀ m n : ℕ,m∣a → n∣a → Odd (a/m) → Odd (a/n) → m < n → 14≤n → m∣n := by
  intro m n dm dn om on mn floor
  have na := Nat.le_of_dvd apos dn
  by_cases same : n=a
  · simpa only [same] using dm
  have mp : 0 < m := by
    by_contra! no
    obtain rfl := Nat.eq_zero_of_le_zero no
    exact apos.ne' (by simpa using dm)
  obtain ⟨D,sp⟩ := odd_right_seed dn on
  obtain ⟨X,_,_,_,_,_,rest⟩ := Thirteen43Component.actual floor (by omega) sp.symm pr bal
  exact nested_index mp mn na (odd_right_seed dm om) sp.symm
    (fun p h => (valid_universe pr p (mem_sdiff.mp h).1).1) rest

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

private def supportList : List ℕ := [47,127,191,281,383,563,751,761,1123,1523,1531,2251,2297,3061,3371,4583,6007,6091,6121,6143,6737,8191,9007,9011,9137,9187,12241,13487,13781,16381,18013,18047,18371,24481,24571,26947,26951,27011,36527,36551,36671,36767,36857,48767,48991,53861,53951,55127,72031,73091,73327,73483,79241,97927,98047]
private def possible : Finset ℕ := {1531,2251,3061,6007,6091,6121,8191,9007,9187,12241,16381,18013,24481,24571,26947,48991,72031,73327,73483,97927,98047}

private theorem finite_filter :
    ∀p∈supportList, 256<p → ¬3∣p+1 → ¬47∣p+1 → ¬281∣p+1 → p∈possible := by decide +kernel

private theorem checked_cap :
    mass possible*((100002:ℚ)/100000)^(possible.card+1)*(100002/99998)<2007/2000 := by
  norm_num [possible,mass,Finset.prod_insert,Finset.card_insert_of_notMem]

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

set_option maxRecDepth 8192 in
theorem zero_gap {S : Finset ℕ}
    (prime : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (square : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ¬c*c∣p+1)
    (budget : (∑p∈S,(p+1).factorization 3)=0) (upper : mass S<257/256) :
    mass S<2007/2000 := by
  have cap : mass S≤((33:ℚ)/32)*(1+1/(2:ℚ)^32) := upper.le.trans (by norm_num)
  have one : (∑p∈S,(p+1).factorization 3)≤1 := by omega
  obtain ⟨large,_,tail⟩ := PhiTenLaw.metric prime child unique one cap
  have pool := PhiTenLaw.finite prime child square one large
  have minimum {p : ℕ} (m : p∈S) : 256<p := by
    by_contra! h
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p m).1.pos
    have hp : (p:ℚ)≤256 := by exact_mod_cast h
    have lo := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
    simp only [mass,Finset.prod_singleton] at lo
    have bad : (1:ℚ)/256 ≤ 1/p := one_div_le_one_div_of_le pos hp
    linarith
  have no3 {p : ℕ} (m : p∈S) : ¬3∣p+1 := by
    intro edge
    have v : 0 < (p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) edge
    have bound : (p+1).factorization 3 ≤ ∑q∈S,(q+1).factorization 3 :=
      single_le_sum (f:=fun q : ℕ => (q+1).factorization 3) (fun _ _ => Nat.zero_le _) m
    rw [budget] at bound
    exact (Nat.not_lt_of_ge bound) v
  let T := S.filter (·≤100000)
  have incl : T⊆possible := by
    intro p mem
    obtain ⟨m,le⟩ := mem_filter.mp mem
    apply finite_filter _ (pool p m le) (minimum m) (no3 m)
    · intro edge
      exact no3 (child 47 (by decide) (by decide) (by decide) p m edge) (by decide)
    · intro edge
      exact no3 (child 281 (by decide) (by decide) (by decide) p m edge) (by decide)
  have c := Nat.add_le_add_right (Finset.card_le_card incl) 1
  have pw := pow_le_pow_right₀ (show 1≤((100002:ℚ)/100000) by norm_num) c
  have pos : 0≤ mass possible := Finset.prod_nonneg fun p _ => by positivity
  exact lt_of_le_of_lt (tail.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul (mass_mono incl) pw (by positivity) pos) (by norm_num))) checked_cap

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

theorem tail_forces_leaf {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (even : Even t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime := by
  have pair := leaf_pair ht k4 pr child unique no3 bulk
  have ev2 : Even (t+2) := even.add (by decide : Even 2)
  have mem := pair.resolve_right (fun m => no_even_mersenne ev2 (by omega) (pr _ m).1)
  exact ⟨mem,(pr _ mem).1⟩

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

/-- For a proper odd multiple of 2^k with k≥4, both 2^k+1 and the
Mersenne number with that exponent are prime. In particular k is itself
a power of two. -/
theorem even_fermat {a k t : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (hk : 4≤k) (more : 1<t) (odd : Odd t) (shape : a=2^k*t) :
    (2^(2^k+1)-1).Prime ∧ (2^k+1).Prime ∧ ∃h : ℕ, k=2^h := by
  have big : 16≤2^k := Nat.pow_le_pow_right (by decide : 0<2) hk
  have room : 2^k+2≤a := by
    have lower := Nat.mul_le_mul_left (2^k) (show 2≤t by omega)
    omega
  have div : 2^(2^k)+1∣2^a+1 := by
    rw [shape,pow_mul]
    simpa using odd.nat_add_dvd_pow_add_pow (2^(2^k)) 1
  have even : Even (2^k) := (even_two.pow_of_ne_zero (by omega))
  have pair := tail_pair pr bal big room div
  have prime := pair.resolve_right (Thirteen43SmallSource.no_even_mersenne (even.add (by decide : Even 2)) (by omega))
  have fp := (Nat.prime_of_pow_sub_one_prime (by omega : 2^k+1≠1) prime).2
  obtain ⟨h,eq⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : k≠0) fp
  exact ⟨prime,fp,h,eq⟩

end Thirteen43Component

/- A large even exponent having an odd cofactor requires a Fermat prime. The
known divisors for F5 to F19 force its two-adic valuation to at least 2^20. -/
namespace Thirteen43Component

private theorem from_factor {h q m : ℕ} (qbig : q≠1) (qsmall : q≤2^m) (floor : m≤2^h)
    (dvd : q∣2^(2^h)+1) : ¬(2^(2^h)+1).Prime := by
  intro prime
  have bound : q≤2^(2^h) := qsmall.trans (Nat.pow_le_pow_right (by decide) floor)
  rcases (Nat.dvd_prime prime).mp dvd with one|all
  · exact qbig one
  · omega

theorem fermat_index_above_19 {h : ℕ} (start : 5≤h) (prime : (2^(2^h)+1).Prime) : 20≤h := by
  by_contra! fail
  have which : h=5 ∨ h=6 ∨ h=7 ∨ h=8 ∨ h=9 ∨ h=10 ∨ h=11 ∨ h=12 ∨ h=13 ∨ h=14 ∨ h=15 ∨ h=16 ∨ h=17 ∨ h=18 ∨ h=19 := by omega
  rcases which with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact from_factor (q:=641) (m:=10) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=641) (k:=5) (by decide +kernel)) prime
  · exact from_factor (q:=274177) (m:=19) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=274177) (k:=6) (by decide +kernel)) prime
  · exact from_factor (q:=59649589127497217) (m:=56) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=59649589127497217) (k:=7) (by decide +kernel)) prime
  · exact from_factor (q:=1238926361552897) (m:=51) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=1238926361552897) (k:=8) (by decide +kernel)) prime
  · exact from_factor (q:=2424833) (m:=22) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=2424833) (k:=9) (by decide +kernel)) prime
  · exact from_factor (q:=45592577) (m:=26) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=45592577) (k:=10) (by decide +kernel)) prime
  · exact from_factor (q:=319489) (m:=19) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=319489) (k:=11) (by decide +kernel)) prime
  · exact from_factor (q:=114689) (m:=17) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=114689) (k:=12) (by decide +kernel)) prime
  · exact from_factor (q:=2710954639361) (m:=42) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=2710954639361) (k:=13) (by decide +kernel)) prime
  · exact from_factor (q:=116928085873074369829035993834596371340386703423373313) (m:=177) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=116928085873074369829035993834596371340386703423373313) (k:=14) (by decide +kernel)) prime
  · exact from_factor (q:=1214251009) (m:=31) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=1214251009) (k:=15) (by decide +kernel)) prime
  · exact from_factor (q:=825753601) (m:=30) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=825753601) (k:=16) (by decide +kernel)) prime
  · exact from_factor (q:=31065037602817) (m:=45) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=31065037602817) (k:=17) (by decide +kernel)) prime
  · exact from_factor (q:=13631489) (m:=24) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=13631489) (k:=18) (by decide +kernel)) prime
  · exact from_factor (q:=70525124609) (m:=37) (by decide) (by decide +kernel) (by decide) (OMA.Thirteen43.fermat_witness (q:=70525124609) (k:=19) (by decide +kernel)) prime

theorem odd_cofactor_floor {a k t : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p)
    (bal : Balance a U) (k20 : 20≤k) (more : 1<t) (odd : Odd t) (shape : a=2^k*t) :
    1048576≤k ∧ (2^(2^k+1)-1).Prime := by
  obtain ⟨mp,fp,h,eq⟩ := even_fermat pr bal (by omega) more odd shape
  have enough : 5≤h := by
    by_contra! small
    have le : 2^h≤(16:ℕ) := Nat.pow_le_pow_right (by decide) (by omega : h≤4)
    omega
  rw [eq] at fp
  have big := fermat_index_above_19 enough fp
  have lower : 1048576≤(2:ℕ)^h := Nat.pow_le_pow_right (by decide : 0<2) big
  exact ⟨eq ▸ lower,mp⟩

/-- The previously certified phase 2^20 | a consists of pure powers of
two and mixed exponents divisible by 2^(2^20). -/
theorem pure_or_huge {a : ℕ} {U : Finset ℕ} (pr : ∀p∈U,Allowed p) (bal : Balance a U)
    (apos : 0<a) (start : 1048576∣a) :
    (∃k:ℕ,20≤k ∧ a=2^k) ∨ 2^1048576∣a := by
  obtain ⟨k,t,odd,shape⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.ne_of_gt apos)
  have k20 : 20≤k := by
    by_contra! small
    have step : 2^(k+1)∣a := (pow_dvd_pow (2:ℕ) (by omega : k+1≤20)).trans start
    rw [pow_succ,shape] at step
    have even : 2∣t := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<2) k) step
    obtain ⟨b,hb⟩ := odd
    omega
  by_cases co : t=1
  · exact Or.inl ⟨k,k20,by simpa only [co,mul_one] using shape⟩
  · have more : 1<t := by obtain ⟨b,hb⟩ := odd; omega
    have big := (odd_cofactor_floor pr bal k20 more odd shape).1
    exact Or.inr (shape ▸ (pow_dvd_pow (2:ℕ) big).mul_right t)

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

/-- Every solution above fifteen belongs to one of four exponent classes.
No residue or seed-divisibility hypotheses are needed. -/
theorem raw_exponent_cases {a : ℕ} {U : Finset ℕ} (floor : 16≤a)
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) :
    a.Prime ∨ a%16=8 ∨ (∃k : ℕ,20≤k ∧ a=2^k) ∨ 2^1048576∣a := by
  have small := forbidden_small_indices pr bal
  have s1 : ({21,35,63,77,91}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have s2 : ({2,4,16,32,64}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have s3 : ({9,11,13}:Finset ℕ) ⊆ ({2,4,9,11,13,16,21,32,35,63,64,77,91}:Finset ℕ) := by decide
  have no43 := OMA.Thirteen43.no_seed_43 pr bal floor (fun d m => small d (s1 m))
  rcases OMA.Thirteen43.exponent_phases pr bal (fun d m => small d (s2 m)) with odd|eight|large
  · exact Or.inl (odd_prime pr bal floor odd (no_eleven pr bal) no43 (fun d m => small d (s3 m)))
  · exact Or.inr (Or.inl eight)
  · exact Or.inr (Or.inr (pure_or_huge pr bal (by omega) large))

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

/-- In the registered odd branch this order statement follows from the
primitive product without a primality assumption on the exponent. -/
theorem odd_seed_terminals {a r : ℕ} {U : Finset ℕ} (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈U,Allowed p) (bal : Balance a U) (prime : r.Prime) (r2 : r≠2) (r3 : r≠3)
    (seed : r∣2^a+1) : orderOf (2:ZMod r)=2*a ∧ 2*a∣r-1 ∧ 2*a+1≤r :=
  large_seed_primes (raw_odd_prime floor odd pr bal) prime r2 r3 seed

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

/-- The 773 balance forbids 257 in the binary source, before any restriction on a. -/
theorem h3_no_257_source {a : ℕ} {V : Finset ℕ} (pr : ∀r∈V,r.Prime ∧ r≠257)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^6*773)*(∏r∈V,r)) : ¬257∣2^a+1 := by
  intro seed
  have hit := (seed.mul_right (2^20)).mul_right (∏r∈V,(r+1))
  rw [bal] at hit
  have prime : Nat.Prime 257 := by decide +kernel
  rcases prime.dvd_mul.mp hit with fixed|ordinary
  · rcases prime.dvd_mul.mp fixed with two|pool
    · exact (by decide : ¬257∣2) (prime.dvd_of_dvd_pow two)
    · exact (by decide : ¬257∣3^6*773) pool
  · obtain ⟨r,m,dv⟩ := prime.prime.exists_mem_finset_dvd ordinary
    exact (pr r m).2 ((Nat.prime_dvd_prime_iff_eq prime (pr r m).1).mp dv).symm

/-- Absence of 257 excludes the intermediate phase once 773 supplies 43. -/
theorem h3_no_eight {a : ℕ} {V : Finset ℕ} (pr : ∀r∈V,r.Prime ∧ r≠257)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^6*773)*(∏r∈V,r)) : a%16≠8 := by
  intro off
  have split : a=16*(a/16)+8 := by omega
  have modP : 2^a≡256 [MOD 257] := by
    conv_lhs => rw [split,pow_add,pow_mul]
    simpa only [one_pow,one_mul,show (2:ℕ)^8=256 by decide] using ((by decide : 2^16≡1 [MOD 257]).pow (a/16)).mul_right 256
  exact h3_no_257_source pr bal (Nat.modEq_zero_iff_dvd.mp ((modP.add_right 1).trans (by decide : 256+1≡0 [MOD 257])))

theorem h3_cases {a : ℕ} {V : Finset ℕ} (floor : 16≤a) (pr : ∀r∈V,permitted r)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^6*773)*(∏r∈V,r)) :
    a.Prime ∨ (∃k : ℕ,20≤k ∧ a=2^k) ∨ 2^1048576∣a := by
  obtain ⟨all,eq⟩ := restored (Or.inr ⟨rfl,rfl⟩) pr bal
  rcases Thirteen43Component.raw_exponent_cases floor all eq with first|eight|rest
  · exact .inl first
  · exact (h3_no_eight (fun r m => ⟨(pr r m).1,fun hit => by subst r;exact (pr 257 m).2 (by decide)⟩) bal eight).elim
  · exact .inr rest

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

private theorem product_one (xs : List ℕ) (h : ∀r∈xs,r≡1 [MOD 8]) : xs.prod≡1 [MOD 8] := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have one := h x (by simp)
    have tail := ih (fun r m => h r (by simp [m]))
    simpa only [List.prod_cons,one_mul] using one.mul tail

theorem exists_source_three_mod_eight {a : ℕ} (floor : 16≤a) (ao : Odd a) (ap : a.Prime) :
    ∃r : ℕ, r.Prime ∧ r≠3 ∧ r∣2^a+1 ∧ r%8=3 := by
  obtain ⟨three,no9⟩ := source_charge floor ao ap
  let D := (2^a+1)/3
  have eq : 3*D=2^a+1 := Nat.mul_div_cancel' three
  have d8 : 8∣2^a := pow_dvd_pow 2 (by omega : 3≤a)
  have modD : D%8=3 := by omega
  have nD : D≠0 := by omega
  have no3 : ¬3∣D := by
    rintro ⟨b,hb⟩
    exact no9 ⟨b,by rw [←eq,hb]; ring⟩
  have sub : D∣2^a+1 := eq ▸ dvd_mul_left D 3
  by_contra! missing
  have h : ∀r∈D.primeFactorsList,r≡1 [MOD 8] := by
    intro r hr
    have rp := Nat.prime_of_mem_primeFactorsList hr
    have rd := Nat.dvd_of_mem_primeFactorsList hr
    have r3 : r≠3 := fun w => no3 (w ▸ rd)
    have seed := rd.trans sub
    have r2 : r≠2 := by
      rintro rfl
      have ex : 2∣2^a := (by decide : 2∣8).trans d8
      omega
    rcases primitive_mod8 ao rp r2 seed with yes|no
    · exact yes
    · exact (missing r rp r3 seed no).elim
  have hD := product_one _ h
  rw [Nat.prod_primeFactorsList nD] at hD
  change D%8=1%8 at hD
  omega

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

/-- Either the 773 source has its specific exceptional terminal, or some
primitive terminal has a genuine predecessor at distance at least a factor of four. -/
theorem non_doubling_edge {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (ao : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (q=773 ∧ a=13913 ∧ 27827∈V) ∨
      ∃r∈V,∃s∈V, r∣2^a+1 ∧ r%8=3 ∧ 2*a∣r-1 ∧
        s∣r+1 ∧ 4*s≤r+1 ∧ (∀v∈V,¬r∣v+1) := by
  have ap := (basic route floor ao pr eqn).1
  obtain ⟨r,rp,r3,sd,rm8⟩ := exists_source_three_mod_eight floor ao ap
  obtain ⟨rm,_,ord,_,term,w⟩ := primitive_terminal route floor ao pr eqn rp r3 sd
  rcases w with ⟨s,sm,edge⟩|⟨qs,ae,rs⟩
  · right
    have sp := (pr s sm).1
    have s2 : s≠2 := by
      rintro rfl
      exact (pr 2 sm).2 (by decide)
    have c : Nat.Coprime 4 s := (Nat.coprime_two_left.mpr (sp.odd_of_ne_two s2)).pow_left 2
    have f : 4∣r+1 := by omega
    have mult := c.mul_dvd_of_dvd_of_dvd f edge
    exact ⟨r,rm,s,sm,sd,rm8,ord,edge,Nat.le_of_dvd (by omega) mult,term⟩
  · exact .inl ⟨qs,ae,rs ▸ rm⟩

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

/-- In each odd residual there is a primitive terminal congruent to 3 modulo 8.
It has a prime predecessor s with 4s ≤ r+1 and cannot divide any other shift. -/
theorem forced_terminal_edge {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (ao : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    ∃r∈V,∃s∈V,r∣2^a+1 ∧ r%8=3 ∧ 2*a∣r-1 ∧ s∣r+1 ∧ 4*s≤r+1 ∧
      (∀v∈V,¬r∣v+1) := by
  have sup : q=257 ∨ q=773 := route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have cut := no_residue13913 sup pr eqn
  rcases non_doubling_edge route floor ao pr eqn with ⟨_,ae,_⟩|yes
  · subst a
    exact (cut (by decide)).elim
  · exact yes

end OMA.Thirteen43Odd
end

section
/- A parametric family of forbidden odd-index progressions coming from safe primes. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

/-- Euler's criterion forces the safe prime 2t+1 into the source when t is 1 modulo 4. -/
theorem safe_prime_source {t : ℕ} (prime : (2*t+1).Prime) (m : t%4=1) :
    2*t+1∣2^t+1 := by
  let r := 2*t+1
  have : Fact r.Prime := ⟨prime⟩
  have r8 : r%8=3 := by dsimp [r];omega
  have r2 : r≠2 := by omega
  have gr : legendreSym r 2 = -1 := by
    rw [legendreSym.at_two r2,ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have pow := legendreSym.eq_pow r 2
  have half : r/2=t := by dsimp [r];omega
  rw [gr,half] at pow
  push_cast at pow
  change r∣2^t+1
  apply (ZMod.natCast_eq_zero_iff _ r).mp
  push_cast
  rw [←pow]
  ring

private theorem lift_source {a t r : ℕ} (sd : r∣2^t+1) (progression : a%(2*t)=t) :
    r∣2^a+1 := by
  have expansion := Nat.mod_add_div a (2*t)
  rw [progression] at expansion
  have grouped : a=t*(2*(a/(2*t))+1) := by
    calc
      a=t+(2*t)*(a/(2*t)) := expansion.symm
      _=t*(2*(a/(2*t))+1) := by ring
  have odd : Odd (2*(a/(2*t))+1) := ⟨a/(2*t),by omega⟩
  have powered := odd.nat_add_dvd_pow_add_pow (x:=2^t) (y:=1)
  simpa only [one_pow,←pow_mul,←grouped] using sd.trans powered

def excluded_odd_factors : Finset ℕ := {5,7,11,13,17,19,43,103,617,398581}

/-- A fixed forbidden factor of t+1 eliminates every exponent congruent to t modulo 2t.
This only requires primality of 2t+1 and permits composite t. -/
theorem forbidden_safe_progression {a t k q f : ℕ} {V : Finset ℕ}
    (sup : q=257 ∨ q=773) (pr : ∀p∈V,permitted p) (eqn : residual a k q V)
    (tl : 2≤t) (tm : t%4=1) (rp : (2*t+1).Prime)
    (fp : f.Prime) (bad : f∈excluded_odd_factors) (factor : f∣t+1) : a%(2*t)≠t := by
  intro idx
  have prime : ∀p∈V,p.Prime := fun p m => (pr p m).1
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have r8 : (2*t+1)%8=3 := by omega
  have rq : 2*t+1≠q := by rcases sup with rfl|rfl <;> omega
  have rm := member_of_seed qp prime eqn rp (by omega) (by omega) rq
    (lift_source (safe_prime_source rp tm) idx)
  have small : ∀x∈excluded_odd_factors, x≠2 ∧ x≠3 ∧ x≠257 ∧ x≠773 ∧
      x∈({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) := by decide +kernel
  obtain ⟨f2,f3,f257,f773,no⟩ := small f bad
  have fq : f≠q := by rcases sup with rfl|rfl <;> assumption
  have off : f∉V := fun v => (pr f v).2 no
  have has : f∣(2*t+1)+1 := by
    rw [show (2*t+1)+1=2*(t+1) by ring]
    exact dvd_mul_of_dvd_right factor _
  exact forbidden_shift qp prime eqn fp f2 f3 fq off rm has

theorem no89_no113 {a k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀p∈V,permitted p) (eqn : residual a k q V) : a%178≠89 ∧ a%226≠113 :=
  ⟨forbidden_safe_progression (t:=89) (f:=5) sup pr eqn (by decide) (by decide)
     (by decide +kernel) (by decide) (by decide) (by decide),
   forbidden_safe_progression (t:=113) (f:=19) sup pr eqn (by decide) (by decide)
     (by decide +kernel) (by decide) (by decide) (by decide)⟩

end OMA.Thirteen43Odd
end

section
/- Exact exponent descent through a prime Wagstaff quotient and immediate branching of the odd source. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

abbrev wagstaff (a : ℕ) : ℕ := (2^a+1)/3

theorem descend_two {a r k q : ℕ} {V : Finset ℕ} (atwo : 2≤a) (rp : 0<r)
    (rm : r∈V) (source : 3*r=2^a+1) (eqn : residual a k q V) :
    residual (a-2) k q (V.erase r) := by
  have e : a=(a-2)+2 := by omega
  have pow : 2^a=4*2^(a-2) := by
    conv_lhs => rw [e,pow_add]
    ring
  have shift : 3*(r+1)=4*(2^(a-2)+1) := by omega
  have num : (r+1)*(∏p∈V.erase r,(p+1))=∏p∈V,(p+1) :=
    mul_prod_erase V (fun x:ℕ=>x+1) rm
  have den : r*(∏p∈V.erase r,p)=∏p∈V,p := mul_prod_erase V (fun x:ℕ=>x) rm
  apply Nat.eq_of_mul_eq_mul_left (show 0<4*r by omega)
  calc
    4*r*((2^(a-2)+1)*2^20*(∏p∈V.erase r,(p+1))) =
        r*(4*(2^(a-2)+1))*2^20*(∏p∈V.erase r,(p+1)) := by ring
    _ = (3*r)*2^20*((r+1)*(∏p∈V.erase r,(p+1))) := by rw [←shift];ring
    _ = (2^a+1)*2^20*(∏p∈V,(p+1)) := by rw [source,num]
    _ = 2^(a+1)*(3^k*q)*(∏p∈V,p) := eqn
    _ = 4*r*(2^((a-2)+1)*(3^k*q)*(∏p∈V.erase r,p)) := by
      rw [←den,show a+1=((a-2)+1)+2 by omega,pow_add]
      ring

private theorem exponent_prime {a k q : ℕ} {V : Finset ℕ} (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5))
    (floor : 16≤a) (odd : Odd a) (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    a.Prime := by
  rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h2_odd floor odd pr eqn
  · exact h3_odd floor odd pr eqn

private theorem small_odd {k q : ℕ} {V : Finset ℕ} (sup : q=257 ∨ q=773)
    (pr : ∀r∈V,permitted r) (eqn : residual 15 k q V) : False := by
  have qp : q.Prime := by rcases sup with rfl|rfl <;> decide +kernel
  have q11 : 11≠q := by rcases sup with rfl|rfl <;> decide
  have member := member_of_seed qp (fun p m => (pr p m).1) eqn
    (r:=11) (by decide) (by decide) (by decide) q11 (by decide)
  exact (pr 11 member).2 (by decide)

private theorem size {a : ℕ} (floor : 16≤a) : 3<wagstaff a := by
  have bound := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
  dsimp [wagstaff]
  omega

theorem prime_quotient_descent {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) (prime : (wagstaff a).Prime) :
    wagstaff a∈V ∧ residual (a-2) (k+1) q (V.erase (wagstaff a)) ∧
      16≤a-2 ∧ (a-2).Prime := by
  have ap := exponent_prime route floor odd pr eqn
  have exact3 : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' (source_charge floor odd ap).1
  have sd : wagstaff a∣2^a+1 := exact3 ▸ dvd_mul_left _ _
  have big := size floor
  have member := (all_terminals_have_predecessor route floor odd pr eqn prime (by omega) sd).1
  have cut := descend_two (by omega) prime.pos member exact3 eqn
  have odd' : Odd (a-2) := by obtain ⟨u,hu⟩ := odd; exact ⟨u-1,by omega⟩
  have rest : ∀r∈V.erase (wagstaff a),permitted r := fun r m => pr r (mem_of_mem_erase m)
  have lb : 16≤a-2 := by
    by_contra! wrong
    have oa := odd
    obtain ⟨u,hu⟩ := oa
    have fifteen : a-2=15 := by omega
    rw [fifteen] at cut
    exact small_odd (route.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)) rest cut
  exact ⟨member,cut,lb,exponent_prime route lb odd' rest cut⟩

theorem composite_in_five_mod_six {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) (five : a%6=5) :
    ¬(wagstaff a).Prime := by
  intro wp
  obtain ⟨_,_,large,twin⟩ := prime_quotient_descent route floor odd pr eqn wp
  have small := (Nat.prime_dvd_prime_iff_eq Nat.prime_three twin).mp (by omega)
  omega

theorem no_consecutive_prime_quotients {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    ¬((wagstaff a).Prime ∧ (wagstaff (a-2)).Prime) := by
  rintro ⟨wa,wb⟩
  have ap := exponent_prime route floor odd pr eqn
  obtain ⟨_,left,lb,bp⟩ := prime_quotient_descent route floor odd pr eqn wa
  have odd' : Odd (a-2) := by obtain ⟨u,hu⟩ := odd;exact ⟨u-1,by omega⟩
  obtain ⟨_,_,lc,cp⟩ := prime_quotient_descent route lb odd'
    (fun r m => pr r (mem_of_mem_erase m)) left wb
  have not3 {v : ℕ} (pv : v.Prime) (big : 16≤v) : ¬3∣v := by
    intro d
    have ex := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pv).mp d
    omega
  have x := not3 ap floor
  have y := not3 bp lb
  have z := not3 cp lc
  omega

end OMA.Thirteen43Odd
end

section
/- Two distinct primitive terminals, or a fork at the only terminal. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

private theorem pair_of_squared_free {D : ℕ} (big : 1<D) (composite : ¬D.Prime)
    (sq : ∀r:ℕ,r.Prime → r∣D → ¬r^2∣D) :
    ∃r s:ℕ, r.Prime ∧ s.Prime ∧ r≠s ∧ r∣D ∧ s∣D := by
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (show D≠1 by omega)
  obtain ⟨b,db⟩ := rd
  have bn : b≠1 := by
    rintro rfl
    apply composite
    simpa only [db,mul_one] using rp
  obtain ⟨s,sp,sb⟩ := Nat.exists_prime_and_dvd bn
  have dr : r∣D := ⟨b,db⟩
  have ds : s∣D := sb.trans (db ▸ dvd_mul_left b r)
  have ne : r≠s := by
    rintro rfl
    apply sq r rp dr
    simpa only [pow_two,db] using Nat.mul_dvd_mul_left r sb
  exact ⟨r,s,rp,sp,ne,dr,ds⟩

theorem composite_source_terminals {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) (np : ¬(wagstaff a).Prime) :
    ∃r∈V,∃s∈V,r≠s ∧ r∣wagstaff a ∧ s∣wagstaff a ∧ 2*a∣r-1 ∧ 2*a∣s-1 := by
  have ap : a.Prime := by
    rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact h2_odd floor odd pr eqn
    · exact h3_odd floor odd pr eqn
  obtain ⟨div,no9⟩ := source_charge floor odd ap
  have val : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' div
  have drop : wagstaff a∣2^a+1 := val ▸ dvd_mul_left _ _
  have big : 1<wagstaff a := by
    have := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
    dsimp [wagstaff]
    omega
  have work {r : ℕ} (rp : r.Prime) (rd : r∣wagstaff a) :
      r∈V ∧ 2*a∣r-1 ∧ ¬r^2∣wagstaff a := by
    have not3 : r≠3 := by
      rintro rfl
      obtain ⟨n,en⟩ := rd
      exact no9 ⟨n,by rw [←val,en];ring⟩
    obtain ⟨m,_,o,sq,_,_⟩ := all_terminals_have_predecessor route floor odd pr eqn rp not3 (rd.trans drop)
    exact ⟨m,o,fun h => sq (h.trans drop)⟩
  obtain ⟨r,s,rp,sp,ne,rd,sd⟩ := pair_of_squared_free big np (fun _ rp rd => (work rp rd).2.2)
  exact ⟨r,(work rp rd).1,s,(work sp sd).1,ne,rd,sd,(work rp rd).2.1,(work sp sd).2.1⟩

/-- The primitive part is composite, or its single prime has two distinct
immediate predecessors, both primitive for exponent a-2. -/
theorem terminals_or_immediate_fork {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    (∃r∈V,∃s∈V,r≠s ∧ r∣wagstaff a ∧ s∣wagstaff a ∧ 2*a∣r-1 ∧ 2*a∣s-1) ∨
    ((wagstaff a).Prime ∧ wagstaff a∈V ∧ (a-2).Prime ∧
      residual (a-2) (k+1) q (V.erase (wagstaff a)) ∧
      ∃r∈V.erase (wagstaff a),∃s∈V.erase (wagstaff a), r≠s ∧
        r∣wagstaff (a-2) ∧ s∣wagstaff (a-2) ∧
        r∣wagstaff a+1 ∧ s∣wagstaff a+1 ∧ 2*(a-2)∣r-1 ∧ 2*(a-2)∣s-1) := by
  by_cases wa : (wagstaff a).Prime
  · right
    obtain ⟨m,cut,low,bp⟩ := prime_quotient_descent route floor odd pr eqn wa
    have odd' : Odd (a-2) := by obtain ⟨u,hu⟩ := odd;exact ⟨u-1,by omega⟩
    have wb : ¬(wagstaff (a-2)).Prime := fun h => no_consecutive_prime_quotients route floor odd pr eqn ⟨wa,h⟩
    obtain ⟨r,rm,s,sm,ne,rd,sd,ri,si⟩ := composite_source_terminals route low odd'
      (fun p h => pr p (mem_of_mem_erase h)) cut wb
    have v : 3*wagstaff (a-2)=2^(a-2)+1 := Nat.mul_div_cancel' (source_charge low odd' bp).1
    have e : a=(a-2)+2 := by omega
    have pow : 2^a=4*2^(a-2) := by
      conv_lhs => rw [e,pow_add]
      ring
    have ap : a.Prime := by
      rcases route with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact h2_odd floor odd pr eqn
      · exact h3_odd floor odd pr eqn
    have div := (source_charge floor odd ap).1
    have v' : 3*wagstaff a=2^a+1 := Nat.mul_div_cancel' div
    have shifted : wagstaff a+1=4*wagstaff (a-2) := by omega
    have sub : wagstaff (a-2)∣wagstaff a+1 := shifted ▸ dvd_mul_left _ _
    exact ⟨wa,m,bp,cut,r,rm,s,sm,ne,rd,sd,rd.trans sub,sd.trans sub,ri,si⟩
  · exact .inl (composite_source_terminals route floor odd pr eqn wa)

end OMA.Thirteen43Odd
end

section
/- For both suppliers, any uniform bound on odd sources with two primitive
terminals extends to every odd source at the cost of two in the bound. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

def two_primitive_terminals (a : ℕ) (V : Finset ℕ) : Prop :=
  ∃r∈V,∃s∈V,r≠s ∧ r∣wagstaff a ∧ s∣wagstaff a ∧ 2*a∣r-1 ∧ 2*a∣s-1

/-- A solution at exponent a, or the one at a-2 obtained by deleting its
only terminal, has two distinct primitive terminal primes. -/
theorem reduce_to_two_terminals {a k q : ℕ} {V : Finset ℕ}
    (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5)) (floor : 16≤a) (odd : Odd a)
    (pr : ∀p∈V,permitted p) (eqn : residual a (k+1) q V) :
    two_primitive_terminals a V ∨
      (16≤a-2 ∧ Odd (a-2) ∧ (a-2).Prime ∧ (wagstaff a).Prime ∧
        residual (a-2) (k+1) q (V.erase (wagstaff a)) ∧
        two_primitive_terminals (a-2) (V.erase (wagstaff a))) := by
  rcases terminals_or_immediate_fork route floor odd pr eqn with done|⟨wa,_,bp,cut,r,rm,s,sm,ne,rd,sd,_,_,ri,si⟩
  · exact .inl done
  · have lb := (prime_quotient_descent route floor odd pr eqn wa).2.2.1
    have odd' : Odd (a-2) := by obtain ⟨u,hu⟩ := odd;exact ⟨u-1,by omega⟩
    exact .inr ⟨lb,odd',bp,wa,cut,r,rm,s,sm,ne,rd,sd,ri,si⟩

theorem bound_from_two_terminals {k q M : ℕ} (route : (q=257 ∧ k=6) ∨ (q=773 ∧ k=5))
    (bound : ∀(b:ℕ)(W:Finset ℕ),16≤b → Odd b → (∀p∈W,permitted p) →
      residual b (k+1) q W → two_primitive_terminals b W → b≤M)
    {a:ℕ} {V:Finset ℕ} (floor : 16≤a) (odd : Odd a) (pr : ∀p∈V,permitted p)
    (eqn : residual a (k+1) q V) : a≤M+2 := by
  rcases reduce_to_two_terminals route floor odd pr eqn with direct|⟨lb,odd',_,_,cut,ends⟩
  · have small := bound a V floor odd pr eqn direct
    omega
  · have small := bound (a-2) (V.erase (wagstaff a)) lb odd'
      (fun p m => pr p (mem_of_mem_erase m)) cut ends
    omega

end OMA.Thirteen43Odd
end

section
/- Direct forms for the two residual equations of the accepted reduction. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

/-- At index a or a-2 there is a solution with two different primitive
prime divisors of the source. In the second case the omitted vertex
is the prime (2^a+1)/3. -/
def two_terminal_reduction (a k q : ℕ) (V : Finset ℕ) : Prop :=
  two_primitive_terminals a V ∨
    (16≤a-2 ∧ Odd (a-2) ∧ (a-2).Prime ∧ (wagstaff a).Prime ∧
      residual (a-2) k q (V.erase (wagstaff a)) ∧
      two_primitive_terminals (a-2) (V.erase (wagstaff a)))

theorem h2_odd_two_terminals {a : ℕ} {V : Finset ℕ} (lower : 16≤a) (odd : Odd a)
    (pr : ∀r∈V,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ))
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^7*257)*(∏r∈V,r)) :
    two_terminal_reduction a 7 257 V :=
  reduce_to_two_terminals (k:=6) (q:=257) (Or.inl ⟨rfl,rfl⟩) lower odd pr bal

theorem h3_odd_two_terminals {a : ℕ} {V : Finset ℕ} (lower : 16≤a) (odd : Odd a)
    (pr : ∀r∈V,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ))
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^6*773)*(∏r∈V,r)) :
    two_terminal_reduction a 6 773 V :=
  reduce_to_two_terminals (k:=5) (q:=773) (Or.inr ⟨rfl,rfl⟩) lower odd pr bal

end OMA.Thirteen43Odd
end
end

section
/- The square is impossible in the 257 residual. -/

section
namespace OMA.OddPool
open Finset

private theorem split_source {R : Finset ℕ} {D F T : ℕ}
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=T*(∏p∈R,p)) :
    ∃X⊆R,∃A B : ℕ,A*B=T ∧
      D*(∏p∈X,(p+1))=A*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=B*(∏p∈R\X,p) := by
  induction R using Finset.induction_on_max generalizing D F with
  | empty =>
    exact ⟨∅,Subset.rfl,D,F,by simpa using eq,by simp,by simp⟩
  | insert p S lt ih =>
    have ps : p∉S := fun h => (lt_irrefl p) (lt p h)
    have prime := (pr p (mem_insert_self ..)).1
    have pOdd := Nat.odd_iff.mp (prime.odd_of_ne_two (pr p (mem_insert_self ..)).2)
    have ordinary (q : ℕ) (m : q∈S) : q.Prime ∧ q≠2 := pr q (mem_insert_of_mem m)
    simp only [prod_insert ps] at eq
    have noRest : ¬p∣∏q∈S,(q+1) := by
      intro bad
      obtain ⟨q,m,dv⟩ := prime.prime.exists_mem_finset_dvd bad
      have qOdd := Nat.odd_iff.mp ((ordinary q m).1.odd_of_ne_two (ordinary q m).2)
      have smaller := lt q m
      have lower := Nat.le_of_dvd (Nat.succ_pos q) dv
      omega
    have noSelf : ¬p∣p+1 := fun d => prime.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl p)).mp d))
    have hit : p∣D*F*((p+1)*∏q∈S,(q+1)) := eq ▸ (dvd_mul_right p _).mul_left _
    have side := prime.dvd_mul.mp ((prime.dvd_mul.mp hit).resolve_right
      (fun other => (prime.dvd_mul.mp other).elim noSelf noRest))
    have remove {A B : ℕ} (bal : (p*A)*B*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q)) :
        (A*(p+1))*B*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
      apply Nat.eq_of_mul_eq_mul_left prime.pos
      simpa only [mul_assoc,mul_left_comm,mul_comm] using bal
    rcases side with ⟨d,rfl⟩|⟨f,rfl⟩
    · obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary (remove eq)
      have px : p∉X := fun h => ps (sub h)
      have comp : insert p S \ insert p X=S\X := by
        ext t
        simp only [mem_sdiff,mem_insert]
        by_cases same : t=p
        · subst t; simp [ps]
        · simp [same]
      refine ⟨insert p X,insert_subset_insert p sub,A,B,total,?_,by simpa only [comp] using right⟩
      simp only [prod_insert px]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) left
    · have flip : (p*f)*D*((p+1)*∏q∈S,(q+1))=T*(p*∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using eq
      have rest : D*(f*(p+1))*(∏q∈S,(q+1))=T*(∏q∈S,q) := by
        simpa only [mul_assoc,mul_left_comm,mul_comm] using remove flip
      obtain ⟨X,sub,A,B,total,left,right⟩ := ih ordinary rest
      have px : p∉X := fun h => ps (sub h)
      have pc : p∉S\X := fun h => ps (mem_sdiff.mp h).1
      refine ⟨X,sub.trans (subset_insert _ _),A,B,total,left,?_⟩
      rw [insert_sdiff_of_notMem _ px]
      simp only [prod_insert pc]
      simpa only [mul_assoc,mul_left_comm,mul_comm] using congrArg (p*·) right

/-- The four terminal factors include the exact complementary binary exponents and odd multipliers. -/
theorem allocate {R : Finset ℕ} {D F I G : ℕ} (oddG : Odd G)
    (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : D*F*(∏p∈R,(p+1))=2^I*G*(∏p∈R,p)) :
    ∃ X⊆R,∃ i k g h : ℕ,i+k=I ∧ g*h=G ∧ 0<g ∧ 0<h ∧ Odd g ∧ Odd h ∧
      D*(∏p∈X,(p+1))=2^i*g*(∏p∈X,p) ∧
      F*(∏p∈R\X,(p+1))=2^k*h*(∏p∈R\X,p) := by
  obtain ⟨X,sub,A,B,total,left,right⟩ := split_source pr eq
  have dvd : A∣2^I*G := total ▸ dvd_mul_right A B
  obtain ⟨a,g,da,dg,rfl⟩ := exists_dvd_and_dvd_of_dvd_mul dvd
  obtain ⟨i,le,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp da
  obtain ⟨h,gh⟩ := dg
  have oddBoth := Nat.odd_mul.mp (show Odd (g*h) from gh ▸ oddG)
  have gpos : 0<g := by obtain ⟨l,hl⟩ := oddBoth.1; omega
  have hpos : 0<h := by obtain ⟨l,hl⟩ := oddBoth.2; omega
  have ik : i+(I-i)=I := by omega
  have other : B=2^(I-i)*h := by
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^i*g)
    rw [total,gh]
    conv_lhs => rw [← ik,pow_add]
    ring
  exact ⟨X,sub,i,I-i,g,h,ik,gh.symm,gpos,hpos,oddBoth.1,oddBoth.2,left,by simpa only [other] using right⟩

end OMA.OddPool

/- Reduced dyadic source factors of coprime odd index. -/
namespace OMA.QIndex

def part (d : ℕ) := (256^d+1)/257

theorem base_dvd {d : ℕ} (od : Odd d) : 257 ∣ 256^d+1 := by
  simpa only [one_pow] using od.nat_add_dvd_pow_add_pow 256 1

theorem part_eq {d : ℕ} (od : Odd d) : 257*part d=256^d+1 :=
  Nat.mul_div_cancel' (base_dvd od)

theorem divides_part {d u : ℕ} (odd : Odd u) (du : d∣u) : part d ∣ part u := by
  obtain ⟨v,eq⟩ := du
  have both := Nat.odd_mul.mp (eq ▸ odd : Odd (d*v))
  have full : 256^d+1 ∣ 256^u+1 := by
    rw [eq,pow_mul]
    simpa only [one_pow] using both.2.nat_add_dvd_pow_add_pow (256^d) 1
  rw [←part_eq both.1,←part_eq odd] at full
  exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 257) full

private theorem divides_square {x c : ℕ} (pos : 1 ≤ x) (h : c∣x+1) : c∣x^2-1 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le pos
  apply h.trans
  refine ⟨t,?_⟩
  have id : (1+t)^2=(1+t+1)*t+1 := by ring
  omega

private theorem not_mod_255 {c r : ℕ} (pc : c.Prime) (cr : c∣256^r+1) (hd : c∣255) : False := by
  have one : 256 ≡ 1 [MOD c] := (show 256 ≡ 1 [MOD 255] by decide).of_dvd hd
  have cong : 256^r+1 ≡ 2 [MOD c] := by simpa using (one.pow r).add_right 1
  have two : c∣2 := Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr cr))
  have same := (Nat.prime_dvd_prime_iff_eq pc Nat.prime_two).mp two
  exact (by decide : ¬2∣255) (same ▸ hd)

/-- A reduced alternating geometric sum of odd length is that length modulo 257. -/
theorem part_mod {d : ℕ} (od : Odd d) : part d ≡ d [MOD 257] := by
  obtain ⟨k,rfl⟩ := od
  induction k with
  | zero => decide
  | succ k ih =>
    let t := 2*k+1
    have ot : Odd t := ⟨k,rfl⟩
    have os : Odd (t+2) := ⟨k+1, by dsimp [t]; omega⟩
    have first := part_eq ot
    have next := part_eq os
    rw [pow_add] at next
    change 257*part (t+2)=256^t*65536+1 at next
    have recurrence : part (t+2)+255=65536*part t := by omega
    have same : part (t+2)+255 ≡ t [MOD 257] := by
      rw [recurrence]
      simpa only [one_mul] using (show 65536 ≡ 1 [MOD 257] by decide).mul ih
    have back := same.add_right 2
    rw [Nat.add_assoc] at back
    change part (t+2)+257 ≡ t+2 [MOD 257] at back
    have cancel : part (t+2)+257 ≡ part (t+2) [MOD 257] := Nat.modEq_iff_dvd.mpr (by simp)
    have : part (t+2) ≡ t+2 [MOD 257] := cancel.symm.trans back
    exact this

set_option maxRecDepth 4096 in
theorem coprime_parts {p q u : ℕ} (odd : Odd u) (pu : p∣u) (qu : q∣u)
    (cp : p.Coprime q) : (part p).Coprime (part q) := by
  apply Nat.coprime_of_dvd
  intro c pc hp hq
  have odd_of {r : ℕ} (d : r∣u) : Odd r := by
    obtain ⟨v,eq⟩ := d
    exact (Nat.odd_mul.mp (eq ▸ odd : Odd (r*v))).1
  have whole {r : ℕ} (d : r∣u) (h : c∣part r) : c∣256^r+1 := by
    rw [←part_eq (odd_of d)]
    exact h.mul_left _
  have square {r : ℕ} (h : c∣256^r+1) : c∣256^(2*r)-1 := by
    rw [Nat.mul_comm 2 r,pow_mul]
    exact divides_square (Nat.one_le_of_lt (pow_pos (by decide : 0 < 256) r)) h
  have gcddiv := Nat.dvd_gcd (square (whole pu hp)) (square (whole qu hq))
  rw [Nat.pow_sub_one_gcd_pow_sub_one,Nat.gcd_mul_left,cp.gcd_eq_one,mul_one] at gcddiv
  change c∣255*257 at gcddiv
  rcases pc.dvd_mul.mp gcddiv with bad|bad
  · exact not_mod_255 pc (whole pu hp) bad
  · have same := (Nat.prime_dvd_prime_iff_eq pc (by decide : Nat.Prime 257)).mp bad
    subst c
    have pd := Nat.modEq_zero_iff_dvd.mp ((part_mod (odd_of pu)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hp))
    have qd := Nat.modEq_zero_iff_dvd.mp ((part_mod (odd_of qu)).symm.trans (Nat.modEq_zero_iff_dvd.mpr hq))
    have bad := Nat.dvd_gcd pd qd
    rw [cp.gcd_eq_one] at bad
    exact (by decide : ¬257∣1) bad

private theorem div_three_square {p : ℕ} (good : ¬3∣p) : 3∣8*p^2+1 := by
  have small := Nat.mod_lt p (by decide : 0 < 3)
  have off : p%3≠0 := fun h => good (Nat.dvd_of_mod_eq_zero h)
  have cases : p%3=1 ∨ p%3=2 := by omega
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
  rcases cases with d|d <;> rw [d]

/-- If every proper divisor forces the indicated Mersenne prime, a prime power
index has exponent at most two. The result also records the forced leaf. -/
theorem of_prime_power {u : ℕ} {R : Finset ℕ} (pow : IsPrimePow u)
    (proper_leaf : ∀d, 2≤d → d∣u → d<u → 2^(8*d+1)-1∈R ∧ (2^(8*d+1)-1).Prime) :
    u.Prime ∨ ∃p : ℕ, p.Prime ∧ u=p^2 ∧ p%3=2 ∧ (8*p+1).Prime ∧
      2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime := by
  obtain ⟨p,k,pp,positive,pk⟩ := (isPrimePow_nat_iff u).mp pow
  have div : p∣u := pk ▸ dvd_pow_self p positive.ne'
  by_cases one : k=1
  · left
    rw [one,pow_one] at pk
    exact pk ▸ pp
  have lower : p<u := by
    rw [←pk]
    simpa only [pow_one] using pow_lt_pow_right₀ pp.one_lt (show 1<k by omega)
  obtain ⟨mem,mers⟩ := proper_leaf p pp.two_le div lower
  have idx := Nat.Prime.of_mersenne mers
  have p3 : ¬3∣p := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d
    subst p
    exact (by decide : ¬(8*3+1 : ℕ).Prime) idx
  have k2 : k=2 := by
    by_contra ne
    have gt : 2<k := by omega
    have sub : p^2∣u := pk ▸ (pow_dvd_pow p gt.le)
    have low : p^2<u := pk ▸ pow_lt_pow_right₀ pp.one_lt gt
    have big : 2≤p^2 := (Nat.le_self_pow (by decide) p).trans' pp.two_le
    have bad := Nat.Prime.of_mersenne ((proper_leaf _ big sub low).2)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three bad).mp (div_three_square p3)
    omega
  have index : ¬3∣8*p+1 := fun d => by
    have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three idx).mp d
    have := pp.two_le
    omega
  exact Or.inr ⟨p,pp,by simpa [k2] using pk.symm,by omega,idx,mem,mers⟩

end OMA.QIndex

/- A zero-charge component of mass K*(2^t+1)/(K*2^t+1) requires one of
the first two possible Mersenne leaves above 2^t. -/
namespace OMA.QIndex
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

theorem mass_mono {T S : Finset ℕ} (sub : T⊆S) : mass T≤ mass S := by
  apply Finset.prod_le_prod_of_subset_of_one_le sub
  · intro p _; positivity
  · intro p _ _
    have : 0≤1/(p:ℚ) := by positivity
    linarith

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

theorem tail_forces_leaf {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16 ≤ t) (even : Even t) (k4 : 4 ≤ K)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S, ∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime := by
  have pair := leaf_pair ht k4 pr child unique no3 bulk
  have ev2 : Even (t+2) := even.add (by decide : Even 2)
  have mem := pair.resolve_right (fun m => no_even_mersenne ev2 (by omega) (pr _ m).1)
  exact ⟨mem,(pr _ mem).1⟩

end OMA.QIndex

/- The closure and uniqueness of a purely dyadic forest follow from its
exact balance and the distinct primes in its denominator. -/

namespace OMA.QIndex
open Finset

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*mass S=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : mass S*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq

/-- A pure complementary factor of the reduced binary seed forces the leaf
of Mersenne exponent 8d+1 in its own denominator. -/
theorem pure_leaf {u d F : ℕ} {S : Finset ℕ} (d2 : 2≤d) (proper : d<u)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    2^(8*d+1)-1∈S ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  have k4 : (4:ℚ) ≤ 2^(8*u-8*d) :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ 8*u-8*d by omega)
  apply tail_forces_leaf (by omega : 16≤8*d) (show Even (8*d) from ⟨4*d,by omega⟩) k4 pr child unique no3
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

end OMA.QIndex

/- Full consumption of an arbitrary fixed odd pool at every nontrivial divisor
restricts the odd index to a prime or a prime square. -/
namespace OMA.QIndex
open Finset

/-- Every factor attached to a nontrivial index takes the whole odd multiplier
and has the specified difference between its binary exponent and the seed exponent. -/
def Full {u : ℕ} (R : Finset ℕ) (G b : ℕ) : Prop :=
  ∀ {d i g : ℕ} {S : Finset ℕ}, 2≤d → d∣u → S⊆R → g∣G →
    part d*(∏p∈S,(p+1))=2^i*g*(∏p∈S,p) → g=G ∧ i+b=8*d

private theorem right_one {G g h : ℕ} (pos : 0<G) (whole : g=G) (all : g*h=G) : h=1 := by
  apply Nat.eq_of_mul_eq_mul_left pos
  simpa only [whole,mul_one] using all

/-- Coprime indices have coprime reduced source factors. Allocating those factors
separately cannot give the full, nontrivial pool twice. -/
theorem prime_power {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (oddG : Odd G) (large : 1<G) (pr : ∀p∈R,p.Prime ∧ p≠2)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p))
    (full : Full (u:=u) R G b) : IsPrimePow u := by
  by_contra no
  obtain ⟨p,mp,q,mq,diff⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le two).mp no
  obtain ⟨pp,pu,_⟩ := Nat.mem_primeFactors.mp mp
  obtain ⟨qq,qu,_⟩ := Nat.mem_primeFactors.mp mq
  have cop := pp.coprime_iff_not_dvd.mpr (fun h => diff ((Nat.prime_dvd_prime_iff_eq pp qq).mp h))
  have both := (coprime_parts odd pu qu cop).mul_dvd_of_dvd_of_dvd
    (divides_part odd pu) (divides_part odd qu)
  obtain ⟨F,rest⟩ := both
  have triple : part p*(part q*F)*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by
    rw [←mul_assoc,←rest]
    exact eq
  obtain ⟨X,sub,i,k,g,h,_,gh,_,_,_,oh,bx,cy⟩ := OMA.OddPool.allocate oddG pr triple
  have hg : g∣G := ⟨h,gh.symm⟩
  have hh : h∣G := ⟨g,gh.symm.trans (mul_comm g h)⟩
  have h1 := right_one (by omega : 0<G) (full pp.two_le pu sub hg bx).1 gh
  have yp : ∀r∈R\X,r.Prime ∧ r≠2 := fun r m => pr r (mem_sdiff.mp m).1
  obtain ⟨Y,subY,_,_,r,s,_,rs,_,_,_,_,qy,_⟩ := OMA.OddPool.allocate oh yp cy
  have rr : r∣h := ⟨s,rs.symm⟩
  have rg := (full qq.two_le qu (subY.trans sdiff_subset) (rr.trans hh) qy).1
  have r1 := Nat.dvd_one.mp (h1 ▸ rr : r∣1)
  omega

/-- The complement to each proper index has a purely dyadic balance. -/
theorem proper_leaf {R : Finset ℕ} {u d n G b : ℕ} (odd : Odd u) (d2 : 2≤d)
    (du : d∣u) (proper : d<u) (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) :
    2^(8*d+1)-1∈R ∧ (2^(8*d+1)-1).Prime := by
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 := right_one (by omega : 0<G) whole gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  obtain ⟨m,prime⟩ := pure_leaf d2 proper (fun p h => pr p (mem_sdiff.mp h).1) seed cy
  exact ⟨(mem_sdiff.mp m).1,prime⟩

theorem classify {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) :
    u.Prime ∨ ∃p : ℕ, p.Prime ∧ u=p^2 ∧ p%3=2 ∧ (8*p+1).Prime ∧
      2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime :=
  of_prime_power (prime_power odd two oddG large (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) eq full)
    (fun _ d2 du lt => proper_leaf odd d2 du lt scale oddG large pr eq full)

/-- Exponent form for an application whose residual number is indexed by a. -/
theorem classify_exponent {R : Finset ℕ} {a n G b : ℕ} (floor : 16≤a) (residue : a%16=8)
    (scale : n+b=a) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part (a/8)*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=a/8) R G b) :
    (∃p : ℕ, p.Prime ∧ a=8*p) ∨ ∃p : ℕ, p.Prime ∧ a=8*p^2 ∧ p%3=2 ∧
      (8*p+1).Prime ∧ 2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime := by
  have au : a=8*(a/8) := by omega
  have odd : Odd (a/8) := ⟨a/16,by omega⟩
  rcases classify odd (by omega) (by omega : n+b=8*(a/8)) oddG large pr eq full with
    first|⟨p,pp,pk,rem,idx,mem,mers⟩
  · exact Or.inl ⟨a/8,first,au⟩
  · exact Or.inr ⟨p,pp,au.trans (congrArg (8*·) pk),rem,idx,mem,mers⟩

end OMA.QIndex

/- A finite divisor sieve for the required complementary Mersenne prime. The listed witnesses are checked in the kernel. Larger divisors were retrieved from the public FactorDB Mersenne records. -/
namespace Thirteen43SmallSource
namespace MersenneSieve
open Finset

private abbrev picked (p : ℕ) : Prop := p=2 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=29 ∨ p=71 ∨ p=101 ∨ p=107 ∨ p=131 ∨ p=137 ∨ p=149 ∨ p=179 ∨ p=239 ∨ p=269 ∨ p=347 ∨ p=401 ∨ p=431 ∨ p=449 ∨ p=479 ∨ p=491 ∨ p=509 ∨ p=557 ∨ p=599 ∨ p=617 ∨ p=659 ∨ p=677 ∨ p=761 ∨ p=809 ∨ p=821 ∨ p=857 ∨ p=929 ∨ p=941 ∨ p=947 ∨ p=977

private abbrev entry (p d : ℕ) : Prop := picked p ∨ p≤1 ∨
  (1<d ∧ d<p ∧ d∣p) ∨ (1<d ∧ d<8*p+1 ∧ d∣8*p+1)

private lemma from_entry {p d : ℕ} (cert : entry p d) (prime : p.Prime) (index : (8*p+1).Prime) : picked p := by
  rcases cert with ok|tiny|⟨lo,hi,dv⟩|⟨lo,hi,dv⟩
  · exact ok
  · have := prime.two_le
    omega
  · rcases (Nat.dvd_prime prime).mp dv with eq|eq <;> omega
  · rcases (Nat.dvd_prime index).mp dv with eq|eq <;> omega

private def row0 : List ℕ := [0,0,0,5,2,0,2,3,2,3,2,0,2,3,2,3,2,0,2,3,2,3,2,5,2,5,2,3,2,0,2,3]
set_option maxRecDepth 8192 in
private theorem block0 : ∀r : Fin 32, entry (0+r.val) (row0[r.val]!) := by decide +kernel

private def row1 : List ℕ := [2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,13,2,7,2,3,2,5,2,5,2,3,2,11,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block1 : ∀r : Fin 32, entry (32+r.val) (row1[r.val]!) := by decide +kernel

private def row2 : List ℕ := [2,5,2,3,2,3,2,0,2,3,2,3,2,7,2,3,2,3,2,5,2,5,2,3,2,23,2,7,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block2 : ∀r : Fin 32, entry (64+r.val) (row2[r.val]!) := by decide +kernel

private def row3 : List ℕ := [2,3,2,3,2,0,2,3,2,3,2,0,2,3,2,3,2,5,2,5,2,3,2,7,2,11,2,3,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block3 : ∀r : Fin 32, entry (96+r.val) (row3[r.val]!) := by decide +kernel

private def row4 : List ℕ := [2,3,2,0,2,7,2,3,2,0,2,3,2,3,2,11,2,5,2,3,2,0,2,3,2,3,2,5,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block4 : ∀r : Fin 32, entry (128+r.val) (row4[r.val]!) := by decide +kernel

private def row5 : List ℕ := [2,7,2,3,2,3,2,7,2,13,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,11,2,3,2,11]
set_option maxRecDepth 8192 in
private theorem block5 : ∀r : Fin 32, entry (160+r.val) (row5[r.val]!) := by decide +kernel

private def row6 : List ℕ := [2,3,2,3,2,19,2,3,2,3,2,7,2,5,2,3,2,11,2,3,2,3,2,5,2,7,2,3,2,13,2,3]
set_option maxRecDepth 8192 in
private theorem block6 : ∀r : Fin 32, entry (192+r.val) (row6[r.val]!) := by decide +kernel

private def row7 : List ℕ := [2,3,2,23,2,3,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,13,2,3,2,7,2,11,2,3]
set_option maxRecDepth 8192 in
private theorem block7 : ∀r : Fin 32, entry (224+r.val) (row7[r.val]!) := by decide +kernel

private def row8 : List ℕ := [2,11,2,7,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,3,2,3,2,13,2,3,2,3,2,7]
set_option maxRecDepth 8192 in
private theorem block8 : ∀r : Fin 32, entry (256+r.val) (row8[r.val]!) := by decide +kernel

private def row9 : List ℕ := [2,17,2,3,2,5,2,5,2,3,2,13,2,7,2,3,2,5,2,3,2,3,2,19,2,3,2,3,2,43,2,11]
set_option maxRecDepth 8192 in
private theorem block9 : ∀r : Fin 32, entry (288+r.val) (row9[r.val]!) := by decide +kernel

private def row10 : List ℕ := [2,3,2,17,2,5,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,11,2,7,2,3,2,0,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block10 : ∀r : Fin 32, entry (320+r.val) (row10[r.val]!) := by decide +kernel

private def row11 : List ℕ := [2,5,2,5,2,3,2,13,2,19,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,13,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block11 : ∀r : Fin 32, entry (352+r.val) (row11[r.val]!) := by decide +kernel

private def row12 : List ℕ := [2,5,2,3,2,11,2,17,2,3,2,5,2,3,2,3,2,0,2,13,2,3,2,11,2,3,2,3,2,7,2,5]
set_option maxRecDepth 8192 in
private theorem block12 : ∀r : Fin 32, entry (384+r.val) (row12[r.val]!) := by decide +kernel

private def row13 : List ℕ := [2,3,2,7,2,3,2,3,2,5,2,7,2,3,2,0,2,3,2,3,2,19,2,3,2,3,2,5,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block13 : ∀r : Fin 32, entry (416+r.val) (row13[r.val]!) := by decide +kernel

private def row14 : List ℕ := [2,0,2,11,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,37,2,7,2,3,2,11,2,5,2,3,2,0]
set_option maxRecDepth 8192 in
private theorem block14 : ∀r : Fin 32, entry (448+r.val) (row14[r.val]!) := by decide +kernel

private def row15 : List ℕ := [2,13,2,3,2,5,2,3,2,3,2,0,2,17,2,3,2,7,2,3,2,3,2,5,2,5,2,3,2,0,2,7]
set_option maxRecDepth 8192 in
private theorem block15 : ∀r : Fin 32, entry (480+r.val) (row15[r.val]!) := by decide +kernel

private def row16 : List ℕ := [2,3,2,5,2,11,2,3,2,11,2,3,2,3,2,17,2,23,2,3,2,13,2,5,2,3,2,7,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block16 : ∀r : Fin 32, entry (512+r.val) (row16[r.val]!) := by decide +kernel

private def row17 : List ℕ := [2,5,2,3,2,3,2,19,2,7,2,3,2,0,2,13,2,3,2,5,2,5,2,3,2,29,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block17 : ∀r : Fin 32, entry (544+r.val) (row17[r.val]!) := by decide +kernel

private def row18 : List ℕ := [2,3,2,3,2,7,2,11,2,3,2,7,2,19,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block18 : ∀r : Fin 32, entry (576+r.val) (row18[r.val]!) := by decide +kernel

private def row19 : List ℕ := [2,3,2,13,2,3,2,3,2,0,2,3,2,3,2,7,2,5,2,3,2,17,2,3,2,3,2,5,2,7,2,3]
set_option maxRecDepth 8192 in
private theorem block19 : ∀r : Fin 32, entry (608+r.val) (row19[r.val]!) := by decide +kernel

private def row20 : List ℕ := [2,23,2,3,2,3,2,31,2,11,2,3,2,5,2,5,2,3,2,0,2,3,2,3,2,5,2,23,2,3,2,11]
set_option maxRecDepth 8192 in
private theorem block20 : ∀r : Fin 32, entry (640+r.val) (row20[r.val]!) := by decide +kernel

private def row21 : List ℕ := [2,3,2,3,2,0,2,7,2,3,2,5,2,5,2,3,2,13,2,3,2,3,2,5,2,17,2,3,2,71,2,19]
set_option maxRecDepth 8192 in
private theorem block21 : ∀r : Fin 32, entry (672+r.val) (row21[r.val]!) := by decide +kernel

private def row22 : List ℕ := [2,3,2,7,2,3,2,3,2,23,2,5,2,3,2,11,2,7,2,3,2,5,2,3,2,3,2,17,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block22 : ∀r : Fin 32, entry (704+r.val) (row22[r.val]!) := by decide +kernel

private def row23 : List ℕ := [2,11,2,3,2,3,2,5,2,5,2,3,2,7,2,3,2,3,2,5,2,3,2,3,2,0,2,7,2,3,2,13]
set_option maxRecDepth 8192 in
private theorem block23 : ∀r : Fin 32, entry (736+r.val) (row23[r.val]!) := by decide +kernel

private def row24 : List ℕ := [2,3,2,3,2,5,2,5,2,3,2,19,2,11,2,3,2,5,2,3,2,3,2,7,2,13,2,3,2,7,2,17]
set_option maxRecDepth 8192 in
private theorem block24 : ∀r : Fin 32, entry (768+r.val) (row24[r.val]!) := by decide +kernel

private def row25 : List ℕ := [2,3,2,11,2,5,2,3,2,0,2,3,2,3,2,5,2,19,2,3,2,0,2,3,2,3,2,13,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block25 : ∀r : Fin 32, entry (800+r.val) (row25[r.val]!) := by decide +kernel

private def row26 : List ℕ := [2,7,2,5,2,3,2,7,2,29,2,3,2,5,2,7,2,3,2,23,2,3,2,3,2,0,2,3,2,3,2,5]
set_option maxRecDepth 8192 in
private theorem block26 : ∀r : Fin 32, entry (832+r.val) (row26[r.val]!) := by decide +kernel

private def row27 : List ℕ := [2,5,2,3,2,11,2,13,2,3,2,5,2,3,2,3,2,7,2,3,2,3,2,47,2,7,2,3,2,19,2,5]
set_option maxRecDepth 8192 in
private theorem block27 : ∀r : Fin 32, entry (864+r.val) (row27[r.val]!) := by decide +kernel

private def row28 : List ℕ := [2,3,2,29,2,17,2,3,2,5,2,3,2,3,2,37,2,11,2,3,2,7,2,3,2,3,2,13,2,5,2,3]
set_option maxRecDepth 8192 in
private theorem block28 : ∀r : Fin 32, entry (896+r.val) (row28[r.val]!) := by decide +kernel

private def row29 : List ℕ := [2,0,2,7,2,3,2,5,2,3,2,3,2,0,2,23,2,3,2,0,2,13,2,3,2,5,2,5,2,3,2,7]
set_option maxRecDepth 8192 in
private theorem block29 : ∀r : Fin 32, entry (928+r.val) (row29[r.val]!) := by decide +kernel

private def row30 : List ℕ := [2,31,2,3,2,5,2,3,2,3,2,17,2,7,2,3,2,0,2,11,2,3,2,5,2,5,2,3,2,23,2,3]
set_option maxRecDepth 8192 in
private theorem block30 : ∀r : Fin 32, entry (960+r.val) (row30[r.val]!) := by decide +kernel

private def row31 : List ℕ := [2,3,2,5,2,3,2,3,2,7,2,17,2,3,2,19,2,3,2,3,2,5,2,5,2,3,2,31,2,3,2,3]
set_option maxRecDepth 8192 in
private theorem block31 : ∀r : Fin 32, entry (992+r.val) (row31[r.val]!) := by decide +kernel

private theorem blocks (b r : Fin 32) : ∃d, entry (32*b.val+r.val) d := by
  fin_cases b
  · exact ⟨_,block0 r⟩
  · exact ⟨_,block1 r⟩
  · exact ⟨_,block2 r⟩
  · exact ⟨_,block3 r⟩
  · exact ⟨_,block4 r⟩
  · exact ⟨_,block5 r⟩
  · exact ⟨_,block6 r⟩
  · exact ⟨_,block7 r⟩
  · exact ⟨_,block8 r⟩
  · exact ⟨_,block9 r⟩
  · exact ⟨_,block10 r⟩
  · exact ⟨_,block11 r⟩
  · exact ⟨_,block12 r⟩
  · exact ⟨_,block13 r⟩
  · exact ⟨_,block14 r⟩
  · exact ⟨_,block15 r⟩
  · exact ⟨_,block16 r⟩
  · exact ⟨_,block17 r⟩
  · exact ⟨_,block18 r⟩
  · exact ⟨_,block19 r⟩
  · exact ⟨_,block20 r⟩
  · exact ⟨_,block21 r⟩
  · exact ⟨_,block22 r⟩
  · exact ⟨_,block23 r⟩
  · exact ⟨_,block24 r⟩
  · exact ⟨_,block25 r⟩
  · exact ⟨_,block26 r⟩
  · exact ⟨_,block27 r⟩
  · exact ⟨_,block28 r⟩
  · exact ⟨_,block29 r⟩
  · exact ⟨_,block30 r⟩
  · exact ⟨_,block31 r⟩


private theorem small_pair (p : Fin 1024) (prime : p.val.Prime) (index : (8*p.val+1).Prime) : picked p.val := by
  let b : Fin 32 := ⟨p.val/32,by have := p.isLt; omega⟩
  let r : Fin 32 := ⟨p.val%32,by omega⟩
  obtain ⟨d,tab⟩ := blocks b r
  have eq : 32*b.val+r.val=p.val := by dsimp [b,r]; omega
  rw [eq] at tab
  exact from_entry tab prime index

set_option maxRecDepth 32768 in
private theorem composite {n : ℕ} (d : ℕ) (lo : 1 < d) (hi : d < 2^n-1)
    (part : d∣2^n-1) : ¬(2^n-1).Prime := by
  intro hp
  rcases (Nat.dvd_prime hp).mp part with one|all <;> omega

set_option maxRecDepth 32768 in
private theorem reject5 : ¬(2^41-1 : ℕ).Prime :=
  composite (n:=41) 13367 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject17 : ¬(2^137-1 : ℕ).Prime :=
  composite (n:=137) 32032215596496435569 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject29 : ¬(2^233-1 : ℕ).Prime :=
  composite (n:=233) 1399 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject71 : ¬(2^569-1 : ℕ).Prime :=
  composite (n:=569) 15854617 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject101 : ¬(2^809-1 : ℕ).Prime :=
  composite (n:=809) 4148386731260605647525186547488842396461625774241327567978137 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject107 : ¬(2^857-1 : ℕ).Prime :=
  composite (n:=857) 6857 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject131 : ¬(2^1049-1 : ℕ).Prime :=
  composite (n:=1049) 33569 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject137 : ¬(2^1097-1 : ℕ).Prime :=
  composite (n:=1097) 980719 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject149 : ¬(2^1193-1 : ℕ).Prime :=
  composite (n:=1193) 121687 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject179 : ¬(2^1433-1 : ℕ).Prime :=
  composite (n:=1433) 20063 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject239 : ¬(2^1913-1 : ℕ).Prime :=
  composite (n:=1913) 6301423 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject269 : ¬(2^2153-1 : ℕ).Prime :=
  composite (n:=2153) 66074717928721 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject347 : ¬(2^2777-1 : ℕ).Prime :=
  composite (n:=2777) 413561875799 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject401 : ¬(2^3209-1 : ℕ).Prime :=
  composite (n:=3209) 314661421704271 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject431 : ¬(2^3449-1 : ℕ).Prime :=
  composite (n:=3449) 565822247 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject449 : ¬(2^3593-1 : ℕ).Prime :=
  composite (n:=3593) 21559 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject479 : ¬(2^3833-1 : ℕ).Prime :=
  composite (n:=3833) 14193959303 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject491 : ¬(2^3929-1 : ℕ).Prime :=
  composite (n:=3929) 160020313 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject509 : ¬(2^4073-1 : ℕ).Prime :=
  composite (n:=4073) 5669617 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject557 : ¬(2^4457-1 : ℕ).Prime :=
  composite (n:=4457) 1631263 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject599 : ¬(2^4793-1 : ℕ).Prime :=
  composite (n:=4793) 67103 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject617 : ¬(2^4937-1 : ℕ).Prime :=
  composite (n:=4937) 224209400033890009931837488284049711636925260561 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject659 : ¬(2^5273-1 : ℕ).Prime :=
  composite (n:=5273) 38134337 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject677 : ¬(2^5417-1 : ℕ).Prime :=
  composite (n:=5417) 433361 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject761 : ¬(2^6089-1 : ℕ).Prime :=
  composite (n:=6089) 52969672361 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject809 : ¬(2^6473-1 : ℕ).Prime :=
  composite (n:=6473) 2796337 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject821 : ¬(2^6569-1 : ℕ).Prime :=
  composite (n:=6569) 6621553 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject857 : ¬(2^6857-1 : ℕ).Prime :=
  composite (n:=6857) 1567422963895137373273 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject929 : ¬(2^7433-1 : ℕ).Prime :=
  composite (n:=7433) 1735955307676370227033 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject941 : ¬(2^7529-1 : ℕ).Prime :=
  composite (n:=7529) 105407 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject947 : ¬(2^7577-1 : ℕ).Prime :=
  composite (n:=7577) 757126627374005209 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
private theorem reject977 : ¬(2^7817-1 : ℕ).Prime :=
  composite (n:=7817) 85164882170233 (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 32768 in
theorem small_mersenne {p : ℕ} (prime : p.Prime) (lt : p < 1024)
    (mers : (2^(8*p+1)-1).Prime) : p=2 ∨ p=11 := by
  have index : (8*p+1).Prime := Nat.Prime.of_mersenne mers
  have pool := small_pair ⟨p,lt⟩ prime index
  change p=2 ∨ p=5 ∨ p=11 ∨ p=17 ∨ p=29 ∨ p=71 ∨ p=101 ∨ p=107 ∨ p=131 ∨ p=137 ∨ p=149 ∨ p=179 ∨ p=239 ∨ p=269 ∨ p=347 ∨ p=401 ∨ p=431 ∨ p=449 ∨ p=479 ∨ p=491 ∨ p=509 ∨ p=557 ∨ p=599 ∨ p=617 ∨ p=659 ∨ p=677 ∨ p=761 ∨ p=809 ∨ p=821 ∨ p=857 ∨ p=929 ∨ p=941 ∨ p=947 ∨ p=977 at pool
  rcases pool with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · omega
  · rw [show 8*5+1=41 by decide] at mers
    exact (reject5 mers).elim
  · omega
  · rw [show 8*17+1=137 by decide] at mers
    exact (reject17 mers).elim
  · rw [show 8*29+1=233 by decide] at mers
    exact (reject29 mers).elim
  · rw [show 8*71+1=569 by decide] at mers
    exact (reject71 mers).elim
  · rw [show 8*101+1=809 by decide] at mers
    exact (reject101 mers).elim
  · rw [show 8*107+1=857 by decide] at mers
    exact (reject107 mers).elim
  · rw [show 8*131+1=1049 by decide] at mers
    exact (reject131 mers).elim
  · rw [show 8*137+1=1097 by decide] at mers
    exact (reject137 mers).elim
  · rw [show 8*149+1=1193 by decide] at mers
    exact (reject149 mers).elim
  · rw [show 8*179+1=1433 by decide] at mers
    exact (reject179 mers).elim
  · rw [show 8*239+1=1913 by decide] at mers
    exact (reject239 mers).elim
  · rw [show 8*269+1=2153 by decide] at mers
    exact (reject269 mers).elim
  · rw [show 8*347+1=2777 by decide] at mers
    exact (reject347 mers).elim
  · rw [show 8*401+1=3209 by decide] at mers
    exact (reject401 mers).elim
  · rw [show 8*431+1=3449 by decide] at mers
    exact (reject431 mers).elim
  · rw [show 8*449+1=3593 by decide] at mers
    exact (reject449 mers).elim
  · rw [show 8*479+1=3833 by decide] at mers
    exact (reject479 mers).elim
  · rw [show 8*491+1=3929 by decide] at mers
    exact (reject491 mers).elim
  · rw [show 8*509+1=4073 by decide] at mers
    exact (reject509 mers).elim
  · rw [show 8*557+1=4457 by decide] at mers
    exact (reject557 mers).elim
  · rw [show 8*599+1=4793 by decide] at mers
    exact (reject599 mers).elim
  · rw [show 8*617+1=4937 by decide] at mers
    exact (reject617 mers).elim
  · rw [show 8*659+1=5273 by decide] at mers
    exact (reject659 mers).elim
  · rw [show 8*677+1=5417 by decide] at mers
    exact (reject677 mers).elim
  · rw [show 8*761+1=6089 by decide] at mers
    exact (reject761 mers).elim
  · rw [show 8*809+1=6473 by decide] at mers
    exact (reject809 mers).elim
  · rw [show 8*821+1=6569 by decide] at mers
    exact (reject821 mers).elim
  · rw [show 8*857+1=6857 by decide] at mers
    exact (reject857 mers).elim
  · rw [show 8*929+1=7433 by decide] at mers
    exact (reject929 mers).elim
  · rw [show 8*941+1=7529 by decide] at mers
    exact (reject941 mers).elim
  · rw [show 8*947+1=7577 by decide] at mers
    exact (reject947 mers).elim
  · rw [show 8*977+1=7817 by decide] at mers
    exact (reject977 mers).elim


theorem square_floor {p : ℕ} (hp : p.Prime) (bound : 12 ≤ p) (mers : (2^(8*p+1)-1).Prime) : 1024 ≤ p := by
  by_contra! small
  rcases small_mersenne hp small mers with one|two <;> omega

end MersenneSieve
end Thirteen43SmallSource

/- A previously certified finite Mersenne sieve gives the size of the square
index when the common H4 source sieve has excluded the residue 88 modulo 176. -/
namespace OMA.QIndex
open Finset

theorem classify_large_square {R : Finset ℕ} {a n G b : ℕ}
    (floor : 16≤a) (residue : a%16=8) (no88 : a%176≠88)
    (scale : n+b=a) (oddG : Odd G) (large : 1<G) (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part (a/8)*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=a/8) R G b) :
    (∃p : ℕ, p.Prime ∧ a=8*p) ∨ ∃p : ℕ, p.Prime ∧ 1024≤p ∧ a=8*p^2 ∧ p%3=2 ∧
      (8*p+1).Prime ∧ 2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime := by
  rcases classify_exponent floor residue scale oddG large pr eq full with
    ok|⟨p,pp,pk,mod3,index,mem,mers⟩
  · exact Or.inl ok
  · have high : 1024≤p := by
      by_contra! small
      rcases Thirteen43SmallSource.MersenneSieve.small_mersenne pp small mers with two|eleven
      · subst p; norm_num at pk; omega
      · subst p; norm_num at pk; omega
    exact Or.inr ⟨p,pp,high,pk,mod3,index,mem,mers⟩

end OMA.QIndex
end

section
namespace OMA.QNormalization
open OMA.QIndex
theorem part_exact {u : ℕ} (hu : Odd u) : 257 * part u = 2 ^ (8*u) + 1 := by
  have divides : 257 ∣ 256^u + 1 := by
    simpa only [one_pow] using hu.nat_add_dvd_pow_add_pow 256 1
  calc
    257 * part u = 256^u + 1 := Nat.mul_div_cancel' divides
    _ = 2^(8*u) + 1 := by rw [pow_mul]; rfl
end OMA.QNormalization
end

section
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def B (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)

def initialNodes (T : ℕ) : Finset ℕ := {2*T-1,4*T-3,8*T-7,16*T-15}

def discount (T : ℕ) : ℚ := 1/(32*(T:ℚ))

def modified (T q : ℕ) : ℚ := B q - if q∈initialNodes T then discount T else 0

theorem composite_fourth {t : ℕ} (floor : 16≤t) (residue : t%12=4) :
    ¬(32*2^t-31 : ℕ).Prime := by
  have split : t=12*(t/12)+4 := by omega
  have modT : 2^t ≡ 16 [MOD 13] := by
    conv_lhs => rw [split,pow_add,pow_mul]
    simpa only [one_pow,one_mul,show (2:ℕ)^4=16 by decide] using ((show 2^12 ≡ 1 [MOD 13] by decide).pow (t/12)).mul_right 16
  have modN := (show 31 ≡ 32*16 [MOD 13] by decide).trans (modT.symm.mul_left 32)
  have low := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at low
  have d := (Nat.modEq_iff_dvd' (show 31≤32*2^t by omega)).mp modN
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 13) h).mp d
  omega

private theorem two_or_four {p q : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pq : q.Prime) (q2 : q≠2) (edge : q∣p+1) :
    p+1=2*q ∨ 4*q≤p+1 := by
  obtain ⟨s,e⟩ := edge
  have odd := pq.odd_of_ne_two q2
  have even : Even (q*s) := by
    rw [←e]
    exact (pp.odd_of_ne_two p2).add_one
  have ev := (Nat.even_mul.mp even).resolve_left (by rintro ⟨v,hv⟩; obtain ⟨w,hw⟩ := odd; omega)
  by_cases two : s=2
  · left; rw [e,two,mul_comm]
  · right
    have positive : 0<s := by
      by_contra! no
      have zero : s=0 := by omega
      simp [zero] at e
    obtain ⟨k,ek⟩ := ev
    have four : 4 ≤ s := by omega
    rw [e,mul_comm 4 q]
    exact Nat.mul_le_mul_left q four

private theorem initialNodes_size {T q : ℕ} (m : q∈initialNodes T) : q≤16*T := by
  simp only [initialNodes,mem_insert,mem_singleton] at m
  omega

private theorem next_initialNodes {T q p : ℕ} (lo : 16≤T) (m : q∈initialNodes T)
    (twice : p+1=2*q) (blocked : ¬(32*T-31).Prime) (prime : p.Prime) : p∈initialNodes T := by
  simp only [initialNodes,mem_insert,mem_singleton] at m ⊢
  by_contra no
  have : p=32*T-31 := by omega
  exact blocked (this ▸ prime)

private theorem small_delta {T q : ℕ} (pos : 2≤q) (m : q∈initialNodes T) :
    discount T ≤ 1/(2*(q:ℚ)) := by
  have le : (q:ℚ) ≤ 16*T := by exact_mod_cast initialNodes_size m
  have hi : (2:ℚ) ≤ q := by exact_mod_cast pos
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

private theorem terminal_room {q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ)+1/(2*q) ≤ B q := by
  have hq : (2:ℚ)≤q := by exact_mod_cast pos
  have hd : (0:ℚ)<q-1 := by linarith
  have hp : (0:ℚ)<q := by linarith
  unfold B
  field_simp
  nlinarith

private theorem step_room {q p : ℕ} (pos : 2≤q) (four : 4*q≤p+1) :
    (1+1/(q:ℚ))*B p+1/(2*q) ≤ B q := by
  have hq : (2:ℚ)≤q := by exact_mod_cast pos
  have h : 4*(q:ℚ)≤p+1 := by exact_mod_cast four
  have hd : (0:ℚ)<q-1 := by linarith
  have hn : (0:ℚ)<4*q-2 := by linarith
  have hp : (0:ℚ)<p-1 := by linarith
  have qpos : (0:ℚ)<q := by linarith
  let x : ℚ := p+1-4*(q:ℚ)
  let y : ℚ := q-2
  have x0 : 0≤x := by dsimp [x];linarith
  have y0 : 0≤y := by dsimp [y];linarith
  have px : (p:ℚ)=4*q-1+x := by dsimp [x];ring
  have qy : (q:ℚ)=y+2 := by dsimp [y];ring
  have ident : 1+1/(q:ℚ) = (q+1)/q := by field_simp
  rw [ident,B,B,div_mul_div_comm,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) hd]
  apply sub_nonneg.mp
  rw [px,qy]
  ring_nf
  positivity

theorem mod_le (T q : ℕ) : modified T q ≤ B q := by
  unfold modified discount
  have nn : (0:ℚ) ≤ 1/(32*T) := by positivity
  split <;> linarith

theorem terminal {T q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ) ≤ modified T q := by
  unfold modified
  split
  · have d := small_delta pos ‹_›
    linarith [terminal_room pos]
  · simpa [B] using one_add_le_B pos

theorem edge {T p q : ℕ} (big : 16≤T) (block : ¬(32*T-31).Prime)
    (pp : p.Prime) (p2 : p≠2) (pq : q.Prime) (q2 : q≠2) (dv : q∣p+1) :
    (1+1/(q:ℚ))*modified T p ≤ modified T q := by
  have scalar : 0≤1+1/(q:ℚ) := by positivity
  have original := B_step pq.two_le (two_mul_le pq q2 pp p2 dv)
  change (1+1/(q:ℚ))*B p≤B q at original
  by_cases mq : q∈initialNodes T
  · rcases two_or_four pp p2 pq q2 dv with eq|height
    · have mp := next_initialNodes big mq eq block pp
      rw [modified,if_pos mp,modified,if_pos mq,mul_sub]
      have extra : discount T≤(1+1/(q:ℚ))*discount T := by
        calc discount T = 1*discount T := (one_mul _).symm
             _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show (0:ℚ)≤1/q by positivity]) (by unfold discount; positivity)
      linarith
    · have saved := step_room pq.two_le height
      have ds := small_delta pq.two_le mq
      have small := mul_le_mul_of_nonneg_left (mod_le T p) scalar
      rw [show modified T q=B q-discount T by simp [modified,mq]]
      linarith
  · rw [show modified T q=B q by simp [modified,mq]]
    exact (mul_le_mul_of_nonneg_left (mod_le T p) scalar).trans original

theorem height_options {p q : ℕ} (pp : p.Prime) (p2 : p≠2)
    (pq : q.Prime) (q2 : q≠2) (edge : q∣p+1) :
    p+1=2*q ∨ 4*q≤p+1 := two_or_four pp p2 pq q2 edge
theorem room_at_leaf {q : ℕ} (pos : 2≤q) : 1+1/(q:ℚ)+1/(2*q) ≤ B q := terminal_room pos
theorem room_on_edge {q p : ℕ} (pos : 2≤q) (four : 4*q≤p+1) :
    (1+1/(q:ℚ))*B p+1/(2*q) ≤ B q := step_room pos four

end OMA.QSquare

namespace OMA.QSquare

/-- If the leaf of exponent t+3 is absent, the maximal product allowed by the
four-node saving and by all remaining roots is below the specified mass. -/
theorem final_window {T K : ℚ} (big : 1024≤T) (far : 1024≤K) :
    (2*T/(2*T-2)-1/(32*T))*(128*T/(128*T-2))*(512*T/(512*T-4)) <
      K*(T+1)/(K*T+1) := by
  let x := T-1024
  let y := K-1024
  have hx : 0≤x := by dsimp [x];linarith
  have hy : 0≤y := by dsimp [y];linarith
  have tx : T=x+1024 := by dsimp [x];ring
  have ky : K=y+1024 := by dsimp [y];ring
  have pos1 : 0<2*T-2 := by linarith
  have pos2 : 0<128*T-2 := by linarith
  have pos3 : 0<512*T-4 := by linarith
  have posT : 0<T := by linarith
  have posK : 0<K := by linarith
  have pos4 : 0<K*T+1 := by positivity
  rw [div_sub_div (2*T) 1 pos1.ne' (show (32*T:ℚ)≠0 by positivity),div_mul_div_comm,div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) pos4]
  apply sub_pos.mp
  rw [tx,ky]
  ring_nf
  positivity

end OMA.QSquare

/- A path-product bound with the four-node saving. -/

namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

/-- Roots of the chosen forest are Mersenne primes. The discount is valid for
the whole forest even when different branches meet at a vertex. -/
theorem root_bound {t : ℕ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (first : 2^(t+1)-1∈S) :
    ∃R⊆S, (∀q∈R,∃k : ℕ, q+1=2^k) ∧ 2^(t+1)-1∈R ∧
         mass S ≤ ∏q∈R,modified (2^t) q := by
  classical
  let T := 2^t
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have block := composite_fourth ht residue
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,modified T q :=  by
    apply path_bound g (modified T) S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact terminal (pr _ m).1.two_le
    · intro p m im; exact edge big block (pr p m).1 (pr p m).2.1 (pr (g p) im).1 (pr (g p) im).2.1 (hg p).1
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

  refine ⟨R,rs,fun q m => shape m,mem_filter.mpr ⟨first,?_⟩,bound⟩
  intro m
  let v := 2^(t+1)-1
  have vp : 0 < (2:ℕ)^(t+1) := by positivity
  have e : v+1=2^(t+1) := by dsimp [v];omega
  have dvd : g v∣2^(t+1) := e ▸ (hg v).1
  exact (pr _ m).2.1 ((Nat.prime_dvd_prime_iff_eq (pr _ m).1 Nat.prime_two).mp ((pr _ m).1.dvd_of_dvd_pow dvd))

end OMA.QSquare

/- All other Mersenne roots have prime exponents in a sparse high tail. -/

namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem sep {R : Finset ℕ} (shape : ∀q∈R,∃k : ℕ,q+1=2^k)
    {p q : ℕ} (mp : p∈R) (mq : q∈R) (lt : p<q) : 2*p+1≤q := by
  obtain ⟨k,ek⟩ := shape p mp
  obtain ⟨j,ej⟩ := shape q mq
  have small : k<j := by
    by_contra! n
    have := Nat.pow_le_pow_right (by decide : 0<2) n
    omega
  have le := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
  rw [pow_succ] at le
  omega

private theorem prime_index {q k : ℕ} (shape : q+1=2^k) (pr : q.Prime) : k.Prime := by
  have eq : 2^k-1=q := by omega
  apply Nat.Prime.of_mersenne
  change (2^k-1).Prime
  rwa [eq]

theorem rest_bound {t : ℕ} {R S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (rs : R⊆S) (pr : ∀q∈S,q.Prime) (shapes : ∀q∈R,∃k : ℕ,q+1=2^k)
    (min : ∀q∈S,2^t<q) (off : 2^(t+3)-1∉S) :
    (∏q∈R.erase (2^(t+1)-1), B q) ≤
      (128*(2:ℚ)^t/(128*2^t-2))*(512*2^t/(512*2^t-4)) := by
  let U := R.erase (2^(t+1)-1)
  let tail := U.erase (2^(t+7)-1)
  let N := 2^(t+9)-1
  have hs : tail⊆R := (erase_subset ..).trans (erase_subset ..)
  have bigN : 4≤N := by
    have pw := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤t+9 by omega)
    norm_num at pw
    dsimp [N];omega
  have index {q : ℕ} (m : q∈tail) : N≤q := by
    obtain ⟨other,inU⟩ := mem_erase.mp m
    obtain ⟨first,inR⟩ := mem_erase.mp inU
    obtain ⟨k,eq⟩ := shapes q inR
    have range : t<k := by
      by_contra! bad
      have := Nat.pow_le_pow_right (by decide : 0<2) bad
      have := min q (rs inR)
      omega
    have kp := prime_index eq (pr q (rs inR))
    have kodd := Nat.odd_iff.mp (kp.odd_of_ne_two (by omega))
    have k3 : ¬3∣k := fun dv => by
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three kp).mp dv
      omega
    have one : k≠t+1 := fun id => first (by rw [id] at eq;omega)
    have three : k≠t+3 := fun id => off ((show 2^(t+3)-1=q by rw [id] at eq;omega) ▸ rs inR)
    have seven : k≠t+7 := fun id => other (by rw [id] at eq;omega)
    have kk : t+9≤k := by omega
    have := Nat.pow_le_pow_right (by decide : 0<2) kk
    dsimp [N];omega
  have small := tail_bound tail.card tail N rfl bigN (fun _ h => index h)
    (fun _ m _ n lt => sep shapes (hs m) (hs n) lt)
  change (∏q∈tail,B q)≤((N:ℚ)+1)/(N-3) at small
  have nc (b : ℕ) : ((2^(t+b)-1 : ℕ):ℚ)=(2:ℚ)^t*2^b-1 := by
    have hk : 0<(2:ℕ)^(t+b) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast;rw [pow_add]
  have sc : (N:ℚ)=512*2^t-1 := by dsimp [N];rw [nc];norm_num;ring
  rw [sc] at small
  have sn : 512*(2:ℚ)^t-1+1=512*2^t := by ring
  have sd : 512*(2:ℚ)^t-1-3=512*2^t-4 := by ring
  rw [sn,sd] at small
  have h7 : B (2^(t+7)-1)=128*(2:ℚ)^t/(128*2^t-2) := by
    rw [B,nc];norm_num;ring
  have hh : 1≤B (2^(t+7)-1) := by
    apply le_trans _ (one_add_le_B _)
    · have v : 0≤1/((2^(t+7)-1:ℕ):ℚ) := by positivity
      linarith
    · have pw := Nat.pow_le_pow_right (by decide : 0<2) (show 2≤t+7 by omega)
      norm_num at pw
      omega
  have nonneg : 0≤∏q∈tail,B q := by
    apply prod_nonneg
    intro p m
    have := index m
    have : (2:ℚ)≤p := by exact_mod_cast (show 2≤p by omega)
    unfold B
    apply div_nonneg <;> linarith
  have cut : (∏p∈U,B p)≤B (2^(t+7)-1)*(∏p∈tail,B p) := by
    by_cases m : 2^(t+7)-1∈U
    · exact le_of_eq (mul_prod_erase U B m).symm
    · dsimp [tail];rw [erase_eq_of_notMem m]
      change 0≤∏p∈U.erase (2^(t+7)-1),B p at nonneg
      rw [erase_eq_of_notMem m] at nonneg
      calc (∏p∈U,B p) = 1*(∏p∈U,B p) := (one_mul _).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right hh nonneg
  apply cut.trans
  rw [←h7]
  exact mul_le_mul_of_nonneg_left small (by linarith)

end OMA.QSquare

/- The second Mersenne leaf of a square-index complement. -/
namespace OMA.QSquare
open Finset OMA.QIndex

theorem large_vertices {t : ℕ} {K : ℚ} {S : Finset ℕ} (far : 1024≤K)
    (pr : ∀p∈S,p.Prime)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : ∀p∈S,2^t<p := by
  let T : ℚ := 2^t
  have tp : 0<T := by dsimp [T];positivity
  change (K*T+1)*mass S=K*(T+1) at bulk
  have pos : 0≤K*T+1 := by nlinarith only [mul_nonneg (by linarith : (0:ℚ) ≤ K) tp.le]
  have upper : mass S < (T+1)/T := by
    rw [lt_div_iff₀ tp]
    by_contra! no
    have bad := mul_le_mul_of_nonneg_left no pos
    have id : (K*T+1)*(mass S*T)=K*T*(T+1) := by linear_combination T*bulk
    nlinarith only [bad,id,tp]
  intro p m
  by_contra! no
  have small : (p:ℚ) ≤ T := by dsimp [T];exact_mod_cast no
  have pp : (0:ℚ)<p := by exact_mod_cast (pr p m).pos
  have low := (mass_mono (singleton_subset_iff.mpr m)).trans_lt upper
  simp only [mass,prod_singleton] at low
  have inv := one_div_le_one_div_of_le pp small
  have id : (T+1)/T=1+1/T := by field_simp
  linarith

theorem twin_leaves {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    2^(t+1)-1∈S ∧ (2^(t+1)-1).Prime ∧ 2^(t+3)-1∈S ∧ (2^(t+3)-1).Prime := by
  have even : Even t := ⟨t/2,by omega⟩
  obtain ⟨first,mp⟩ := tail_forces_leaf ht even (by linarith : 4≤K) pr child unique no3 bulk
  have min := large_vertices far (fun p m => (pr p m).1) bulk
  suffices second : 2^(t+3)-1∈S from ⟨first,mp,second,(pr _ second).1⟩
  by_contra none
  obtain ⟨R,sub,shape,mem,upper⟩ := root_bound ht residue pr child unique no3 first
  let T : ℕ := 2^t
  let M : ℕ := 2^(t+1)-1
  have massM : modified T M = 2*(T:ℚ)/(2*T-2)-1/(32*T) := by
    have largeT : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
    have natM : M=2*T-1 := by dsimp [M,T];rw [pow_succ,mul_comm]
    have on : M∈initialNodes T := by simp [initialNodes,natM]
    have ratM : (M:ℚ)=2*T-1 := by rw [natM,Nat.cast_sub (by omega)];push_cast;ring
    rw [modified,if_pos on,B,ratM,discount]
    ring
  change mass S ≤ ∏q∈R,modified T q at upper
  have weigh := (mul_prod_erase R (modified T) mem).symm
  rw [weigh] at upper
  have posM : 0≤ modified T M := by
    have two : 2≤M := (pr M first).1.two_le
    have w := terminal (T:=T) two
    have v : 0≤1/(M:ℚ) := by positivity
    linarith
  have pos {q : ℕ} (m : q∈R.erase M) : 0≤ modified T q := by
    have w := terminal (T:=T) (pr q (sub (mem_of_mem_erase m))).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have basic := prod_le_prod (fun q h => pos h) (fun q _ => mod_le T q)
  have rest := rest_bound ht residue sub (fun p m => (pr p m).1) shape min none
  have up := upper.trans (mul_le_mul_of_nonneg_left (basic.trans rest) posM)
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [TK] at up
  change mass S≤ modified T M*(128*(T:ℚ)/(128*T-2)*(512*T/(512*T-4))) at up
  rw [massM,←mul_assoc] at up
  have tbound : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := up.trans_lt (final_window tbound far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare

/- A root estimate for any potential satisfying the path inequalities. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem root_function {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (f : ℕ→ℚ) (stop : ∀p∈S,1+1/(p:ℚ)≤f p)
    (step : ∀p∈S,∀q∈S,q∣p+1 → (1+1/(q:ℚ))*f p≤f q) :
    ∃R⊆S, (∀q∈R,∃k : ℕ, q+1=2^k) ∧ (∀j,2^j-1∈S → 2^j-1∈R) ∧
      mass S ≤ ∏q∈R,f q := by
  classical
  obtain ⟨g,hg⟩ := exists_child (∅ : Finset ℕ)
  let R := S.filter (fun q => g q∉S)
  have rs : R⊆S := fun _ m => (mem_filter.mp m).1
  have inside {p : ℕ} (m : p∈S) (n : g p≠1) : g p∈S := by
    obtain ⟨prime,no2,_⟩ := (hg p).2.2.1 n
    have c3 : g p≠3 := fun eq => no3 p m (eq ▸ (hg p).1)
    exact child _ prime no2 c3 p m (hg p).1
  have cp {p : ℕ} (m : p∈S) (im : g p∈S) : 2*g p ≤ p+1 :=
    two_mul_le (pr _ im).1 (pr _ im).2.1 (pr _ m).1 (pr _ m).2.1 (hg p).1
  have bound : mass S ≤ ∏q∈R,f q :=  by
    apply path_bound g f S.card S rfl (fun q m => (pr q m).1.pos)
    · intro p m im
      have pp := (pr _ im).1.two_le
      have h := cp m im
      omega
    · intro p m q mq im id
      exact unique _ (pr _ im).1 (pr _ im).2.1 (pr _ im).2.2 p m q mq (hg p).1 (id ▸ (hg q).1)
    · intro p m; exact stop p m
    · intro p m im; exact step p m (g p) im (hg p).1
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

  refine ⟨R,rs,fun q m => shape m,?_,bound⟩
  intro j first
  refine mem_filter.mpr ⟨first,?_⟩
  intro m
  let v := 2^(j)-1
  have vp : 0 < (2:ℕ)^(j) := by positivity
  have e : v+1=2^(j) := by dsimp [v];omega
  have dvd : g v∣2^(j) := e ▸ (hg v).1
  exact (pr _ m).2.1 ((Nat.prime_dvd_prime_iff_eq (pr _ m).1 Nat.prime_two).mp ((pr _ m).1.dvd_of_dvd_pow dvd))

end OMA.QSquare

/- Joint savings at the two forced roots when 4T-3 is absent. -/
namespace OMA.QSquare
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

def saving (T q : ℕ) : ℚ :=
  if q=2*T-1 then 1/(4*(T:ℚ)) else if q=8*T-1 ∨ q=16*T-3 then 1/(32*(T:ℚ)) else 0

def adjusted (T q : ℕ) : ℚ := B q-saving T q

theorem blocked_next {t : ℕ} (ht : 16≤t) (residue : t%12=4) : ¬(32*2^t-7:ℕ).Prime := by
  have split : t=4*(t/4) := by omega
  have pc : 2^t ≡ 1 [MOD 5] := by
    conv_lhs => rw [split,pow_mul]
    simpa only [one_pow] using (show 2^4 ≡ 1 [MOD 5] by decide).pow (t/4)
  have eq := (show 7 ≡ 32*1 [MOD 5] by decide).trans (pc.symm.mul_left 32)
  have lo := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at lo
  have d := (Nat.modEq_iff_dvd' (show 7≤32*2^t by omega)).mp eq
  intro h
  have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) h).mp d
  omega

private theorem save_nonneg (T q : ℕ) : 0 ≤ saving T q := by
  unfold saving
  split <;> positivity

private theorem save_room {T q : ℕ} (big : 16≤T) (q2 : 2≤q) : saving T q ≤ 1/(2*(q:ℚ)) := by
  have pos : (0:ℚ)<2*q := by exact_mod_cast (show 0<2*q by omega)
  unfold saving
  split
  · rename_i eq
    apply one_div_le_one_div_of_le pos
    exact_mod_cast (show 2*q≤4*T by omega)
  · split
    · rename_i eq
      apply one_div_le_one_div_of_le pos
      exact_mod_cast (show 2*q≤32*T by omega)
    · positivity

private theorem save_step {T p q : ℕ} (big : 16≤T) (pp : p.Prime) (miss : p≠4*T-3)
    (block : ¬(32*T-7).Prime) (eq : p+1=2*q) : saving T q≤ saving T p := by
  by_cases one : q=2*T-1
  · exact (miss (by omega)).elim
  by_cases two : q=8*T-1
  · have poff : p≠2*T-1 := by omega
    have next : p=16*T-3 := by omega
    rw [saving,if_neg one,if_pos (Or.inl two),saving,if_neg poff,if_pos (Or.inr next)]
  by_cases three : q=16*T-3
  · have e : p=32*T-7 := by omega
    exact (block (e ▸ pp)).elim
  · have zero : saving T q=0 := by simp [saving,one,two,three]
    rw [zero]; exact save_nonneg T p

theorem adjusted_le (T q : ℕ) : adjusted T q≤B q := sub_le_self _ (save_nonneg T q)

theorem adjusted_terminal {T q : ℕ} (big : 16≤T) (q2 : 2≤q) : 1+1/(q:ℚ)≤adjusted T q := by
  unfold adjusted
  linarith [save_room big q2,room_at_leaf q2]

theorem adjusted_edge {T p q : ℕ} (big : 16≤T) (block : ¬(32*T-7).Prime)
    (pp : p.Prime) (p2 : p≠2) (pq : q.Prime) (q2 : q≠2) (dv : q∣p+1) (miss : p≠4*T-3) :
    (1+1/(q:ℚ))*adjusted T p ≤ adjusted T q := by
  have lo : 0≤1+1/(q:ℚ) := by positivity
  rcases height_options pp p2 pq q2 dv with minimal|height
  · have old := B_step pq.two_le (two_mul_le pq q2 pp p2 dv)
    change (1+1/(q:ℚ))*B p≤B q at old
    have rule := save_step big pp miss block minimal
    have rest : saving T p ≤ (1+1/(q:ℚ))*saving T p := by
      calc saving T p = 1*saving T p := (one_mul _).symm
           _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [show (0:ℚ)≤1/q by positivity]) (save_nonneg T p)
    unfold adjusted
    rw [mul_sub];linarith
  · have orig := room_on_edge pq.two_le height
    have d := save_room big pq.two_le
    have small := mul_le_mul_of_nonneg_left (adjusted_le T p) lo
    rw [show adjusted T q=B q-saving T q from rfl]
    linarith

end OMA.QSquare

/- Quantitative deficit when the parent 4T-3 is absent. -/

namespace OMA.QSquare

/-- If the leaf of exponent t+3 is absent, the maximal product allowed by the
four-node saving and by all remaining roots is below the specified mass. -/
theorem missing_parent_window {T K : ℚ} (big : 1024≤T) (far : 1024≤K) :
    (2*T/(2*T-2)-1/(4*T))*(8*T/(8*T-2)-1/(32*T))*(128*T/(128*T-2))*(512*T/(512*T-4)) <
      K*(T+1)/(K*T+1) := by
  let x := T-1024
  let y := K-1024
  have hx : 0≤x := by dsimp [x];linarith
  have hy : 0≤y := by dsimp [y];linarith
  have tx : T=x+1024 := by dsimp [x];ring
  have ky : K=y+1024 := by dsimp [y];ring
  have pos1 : 0<2*T-2 := by linarith
  have pos8 : 0<8*T-2 := by linarith
  have pos2 : 0<128*T-2 := by linarith
  have pos3 : 0<512*T-4 := by linarith
  have posT : 0<T := by linarith
  have posK : 0<K := by linarith
  have pos4 : 0<K*T+1 := by positivity
  rw [div_sub_div (2*T) 1 pos1.ne' (show (4*T:ℚ)≠0 by positivity),
    div_sub_div (8*T) 1 pos8.ne' (show (32*T:ℚ)≠0 by positivity),
    div_mul_div_comm,div_mul_div_comm,div_mul_div_comm,
    div_lt_div_iff₀ (by positivity) pos4]
  apply sub_pos.mp
  rw [tx,ky]
  ring_nf
  positivity

end OMA.QSquare

/- The first larger prime linked to M=2^(t+1)-1 must be 2M-1. -/
namespace OMA.QSquare
open Finset OMA.QIndex

theorem first_parent {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (residue : t%12=4)
    (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) :
    4*2^t-3∈S ∧ (4*2^t-3).Prime := by
  obtain ⟨mf,_,ms,_⟩ := twin_leaves ht residue far pr child unique no3 bulk
  suffices m : 4*2^t-3∈S from ⟨m,(pr _ m).1⟩
  by_contra absent
  let T := (2:ℕ)^t
  let M := 2^(t+1)-1
  let P := 2^(t+3)-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have em : M=2*T-1 := by dsimp [M,T]; rw [pow_add];norm_num;omega
  have ep : P=8*T-1 := by dsimp [P,T]; rw [pow_add];norm_num;omega
  have neq : M≠P := by omega
  have block := blocked_next ht residue
  obtain ⟨R,rs,shape,root,up⟩ := root_function pr child unique no3 (adjusted T)
    (fun q m => adjusted_terminal big (pr q m).1.two_le)
    (fun p m q v d => adjusted_edge big block (pr p m).1 (pr p m).2.1 (pr q v).1 (pr q v).2.1 d
      (fun e => absent (e ▸ m)))
  have mh : M∈R := root (t+1) mf
  have ph : P∈R := root (t+3) ms
  have mr : M∈R.erase P := mem_erase.mpr ⟨neq,mh⟩
  rw [←mul_prod_erase R (adjusted T) ph,←mul_prod_erase (R.erase P) (adjusted T) mr] at up
  have positive {q : ℕ} (m : q∈R) : 0≤adjusted T q := by
    have w := adjusted_terminal big (pr q (rs m)).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have cut := prod_le_prod (s:=(R.erase P).erase M)
    (fun q h => positive (mem_of_mem_erase (mem_of_mem_erase h))) (fun q _ => adjusted_le T q)
  have es : R.erase P⊆S.erase P := fun q h => mem_erase.mpr ⟨(mem_erase.mp h).1,rs (mem_of_mem_erase h)⟩
  have min := large_vertices far (fun q m => (pr q m).1) bulk
  have tail := rest_bound ht residue es (fun q m => (pr q (mem_of_mem_erase m)).1)
    (fun q m => shape q (mem_of_mem_erase m)) (fun q m => min q (mem_of_mem_erase m)) (notMem_erase _ _)
  have all := up.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cut.trans tail) (positive mh)) (positive ph))
  have ratM : (M:ℚ)=2*T-1 := by rw [em,Nat.cast_sub (by omega)];push_cast;ring
  have ratP : (P:ℚ)=8*T-1 := by rw [ep,Nat.cast_sub (by omega)];push_cast;ring
  have am : adjusted T M=2*(T:ℚ)/(2*T-2)-1/(4*T) := by
    rw [adjusted,saving,if_pos em,B,ratM]
    ring
  have ap : adjusted T P=8*(T:ℚ)/(8*T-2)-1/(32*T) := by
    rw [adjusted,saving,if_neg (show P≠2*T-1 by omega),if_pos (Or.inl ep),B,ratP];ring
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [ap,am,TK] at all
  have re : ∀x y z w : ℚ,y*(x*(z*w))=x*y*z*w := by intros;ring
  rw [re] at all
  have largeT : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := all.trans_lt (missing_parent_window largeT far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare

/- The four smallest candidate terms already exceed the exact mass. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private lemma sum_below (S : Finset ℕ) :
    1+(∑p∈S,1/(p:ℚ))≤ mass S := by
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | insert p S off ih =>
    rw [sum_insert off]
    have cur : 0≤1/(p:ℚ) := by positivity
    have sumpos : 0≤∑q∈S,1/(q:ℚ) := sum_nonneg fun _ _ => by positivity
    have prod := mul_le_mul_of_nonneg_left ih (by linarith : 0≤1+1/(p:ℚ))
    change _ ≤ (∏q∈insert p S,(1+1/(q:ℚ)))
    rw [prod_insert off]
    nlinarith only [prod,mul_nonneg cur sumpos]

theorem missing_second_parent {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (far : 1024≤K)
    (first : 2^(t+1)-1∈S) (par : 4*2^t-3∈S) (twin : 2^(t+3)-1∈S)
    (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : 8*2^t-7∉S := by
  intro next
  let T := 2^t
  let a := 2*T-1
  let b := 4*T-3
  let c := 8*T-7
  let d := 8*T-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have ma : a∈S := by dsimp [a,T];simpa only [pow_add,show (2:ℕ)^1=2 by decide,mul_comm 2] using first
  have md : d∈S := by dsimp [d,T];simpa only [pow_add,show (2:ℕ)^3=8 by decide,mul_comm 8] using twin
  let C : Finset ℕ := {a,b,c,d}
  have sub : C⊆S := by
    intro p pm
    simp only [C,mem_insert,mem_singleton] at pm
    rcases pm with rfl|rfl|rfl|rfl <;> assumption
  have low := (sum_below C).trans (mass_mono sub)
  have ab : a<b := by dsimp [a,b];omega
  have bc : b<c := by dsimp [b,c];omega
  have cd : c<d := by dsimp [c,d];omega
  have ha : a∉({b,c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
  have hb : b∉({c,d} : Finset ℕ) := by simp only [mem_insert,mem_singleton];omega
  have hc : c∉({d} : Finset ℕ) := by simp only [mem_singleton];omega
  simp only [C,sum_insert ha,sum_insert hb,sum_insert hc,sum_singleton] at low
  have posA : (0:ℚ)<a := by exact_mod_cast (show 0<a by dsimp[a];omega)
  have posB : (0:ℚ)<b := by exact_mod_cast (show 0<b by dsimp[b];omega)
  have posC : (0:ℚ)<c := by exact_mod_cast (show 0<c by dsimp[c];omega)
  have posD : (0:ℚ)<d := by exact_mod_cast (show 0<d by dsimp[d];omega)
  have ua : (1:ℚ)/(2*T)≤1/a := one_div_le_one_div_of_le posA (by exact_mod_cast (show a≤2*T by dsimp[a];omega))
  have ub : (1:ℚ)/(4*T)≤1/b := one_div_le_one_div_of_le posB (by exact_mod_cast (show b≤4*T by dsimp[b];omega))
  have uc : (1:ℚ)/(8*T)≤1/c := one_div_le_one_div_of_le posC (by exact_mod_cast (show c≤8*T by dsimp[c];omega))
  have ud : (1:ℚ)/(8*T)≤1/d := one_div_le_one_div_of_le posD (by exact_mod_cast (show d≤8*T by dsimp[d];omega))
  have posT : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have sum : 1/(2*(T:ℚ))+1/(4*T)+1/(8*T)+1/(8*T)=1/T := by field_simp;ring
  have wide : 1+1/(T:ℚ)≤ mass S := by linarith only [low,ua,ub,uc,ud,sum]
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) posT.le) (by norm_num)
  have bad := mul_le_mul_of_nonneg_left wide scale.le
  have one : (K*(T:ℚ)+1)*(1+1/T)=K*(T+1)+(1+1/T) := by field_simp
  rw [one,bulk] at bad
  nlinarith only [bad,one_div_pos.mpr posT]

end OMA.QSquare

/- Consequences of simultaneous primality for the square index modulo thirty. -/
namespace OMA.QSquare

theorem mod_thirty {p : ℕ} (min : 5<p) (prime : p.Prime) (rem3 : p%3=2)
    (first : (8*p+1).Prime) (third : (8*p+3).Prime) (parent : (4*2^(8*p)-3 : ℕ).Prime) :
    p%30=11 := by
  have odd := Nat.odd_iff.mp (prime.odd_of_ne_two (by omega))
  have five {n : ℕ} (pr : n.Prime) (less : 5<n) : ¬5∣n := fun dv => by
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) pr).mp dv
    omega
  have a := five prime min
  have c := five first (by omega)
  have d := five third (by omega)
  have two : p%5≠2 := by
    intro mod5
    have split : 8*p=10*((8*p)/10)+6 := by omega
    have power : 2^(8*p) ≡ 9 [MOD 11] := by
      conv_lhs => rw [split,pow_add,pow_mul]
      have step := ((show 2^10 ≡ 1 [MOD 11] by decide).pow ((8*p)/10)).mul_right (2^6)
      simpa only [one_pow,one_mul] using step.trans (by simpa only [one_pow,one_mul] using (show 2^6 ≡ 9 [MOD 11] by decide))
    have cong := (show 3≡4*9 [MOD 11] by decide).trans (power.symm.mul_left 4)
    have low := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*p by omega)
    norm_num at low
    have dv := (Nat.modEq_iff_dvd' (show 3≤4*2^(8*p) by omega)).mp cong
    have same := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) parent).mp dv
    omega
  have z : p%5≠0 := fun m => a (Nat.dvd_of_mod_eq_zero m)
  have three : p%5≠3 := fun m => c ⟨8*(p/5)+5,by omega⟩
  have four : p%5≠4 := fun m => d ⟨8*(p/5)+7,by omega⟩
  have rem5 : p%5=1 := by omega
  have table : ∀r : Fin 30,r.val%2=1 → r.val%3=2 → r.val%5=1 → r.val=11 := by decide +kernel
  let r : Fin 30 := ⟨p%30,Nat.mod_lt _ (by decide)⟩
  apply table r
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 2∣30)] using odd
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 3∣30)] using rem3
  · simpa only [r,Nat.mod_mod_of_dvd _ (by decide : 5∣30)] using rem5

end OMA.QSquare

/- Lift the twin Mersenne leaves from a dyadic forest to the normalized
source of a prime-square index. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private theorem valuation {S : Finset ℕ} {D i : ℕ} (pr : ∀ p∈S, p.Prime)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) (r : ℕ) (r2 : r≠2) :
    D.factorization r + (∑p∈S,(p+1).factorization r) = if r∈S then 1 else 0 := by
  have den : (∏p∈S,p) ≠ 0 := (prod_pos fun p h => (pr p h).pos).ne'
  have num : (∏p∈S,(p+1)) ≠ 0 := (prod_pos fun p _ => Nat.succ_pos p).ne'
  have rhs : 0 < 2^i*(∏p∈S,p) := by positivity
  rw [←bal] at rhs
  have dpos : D ≠ 0 := (Nat.pos_of_mul_pos_right rhs).ne'
  have vector := congrArg Nat.factorization bal
  rw [Nat.factorization_mul dpos num,Nat.factorization_mul (a:=2^i) (by positivity) den,
      Nat.factorization_prod (g:=fun p:ℕ => p+1) (fun _ _ => Nat.succ_ne_zero _),
      Nat.factorization_prod (g:=fun p:ℕ => p) (fun p h => (pr p h).ne_zero),
      Nat.prime_two.factorization_pow] at vector
  have values := congrArg (fun g : ℕ →₀ ℕ => g r) vector
  have simple : (∑p∈S,p.factorization r) = if r∈S then 1 else 0 := by
    calc (∑p∈S,p.factorization r) = ∑p∈S, (if p=r then 1 else 0) := by
          apply sum_congr rfl
          intro p hp
          rw [(pr p hp).factorization,Finsupp.single_apply]
         _ = _ := by simp
  simpa only [Finsupp.add_apply,Finsupp.finsetSum_apply,Finsupp.single_apply,
    simple,Ne.symm r2,if_false,zero_add] using values

private theorem forest {S : Finset ℕ} {D i : ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : D*(∏p∈S,(p+1))=2^i*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) := by
  have child (c : ℕ) (pc : c.Prime) (c2 : c≠2) (p : ℕ) (m : p∈S) (edge : c∣p+1) : c∈S := by
    by_contra no
    have v := valuation (fun q h => (pr q h).1) bal c c2
    rw [if_neg no] at v
    have own : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) edge
    have le := single_le_sum (f:=fun q : ℕ => (q+1).factorization c) (fun _ _ => Nat.zero_le _) m
    omega
  refine ⟨fun c pc c2 _ => child c pc c2,?_,?_⟩
  · intro c pc c2 _ p mp q mq ep eq
    by_contra ne
    have v := valuation (fun n h => (pr n h).1) bal c c2
    have ub : (∑p∈S,(p+1).factorization c) ≤ 1 := by split at v <;> omega
    have qr : q∈S.erase p := mem_erase.mpr ⟨Ne.symm ne,mq⟩
    have qrle := single_le_sum (f:=fun r : ℕ => (r+1).factorization c)
      (fun _ _ => Nat.zero_le _) qr
    have back := sum_erase_add S (fun r : ℕ => (r+1).factorization c) mp
    have pv : 0 < (p+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) ep
    have qv : 0 < (q+1).factorization c := pc.factorization_pos_of_dvd (Nat.succ_ne_zero _) eq
    omega
  · intro p m e
    exact (pr 3 (child 3 Nat.prime_three (by decide) p m e)).2.2 rfl

private theorem scalar {S : Finset ℕ} {D N : ℕ} (pos : ∀p∈S,0<p)
    (eq : D*(∏p∈S,(p+1))=N*(∏p∈S,p)) : (D:ℚ)*mass S=N := by
  have nz : ((∏p∈S,p : ℕ):ℚ)≠0 := by exact_mod_cast (prod_ne_zero_iff.mpr fun p h => (pos p h).ne')
  apply mul_right_cancel₀ nz
  rw [mul_assoc]
  have simplify : mass S*(((∏p∈S,p : ℕ)):ℚ)=((∏p∈S,(p+1) : ℕ):ℚ) := by
    dsimp only [mass]
    push_cast
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro p hp
    have nz' : (p:ℚ)≠0 := by exact_mod_cast (pos p hp).ne'
    field_simp
  rw [simplify]
  exact_mod_cast eq

theorem pure_twins {u d F : ℕ} {S : Finset ℕ} (d2 : 2≤d) (proper : d<u)
    (residue : (8*d)%12=4) (gap : 10≤8*u-8*d)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    2^(8*d+1)-1∈S ∧ (2^(8*d+1)-1).Prime ∧ 2^(8*d+3)-1∈S ∧ (2^(8*d+3)-1).Prime := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  have far : (1024:ℚ) ≤ 2^(8*u-8*d) :=
    pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) gap
  apply twin_leaves (by omega : 16≤8*d) residue far pr child unique no3
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

theorem square_twins {R : Finset ℕ} {p n G b : ℕ} (odd : Odd (p^2)) (p2 : 2≤p)
    (residue : p%3=2) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b) :
    (8*p+1).Prime ∧ (8*p+3).Prime ∧ 2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime ∧
      2^(8*p+3)-1∈R ∧ (2^(8*p+3)-1).Prime := by
  let d := p
  let u := p^2
  have du : d∣u := dvd_pow_self _ (by decide : 2≠0)
  have grow : p+2≤p^2 := by nlinarith [Nat.mul_le_mul p2 p2]
  have proper : d<u := by dsimp [d,u];omega
  have d2 : 2≤d := p2
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 : h=1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<G)
    simpa only [whole,mul_one] using gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  have gap : 10≤8*u-8*d := by dsimp [u,d];omega
  obtain ⟨ma,pa,mb,pb⟩ := pure_twins d2 proper (show (8*d)%12=4 by dsimp [d];omega) gap
    (fun r m => pr r (mem_sdiff.mp m).1) seed cy
  exact ⟨Nat.Prime.of_mersenne pa,Nat.Prime.of_mersenne pb,(mem_sdiff.mp ma).1,pa,(mem_sdiff.mp mb).1,pb⟩

theorem pure_data {u d F : ℕ} {S : Finset ℕ} (proper : d<u)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (source : F*(2^(8*d)+1)=2^(8*u)+1)
    (balance : F*(∏p∈S,(p+1))=2^(8*u-8*d)*(∏p∈S,p)) :
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S) ∧
    (∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q) ∧
    (∀p∈S,¬3∣p+1) ∧
    ((2:ℚ)^(8*u-8*d)*2^(8*d)+1)*mass S=2^(8*u-8*d)*(2^(8*d)+1) := by
  obtain ⟨child,unique,no3⟩ := forest pr balance
  have bulk := scalar (fun p m => (pr p m).1.pos) balance
  push_cast at bulk
  have prodQ : (F:ℚ)*((2:ℚ)^(8*d)+1)=2^(8*u)+1 := by exact_mod_cast source
  have ex : 8*u=(8*u-8*d)+8*d := by omega
  have poweq : (2:ℚ)^(8*u)=2^(8*u-8*d)*2^(8*d) := by conv_lhs => rw [ex,pow_add]
  refine ⟨child,unique,no3,?_⟩
  rw [←poweq,←prodQ]
  linear_combination (2^(8*d)+1)*bulk

end OMA.QSquare

/- The forced prime vertices and the missing second parent in the whole
denominator of the square-index source. -/
namespace OMA.QSquare
open Finset OMA.QIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private theorem source_cap {X : Finset ℕ} {D N : ℕ} (pr : ∀q∈X,q.Prime ∧ q≠2)
    (positive : 0<D) (bal : D*(∏q∈X,(q+1))=N*(∏q∈X,q)) {p : ℕ} (m : p∈X) : p≤D := by
  let x := X.max' ⟨p,m⟩
  have mx : x∈X := max'_mem _ _
  have xp := (pr x mx).1
  have hit : x∣D*(∏q∈X,(q+1)) := by
    rw [bal]
    exact (dvd_prod_of_mem (fun a : ℕ => a) mx).mul_left N
  rcases xp.dvd_mul.mp hit with seed|link
  · exact (le_max' _ p m).trans (Nat.le_of_dvd positive seed)
  · obtain ⟨q,mq,dv⟩ := xp.prime.exists_mem_finset_dvd link
    have large := two_mul_le xp (pr x mx).2 (pr q mq).1 (pr q mq).2 dv
    have small : q≤x := le_max' _ q mq
    have xpos := xp.two_le
    omega

theorem square_path {R : Finset ℕ} {p n G b : ℕ} (odd : Odd (p^2)) (min : 5<p) (prime : p.Prime)
    (residue : p%3=2) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b) :
    p%30=11 ∧ (8*p+1).Prime ∧ (8*p+3).Prime ∧
    2^(8*p+1)-1∈R ∧ (2^(8*p+1)-1).Prime ∧ 2^(8*p+3)-1∈R ∧ (2^(8*p+3)-1).Prime ∧
    4*2^(8*p)-3∈R ∧ (4*2^(8*p)-3).Prime ∧ 8*2^(8*p)-7∉R := by
  have p2 : 2≤p := by omega
  let d := p
  let u := p^2
  have du : d∣u := dvd_pow_self _ (by decide : 2≠0)
  have grow : p+2≤p^2 := by nlinarith [Nat.mul_le_mul p2 p2]
  have proper : d<u := by dsimp [d,u];omega
  have d2 : 2≤d := p2
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 : h=1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<G)
    simpa only [whole,mul_one] using gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  have gap : 10≤8*u-8*d := by dsimp [u,d];omega
  let S := R\X
  have sp : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠3 := fun q m => pr q (mem_sdiff.mp m).1
  obtain ⟨child,unique,no3,bulk⟩ := pure_data proper sp seed cy
  have largeD : 16≤8*d := by omega
  have modD : (8*d)%12=4 := by dsimp [d];omega
  have far : (1024:ℚ)≤2^(8*u-8*d) := pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) gap
  obtain ⟨ma,pa,mb,pb⟩ := twin_leaves largeD modD far sp child unique no3 bulk
  obtain ⟨mh,ph⟩ := first_parent largeD modD far sp child unique no3 bulk
  have noC := missing_second_parent largeD far ma mh mb bulk
  have ia := Nat.Prime.of_mersenne pa
  have ib := Nat.Prime.of_mersenne pb
  have modp := mod_thirty min prime residue ia ib ph
  refine ⟨modp,ia,ib,(mem_sdiff.mp ma).1,pa,(mem_sdiff.mp mb).1,pb,(mem_sdiff.mp mh).1,ph,?_⟩
  intro bad
  change 8*2^(8*d)-7∈R at bad
  by_cases before : 8*2^(8*d)-7∈X
  · have seedD : 257*part d=2^(8*d)+1 := by rw [pw];exact part_eq od
    have width := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*d by omega)
    norm_num at width
    have cap := source_cap (fun q m => ⟨(pr q (sub m)).1,(pr q (sub m)).2.1⟩)
      (show 0<part d by omega) bx before
    omega
  · exact noC (mem_sdiff.mpr ⟨bad,before⟩)

end OMA.QSquare

/- A bounded coefficient in c*256^p ≡ h modulo a vertex precludes
that vertex from dividing the square-index seed. -/
namespace OMA.QSquare
open Finset OMA.QIndex

private theorem no_seed_shift {p r c h : ℕ} (co : c*256^p ≡ h [MOD r]) (cp : 0<c)
    (cmax : c≤256) (hmax : h≤256) (high : 2*256^p<r) : ¬r∣(256^p)^p+1 := by
  intro div
  have multi : r ∣ c^p*((256^p)^p+1) := div.mul_left _
  have idem : (c*256^p)^p+c^p=c^p*((256^p)^p+1) := by rw [mul_pow];ring
  rw [←idem] at multi
  have cong := (co.pow p).add_right (c^p)
  have hit := Nat.modEq_zero_iff_dvd.mp (cong.symm.trans (Nat.modEq_zero_iff_dvd.mpr multi))
  have hc := Nat.pow_le_pow_left cmax p
  have hh := Nat.pow_le_pow_left hmax p
  have pos : 0<h^p+c^p := by have hp := Nat.pow_pos cp (n:=p);omega
  have lower := Nat.le_of_dvd pos hit
  omega

theorem large_parents {p G n : ℕ} {R : Finset ℕ} (p2 : 2≤p) (odd : Odd (p^2))
    (pr : ∀q∈R,q.Prime ∧ q≠2) (bal : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q))
    (first : 4*2^(8*p)-3∈R) (second : 2^(8*p+3)-1∈R) (missing : 8*2^(8*p)-7∉R) :
    (∃q∈R,(4*2^(8*p)-3)∣q+1 ∧ 16*2^(8*p)-13≤q) ∧
    (∃q∈R,(2^(8*p+3)-1)∣q+1 ∧ 16*2^(8*p)-3≤q) := by
  let T := 256^p
  have td : 2^(8*p)=T := by dsimp [T];rw [pow_mul];rfl
  have largeT : 16≤T := by
    rw [←td]
    exact Nat.pow_le_pow_right (by decide : 0<2) (show 4≤8*p by omega)
  have sd : 2^(8*p+3)=8*T := by rw [pow_add,td];norm_num;ring
  rw [td] at first missing ⊢
  rw [sd] at second ⊢
  have carrier : ∀r∈R,¬r∣T^p+1 → ∃q∈R,r∣q+1 := by
    intro r mr no
    have off : ¬r∣part (p^2) := by
      intro d
      apply no
      have full := d.mul_left 257
      rw [part_eq odd] at full
      simpa [T,pow_two,pow_mul] using full
    have hit : r∣part (p^2)*(∏q∈R,(q+1)) := by
      rw [bal]
      exact (dvd_prod_of_mem (fun x : ℕ => x) mr).mul_left _
    exact (pr r mr).1.prime.exists_mem_finset_dvd (((pr r mr).1.dvd_mul.mp hit).resolve_left off)
  have mod1 : 4*T ≡ 3 [MOD 4*T-3] := ((Nat.modEq_iff_dvd' (show 3≤4*T by omega)).mpr (dvd_refl _)).symm
  have mod2 : 8*T ≡ 1 [MOD 8*T-1] := ((Nat.modEq_iff_dvd' (show 1≤8*T by omega)).mpr (dvd_refl _)).symm
  have off1 := no_seed_shift (p:=p) mod1 (by decide) (by decide) (by decide) (by change 2*T<4*T-3;omega)
  have off2 := no_seed_shift (p:=p) mod2 (by decide) (by decide) (by decide) (by change 2*T<8*T-1;omega)
  obtain ⟨a,ma,ea⟩ := carrier _ first off1
  obtain ⟨b,mb,eb⟩ := carrier _ second off2
  refine ⟨⟨a,ma,ea,?_⟩,⟨b,mb,eb,?_⟩⟩
  · rcases height_options (pr a ma).1 (pr a ma).2 (pr _ first).1 (pr _ first).2 ea with equal|four
    · exact (missing ((show a=8*T-7 by omega) ▸ ma)).elim
    · omega
  · have ht := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (pr _ second).1 (pr _ second).2
      (pr b mb).1 (pr b mb).2 eb
    omega

end OMA.QSquare
end

section
namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare

theorem one_mod_three {S : Finset ℕ} (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (no3 : ∀p∈S,¬3∣p+1) {p : ℕ} (m : p∈S) : p%3=1 := by
  have a : ¬3∣p := fun d => (pr p m).2.2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p m).1).mp d).symm
  have b := no3 p m
  omega

theorem heights {p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pc : p%3=1) (pq : q.Prime)
    (q2 : q≠2) (qc : q%3=1) (edge : q∣p+1) :
    p+1=2*q ∨ p+1=8*q ∨ 14*q≤p+1 := by
  obtain ⟨s,e⟩ := edge
  have even : Even (q*s) := by rw [←e];exact (pp.odd_of_ne_two p2).add_one
  have odd := pq.odd_of_ne_two q2
  have esm := (Nat.even_mul.mp even).resolve_left (by rintro ⟨v,hv⟩;obtain ⟨w,hw⟩ := odd;omega)
  have eq3 := congrArg (fun v : ℕ => v%3) e
  change (p+1)%3=(q*s)%3 at eq3
  rw [Nat.add_mod,Nat.mul_mod,pc,qc] at eq3
  have smod : s%3=2 := by simpa using eq3.symm
  obtain ⟨k,ek⟩ := esm
  rcases (show s=2 ∨ s=8 ∨ 14 ≤ s by omega) with e2|e8|eh
  · left;rw [e,e2,mul_comm]
  · right;left;rw [e,e8,mul_comm]
  · right;right;rw [e,mul_comm 14 q];exact Nat.mul_le_mul_left q eh

theorem no_large_doubling {t : ℕ} (low : 16≤t) (residue : t%12=4) :
    ¬(64*2^t-51 : ℕ).Prime ∧ ¬(128*2^t-25 : ℕ).Prime := by
  have split : t=3*(t/3)+1 := by omega
  have value : 2^t ≡ 2 [MOD 7] := by
    conv_lhs => rw [split,pow_add,pow_mul]
    simpa only [one_pow,one_mul,pow_one] using ((show 2^3 ≡ 1 [MOD 7] by decide).pow (t/3)).mul_right 2
  have lb := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  norm_num at lb
  have reject {n m : ℕ} (num : m≡n*2 [MOD 7]) (nn : m≤n*2^t) (large : 7<n*2^t-m) :
      ¬(n*2^t-m).Prime := by
    have d := (Nat.modEq_iff_dvd' nn).mp (num.trans (value.symm.mul_left n))
    intro prime
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) prime).mp d
    omega
  exact ⟨reject (by decide) (by omega) (by omega),reject (by decide) (by omega) (by omega)⟩

theorem height_room {p q k : ℕ} (pq : 2≤q) (pp : 2≤p) (kk : 2≤k) (high : k*q≤p+1) :
    (1+1/(q:ℚ))*B p + ((k:ℚ)-2)/(k*q) ≤ B q := by
  have qr : (2:ℚ)≤q := by exact_mod_cast pq
  have pr : (2:ℚ)≤p := by exact_mod_cast pp
  have kr : (2:ℚ)≤k := by exact_mod_cast kk
  have hr : (k:ℚ)*q≤p+1 := by exact_mod_cast high
  have qpos : (0:ℚ)<q := by linarith
  have kpos : (0:ℚ)<k := by linarith
  have qd : (0:ℚ)<q-1 := by linarith
  have pd : (0:ℚ)<p-1 := by linarith
  have ident : 1+1/(q:ℚ)=(q+1)/q := by field_simp
  rw [ident,B,B,div_mul_div_comm,div_add_div _ _ (by positivity) (by positivity),
    div_le_div_iff₀ (by positivity) qd]
  let x : ℚ := (p:ℚ)+1-k*q
  let y : ℚ := (q:ℚ)-2
  let z : ℚ := (k:ℚ)-2
  have xn : 0≤x := by dsimp [x];linarith
  have yn : 0≤y := by dsimp [y];linarith
  have zn : 0≤z := by dsimp [z];linarith
  have px : (p:ℚ)=k*q-1+x := by dsimp [x];ring
  have qy : (q:ℚ)=y+2 := by dsimp [y];ring
  have kz : (k:ℚ)=z+2 := by dsimp [z];ring
  apply sub_nonneg.mp
  rw [px,qy,kz]
  ring_nf
  positivity

theorem stop_room {q : ℕ} (pq : 2≤q) : 1+1/(q:ℚ)+1/q ≤ B q := by
  have h : (2:ℚ)≤q := by exact_mod_cast pq
  have p : (0:ℚ)<q := by linarith
  have d : (0:ℚ)<q-1 := by linarith
  unfold B
  field_simp
  nlinarith

end OMA.QSquare.OddSteps

/- A path estimate for the two smallest leaves; weights are expressed as
multiples of the common reciprocal source height. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare

def deduction (T r : ℕ) : ℚ :=
  if r=2*T-1 ∨ r=4*T-3 then 27/128
  else if r=8*T-1 ∨ r=16*T-3 then 3/56
  else if r=32*T-25 then 3/128 else 0

def reduced (T r : ℕ) : ℚ := B r-deduction T r/T

theorem rows {T : ℕ} (big : 16≤T) :
    deduction T (2*T-1)=27/128 ∧ deduction T (4*T-3)=27/128 ∧
    deduction T (8*T-1)=3/56 ∧ deduction T (16*T-3)=3/56 ∧
    deduction T (32*T-25)=3/128 := by
  refine ⟨by simp [deduction],by simp [deduction],?_,?_,?_⟩ <;>
    unfold deduction <;> split_ifs <;> first | rfl | omega

private theorem deduction_pos (T r : ℕ) : 0≤deduction T r := by
  unfold deduction
  split_ifs <;> norm_num

theorem reduced_le (T r : ℕ) : reduced T r≤B r := sub_le_self _ (div_nonneg (deduction_pos T r) (by positivity))

private theorem rate {T q : ℕ} {c l h : ℚ} (hT : 0<(T:ℚ)) (hq : 0<(q:ℚ)) (positive : 0≤c)
    (bound : (q:ℚ)≤l*T) (enough : c*l≤h) : c/T≤h/q := by
  rw [div_le_div_iff₀ hT hq]
  have cost := mul_le_mul_of_nonneg_left bound positive
  have allowed := mul_le_mul_of_nonneg_right enough hT.le
  linarith only [cost,allowed,mul_assoc c l (T:ℚ)]

theorem terminal {T r : ℕ} (big : 16≤T) (p : 2≤r) : 1+1/(r:ℚ) ≤ reduced T r := by
  have ht : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have hr : (0:ℚ)<r := by exact_mod_cast (show 0<r by omega)
  have height (k : ℕ) (h : r≤k*T) : (r:ℚ)≤k*T := by exact_mod_cast h
  have h : deduction T r/T ≤ (1:ℚ)/r := by
    unfold deduction
    split
    · exact rate ht hr (by norm_num) (height 4 (by omega)) (by norm_num)
    · split
      · exact rate ht hr (by norm_num) (height 16 (by omega)) (by norm_num)
      · split
        · exact rate ht hr (by norm_num) (height 32 (by omega)) (by norm_num)
        · rw [zero_div];positivity
  unfold reduced
  linarith [stop_room p]

theorem edge {T p q : ℕ} (big : 16≤T) (pp : p.Prime) (p2 : p≠2) (pc : p%3=1)
    (pq : q.Prime) (q2 : q≠2) (qc : q%3=1) (dv : q∣p+1) (off : p≠8*T-7)
    (stopE : ¬(64*T-51).Prime) (stopD2 : ¬(32*T-7).Prime) (stopD8 : ¬(128*T-25).Prime) :
    (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
  have ht : (0:ℚ)<T := by exact_mod_cast (show 0<T by omega)
  have qr : (0:ℚ)<q := by exact_mod_cast pq.pos
  have non := deduction_pos T p
  have n : 0≤deduction T p/(T:ℚ) := div_nonneg non ht.le
  have one : 1≤1+1/(q:ℚ) := by linarith [show (0:ℚ)≤1/q by positivity]
  have propagate : deduction T p/T ≤ (1+1/(q:ℚ))*(deduction T p/T) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right one n
  have pay {h : ℚ} (gain : (1+1/(q:ℚ))*B p+h/q ≤ B q)
      (bill : (deduction T q-deduction T p)/T ≤ h/q) :
      (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
    unfold reduced
    rw [mul_sub]
    rw [sub_div] at bill
    linarith only [gain,bill,propagate]
  have base := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.B_step pq.two_le
    (OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le pq q2 pp p2 dv)
  change (1+1/(q:ℚ))*B p≤B q at base
  have carry (go : deduction T q≤deduction T p) :
      (1+1/(q:ℚ))*reduced T p ≤ reduced T q := by
    apply pay (h:=0) (by simpa only [zero_div,add_zero] using base)
    rw [zero_div]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr go) ht.le
  have g8 (height : 8*q≤p+1) : (1+1/(q:ℚ))*B p+(3/4:ℚ)/q ≤ B q := by
    have z := height_room pq.two_le pp.two_le (by decide : 2≤8) height
    simp only [Nat.cast_ofNat] at z
    rwa [show ((8:ℚ)-2)/(8*q)=(3/4)/q by field_simp;ring] at z
  have g14 (height : 14*q≤p+1) : (1+1/(q:ℚ))*B p+(6/7:ℚ)/q ≤ B q := by
    have z := height_room pq.two_le pp.two_le (by decide : 2≤14) height
    simp only [Nat.cast_ofNat] at z
    rwa [show ((14:ℚ)-2)/(14*q)=(6/7)/q by field_simp;ring] at z
  have height (k : ℕ) (h : q≤k*T) : (q:ℚ)≤k*T := by exact_mod_cast h
  have spend {c l h : ℚ} (row : deduction T q=c) (cn : 0≤c) (size : (q:ℚ)≤l*T) (cost : c*l≤h)
      (gain : (1+1/(q:ℚ))*B p+h/q≤B q) : (1+1/(q:ℚ))*reduced T p≤reduced T q := by
    apply pay gain
    apply le_trans _ (rate ht qr cn size cost)
    rw [row]
    exact div_le_div_of_nonneg_right (sub_le_self _ non) ht.le
  obtain ⟨ra,rb,rc,rd,re⟩ := rows big
  have cases := heights pp p2 pc pq q2 qc dv
  by_cases a : q=2*T-1
  · rw [←a] at ra
    rcases cases with twice|eight|fourteen
    · have ep : p=4*T-3 := by omega
      exact carry (by rw [ra,ep,rb])
    · exact spend ra (by norm_num) (height 2 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend ra (by norm_num) (height 2 (by omega)) (by norm_num) (g14 fourteen)
  by_cases b : q=4*T-3
  · rw [←b] at rb
    rcases cases with twice|eight|fourteen
    · exact (off (by omega)).elim
    · have ep : p=32*T-25 := by omega
      apply pay (g8 (by omega))
      rw [rb,ep,re]
      exact rate ht qr (by norm_num) (height 4 (by omega)) (by norm_num)
    · exact spend rb (by norm_num) (height 4 (by omega)) (by norm_num) (g14 fourteen)
  by_cases c : q=8*T-1
  · rw [←c] at rc
    rcases cases with twice|eight|fourteen
    · have ep : p=16*T-3 := by omega
      exact carry (by rw [rc,ep,rd])
    · exact spend rc (by norm_num) (height 8 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend rc (by norm_num) (height 8 (by omega)) (by norm_num) (g14 fourteen)
  by_cases d : q=16*T-3
  · rw [←d] at rd
    rcases cases with twice|eight|fourteen
    · exact (stopD2 ((show p=32*T-7 by omega) ▸ pp)).elim
    · exact (stopD8 ((show p=128*T-25 by omega) ▸ pp)).elim
    · exact spend rd (by norm_num) (height 16 (by omega)) (by norm_num) (g14 fourteen)
  by_cases e : q=32*T-25
  · rw [←e] at re
    rcases cases with twice|eight|fourteen
    · exact (stopE ((show p=64*T-51 by omega) ▸ pp)).elim
    · exact spend re (by norm_num) (height 32 (by omega)) (by norm_num) (g8 (by omega))
    · exact spend re (by norm_num) (height 32 (by omega)) (by norm_num) (g14 fourteen)
  apply carry
  simpa [deduction,a,b,c,d,e] using non

end OMA.QSquare.OddSteps

/- All Mersenne roots after the two forced ones have exponent at least t+9.
In particular the potential root at t+7 is eliminated modulo five. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QSquare
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

theorem roots_from_nine {t : ℕ} {L : Finset ℕ} (ht : 16≤t) (r12 : t%12=4) (r5 : t%5=3)
    (pr : ∀q∈L,q.Prime) (shapes : ∀q∈L,∃k : ℕ,q+1=2^k) (min : ∀q∈L,2^t<q)
    (off1 : 2^(t+1)-1∉L) (off3 : 2^(t+3)-1∉L) :
    (∏q∈L,B q)≤512*(2:ℚ)^t/(512*2^t-4) := by
  let N := 2^(t+9)-1
  have bigN : 4≤N := by
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show 3≤t+9 by omega)
    norm_num at v
    dsimp [N];omega
  have index {q : ℕ} (m : q∈L) : N≤q := by
    obtain ⟨k,eq⟩ := shapes q m
    have range : t<k := by
      by_contra! n
      have v := Nat.pow_le_pow_right (by decide : 0<2) n
      have w := min q m
      omega
    have kp : k.Prime := by
      apply Nat.Prime.of_mersenne
      change (2^k-1).Prime
      rw [show 2^k-1=q by omega]
      exact pr q m
    have ko := Nat.odd_iff.mp (kp.odd_of_ne_two (by omega))
    have k3 : ¬3∣k := fun d => by
      have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three kp).mp d
      omega
    have k5 : ¬5∣k := fun d => by
      have e := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) kp).mp d
      omega
    have one : k≠t+1 := fun e => off1 ((show 2^(t+1)-1=q by rw [e] at eq;omega) ▸ m)
    have three : k≠t+3 := fun e => off3 ((show 2^(t+3)-1=q by rw [e] at eq;omega) ▸ m)
    have seven : k≠t+7 := fun e => k5 (by omega)
    have kk : t+9≤k := by omega
    have v := Nat.pow_le_pow_right (by decide : 0<2) kk
    dsimp [N];omega
  have sep (q : ℕ) (mq : q∈L) (p : ℕ) (mp : p∈L) (lt : q<p) : 2*q+1≤p := by
    obtain ⟨k,eq⟩ := shapes q mq
    obtain ⟨j,ep⟩ := shapes p mp
    have kj : k<j := by
      by_contra! no
      have v := Nat.pow_le_pow_right (by decide : 0<2) no
      omega
    have v := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
    rw [pow_succ] at v;omega
  have ub := tail_bound L.card L N rfl bigN (fun _ m => index m) sep
  change (∏q∈L,B q)≤((N:ℚ)+1)/(N-3) at ub
  have nc : (N:ℚ)=512*2^t-1 := by
    dsimp [N]
    have pos : 0 < (2:ℕ)^(t+9) := by positivity
    rw [Nat.cast_sub (by omega)]
    push_cast;rw [pow_add];norm_num;ring
  rwa [nc,show 512*(2:ℚ)^t-1+1=512*2^t by ring,show 512*(2:ℚ)^t-1-3=512*2^t-4 by ring] at ub

end OMA.QSquare.OddSteps

/- Rational comparison for the two forced Mersenne paths and all remaining roots. -/

namespace OMA.QSquare.OddSteps

theorem final_mass_bound {T K : ℚ} (ht : 1024 ≤ T) (hk : 1024 ≤ K) :
    (2*T/(2*T-2) - 27/(128*T)) * (8*T/(8*T-2) - 3/(56*T)) *
      (512*T/(512*T-4)) < K*(T+1)/(K*T+1) := by
  have d1 : 0 < 2*T-2 := by linarith
  have d2 : 0 < 8*T-2 := by linarith
  have d3 : 0 < 512*T-4 := by linarith
  have t0 : 0 < T := by linarith
  have k0 : 0 < K := by linarith
  rw [div_sub_div _ _ d1.ne' (by positivity : 128*T ≠ 0),
      div_sub_div _ _ d2.ne' (by positivity : 56*T ≠ 0),
      div_mul_div_comm, div_mul_div_comm]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_pos.mp
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hk
  ring_nf
  positivity

end OMA.QSquare.OddSteps

/- The pure complementary forest has insufficient mass for a square index. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QIndex OMA.QSquare

theorem no_square_forest {t : ℕ} {K : ℚ} {S : Finset ℕ} (ht : 16≤t) (r12 : t%12=4)
    (r5 : t%5=3) (far : 1024≤K) (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c, c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (K*(2:ℚ)^t+1)*mass S=K*(2^t+1)) : False := by
  obtain ⟨ma,_,mc,_⟩ := twin_leaves ht r12 far pr child unique no3 bulk
  obtain ⟨mb,_⟩ := first_parent ht r12 far pr child unique no3 bulk
  let T : ℕ := 2^t
  let A := 2^(t+1)-1
  let C := 2^(t+3)-1
  have big : 16≤T := Nat.pow_le_pow_right (by decide : 0<2) (show 4≤t by omega)
  have ea : A=2*T-1 := by dsimp [A,T];rw [pow_add];norm_num;omega
  have ec : C=8*T-1 := by dsimp [C,T];rw [pow_add];norm_num;omega
  have ne : A≠C := by omega
  have off : 8*T-7∉S := missing_second_parent ht far ma mb mc bulk
  have d2 := blocked_next ht r12
  obtain ⟨e2,d8⟩ := no_large_doubling ht r12
  have step : ∀p∈S,∀q∈S,q∣p+1 → (1+1/(q:ℚ))*reduced T p ≤ reduced T q :=
    fun p m q v d => OddSteps.edge big (pr p m).1 (pr p m).2.1 (one_mod_three pr no3 m)
      (pr q v).1 (pr q v).2.1 (one_mod_three pr no3 v) d (fun e => off (e ▸ m)) e2 d2 d8
  obtain ⟨L,ls,shape,root,up⟩ := root_function pr child unique no3 (reduced T)
    (fun q m => OddSteps.terminal big (pr q m).1.two_le) step
  have ar : A∈L := root _ ma
  have cr : C∈L := root _ mc
  have aa : A∈L.erase C := mem_erase.mpr ⟨ne,ar⟩
  rw [←mul_prod_erase L (reduced T) cr,←mul_prod_erase (L.erase C) (reduced T) aa] at up
  let Y := (L.erase C).erase A
  have ysub : Y⊆L := (erase_subset ..).trans (erase_subset ..)
  have min := large_vertices far (fun p m => (pr p m).1) bulk
  have old := roots_from_nine (L:=Y) ht r12 r5 (fun q m => (pr q (ls (ysub m))).1)
    (fun q m => shape q (ysub m)) (fun q m => min q (ls (ysub m)))
    (fun m => (mem_erase.mp m).1 rfl) (fun m => (mem_erase.mp (mem_of_mem_erase m)).1 rfl)
  have pos {q : ℕ} (m : q∈L) : 0≤reduced T q := by
    have w := OddSteps.terminal big (pr q (ls m)).1.two_le
    have v : 0≤1/(q:ℚ) := by positivity
    linarith
  have cut := prod_le_prod (s:=Y) (fun q m => pos (ysub m)) (fun q _ => reduced_le T q)
  have all := up.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (cut.trans old) (pos ar)) (pos cr))
  obtain ⟨rowA,_,rowC,_,_⟩ := rows big
  have av : (A:ℚ)=2*T-1 := by rw [ea,Nat.cast_sub (by omega)];push_cast;ring
  have cv : (C:ℚ)=8*T-1 := by rw [ec,Nat.cast_sub (by omega)];push_cast;ring
  have valueA : reduced T A=2*(T:ℚ)/(2*T-2)-27/(128*T) := by
    rw [reduced,B,av,show deduction T A=27/128 by rwa [ea],div_div];ring
  have valueC : reduced T C=8*(T:ℚ)/(8*T-2)-3/(56*T) := by
    rw [reduced,B,cv,show deduction T C=3/56 by rwa [ec],div_div];ring
  have TK : (2:ℚ)^t=T := by dsimp [T];norm_cast
  rw [valueA,valueC,TK] at all
  have re : ∀x y w : ℚ,y*(x*w)=x*y*w := by intros;ring
  rw [re] at all
  have tb : (1024:ℚ)≤T := by
    exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) (show 10≤t by omega))
  have close := all.trans_lt (final_mass_bound tb far)
  rw [TK] at bulk
  have scale : 0<K*(T:ℚ)+1 := add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) (by positivity)) (by norm_num)
  have exactMass : mass S=K*(T+1)/(K*T+1) := (eq_div_iff scale.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact close.ne exactMass

end OMA.QSquare.OddSteps

/- An index whose nontrivial divisors consume the entire odd coefficient
is a prime. This result is independent of the three specific coefficients. -/
namespace OMA.QSquare.OddSteps
open Finset OMA.QIndex OMA.QSquare

theorem normalized_square_impossible {R : Finset ℕ} {p n G b : ℕ} (odd : Odd (p^2)) (min : 5<p)
    (residue : p%30=11) (scale : n+b=8*p^2) (oddG : Odd G) (large : 1<G)
    (pr : ∀q∈R,q.Prime ∧ q≠2 ∧ q≠3)
    (eq : part (p^2)*(∏q∈R,(q+1))=2^n*G*(∏q∈R,q)) (full : Full (u:=p^2) R G b) :
    False := by
  have p2 : 2≤p := by omega
  let d := p
  let u := p^2
  have du : d∣u := dvd_pow_self _ (by decide : 2≠0)
  have grow : p+2≤p^2 := by nlinarith [Nat.mul_le_mul p2 p2]
  have proper : d<u := by dsimp [d,u];omega
  have d2 : 2≤d := p2
  obtain ⟨F,spl⟩ := divides_part odd du
  have separate : part d*F*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p) := by rw [←spl]; exact eq
  obtain ⟨X,sub,i,k,g,h,ik,gh,_,_,_,_,bx,cy⟩ :=
    OMA.OddPool.allocate oddG (fun p m => ⟨(pr p m).1,(pr p m).2.1⟩) separate
  obtain ⟨whole,shift⟩ := full d2 du sub (show g∣G from ⟨h,gh.symm⟩) bx
  have h1 : h=1 := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0<G)
    simpa only [whole,mul_one] using gh
  have binary : k=8*u-8*d := by omega
  rw [h1,binary,mul_one] at cy
  have od : Odd d := by obtain ⟨v,e⟩ := du; exact (Nat.odd_mul.mp (e ▸ odd : Odd (d*v))).1
  have pw (m : ℕ) : 2^(8*m)=256^m := by rw [pow_mul];rfl
  have seed : F*(2^(8*d)+1)=2^(8*u)+1 := by
    rw [pw,pw,←part_eq od,←part_eq odd,spl]
    ring
  have gap : 10≤8*u-8*d := by dsimp [u,d];omega
  let S := R\X
  have sp : ∀q∈S,q.Prime ∧ q≠2 ∧ q≠3 := fun q m => pr q (mem_sdiff.mp m).1
  obtain ⟨child,unique,no3,bulk⟩ := pure_data proper sp seed cy
  have largeD : 16≤8*d := by omega
  have modD : (8*d)%12=4 := by dsimp [d];omega
  have five : (8*d)%5=3 := by dsimp [d];omega
  have far : (1024:ℚ)≤2^(8*u-8*d) := pow_le_pow_right₀ (by norm_num : 1≤(2:ℚ)) gap
  exact no_square_forest largeD modD five far sp child unique no3 bulk

theorem prime_index {R : Finset ℕ} {u n G b : ℕ} (odd : Odd u) (two : 2≤u)
    (scale : n+b=8*u) (oddG : Odd G) (large : 1<G)
    (pr : ∀p∈R,p.Prime ∧ p≠2 ∧ p≠3)
    (eq : part u*(∏p∈R,(p+1))=2^n*G*(∏p∈R,p)) (full : Full (u:=u) R G b) : u.Prime := by
  rcases classify odd two scale oddG large pr eq full with prime|⟨p,pp,sq,rem,_,_,mers⟩
  · exact prime
  · subst u
    have min : 5<p := by
      by_contra! small
      rcases Thirteen43SmallSource.MersenneSieve.small_mersenne pp (by omega) mers with two|eleven
      · subst p
        exact (by decide : ¬Odd (2^2 : ℕ)) odd
      · omega
    obtain ⟨mod30,_⟩ := square_path odd min pp rem scale oddG large pr eq full
    exact (normalized_square_impossible odd min mod30 scale oddG large pr eq full).elim

end OMA.QSquare.OddSteps
end

section
namespace Thirteen43SmallSource
open Finset

private theorem alternatives {s i j : ℕ} (hj : j ≤ 7)
    (lo : 255*2^s < 256*(2^i*3^j)) (hi : 8*(2^i*3^j) < 9*2^s) :
    (j=0 ∧ i=s) ∨ j=7 := by
  let d := Nat.log 2 (3^j)
  have low : 2^d ≤ 3^j := Nat.pow_log_le_self 2 (by positivity)
  have high : 3^j < 2^(d+1) := Nat.lt_pow_succ_log_self (by decide) _
  have blo : 2^(i+d) ≤ 2^i*3^j := by rw [pow_add]; exact Nat.mul_le_mul_left _ low
  have bhi : 2^i*3^j < 2^(i+d+1) := by
    rw [Nat.add_assoc,pow_add]
    exact Nat.mul_lt_mul_of_pos_left high (by positivity)
  have hh : i+d < s+1 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  have ll : s < i+d+2 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_succ]
    omega
  rcases (show s=i+d ∨ s=i+(d+1) by omega) with eq|eq
  · rw [eq,pow_add] at hi
    have hh' : 8*3^j < 9*2^d := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hi
    have finite : ∀ v : Fin 8, 8*3^v.val < 9*2^(Nat.log 2 (3^v.val)) →
        (v.val=0 ∧ Nat.log 2 (3^v.val)=0) ∨ v.val=7 := by decide +kernel
    rcases finite ⟨j,by omega⟩ hh' with ⟨zero,dd⟩|seven
    · left; refine ⟨zero,?_⟩; change d=0 at dd; omega
    · exact Or.inr seven
  · rw [eq,pow_add] at lo
    have low' : 255*2^(d+1) < 256*3^j := by
      apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
      simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lo
    have finite : ∀v : Fin 8, ¬255*2^(Nat.log 2 (3^v.val)+1) < 256*3^v.val := by decide +kernel
    exact (finite ⟨j,by omega⟩ low').elim

theorem takes_seven {t i j : ℕ} {S : Finset ℕ} (ht : 16 ≤ t) (hj : j ≤ 7) (dv : 257∣2^t+1)
    (pr : ∀p∈S,p.Prime ∧ p ≠ 2 ∧ p ≠ 3)
    (bal : ((2^t+1)/257)*(∏p∈S,(p+1))=2^i*3^j*(∏p∈S,p))
    (cap : mass S ≤ 27/25) : j=7 := by
  let s := t-8
  have ts : t=s+8 := by dsimp [s]; omega
  have s8 : 8 ≤ s := by dsimp [s]; omega
  let K : ℚ := 2^s
  have kp : 0 < K := by dsimp [K]; positivity
  have kl : 256 ≤ K := by
    change (2:ℚ)^8 ≤ 2^s
    exact pow_le_pow_right₀ (by norm_num) s8
  have split : (2:ℚ)^t=256*K := by rw [ts,pow_add]; dsimp [K]; ring
  have val := ThirteenPhase.scalar (fun p m => (pr p m).1.pos) bal
  change (((2^t+1)/257 : ℕ):ℚ)*mass S = ((2^i*3^j : ℕ):ℚ) at val
  have integral := Nat.mul_div_cancel' dv
  have req : (257:ℚ)*(((2^t+1)/257 : ℕ):ℚ)=(2:ℚ)^t+1 := by exact_mod_cast integral
  have eq : (256*K+1)*mass S=257*((2:ℚ)^i*3^j) := by
    rw [←split,←req,mul_assoc,val]; norm_cast
  have one : 1 ≤ mass S := ThirteenPhase.weight_one_le S
  have bpos : 0 ≤ 256*K+1 := by positivity
  have lower := mul_le_mul_of_nonneg_left one bpos
  have upper := mul_le_mul_of_nonneg_left cap bpos
  have lo : (255:ℚ)*K < 256*(2^i*3^j) := by nlinarith only [eq,lower,kp]
  have hi : 8*((2:ℚ)^i*3^j) < 9*K := by nlinarith only [eq,upper,kl]
  change (255:ℚ)*2^s < 256*(2^i*3^j) at lo
  change 8*((2:ℚ)^i*3^j) < 9*2^s at hi
  have loN : 255*2^s < 256*(2^i*3^j) := by exact_mod_cast lo
  have hiN : 8*(2^i*3^j) < 9*2^s := by exact_mod_cast hi
  rcases alternatives hj loN hiN with ⟨zero,is⟩|seven
  · have small : (256*K+1)*mass S=257*K := by simpa [zero,is,K] using eq
    have up : mass S < 257/256 := by
      by_contra! h
      have bad := mul_le_mul_of_nonneg_left h bpos
      nlinarith only [small,bad]
    have pv := ThirteenEleven.pool_valuation (fun p m => (pr p m).1) bal 3
    have no : 3∉S := fun m => (pr 3 m).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,no,add_zero,zero] at pv
    have budget : (∑p∈S,(p+1).factorization 3)=0 := by omega
    have forest := @ThirteenEleven.forest_facts S ((2^t+1)/257) i j (fun p m => (pr p m).1) bal
    have gap := zero_gap pr (fun c hc c2 c3 => (forest hc c2 c3).1)
      (fun c hc c2 c3 => (forest hc c2 c3).2.1) (fun c hc c2 c3 => (forest hc c2 c3).2.2.1) budget up
    have bad := mul_le_mul_of_nonneg_left gap.le bpos
    nlinarith only [small,bad,kl]
  · exact seven

end Thirteen43SmallSource
namespace Thirteen43SmallSource
open Finset

theorem binary_phase {t i : ℕ} {S : Finset ℕ} (ht : 16 ≤ t) (dv : 257∣2^t+1)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (bal : ((2^t+1)/257)*(∏p∈S,(p+1))=2^i*3^7*(∏p∈S,p))
    (cap : mass S ≤ 27/25) : i+19=t := by
  have w := ThirteenPhase.scalar (fun p m => (pr p m).1.pos) bal
  change (((2^t+1)/257 : ℕ):ℚ)*mass S = ((2^i*3^7 : ℕ):ℚ) at w
  have pc : (257:ℚ)*(((2^t+1)/257 : ℕ):ℚ)=(2:ℚ)^t+1 := by exact_mod_cast Nat.mul_div_cancel' dv
  have eq : ((2:ℚ)^t+1)*mass S=562059*2^i := by
    rw [←pc,mul_assoc,w]
    push_cast; ring
  have pp : 0 < (2:ℚ)^i := by positivity
  have tt : 4 ≤ (2:ℚ)^t := pow_le_pow_right₀ (by norm_num : 1 ≤ (2:ℚ)) (show 2 ≤ t by omega)
  have ok : (0:ℚ) ≤ 2^t+1 := by positivity
  have lo := mul_le_mul_of_nonneg_left (ThirteenPhase.weight_one_le S) ok
  change (_:ℚ)*1 ≤ _*mass S at lo
  have hi := mul_le_mul_of_nonneg_left cap ok
  have lower : t < i+20 := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
    rw [pow_add]; norm_num
    nlinarith only [lo,eq,pp]
  have upper : i+19 < t+1 := by
    apply (pow_lt_pow_iff_right₀ (by norm_num : (1:ℚ) < 2)).mp
    rw [pow_add (2:ℚ) i 19,pow_succ (2:ℚ) t]; norm_num
    nlinarith only [hi,eq,tt]
  omega

end Thirteen43SmallSource
end

section
namespace Thirteen43SmallSource
theorem base_dvd {d : ℕ} (od : Odd d) : 257∣256^d+1 := OMA.QIndex.base_dvd od
end Thirteen43SmallSource
end

section
namespace OMA.Thirteen43PrimeOnly
open Finset OMA.QIndex

/-- Every nontrivial divisor of the dyadic index takes all seven powers of three. -/
theorem seven_full {u : ℕ} {R : Finset ℕ} (odd : Odd u)
    (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3) (cap : Thirteen43SmallSource.mass R≤27/25) :
    Full (u:=u) R (3^7) 19 := by
  intro d i g S two du sub gd bx
  obtain ⟨j,jle,jg⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp gd
  subst g
  obtain ⟨v,ev⟩ := du
  have od := (Nat.odd_mul.mp (ev ▸ odd : Odd (d*v))).1
  have dv : 257∣2^(8*d)+1 := by
    rw [pow_mul]
    exact Thirteen43SmallSource.base_dvd od
  have X : ∀r∈S,r.Prime ∧ r≠2 ∧ r≠3 := fun r m => pr r (sub m)
  have bound := (Thirteen43SmallSource.mass_mono sub).trans cap
  have source : ((2^(8*d)+1)/257)*(∏r∈S,(r+1))=2^i*3^j*(∏r∈S,r) := by
    rw [pow_mul];exact bx
  have seven := Thirteen43SmallSource.takes_seven (by omega : 16≤8*d) jle dv X source bound
  subst j
  exact ⟨rfl,Thirteen43SmallSource.binary_phase (by omega) dv X source bound⟩

theorem normalized {u n : ℕ} {R : Finset ℕ} (odd : Odd u) (two : 2≤u)
    (scale : n+19=8*u) (pr : ∀r∈R,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : part u*(∏r∈R,(r+1))=2^n*3^7*(∏r∈R,r)) (cap : Thirteen43SmallSource.mass R≤27/25) :
    u.Prime :=
  OMA.QSquare.OddSteps.prime_index odd two scale (by decide : Odd (3^7:ℕ))
    (by decide) pr bal (seven_full odd pr cap)
/-- The exact residual in the accepted H2. The listed primality exclusions imply the shorter support assumption. -/
theorem h2 {a : ℕ} {V : Finset ℕ} (floor : 16≤a) (res : a%16=8)
    (pr : ∀r∈V,r.Prime ∧ r≠2 ∧ r≠3)
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^7*257)*(∏r∈V,r)) :
    (a/8).Prime := by
  let u := a/8
  have idx : a=8*u := by dsimp [u];omega
  have odd : Odd u := Nat.odd_iff.mpr (by dsimp [u];omega)
  have large : 19≤a := by omega
  have s := OMA.QNormalization.part_exact odd
  have seed : 257*part u=2^a+1 := idx ▸ s
  have split : a+1=(a-19)+20 := by omega
  have eq : part u*(∏r∈V,(r+1))=2^(a-19)*3^7*(∏r∈V,r) := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<257*2^20)
    calc
      257*2^20*(part u*(∏r∈V,(r+1)))=(2^a+1)*2^20*(∏r∈V,(r+1)) := by rw [←seed];ring
      _ = _ := bal
      _ = _ := by rw [split,pow_add];ring
  have w := ThirteenPhase.scalar (fun r m => (pr r m).1.pos) bal
  change (((2^a+1)*2^20:ℕ):ℚ)*Thirteen43SmallSource.mass V=((2^(a+1)*(3^7*257):ℕ):ℚ) at w
  push_cast at w
  rw [pow_succ (2:ℚ) a] at w
  have cap : Thirteen43SmallSource.mass V ≤ 27/25 := by
    by_contra! bad
    have bound := mul_lt_mul_of_pos_left bad (by positivity : 0<((2:ℚ)^a+1)*2^20)
    have pos : 0≤(2:ℚ)^a := by positivity
    nlinarith only [bound,w,pos]
  exact normalized odd (by omega) (by omega) pr eq cap

end OMA.Thirteen43PrimeOnly
end
end

section
/- A prime full binary source descends by one, including a prime Fermat
source in the deep two-adic branch. Composite Fermat sources have two
distinct supported prime factors, each congruent to one modulo 4a. -/
namespace OMA.Thirteen43Odd
open Finset Thirteen43ResidualPhases

theorem full_source_descent {a k q r : ℕ} {V : Finset ℕ}
    (pos : 0<a) (rm : r∈V) (source : r=2^a+1) (eqn : residual a k q V) :
    residual (a-1) k q (V.erase r) := by
  have e : a=(a-1)+1 := by omega
  have pow : 2^a=2*2^(a-1) := by
    conv_lhs => rw [e,pow_succ]
    ring
  have shift : r+1=2*(2^(a-1)+1) := by omega
  have num : (r+1)*(∏p∈V.erase r,(p+1))=∏p∈V,(p+1) := mul_prod_erase V (fun x:ℕ=>x+1) rm
  have den : r*(∏p∈V.erase r,p)=∏p∈V,p := mul_prod_erase V (fun x:ℕ=>x) rm
  apply Nat.eq_of_mul_eq_mul_left (show 0<2*r by omega)
  calc
    2*r*((2^(a-1)+1)*2^20*(∏p∈V.erase r,(p+1))) =
        r*(2*(2^(a-1)+1))*2^20*(∏p∈V.erase r,(p+1)) := by ring
    _ = (2^a+1)*2^20*(∏p∈V,(p+1)) := by rw [←shift,←num,←source];ring
    _ = 2^(a+1)*(3^k*q)*(∏p∈V,p) := eqn
    _ = 2*r*(2^((a-1)+1)*(3^k*q)*(∏p∈V.erase r,p)) := by rw [←den,←e,pow_succ];ring

theorem h2_full_descent {a : ℕ} {V : Finset ℕ} (lower : 16≤a)
    (pr : ∀r∈V,permitted r) (bal : residual a 7 257 V) (prime : (2^a+1).Prime) :
    2^a+1∈V ∧ residual (a-1) 7 257 (V.erase (2^a+1)) := by
  have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) lower
  have qt : 257<2^a+1 := by omega
  have rm := member_of_seed (by decide +kernel : Nat.Prime 257) (fun r m => (pr r m).1)
    bal prime (by omega) (by omega) (by omega) (dvd_refl (2^a+1))
  exact ⟨rm,full_source_descent (by omega) rm rfl bal⟩

theorem fermat_factor_form {a k r : ℕ} (k3 : 3≤k) (exp : a=2^k)
    (rp : r.Prime) (r2 : r≠2) (seed : r∣2^a+1) :
    orderOf (2:ZMod r)=2*a ∧ 4*a∣r-1 := by
  have : Fact r.Prime := ⟨rp⟩
  have two : (2:ZMod r)≠0 := by
    intro h
    have dv := (ZMod.natCast_eq_zero_iff 2 r).mp (by exact_mod_cast h)
    exact r2 ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp dv)
  have z : (2:ZMod r)^a+1=0 := by exact_mod_cast (ZMod.natCast_eq_zero_iff (2^a+1) r).mpr seed
  have minus : (2:ZMod r)^a= -1 := by linear_combination z
  have apos : 0<a := exp ▸ pow_pos (by decide) _
  have ord : orderOf (2:ZMod r)=2*a := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by omega)
    · rw [Nat.mul_comm 2 a,pow_mul,minus];norm_num
    · intro p pp dv
      have div : p∣2 := by
        rcases pp.dvd_mul.mp dv with yes|da
        · exact yes
        · exact pp.dvd_of_dvd_pow (exp ▸ da)
      have peq := (Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp div
      subst p
      rw [Nat.mul_div_cancel_left a (by decide : 0<2)]
      intro one
      exact two (by simpa only [one,one_add_one_eq_two] using z)
  have ordvd := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (a:=2) two)
  rw [ord] at ordvd
  have eigh : 8∣a := exp ▸ pow_dvd_pow 2 k3
  have eight : 8∣r-1 := (eigh.trans (dvd_mul_left a 2)).trans ordvd
  have lo := rp.two_le
  have r8 : r%8=1 := by omega
  obtain ⟨x,ex⟩ := (ZMod.exists_sq_eq_two_iff r2).mpr (.inl r8)
  have x0 : x≠0 := by rintro rfl;exact two (by simpa using ex)
  have even : 2*((r-1)/2)=r-1 := by omega
  have root : (2:ZMod r)^((r-1)/2)=1 := by
    rw [ex,←pow_two,←pow_mul,even]
    exact ZMod.pow_card_sub_one_eq_one x0
  have half := orderOf_dvd_of_pow_eq_one root
  rw [ord] at half
  have doubled := Nat.mul_dvd_mul_left 2 half
  rw [even,show 2*(2*a)=4*a by ring] at doubled
  exact ⟨ord,doubled⟩

def two_fermat_terminals (a : ℕ) (V : Finset ℕ) : Prop :=
  ∃r∈V,∃s∈V,r≠s ∧ r∣2^a+1 ∧ s∣2^a+1 ∧ 4*a∣r-1 ∧ 4*a∣s-1

theorem composite_fermat_terminals {a k : ℕ} {V : Finset ℕ} (k20 : 20≤k) (exp : a=2^k)
    (pr : ∀p∈V,permitted p) (bal : residual a 7 257 V) (composite : ¬(2^a+1).Prime) :
    two_fermat_terminals a V := by
  have apos : 0<a := exp ▸ pow_pos (by decide) _
  have big : 1<2^a+1 := by have := Nat.two_pow_pos a;omega
  have twoa : 2∣a := exp ▸ dvd_pow_self 2 (by omega : k≠0)
  have sixteen : 16∣a := exp ▸ pow_dvd_pow 2 (by omega : 4≤k)
  have no3 : ¬3∣2^a+1 := by
    obtain ⟨m,hm⟩ := twoa
    have powM : 2^a≡1 [MOD 3] := by
      rw [hm,pow_mul];simpa only [one_pow] using (by decide : 2^2≡1 [MOD 3]).pow m
    change 2^a%3=1%3 at powM
    omega
  have no257 : ¬257∣2^a+1 := by
    obtain ⟨m,hm⟩ := sixteen
    have powM : 2^a≡1 [MOD 257] := by
      rw [hm,pow_mul];simpa only [one_pow] using (by decide : 2^16≡1 [MOD 257]).pow m
    change 2^a%257=1%257 at powM
    omega
  have data {p : ℕ} (pp : p.Prime) (sd : p∣2^a+1) :
      p∈V ∧ 4*a∣p-1 ∧ ¬p^2∣2^a+1 := by
    have p2 : p≠2 := by rintro rfl;have h := dvd_pow_self 2 apos.ne';omega
    have p3 : p≠3 := fun h => no3 (h ▸ sd)
    have pq : p≠257 := fun h => no257 (h ▸ sd)
    have rest := seed_terminal (by decide +kernel : Nat.Prime 257) (fun p m => (pr p m).1) bal pp p2 p3 pq sd
    exact ⟨rest.1,(fermat_factor_form (by omega) exp pp p2 sd).2,rest.2.1⟩
  obtain ⟨r,rp,rd⟩ := Nat.exists_prime_and_dvd (show 2^a+1≠1 by omega)
  obtain ⟨b,hb⟩ := rd
  have bn : b≠1 := by rintro rfl;apply composite;simpa only [hb,mul_one] using rp
  obtain ⟨s,sp,sb⟩ := Nat.exists_prime_and_dvd bn
  have rd' : r∣2^a+1 := ⟨b,hb⟩
  have sd : s∣2^a+1 := sb.trans (hb ▸ dvd_mul_left b r)
  have ne : r≠s := by
    rintro rfl
    apply (data rp rd').2.2
    simpa only [pow_two,hb] using Nat.mul_dvd_mul_left r sb
  exact ⟨r,(data rp rd').1,s,(data sp sd).1,ne,rd',sd,(data rp rd').2.1,(data sp sd).2.1⟩
end OMA.Thirteen43Odd
end

section
/- Four bounds suffice for the accepted 257-supplier problem:
an odd source with two terminals, an index 8p, a composite Fermat source
with two terminals, and a mixed deep dyadic index with simultaneous primality. -/
namespace OMA.Thirteen43Bound257
open Finset Thirteen43ResidualPhases Thirteen43Odd

def Sieve (a : ℕ) : Prop :=
  ∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d

def Support (V : Finset ℕ) : Prop :=
  (∀p∈V,permitted p) ∧ (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) ∧ (23∈V ∨ 31∈V ∨ 47∈V)

def Data (a : ℕ) (V : Finset ℕ) : Prop :=
  16≤a ∧ Sieve a ∧ Support V ∧ (¬11∣2^a+1 ∧ ¬43∣2^a+1) ∧ residual a 7 257 V

def OddTerminals : Prop :=
  ∃M : ℕ, ∀(a:ℕ)(V:Finset ℕ),16≤a → Odd a → a.Prime → Support V →
    residual a 7 257 V → two_primitive_terminals a V → a≤M

def EightPrime : Prop :=
  ∃M : ℕ, ∀(p:ℕ)(V:Finset ℕ),p.Prime → (8*p)%16=8 → Data (8*p) V → 8*p≤M

def FermatTerminals : Prop :=
  ∃M : ℕ, ∀(k:ℕ)(V:Finset ℕ),20≤k → Data (2^k) V → ¬(2^(2^k)+1).Prime →
    two_fermat_terminals (2^k) V → 2^k≤M

def Mixed : Prop :=
  ∃M : ℕ, ∀(h t:ℕ)(V:Finset ℕ),20≤h → 1<t → Odd t →
    (2^(2^h)+1).Prime → (2^(2^(2^h)+1)-1).Prime →
    Data (2^(2^h)*t) V → 2^(2^h)*t≤M

private theorem retained {V : Finset ℕ} {r : ℕ} (S : Support V) (big : 47<r) :
    Support (V.erase r) := by
  refine ⟨fun p h => S.1 p (mem_of_mem_erase h),fun p h => S.2.1 p (mem_of_mem_erase h),?_⟩
  rcases S.2.2 with h|h|h
  · exact .inl (mem_erase.mpr ⟨by omega,h⟩)
  · exact .inr (.inl (mem_erase.mpr ⟨by omega,h⟩))
  · exact .inr (.inr (mem_erase.mpr ⟨by omega,h⟩))

private theorem restored {a : ℕ} {V : Finset ℕ} (pr : ∀r∈V,permitted r)
    (bal : residual a 7 257 V) :
    (∀r∈insert 257 V,Thirteen43Component.Allowed r) ∧ Thirteen43Component.Balance a (insert 257 V) := by
  have fresh : 257∉V := fun m => (pr _ m).2 (by decide)
  constructor
  · intro r m
    rcases mem_insert.mp m with rfl|rm
    · decide +kernel
    obtain ⟨prime,off⟩ := pr r rm
    simp only [mem_insert,mem_singleton,not_or] at off
    exact ⟨prime,by tauto,by tauto,by tauto,by simp only [mem_insert,mem_singleton,not_or];tauto⟩
  · unfold Thirteen43Component.Balance
    rw [prod_insert fresh,prod_insert fresh]
    calc
      _ = 129*((2^a+1)*2^20*(∏r∈V,(r+1))) := by ring
      _ = _ := by rw [bal];ring

private theorem odd_bound {M : ℕ}
    (solve : ∀(a:ℕ)(V:Finset ℕ),16≤a → Odd a → a.Prime → Support V →
      residual a 7 257 V → two_primitive_terminals a V → a≤M)
    {a : ℕ} {V : Finset ℕ} (floor : 16≤a) (odd : Odd a) (S : Support V)
    (bal : residual a 7 257 V) : a≤M+2 := by
  rcases h2_odd_two_terminals floor odd S.1 bal with straight|⟨room,oo,ap,_,cut,ends⟩
  · exact (solve a V floor odd (h2_odd floor odd S.1 bal) S bal straight).trans (by omega)
  · have size := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
    have big : 47<wagstaff a := by dsimp [wagstaff];omega
    have bound := solve _ _ room oo ap (retained S big) cut ends
    omega

theorem official : OddTerminals → EightPrime → FermatTerminals → Mixed →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro ⟨B,oddSolve⟩ ⟨C,eightSolve⟩ ⟨D,fermatSolve⟩ ⟨E,mixedSolve⟩
  refine ⟨max (max (B+3) C) (max D E),?_⟩
  intro a V floor sieve phases _ pr seed bal shifts small
  have support : Support V := ⟨pr,shifts,small⟩
  have data : Data a V := ⟨floor,sieve,support,seed,bal⟩
  have cap : (a≤B+3 ∨ a≤C ∨ a≤D ∨ a≤E) := by
    rcases phases with odd|eight|deep
    · have b := odd_bound oddSolve floor odd support bal
      exact .inl (by omega)
    · have pp := Thirteen43PrimeOnly.h2 floor eight (fun r m => ⟨(pr r m).1,
        by rintro rfl;exact (pr _ m).2 (by decide),by rintro rfl;exact (pr _ m).2 (by decide)⟩) bal
      have eq : 8*(a/8)=a := by omega
      have smallC := eightSolve (a/8) V pp (by rw [eq];exact eight) (by rw [eq];exact data)
      rw [eq] at smallC
      exact .inr (.inl smallC)
    · obtain ⟨k,t,oddT,shape⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
      have k20 : 20≤k := by
        by_contra! wrong
        have step : 2^(k+1)∣a := (pow_dvd_pow (2:ℕ) (by omega : k+1≤20)).trans deep
        rw [pow_succ,shape] at step
        have even : 2∣t := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<2) k) step
        obtain ⟨b,hb⟩ := oddT
        omega
      by_cases t1 : t=1
      · have eq : a=2^k := by simpa only [t1,mul_one] using shape
        by_cases prime : (2^a+1).Prime
        · have low : 1048576≤a := eq ▸ Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) k20
          obtain ⟨_,cut⟩ := h2_full_descent floor pr bal prime
          have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
          have even : 2∣a := (by decide : 2∣1048576).trans deep
          have odd : Odd (a-1) := Nat.odd_iff.mpr (by omega)
          have b := odd_bound oddSolve (by omega) odd (retained support (by omega)) cut
          exact .inl (by omega)
        · have terms := composite_fermat_terminals k20 eq pr bal prime
          have smallD := fermatSolve k V k20 (eq ▸ data) (eq ▸ prime) (eq ▸ terms)
          rw [←eq] at smallD
          exact .inr (.inr (.inl smallD))
      · have more : 1<t := by obtain ⟨b,hb⟩ := oddT;omega
        obtain ⟨ordinary,full⟩ := restored pr bal
        obtain ⟨mp,fp,h,expo⟩ := Thirteen43Component.even_fermat ordinary full (by omega) more oddT shape
        have h5 : 5≤h := by
          by_contra! no
          have up := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : h≤4)
          omega
        have h20 := Thirteen43Component.fermat_index_above_19 h5 (expo ▸ fp)
        have newshape : a=2^(2^h)*t := by rw [←expo];exact shape
        have smallE := mixedSolve h t V h20 more oddT (expo ▸ fp) (expo ▸ mp) (newshape ▸ data)
        rw [←newshape] at smallE
        exact .inr (.inr (.inr smallE))
  rcases cap with h|h|h|h <;> omega

end OMA.Thirteen43Bound257
end

section
/- Bounds, period exclusions, and residue conditions for a mixed exponent. -/

section

/- In the deep even phase, every proper power of the unique odd index prime forces a prime Mersenne number and a prime exponent. An exponent cannot repeat a multiplicative residue at an already forced prime. -/
namespace OMA.Thirteen43Mixed
open Finset Thirteen43Component

theorem prime_layers {K p e : ℕ} {U : Finset ℕ}
    (pr : ∀ r∈U,Allowed r) (bal : Balance (K*p^e) U)
    (large : 16≤K) (evenK : Even K) (pp : p.Prime) (p2 : p≠2) :
    ∀ j, j<e → (K*p^j+1).Prime ∧ (2^(K*p^j+1)-1).Prime := by
  intro j je
  let u := K*p^j
  let t := p^(e-j)
  have hK : 0<K := by omega
  have ularge : 16≤u := le_trans large (Nat.le_mul_of_pos_right _ (pow_pos pp.pos _))
  have ue : Even u := evenK.mul_right _
  have to1 : 1<t := Nat.one_lt_pow (by omega) pp.one_lt
  have toOdd : Odd t := (pp.odd_of_ne_two p2).pow
  have sh : K*p^e=u*t := by
    rw [show e=j+(e-j) by omega,pow_add]
    simp only [u,t]; ring
  have room : u+2≤K*p^e := by
    rw [sh]
    have upper := Nat.mul_le_mul_left u (show 2≤t by omega)
    omega
  have dv : 2^u+1∣2^(K*p^e)+1 := by
    rw [sh,pow_mul 2 u t]
    simpa using toOdd.nat_add_dvd_pow_add_pow (2^u) 1
  have choice := tail_pair pr bal ularge room dv
  have mp := choice.resolve_right (Thirteen43SmallSource.no_even_mersenne
    (ue.add (by decide : Even 2)) (by omega))
  exact ⟨(Nat.prime_of_pow_sub_one_prime (by omega : u+1≠1) mp).2,mp⟩

theorem no_period {K p e : ℕ} (Kpos : 0<K) (pp : p.Prime)
    (layers : ∀j,j<e → (K*p^j+1).Prime) {j d : ℕ} (dp : 0<d) (inside : j+d<e) :
    ¬p^d ≡ 1 [MOD K*p^j+1] := by
  intro h
  have eqmod : K*p^(j+d)+1 ≡ K*p^j+1 [MOD K*p^j+1] := by
    simpa only [pow_add,←mul_assoc,mul_one] using (h.mul_left (K*p^j)).add_right 1
  have div : K*p^j+1 ∣ K*p^(j+d)+1 :=
    Nat.modEq_zero_iff_dvd.mp (eqmod.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
  have eq := (Nat.prime_dvd_prime_iff_eq (layers j (by omega)) (layers _ inside)).mp div
  have grow := (Nat.pow_lt_pow_iff_right pp.one_lt).mpr (show j<j+d by omega)
  have strict := Nat.mul_lt_mul_of_pos_left grow Kpos
  omega

theorem bounded_multiplicity {K p e : ℕ} (large : 16≤K) (Kmod : K%3=1)
    (pp : p.Prime) (ep : 0<e) (layers : ∀j,j<e → (K*p^j+1).Prime) :
    (2≤e → p%3≠2) ∧ e≤K := by
  have F : (K+1).Prime := by simpa using layers 0 ep
  have modp (two : 2≤e) : p%3≠2 := by
    intro bad
    have prime : (K*p+1).Prime := by simpa using layers 1 (by omega)
    have dvd : 3∣K*p+1 := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,Nat.mul_mod,Kmod,bad]
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three prime).mp dvd
    have low := Nat.le_mul_of_pos_right K pp.pos
    omega
  refine ⟨modp,?_⟩
  by_contra! too
  have ne : p≠K+1 := by
    intro eq
    have m : p%3=2 := by rw [eq,Nat.add_mod,Kmod]
    exact modp (by omega) m
  have cop : p.Coprime (K+1) :=
    pp.coprime_iff_not_dvd.mpr fun hd => ne ((Nat.prime_dvd_prime_iff_eq pp F).mp hd)
  have turn : p^K ≡ 1 [MOD K+1] := by
    simpa using Nat.ModEq.pow_card_sub_one_eq_one F cop
  have denied := no_period (K:=K) (p:=p) (e:=e) (by omega) pp layers (j:=0) (d:=K)
    (by omega) (by omega)
  exact denied (by simpa using turn)

theorem mixed_signature {K p e : ℕ} {U : Finset ℕ}
    (pr : ∀r∈U,Allowed r) (bal : Balance (K*p^e) U) (large : 16≤K)
    (evenK : Even K) (Kmod : K%3=1) (pp : p.Prime) (p2 : p≠2) (ep : 0<e) :
    (∀j,j<e → (K*p^j+1).Prime ∧ (2^(K*p^j+1)-1).Prime) ∧
    (∀j d,0<d → j+d<e → ¬p^d ≡ 1 [MOD K*p^j+1]) ∧
    (2≤e → p%3≠2) ∧ e≤K := by
  have both := prime_layers pr bal large evenK pp p2
  have layers := fun j (h : j<e) => (both j h).1
  exact ⟨both,fun _ _ hd hm => no_period (by omega) pp layers hd hm,
    bounded_multiplicity large Kmod pp ep layers⟩

end OMA.Thirteen43Mixed
end
section

/- A Fermat prime rules out long sequences of mixed layers unless the odd prime index is zero or one modulo that Fermat prime. -/
namespace OMA.Thirteen43Mixed

private theorem peel_squares {F : Type*} [Field F] (x : F) (s : ℕ)
    (full : x^(2^s)=1) (avoid : ∀j,j<s → x^(2^j)≠ -1) : x=1 := by
  induction s with
  | zero => simpa using full
  | succ s ih =>
    have square : (x^(2^s))^2=1 := by simpa only [←pow_mul,←pow_succ] using full
    have short := (sq_eq_one_iff.mp square).resolve_right (avoid s (by omega))
    exact ih short (fun j hj => avoid j (by omega))

theorem dyadic_modulus {K p e l s t : ℕ} (lp : l.Prime) (form : l=t*2^s+1) (large : l≤K)
    (unitK : K ≡ 1 [MOD l]) (pos : 0<p) (long : t*2^(s-1)<e)
    (layers : ∀j,j<e → (K*p^j+1).Prime) : l∣p ∨ p^t ≡ 1 [MOD l] := by
  by_cases div : l∣p
  · exact Or.inl div
  right
  have : Fact l.Prime := ⟨lp⟩
  let x : ZMod l := (p:ZMod l)^t
  have cop := (lp.coprime_iff_not_dvd.mpr div).symm
  have period : p^(t*2^s) ≡ 1 [MOD l] := by
    have rem : l-1=t*2^s := by simp only [form,Nat.add_sub_cancel]
    simpa only [rem] using Nat.ModEq.pow_card_sub_one_eq_one lp cop
  have full : x^(2^s)=1 := by
    simpa only [Nat.cast_pow,Nat.cast_one,x,pow_mul] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr period
  have castK : (K:ZMod l)=1 := by
    simpa only [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr unitK
  have avoid : ∀j,j<s → x^(2^j)≠ -1 := by
    intro j hj bad
    have idx : t*2^j<e := lt_of_le_of_lt (Nat.mul_le_mul_left t
      (Nat.pow_le_pow_right (by decide : 0<2) (show j ≤ s - 1 by omega))) long
    have bigger := Nat.le_mul_of_pos_right K (pow_pos pos (t*2^j))
    have z : ((K*p^(t*2^j)+1 : ℕ) : ZMod l)=0 := by
      push_cast
      rw [pow_mul]
      change (K:ZMod l)*x^(2^j)+1=0
      rw [castK,bad];ring
    have d := (ZMod.natCast_eq_zero_iff _ _).mp z
    have eq := (Nat.prime_dvd_prime_iff_eq lp (layers _ idx)).mp d
    omega
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mp (by simpa only [Nat.cast_one,Nat.cast_pow,x] using peel_squares x s full avoid)

theorem fermat_sieve {K p e l s : ℕ} (lp : l.Prime) (form : l=2^s+1) (large : l≤K)
    (unitK : K ≡ 1 [MOD l]) (pos : 0<p) (long : 2^(s-1)<e)
    (layers : ∀j,j<e → (K*p^j+1).Prime) : l∣p ∨ p ≡ 1 [MOD l] := by
  simpa only [pow_one] using dyadic_modulus (t:=1) (s:=s) lp (by simpa only [one_mul] using form)
    large unitK pos (by simpa only [one_mul] using long) layers

end OMA.Thirteen43Mixed
end
section

/- Concrete simultaneous restrictions on the unique odd prime in the mixed deep 257 branch. -/
namespace OMA.Thirteen43Mixed

theorem high_parameters {h : ℕ} (floor : 6≤h) :
    65537≤2^(2^h) ∧ 2^(2^h) ≡ 1 [MOD 4294967295] ∧ 2^(2^h) ≡ 1 [MOD 641] := by
  have er : 64≤2^h := Nat.pow_le_pow_right (by decide : 0<2) floor
  have low : 65537 ≤ 2^(2^h) := (show 65537≤2^64 by decide).trans
    (Nat.pow_le_pow_right (by decide : 0<2) er)
  have dv : 64∣2^h := pow_dvd_pow (2:ℕ) floor
  obtain ⟨u,su⟩ := dv
  have powerAt (m : ℕ) (one : 2^64 ≡ 1 [MOD m]) : 2^(2^h) ≡ 1 [MOD m] := by
    rw [su,pow_mul];simpa only [one_pow] using one.pow u
  exact ⟨low,powerAt 4294967295 (by decide +kernel),powerAt 641 (by decide +kernel)⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 900000 in
theorem deep_residues {h p e : ℕ} (floor : 6≤h) (pp : p.Prime)
    (layers : ∀j,j<e → (2^(2^h)*p^j+1).Prime) :
    (3≤e → p ≡ 1 [MOD 15]) ∧ (9≤e → p ≡ 1 [MOD 255]) ∧
    (129≤e → p ≡ 1 [MOD 65535]) ∧ (321≤e → p^5 ≡ 1 [MOD 641]) ∧
    (32769≤e → p ≡ 1 [MOD 4294967295]) := by
  obtain ⟨floorK,K1,K641⟩ := high_parameters floor
  have test (l s : ℕ) (lp : l.Prime) (form : l=2^s+1) (small : l≤65537)
      (part : l∣4294967295) (long : 2^(s-1)<e) : p=l ∨ p ≡ 1 [MOD l] := by
    rcases fermat_sieve lp form (small.trans floorK) (K1.of_dvd part) pp.pos long layers with hit|one
    · exact Or.inl ((Nat.prime_dvd_prime_iff_eq lp pp).mp hit).symm
    · exact Or.inr one
  have three (long : 2≤e) : p=3 ∨ p ≡ 1 [MOD 3] :=
    test 3 1 (by decide) (by decide) (by decide) (by decide) long
  have five (long : 3≤e) : p=5 ∨ p ≡ 1 [MOD 5] :=
    test 5 2 (by decide) (by decide) (by decide) (by decide) long
  have kill (l : ℕ) (bad : l%3=2) (long : 2≤e) : p≠l := by
    rintro rfl
    rcases three long with eq|eq
    · rw [eq] at bad;contradiction
    · change p%3=1 at eq;omega
  have fifteen (long : 3≤e) : p ≡ 1 [MOD 15] := by
    have five' := (five long).resolve_left (kill 5 (by decide) (by omega))
    have three' := (three (by omega)).resolve_left (fun eq => (by decide : ¬3 ≡ 1 [MOD 5]) (eq ▸ five'))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 3 5)).mp ⟨three',five'⟩
  have ff (long : 9≤e) : p ≡ 1 [MOD 255] := by
    have r := (test 17 4 (by decide) (by decide) (by decide) (by decide) long).resolve_left
      (kill 17 (by decide) (by omega))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 15 17)).mp ⟨fifteen (by omega),r⟩
  have ffff (long : 129≤e) : p ≡ 1 [MOD 65535] := by
    have r := (test 257 8 (by decide) (by decide) (by decide) (by decide) long).resolve_left
      (kill 257 (by decide) (by omega))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide : Nat.Coprime 255 257)).mp ⟨ff (by omega),r⟩
  refine ⟨fifteen,ff,ffff,?_,?_⟩
  · intro long
    have q : Nat.Prime 641 := by decide +kernel
    rcases dyadic_modulus (t:=5) (s:=7) q (by decide) ((by decide : 641≤65537).trans floorK)
        K641 pp.pos long layers with div|res
    · exact (kill 641 (by decide) (by omega) ((Nat.prime_dvd_prime_iff_eq q pp).mp div).symm).elim
    · exact res
  · intro long
    have r := (test 65537 16 (by norm_num) (by decide) (by decide) (by decide) long).resolve_left
      (kill 65537 (by decide) (by omega))
    exact (Nat.modEq_and_modEq_iff_modEq_mul (by decide +kernel : Nat.Coprime 65535 65537)).mp
      ⟨ffff (by omega),r⟩

end OMA.Thirteen43Mixed
end
end

section
/- Witness form of the classification with a loss of at most three. -/
namespace OMA.Thirteen43Normalize257
open Finset Thirteen43ResidualPhases Thirteen43Odd Thirteen43Bound257

private theorem retained {V : Finset ℕ} {r : ℕ} (S : Support V) (big : 47<r) :
    Support (V.erase r) := by
  refine ⟨fun p h => S.1 p (mem_of_mem_erase h),fun p h => S.2.1 p (mem_of_mem_erase h),?_⟩
  rcases S.2.2 with h|h|h
  · exact .inl (mem_erase.mpr ⟨by omega,h⟩)
  · exact .inr (.inl (mem_erase.mpr ⟨by omega,h⟩))
  · exact .inr (.inr (mem_erase.mpr ⟨by omega,h⟩))

private theorem restored {a : ℕ} {V : Finset ℕ} (pr : ∀r∈V,permitted r)
    (bal : residual a 7 257 V) :
    (∀r∈insert 257 V,Thirteen43Component.Allowed r) ∧ Thirteen43Component.Balance a (insert 257 V) := by
  have fresh : 257∉V := fun m => (pr _ m).2 (by decide)
  constructor
  · intro r m
    rcases mem_insert.mp m with rfl|rm
    · decide +kernel
    obtain ⟨prime,off⟩ := pr r rm
    simp only [mem_insert,mem_singleton,not_or] at off
    exact ⟨prime,by tauto,by tauto,by tauto,by simp only [mem_insert,mem_singleton,not_or];tauto⟩
  · unfold Thirteen43Component.Balance
    rw [prod_insert fresh,prod_insert fresh]
    calc
      _ = 129*((2^a+1)*2^20*(∏r∈V,(r+1))) := by ring
      _ = _ := by rw [bal];ring

def EightShape (b : ℕ) : Prop := ∃p : ℕ,p.Prime ∧ b=8*p ∧ b%16=8
def PureShape (b : ℕ) (W : Finset ℕ) : Prop :=
  ∃k:ℕ,20≤k ∧ b=2^k ∧ ¬(2^b+1).Prime ∧ two_fermat_terminals b W
def MixedShape (b : ℕ) : Prop :=
  ∃h p e:ℕ,20≤h ∧ p.Prime ∧ p≠2 ∧ 0<e ∧ b=2^(2^h)*p^e ∧
    (∀j,j<e → (2^(2^h)*p^j+1).Prime ∧ (2^(2^(2^h)*p^j+1)-1).Prime) ∧
    (∀j d,0<d → j+d<e → ¬p^d≡1 [MOD 2^(2^h)*p^j+1]) ∧
    (2≤e → p%3≠2) ∧ e≤2^(2^h) ∧
        (3≤e → p≡1 [MOD 15]) ∧ (9≤e → p≡1 [MOD 255]) ∧ (129≤e → p≡1 [MOD 65535]) ∧ (321≤e → p^5≡1 [MOD 641]) ∧ (32769≤e → p≡1 [MOD 4294967295])

def Normal (a : ℕ) (original : Finset ℕ) (b : ℕ) (W : Finset ℕ) : Prop :=
  b≤a ∧ a≤b+3 ∧ 16≤b ∧ Support W ∧ residual b 7 257 W ∧
    ((Odd b ∧ b.Prime ∧ two_primitive_terminals b W) ∨
      (b=a ∧ W=original ∧ (EightShape b ∨ PureShape b W ∨ MixedShape b)))

private theorem odd_witness {a b : ℕ} {V original : Finset ℕ} (back : b≤a) (step : a≤b+1) (floor : 16≤b)
    (odd : Odd b) (support : Support V) (bal : residual b 7 257 V) : ∃n W,Normal a original n W := by
  rcases h2_odd_two_terminals floor odd support.1 bal with both|⟨floor',odd',prime,_,cut,both⟩
  · exact ⟨b,V,back,by omega,floor,support,bal,.inl ⟨odd,h2_odd floor odd support.1 bal,both⟩⟩
  · have size := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
    have big : 47<wagstaff b := by dsimp [wagstaff];omega
    exact ⟨b-2,V.erase (wagstaff b),by omega,by omega,floor',retained support big,cut,.inl ⟨odd',prime,both⟩⟩

private theorem scaled_prime_power {a K t:ℕ} {U:Finset ℕ}
    (large : 16≤K) (more : 1<t) (odd : Odd t) (shape : a=K*t)
    (pr : ∀r∈U,Thirteen43Component.Allowed r) (bal : Thirteen43Component.Balance a U) :
    ∃p e:ℕ,p.Prime ∧ p≠2 ∧ 0<e ∧ t=p^e := by
  have chain := Forest43Gap.actual_divisor_chain pr bal (shape ▸ Nat.mul_pos (by omega) (by omega))
  have comp {r s : ℕ} (rp : r.Prime) (sp : s.Prime) (rd : r∣t) (sd : s∣t) (rs : r<s) : False := by
    have kp : 0<K := by omega
    have part {x : ℕ} (xd : x∣t) (xp : x.Prime) : K*x∣a ∧ Odd (a/(K*x)) := by
      obtain ⟨v,vt⟩ := xd
      have full : a=(K*x)*v := by rw [shape,vt,mul_assoc]
      have div : a/(K*x)=v := by rw [full,Nat.mul_div_cancel_left _ (Nat.mul_pos kp xp.pos)]
      exact ⟨⟨v,full⟩,div ▸ (Nat.odd_mul.mp (vt ▸ odd)).2⟩
    obtain ⟨kr,orr⟩ := part rd rp
    obtain ⟨ks,ors⟩ := part sd sp
    have sq : 14≤K*s := (by omega : 14≤K).trans (Nat.le_mul_of_pos_right _ sp.pos)
    have d := chain (K*r) (K*s) kr ks orr ors (Nat.mul_lt_mul_of_pos_left rs kp) sq
    have rs' : r∣s := Nat.dvd_of_mul_dvd_mul_left kp d
    exact (Nat.ne_of_lt rs) ((Nat.prime_dvd_prime_iff_eq rp sp).mp rs')
  have power : IsPrimePow t := by
    by_contra no
    obtain ⟨p,mp,q,mq,ne⟩ := (Nat.not_isPrimePow_iff_nontrivial_of_two_le more).mp no
    obtain ⟨pp,dp,_⟩ := Nat.mem_primeFactors.mp mp
    obtain ⟨qp,dq,_⟩ := Nat.mem_primeFactors.mp mq
    rcases lt_or_gt_of_ne ne with lo|hi
    · exact comp pp qp dp dq lo
    · exact comp qp pp dq dp hi
  obtain ⟨p,e,pp,ep,form⟩ := (isPrimePow_nat_iff t).mp power
  have pt : p∣t := form ▸ dvd_pow_self p (by omega)
  have not2 : p≠2 := by rintro rfl;obtain ⟨v,ev⟩ := odd;omega
  exact ⟨p,e,pp,not2,ep,form.symm⟩

theorem normalize {a : ℕ} {V : Finset ℕ} (floor : 16≤a) (support : Support V) (bal : residual a 7 257 V)
    (phases : Odd a ∨ a%16=8 ∨ 1048576∣a) : ∃b W,Normal a V b W := by
  have pr := support.1
  have unchanged (sh : EightShape a ∨ PureShape a V ∨ MixedShape a) : ∃b W,Normal a V b W :=
    ⟨a,V,le_rfl,by omega,floor,support,bal,.inr ⟨rfl,rfl,sh⟩⟩
  rcases phases with odd|eight|deep
  · exact odd_witness le_rfl (by omega) floor odd support bal
  · have pp := Thirteen43PrimeOnly.h2 floor eight (fun r m => ⟨(pr r m).1,
      by rintro rfl;exact (pr _ m).2 (by decide),by rintro rfl;exact (pr _ m).2 (by decide)⟩) bal
    exact unchanged (.inl ⟨a/8,pp,by omega,eight⟩)
  obtain ⟨k,t,oddT,shape⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : a≠0)
  have k20 : 20≤k := by
    by_contra! small
    have step : 2^(k+1)∣a := (pow_dvd_pow (2:ℕ) (by omega : k+1≤20)).trans deep
    rw [pow_succ,shape] at step
    have even : 2∣t := Nat.dvd_of_mul_dvd_mul_left (pow_pos (by decide : 0<2) k) step
    obtain ⟨v,hv⟩ := oddT
    omega
  by_cases one : t=1
  · have origin : a=2^k := by simpa only [one,mul_one] using shape
    by_cases prime : (2^a+1).Prime
    · have huge : 1048576≤a := origin ▸ Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) k20
      obtain ⟨_,cut⟩ := h2_full_descent floor pr bal prime
      have big := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) floor
      have two : 2∣a := (by decide : 2∣1048576).trans deep
      exact odd_witness (by omega) (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
        (retained support (by omega)) cut
    · exact unchanged (.inr (.inl ⟨k,k20,origin,prime,composite_fermat_terminals k20 origin pr bal prime⟩))
  have more : 1<t := by obtain ⟨b,hb⟩ := oddT;omega
  obtain ⟨fields,identity⟩ := restored pr bal
  obtain ⟨_,fp,h,expo⟩ := Thirteen43Component.even_fermat fields identity (by omega) more oddT shape
  have h5 : 5≤h := by
    by_contra! no
    have up := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : h≤4)
    omega
  have h20 := Thirteen43Component.fermat_index_above_19 h5 (expo ▸ fp)
  let K := 2^(2^h)
  have Kshape : a=K*t := by dsimp [K];rw [←expo];exact shape
  have large : 16≤K := by
    dsimp only [K];rw [←expo]
    exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : 4≤k)
  obtain ⟨p,e,pp,p2,ep,tform⟩ := scaled_prime_power large more oddT Kshape fields identity
  have whole : a=K*p^e := by rw [←tform,Kshape]
  have twoK : Even K := even_two.pow_of_ne_zero (Nat.two_pow_pos h).ne'
  have eo : Even (2^h) := even_two.pow_of_ne_zero (by omega)
  have modK : K%3=1 := by
    obtain ⟨n,hn⟩ := eo
    have e2 : 2^h=2*n := by omega
    have d : K≡1 [MOD 3] := by
      dsimp [K];rw [e2,pow_mul]
      simpa only [one_pow] using (by decide : 2^2≡1 [MOD 3]).pow n
    exact d
  have sig := Thirteen43Mixed.mixed_signature fields (whole ▸ identity) large twoK modK pp p2 ep
  have congruences := Thirteen43Mixed.deep_residues (h:=h) (e:=e) (by omega) pp (fun j hj => (sig.1 j hj).1)
  exact unchanged (.inr (.inr ⟨h,p,e,h20,pp,p2,ep,whole,sig.1,sig.2.1,sig.2.2.1,sig.2.2.2,congruences⟩))

end OMA.Thirteen43Normalize257
end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  refine ⟨3,le_rfl,?_⟩
  intro a V low phases pr shifts small bal
  obtain ⟨b,W,back,loss,lb,S,eq,forms⟩ := OMA.Thirteen43Normalize257.normalize low ⟨pr,shifts,small⟩ bal phases
  exact ⟨b,W,back,loss,lb,S.1,S.2.1,S.2.2,eq,forms⟩
