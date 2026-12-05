import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1

/-! Exclusion of nontrivial odd coindices in the original 257-supplier balance. -/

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

end OMA.Thirteen43

namespace OMA.Thirteen43
open Finset

private theorem firstPrime5 : Nat.Prime 5 := by norm_num

private theorem firstPrime13 : Nat.Prime 13 := by norm_num

private theorem firstPrime2 : Nat.Prime 2 := by norm_num

private theorem firstPrime3 : Nat.Prime 3 := by norm_num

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

end Forest43Gap

/- A one-charge Graham forest cannot have mass between 129/128 and 128/127. -/
namespace Forest43Gap
open Finset
set_option maxRecDepth 8192 in

private theorem mass_mono {S T : Finset ℕ} (h : S⊆T) :
    (∏p∈S,(1+1/(p:ℚ)))≤∏p∈T,(1+1/(p:ℚ)) := by
  apply prod_le_prod_of_subset_of_one_le h
  · intro p _
    positivity
  · intro p _ _
    have hh : 0≤1/(p:ℚ) := by positivity
    linarith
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

end Thirteen43Allocation

/- The repeated-prime exponent thirteen admits no input with 43 in the dyadic seed. -/
namespace OMA.Thirteen43
open Finset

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

end Forest43Gap

/- An arithmetic divisibility chain and a congruence for the registered residual equation. -/
namespace Forest43Gap
open Finset Thirteen43Component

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

end Thirteen43SmallSource

/- Two large dyadic divisors of the same source share an ordinary prime.
The maximal prime in the intersection of their supporting sets is terminal
in each set. -/
namespace Thirteen43Component
open Finset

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

end Thirteen43Component

/- Odd exponents in the normalized 3^8·43 equation have at most one
large prime factor, exclusively to the first or second power. -/
namespace Thirteen43Component
open Finset

end Thirteen43Component

/- The normalized residual enforces a prime exponent on its entire odd branch.
A large even exponent with a nontrivial odd cofactor forces a Fermat prime
and the corresponding Mersenne prime one level later. -/
namespace Thirteen43Component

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

/- The thirteen inherited residues used in the phase proof are already
impossible from the bare normalized balance. Each displayed prime is a
checked divisor of the seed or the next shifted factor. -/
namespace Thirteen43Component
open Finset

end Thirteen43Component

/- The odd and deeply even exponent constraints for the primitive
3^8·43 product, with the necessary small residues discharged internally. -/
namespace Thirteen43Component
open Finset

end Thirteen43Component
end

section
/- Quantitative estimates for a pure complementary forest with a blocked first doubling. -/
namespace OMA.Thirteen43FermatTail
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

abbrev mass (S : Finset ℕ) : ℚ := ∏p∈S,(1+1/(p:ℚ))

def B (q : ℕ) : ℚ := ((q:ℚ)+1)/(q-1)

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

/-- Distinct odd Mersenne exponents force quadrupling of successive root heights. -/
theorem fourth_tail : ∀n:ℕ,∀(S:Finset ℕ)(a:ℕ),S.card=n → 4≤a → (∀p∈S,a≤p) →
    (∀p∈S,∀q∈S,p<q → 4*p+3≤q) → (∏p∈S,B p)≤(3*(a:ℚ)+3)/(3*(a:ℚ)-5) := by
  intro n
  induction n with
  | zero =>
    intro S a sz low _ _
    have four : (4:ℚ)≤a := by exact_mod_cast low
    rw [card_eq_zero.mp sz,prod_empty,le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro S a sz low large gap
    have ne : S.Nonempty := card_pos.mp (by omega)
    let p := S.min' ne
    have pm : p∈S := min'_mem _ _
    have leq : a≤p := large p pm
    have next := ih (S.erase p) (4*p+3) (by rw [card_erase_of_mem pm,sz];rfl) (by omega)
      (fun q m=>gap p pm q (mem_of_mem_erase m) (lt_of_le_of_ne (min'_le S q (mem_of_mem_erase m)) (ne_of_mem_erase m).symm))
      (fun x m y w=>gap x (mem_of_mem_erase m) y (mem_of_mem_erase w))
    have ar : (4:ℚ)≤a := by exact_mod_cast low
    have pq : (a:ℚ)≤p := by exact_mod_cast leq
    have bp : 0≤B p := div_nonneg (by linarith) (by linarith)
    rw [←mul_prod_erase S B pm]
    calc
      _ ≤ B p*((3*((4*p+3:ℕ):ℚ)+3)/(3*((4*p+3:ℕ):ℚ)-5)) := mul_le_mul_of_nonneg_left next bp
      _ ≤ (3*(p:ℚ)+3)/(3*(p:ℚ)-5) := by
        unfold B
        push_cast
        rw [div_mul_div_comm,div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith
      _ ≤ _ := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

def reduced (M p : ℕ) : ℚ := if p=M then B p-3/(4*(p:ℚ)) else B p

private theorem reduced_le (M p : ℕ) : reduced M p≤B p := by
  unfold reduced
  split
  · exact sub_le_self _ (by positivity)
  · rfl

theorem reduced_stop {M p : ℕ} (pp : 2≤p) : 1+1/(p:ℚ)≤reduced M p := by
  have left := stop_room pp
  have pos : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
  have sub : (3:ℚ)/(4*p)≤1/p := by rw [div_le_div_iff₀ (by positivity) pos];linarith
  unfold reduced
  split
  · linarith
  · exact one_add_le_B pp

theorem reduced_edge {M p q : ℕ} (pp : p.Prime) (p2 : p≠2) (pc : p%3=1)
    (qp : q.Prime) (q2 : q≠2) (qc : q%3=1) (dv : q∣p+1) (blocked : q=M → p+1≠2*q) :
    (1+1/(q:ℚ))*reduced M p≤reduced M q := by
  have upper := mul_le_mul_of_nonneg_left (reduced_le M p) (by positivity : (0:ℚ)≤1+1/q)
  by_cases same : q=M
  · have high : 8*q≤p+1 := by
      rcases heights pp p2 pc qp q2 qc dv with e|e|e
      · exact (blocked same e).elim
      · omega
      · omega
    have save := height_room qp.two_le pp.two_le (by decide : 2≤8) high
    have qr : (0:ℚ)<q := by exact_mod_cast qp.pos
    have id : ((8:ℚ)-2)/(8*q)=3/(4*q) := by field_simp;ring
    change (1+1/(q:ℚ))*B p+((8:ℚ)-2)/(8*q)≤B q at save
    rw [id] at save
    rw [show reduced M q=B q-3/(4*(q:ℚ)) from if_pos same]
    linarith only [upper,save]
  · rw [show reduced M q=B q from if_neg same]
    exact upper.trans (B_step qp.two_le (two_mul_le qp q2 pp p2 dv))

/-- The full finite root bound lies strictly below the exact mass as soon
as both integer scales reach 1024. -/
theorem compare {T Z : ℚ} (ht : 1024≤T) (hz : 1024≤Z) :
    (2*T/(2*T-2)-3/(4*(2*T-1)))*(3*T/(3*T-1)) < Z*(T+1)/(Z*T+1) := by
  have qt : 0<T := by linarith
  have qz : 0<Z := by linarith
  have d1 : 0<2*T-2 := by linarith
  have d2 : 0<4*(2*T-1) := by linarith
  have d3 : 0<3*T-1 := by linarith
  rw [div_sub_div _ _ d1.ne' d2.ne',div_mul_div_comm]
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  apply sub_pos.mp
  obtain ⟨x,hx,rfl⟩ := exists_nonneg_add_of_le ht
  obtain ⟨y,hy,rfl⟩ := exists_nonneg_add_of_le hz
  ring_nf
  positivity

end OMA.Thirteen43FermatTail
end

section
/- A blocked first doubling excludes the whole pure complementary forest,
with no assumption on the number of terminal primes or on branching. -/
namespace OMA.Thirteen43FermatTail
open Finset

theorem no_blocked_forest {t : ℕ} {Z : ℚ} {S : Finset ℕ} (ht : 16≤t) (ev : Even t)
    (residue : (2^t)%11=9) (far : 1024≤Z)
    (pr : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3)
    (child : ∀c,c.Prime → c≠2 → c≠3 → ∀p∈S,c∣p+1 → c∈S)
    (unique : ∀c,c.Prime → c≠2 → c≠3 → ∀p∈S,∀q∈S,c∣p+1 → c∣q+1 → p=q)
    (no3 : ∀p∈S,¬3∣p+1) (bulk : (Z*(2:ℚ)^t+1)*mass S=Z*(2^t+1)) : False := by
  classical
  let T : ℕ := 2^t
  let M : ℕ := 2^(t+1)-1
  have tl : 1024≤T := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 10≤t)
  have tz : (1024:ℚ)≤T := by exact_mod_cast tl
  have cast : (2:ℚ)^t=(T:ℚ) := by dsimp only [T];norm_cast
  have mf : M=2*T-1 := by dsimp only [M,T];rw [pow_succ']
  have zpos : 0<Z := by linarith
  have tp : (0:ℚ)<T := by linarith
  have num : 0<Z*T+1 := by positivity
  rw [cast] at bulk
  have upper : mass S<1+1/(T:ℚ) := by
    apply (mul_lt_mul_iff_right₀ num).mp
    rw [bulk]
    field_simp
    nlinarith
  have floor (p : ℕ) (pm : p∈S) : T<p := by
    by_contra! le
    have lo := (Thirteen43SmallSource.mass_mono (singleton_subset_iff.mpr pm)).trans_lt upper
    simp only [Thirteen43SmallSource.mass,prod_singleton] at lo
    have pp : (0:ℚ)<p := by exact_mod_cast (pr p pm).1.pos
    have rev := one_div_le_one_div_of_le pp (show (p:ℚ)≤T by exact_mod_cast le)
    linarith
  have m0 : M∈S := by
    have start := Thirteen43SmallSource.leaf_pair ht (by linarith : 4≤Z) pr child unique no3 (cast ▸ bulk)
    exact start.resolve_right (fun h=>Thirteen43SmallSource.no_even_mersenne (ev.add (by decide : Even 2)) (by omega) (pr _ h).1)
  have edge (p : ℕ) (pm : p∈S) (q : ℕ) (qm : q∈S) (dvd : q∣p+1) :
      (1+1/(q:ℚ))*reduced M p≤reduced M q := by
    apply reduced_edge (pr p pm).1 (pr p pm).2.1 (one_mod_three pr no3 pm) (pr _ qm).1 (pr _ qm).2.1 (one_mod_three pr no3 qm) dvd
    rintro rfl twice
    change T%11=9 at residue
    have d : 11∣p := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (pr p pm).1).mp d
    have pl := floor p pm
    omega
  obtain ⟨R,rs,form,origin,cap⟩ := root_function pr child unique no3 (reduced M) (fun p pm=>reduced_stop (pr p pm).1.two_le) edge
  have mm : M∈R := origin (t+1) m0
  let L := R.erase M
  have sub : L⊆R := erase_subset _ _
  have odd_exp (p : ℕ) (pm : p∈R) {i : ℕ} (eq : p+1=2^i) : Odd i := by
    have pv := floor p (rs pm)
    have i1 : i≠1 := by rintro rfl;norm_num at eq;omega
    have mp : (2^i-1).Prime := by rw [←eq,Nat.add_sub_cancel];exact (pr p (rs pm)).1
    have ip := (Nat.prime_of_pow_sub_one_prime i1 mp).2
    apply ip.odd_of_ne_two
    rintro rfl
    norm_num at eq
    omega
  have first (p : ℕ) (pm : p∈L) : 8*T-1≤p := by
    obtain ⟨i,eq⟩ := form p (sub pm)
    have iv := odd_exp p (sub pm) eq
    have it : t< i := by
      by_contra! le
      have no := Nat.pow_le_pow_right (by decide : 0<2) le
      have pl := floor p (rs (sub pm))
      change 2^i≤T at no
      omega
    have ne : i≠t+1 := by
      rintro rfl
      apply (mem_erase.mp pm).1
      change p=2^(t+1)-1
      omega
    have min : t+3≤ i := by obtain ⟨j,jv⟩ := iv;obtain ⟨v,vv⟩ := ev;omega
    have lb := Nat.pow_le_pow_right (by decide : 0<2) min
    rw [pow_add,show (2:ℕ)^3=8 by decide] at lb
    change T*8≤2^i at lb
    omega
  have gap (p : ℕ) (pm : p∈L) (q : ℕ) (qm : q∈L) (less : p<q) : 4*p+3≤q := by
    obtain ⟨i,eq⟩ := form p (sub pm)
    obtain ⟨j,eq'⟩ := form q (sub qm)
    have ij : i<j := by
      by_contra! le
      have no := Nat.pow_le_pow_right (by decide : 0<2) le
      omega
    obtain ⟨v,vv⟩ := odd_exp p (sub pm) eq
    obtain ⟨w,ww⟩ := odd_exp q (sub qm) eq'
    have no := Nat.pow_le_pow_right (by decide : 0<2) (show i+2≤j by omega)
    rw [pow_add,show (2:ℕ)^2=4 by decide,←eq,←eq'] at no
    omega
  have tail := fourth_tail L.card L (8*T-1) rfl (by omega) first gap
  have target : (∏p∈L,B p)≤3*(T:ℚ)/(3*T-1) := by
    have castMin : ((8*T-1:ℕ):ℚ)=8*(T:ℚ)-1 := by rw [Nat.cast_sub (by omega)];push_cast;ring
    rw [castMin] at tail
    convert tail using 1
    apply (div_eq_div_iff (by linarith) (by linarith)).mpr
    ring
  have prod : (∏p∈L,reduced M p) = ∏p∈L,B p := prod_congr rfl (fun p m=>if_neg (mem_erase.mp m).1)
  rw [←mul_prod_erase R (reduced M) mm] at cap
  change mass S≤reduced M M*(∏p∈L,reduced M p) at cap
  rw [prod] at cap
  have pos : 0≤reduced M M := by
    have v := reduced_stop (M:=M) (by omega : 2≤M)
    have w : (0:ℚ)≤1/M := by positivity
    linarith
  have cm : (M:ℚ)=2*(T:ℚ)-1 := by rw [mf,Nat.cast_sub (by omega)];push_cast;ring
  have val : reduced M M=2*(T:ℚ)/(2*T-2)-3/(4*(2*T-1)) := by
    rw [reduced,if_pos rfl,B,cm]
    ring
  have all := cap.trans (mul_le_mul_of_nonneg_left target pos)
  rw [val] at all
  have exactM : mass S=Z*(T+1)/(Z*T+1) := (eq_div_iff num.ne').mpr (by simpa only [mul_comm (mass S)] using bulk)
  exact ((all.trans_lt (compare tz far)).ne) exactM

end OMA.Thirteen43FermatTail
end

section
/- Every binary valuation at least four in the original 43 equation
has trivial odd coindex. -/
namespace OMA.Thirteen43FermatTail
open Finset

private theorem power_class {k : ℕ} (kl : 4≤k) (form : ∃h:ℕ,k=2^h) :
    (2^(2^k))%11=9 := by
  obtain ⟨h,kh⟩ := form
  have h2 : 2≤h := by
    by_contra! small
    have up := Nat.pow_le_pow_right (by decide : 0<2) (show h≤1 by omega)
    omega
  obtain ⟨j,kj⟩ := (show 4∣k from kh ▸ pow_dvd_pow 2 h2)
  have jp : 0<j := by omega
  have cycle (m : ℕ) : 16^(m+1)≡6 [MOD 10] := by
    induction m with
    | zero => decide
    | succ m ih =>
      rw [pow_succ]
      exact (ih.mul_right 16).trans (by decide : 6*16≡6 [MOD 10])
  have kr : 2^k ≡ 6 [MOD 10] := by
    rw [kj,pow_mul]
    have jj : j=j-1+1 := by omega
    exact jj ▸ cycle (j-1)
  let u := 2^k
  have res : u%10=6 := kr
  have eq : u=10*(u/10)+6 := by omega
  change (2^u)%11=9
  calc
    (2^u)%11 = (2^(10*(u/10)+6))%11 := congrArg (fun n:ℕ=>(2^n)%11) eq
    _ = 9 := by
      rw [pow_add,pow_mul]
      exact (((by decide : 2^10≡1 [MOD 11]).pow (u/10)).mul_right (2^6)).trans (show 1^(u/10)*2^6 ≡ 9 [MOD 11] by simp only [one_pow,one_mul]; decide)

/-- The hypothesis on the 2-adic valuation is precisely the entry point
of the existing Fermat-index theorem. The odd coindex is otherwise unrestricted. -/
theorem no_deep_mixed {a k t : ℕ} {U : Finset ℕ} (kl : 4≤k) (more : 1<t) (ot : Odd t)
    (shape : a=2^k*t) (pr : ∀p∈U,Thirteen43Component.Allowed p) (bal : Thirteen43Component.Balance a U) : False := by
  obtain ⟨_,_,form⟩ := Thirteen43Component.even_fermat pr bal kl more ot shape
  let u := 2^k
  have low : 16≤u := Nat.pow_le_pow_right (by decide : 0<2) kl
  have evenU : Even u := even_two.pow_of_ne_zero (by omega : k≠0)
  have enough := Nat.mul_le_mul_left u (show 2≤t by omega)
  have room : u+10≤a := by rw [shape];change u+10≤u*t;omega
  have dvd : 2^u+1∣2^a+1 := by rw [shape,pow_mul];simpa only [u,one_pow] using ot.nat_add_dvd_pow_add_pow (2^u) 1
  obtain ⟨D,sp⟩ := dvd
  obtain ⟨B,_,_,_,_,_,tail⟩ := Thirteen43Component.actual (by omega : 14≤u) (by omega : u<a) sp.symm pr bal
  let S := Thirteen43Component.augmented U\B
  have ok : ∀p∈S,p.Prime ∧ p≠2 ∧ p≠3 := fun p m=>Thirteen43Component.valid_universe pr p (mem_sdiff.mp m).1
  have pure : D*(∏p∈S,(p+1))=2^(a-u)*3^0*(∏p∈S,p) := by simpa only [pow_zero,mul_one] using tail
  have law {c : ℕ} (cp : c.Prime) (c2 : c≠2) (c3 : c≠3) :=
    ThirteenEleven.forest_facts (fun p m=>(ok p m).1) pure cp c2 c3
  have no3 (p : ℕ) (m : p∈S) : ¬3∣p+1 := by
    have v := ThirteenEleven.pool_valuation (fun p m=>(ok p m).1) pure 3
    have miss : 3∉S := fun mem=>(ok 3 mem).2.2 rfl
    simp only [show ¬(3:ℕ)=2 by decide,if_false,if_true,miss,add_zero] at v
    have van := (Nat.add_eq_zero_iff.mp v).2
    have me := Finset.single_le_sum (f:=fun p:ℕ=>(p+1).factorization 3) (fun _ _=>Nat.zero_le _) m
    intro d
    have cost : 0<(p+1).factorization 3 := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero _) d
    omega
  let Z : ℚ := 2^(a-u)
  have far : 1024≤Z := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 10≤a-u by omega)
  have metric := ThirteenPhase.scalar (fun p m=>(ok p m).1.pos) tail
  push_cast at metric
  change (D:ℚ)*mass S=Z at metric
  have src : (2:ℚ)^a+1=(2^u+1)*(D:ℚ) := by exact_mod_cast sp
  have scale : Z*(2:ℚ)^u=2^a := by dsimp only [Z];rw [←pow_add,show a-u+u=a by omega]
  have physical : (Z*(2:ℚ)^u+1)*mass S=Z*(2^u+1) := by rw [scale,src,mul_assoc,metric,mul_comm]
  exact no_blocked_forest low evenU (power_class kl form) far ok
    (fun _ cp c2 c3=>(law cp c2 c3).1) (fun _ cp c2 c3=>(law cp c2 c3).2.1) no3 physical

end OMA.Thirteen43FermatTail
end

namespace OMA.FermatH4Restore
open Finset

theorem restored {a : ℕ} {V : Finset ℕ} (pr : ∀r∈V,r.Prime ∧ r∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ))
    (bal : (2^a+1)*2^20*(∏r∈V,(r+1))=2^(a+1)*(3^7*257)*(∏r∈V,r)) :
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

end OMA.FermatH4Restore

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1_H4_R1.H1 := by
  refine ⟨1,by decide,?_⟩
  intro a k t W high odd shape pr bal
  by_contra! more
  obtain ⟨allowed,eq⟩ := OMA.FermatH4Restore.restored pr bal
  exact OMA.Thirteen43FermatTail.no_deep_mixed high more odd shape allowed eq
