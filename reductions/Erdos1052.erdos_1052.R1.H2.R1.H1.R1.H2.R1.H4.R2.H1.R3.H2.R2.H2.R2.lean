import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2

/-!
# A bounded search for the first repeated-prime contribution or ordinary branching point

Credit: @ryouiki. The two blocks of eight explicit successors, the identity
`F(k) + 255 = 65536 F(k−2)`, and the obstruction at 97 are due to @tctx.
See `research/erdos1052/EarlyOrdinaryBranch.md` and `PrimeIndexEightVertexChart.lean`
in `tctx/left-to-solve-public-proofs`, revision f8d30cd86e897eccfe155763f52c7d83dd94469c.
The ordinary-prime supply facts are due to @adammcarter. See also the prime-factor
order argument for the other source in Weight257ResidueTransfer607.lean by
@RGerhardt-Pressmind. The exponent restrictions
use the residue argument from @AlfredMelson (PR 49724). The multiplier 71 uses the
witness in @RGerhardt-Pressmind's `Weight257Companion991.lean`. The multiplier
73 and 79 cases were also proved by @proxical (PR 72925).

For each prime index l greater than 257, select an actual prime divisor r of both n
and F(l) whose order modulo 257 is a multiple of the order of l. When l is a
quadratic nonresidue modulo 257 this r has full order 256. The proof also checks
seventeen primes that cannot divide a successor in either block, at any odd index.

The two residual bounds concern indices for which a successor from the blocks is
divisible by 257, and the remaining indices where an ordinary split occurs. In
the first case l lies in fifteen residue classes modulo 257. In the second case
the two ordinary divisors occur together at the source or at a particular successor.
-/

namespace OMA.Z257Quotient

lemma odd_power_expansion (k : ℕ) :
    ∃ t : ℕ, 256 ^ (2 * k + 1) + 1 = 257 * (2 * k + 1 + 257 * t) := by
  induction k with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨65536 * t + 510 * k + 254, ?_⟩
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add,
      show (256 : ℕ) ^ 2 = 65536 by decide]
    omega

theorem index_congruence {l : ℕ} (hl : Odd l) :
    (256 ^ l + 1) / 257 % 257 = l % 257 := by
  obtain ⟨k, rfl⟩ := hl
  obtain ⟨t, ht⟩ := odd_power_expansion k
  rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 257)]
  simp [Nat.add_mod]

theorem quotient_exact {l : ℕ} (hl : Odd l) :
    257 * ((256 ^ l + 1) / 257) = 256 ^ l + 1 := by
  obtain ⟨k, rfl⟩ := hl
  obtain ⟨t, ht⟩ := odd_power_expansion k
  rw [ht, Nat.mul_div_cancel_left _ (by decide : 0 < 257)]

end OMA.Z257Quotient
namespace OMA.Z257IndexSlide

theorem quotient_slide {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    (256^k+1)/257 + 255 = 65536 * ((256^(k-2)+1)/257) := by
  have hprev : Odd (k-2) := by
    obtain ⟨j, hj⟩ := hk
    exact ⟨j-1, by omega⟩
  have exact_div {v : ℕ} (hv : Odd v) : (256^v+1)/257 * 257 = 256^v+1 :=
    Nat.div_mul_cancel (by simpa using hv.nat_add_dvd_pow_add_pow 256 1)
  have hcurr := exact_div hk
  have hbefore := exact_div hprev
  have hpow : 256^k = 256^(k-2)*65536 := by
    calc (256:ℕ)^k = 256^((k-2)+2) := by congr 1; omega
         _ = _ := by rw [pow_add]; norm_num
  omega

private theorem dyadic_divisor {k j : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hj : j ≤ 8) :
    2^j ∣ (256^k+1)/257-1 := by
  have h := quotient_slide hk hk3
  have h256 : 256 ∣ (256^k+1)/257-1 := by omega
  exact (pow_dvd_pow 2 hj).trans h256

theorem q_index {k j : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hj : j ≤ 8) :
    2^j * ((1+(((256^k+1)/257)-1)/2^j)-1) = ((256^k+1)/257)-1 := by
  simp only [Nat.add_sub_cancel_left]
  rw [Nat.mul_comm, Nat.div_mul_cancel (dyadic_divisor hk hk3 hj)]

/-- Each of the first eight successor halves is exact, beginning at the
quotient. This includes the seven edges leading to the shifted source. -/
theorem half_step {k j : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hj : j < 8) :
    (1+(((256^k+1)/257)-1)/2^j) + 1 =
      2*(1+(((256^k+1)/257)-1)/2^(j+1)) := by
  obtain ⟨t, ht⟩ := dyadic_divisor hk hk3 (show j+1 ≤ 8 by omega)
  have hdiv : 2^(j+1)*t / 2^j = 2*t := by
    rw [pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  rw [ht, hdiv, Nat.mul_div_cancel_left _ (by positivity)]
  omega

private theorem half_large_odd_aux {k j : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) (hj : j ≤ 7) :
    1 < 1+(((256^k+1)/257)-1)/2^j ∧ Odd (1+(((256^k+1)/257)-1)/2^j) := by
  have slide_large {f g : ℕ} (h : f+255 = 65536*g) : 1 < f := by omega
  have hgt := slide_large (quotient_slide hk hk3)
  obtain ⟨t, ht⟩ := dyadic_divisor hk hk3 (show j+1 ≤ 8 by omega)
  have htpos : 0 < t := by
    by_contra! hz
    rw [Nat.eq_zero_of_le_zero hz, Nat.mul_zero] at ht
    omega
  rw [ht, pow_succ, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by positivity)]
  exact ⟨by omega, t, by omega⟩

theorem quotient_large_odd {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    1 < (256^k+1)/257 ∧ Odd ((256^k+1)/257) := by
  obtain ⟨hgt, hodd⟩ := half_large_odd_aux (j := 0) hk hk3 (by decide)
  simp only [pow_zero, Nat.div_one] at hgt hodd
  have heq : 1+(((256^k+1)/257)-1) = (256^k+1)/257 := by omega
  exact heq ▸ ⟨hgt, hodd⟩

theorem half_large_odd {k j : ℕ} (hk : Odd k) (hk5 : 5 ≤ k) (hj : j ≤ 7) :
    1 < 1+(((256^k+1)/257)-1)/2^j ∧ Odd (1+(((256^k+1)/257)-1)/2^j) :=
  half_large_odd_aux hk (by omega) hj

/-- At level seven the successor is a power of two times the quotient
with exponent lowered by two. -/
theorem seven_half_steps {k : ℕ} (hk : Odd k) (hk3 : 3 ≤ k) :
    (1+(((256^k+1)/257)-1)/2^7) + 1 = 512*((256^(k-2)+1)/257) := by
  have divide {f g : ℕ} (h : f+255 = 65536*g) :
      1 + (f-1)/128 + 1 = 512*g := by omega
  exact divide (quotient_slide hk hk3)

theorem divisor_97 {k : ℕ} (hk : k%6 = 3) : 97 ∣ (256^k+1)/257 := by
  let t := 2*(k/6)+1
  have ht : Odd t := ⟨k/6, rfl⟩
  have he : k=3*t := by dsimp [t]; omega
  have hkodd : Odd k := ⟨3*(k/6)+1, by omega⟩
  have h97 : 97 ∣ 256^k+1 := by
    rw [he, pow_mul]
    have hfirst : 97 ∣ (256:ℕ)^3+1 := by decide
    exact hfirst.trans (by simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (256^3) 1)
  have heq : (256^k+1)/257 * 257 = 256^k+1 :=
    Nat.div_mul_cancel (by simpa using hkodd.nat_add_dvd_pow_add_pow 256 1)
  rw [←heq] at h97
  exact ((show Nat.Prime 97 by norm_num).dvd_mul.mp h97).resolve_right (by decide)

theorem seventh_successor_97 {k : ℕ} (hk : k%6 = 5) :
    97 ∣ (1+(((256^k+1)/257)-1)/2^7) + 1 := by
  have hodd : Odd k := ⟨3*(k/6)+2, by omega⟩
  rw [seven_half_steps hodd (by omega)]
  exact dvd_mul_of_dvd_right (divisor_97 (by omega : (k-2)%6=3)) _

end OMA.Z257IndexSlide

namespace OMA.Z257LocalStep

theorem prime_ordinary_source {P : Finset ℕ} {m : ℕ}
    (hclose : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → q ∣ m → q ∈ P)
    (hsquare : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ¬ q*q ∣ m)
    (hm : 1 < m) (hodd : Odd m) (h257 : ¬ 257 ∣ m)
    (hsingle : ∀ x ∈ P, ∀ y ∈ P, x ∣ m → y ∣ m → x = y) : m.Prime ∧ m ∈ P := by
  have ordinary {q : ℕ} (hq : q.Prime) (hqm : q ∣ m) : q ≠ 2 ∧ q ≠ 257 ∧ q ∈ P := by
    have h2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqm)
    have hz : q ≠ 257 := fun h => h257 (h ▸ hqm)
    exact ⟨h2,hz,hclose q hq h2 hz hqm⟩
  obtain ⟨c,hc,hcm⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
  obtain ⟨hc2,hc257,hcP⟩ := ordinary hc hcm
  obtain ⟨t,ht⟩ := hcm
  have ht1 : t=1 := by
    by_contra hne
    obtain ⟨d,hd,hdt⟩ := Nat.exists_prime_and_dvd hne
    have hdm : d ∣ m := by rw [ht]; exact dvd_mul_of_dvd_right hdt _
    have hcm' : c ∣ m := by rw [ht]; exact dvd_mul_right c _
    have heq := hsingle d (ordinary hd hdm).2.2 c hcP hdm hcm'
    subst d
    have hcc : c*c ∣ m := by rw [ht]; exact Nat.mul_dvd_mul_left c hdt
    exact hsquare c hc hc2 hc257 hcc
  simpa [ht,ht1] using And.intro hc hcP

theorem prime_odd_part {P : Finset ℕ} {p m j : ℕ}
    (hclose : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ x ∈ P, q ∣ x+1 → q ∈ P)
    (hsquare : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ x ∈ P, ¬ q*q ∣ x+1)
    (hp : p ∈ P) (hfactor : p + 1 = 2 ^ j * m) (hm : 1 < m) (hodd : Odd m)
    (h257 : ¬ 257 ∣ m)
    (hsingle : ∀ x ∈ P, ∀ y ∈ P, x ∣ p+1 → y ∣ p+1 → x=y) : m.Prime ∧ m ∈ P := by
  have hmp : m ∣ p+1 := by rw [hfactor]; exact dvd_mul_left m _
  exact prime_ordinary_source
    (fun q hq h2 hz hd => hclose q hq h2 hz p hp (hd.trans hmp))
    (fun q hq h2 hz hd => hsquare q hq h2 hz p hp (hd.trans hmp))
    hm hodd h257
    (fun x hx y hy hdx hdy => hsingle x hx y hy (hdx.trans hmp) (hdy.trans hmp))

theorem not97 {P : Finset ℕ}
    (hsquare : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ x ∈ P, ¬ q*q ∣ x+1) :
    97 ∉ P := fun h => hsquare 7 (by decide) (by decide) (by decide) 97 h (by decide)

end OMA.Z257LocalStep


namespace OMA.Z257ChargeResidues

/-- A successor divisible by 257 fixes the root index modulo 257. -/
theorem charged_index {k j q : ℕ} (hk : Odd k)
    (hnode : 2 ^ j * (q - 1) = (256 ^ k + 1) / 257 - 1)
    (hcharge : 257 ∣ q + 1) : (k + 2 ^ (j + 1)) % 257 = 1 := by
  let F := (256 ^ k + 1) / 257
  have hres : F % 257 = k % 257 := OMA.Z257Quotient.index_congruence hk
  have hexact : 257 * F = 256 ^ k + 1 := OMA.Z257Quotient.quotient_exact hk
  change 2 ^ j * (q - 1) = F - 1 at hnode
  obtain ⟨t, ht⟩ := hcharge
  have hq : q - 1 + 2 = q + 1 := by omega
  have hFpos : 0 < F := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero] at hexact
    simp at hexact
  have hF : F = 2 ^ j * (q - 1) + 1 := by rw [hnode, Nat.sub_add_cancel hFpos]
  have hsum : F + 2 ^ j * 2 = 257 * (2 ^ j * t) + 1 := calc
    F + 2 ^ j * 2 = 2 ^ j * (q - 1) + 1 + 2 ^ j * 2 := by rw [hF]
    _ = 2 ^ j * (q - 1 + 2) + 1 := by ring
    _ = 257 * (2 ^ j * t) + 1 := by rw [hq, ht]; ring
  calc
    (k + 2 ^ (j + 1)) % 257 = (F + 2 ^ j * 2) % 257 := by
      rw [pow_succ, Nat.add_mod k, ← hres, ← Nat.add_mod]
    _ = 1 := by rw [hsum]; simp

/-- The two initial quotients together allow only these 15 residues
for a 257-divisible successor at depths zero through seven. -/
theorem charged_residue {l k j q : ℕ} (hk : Odd k) (hj : j < 8)
    (hindex : l = k ∨ l = k + 2)
    (hnode : 2 ^ j * (q - 1) = (256 ^ k + 1) / 257 - 1)
    (hcharge : 257 ∣ q + 1) :
    l % 257 ∈ ([1,2,4,130,132,194,196,226,228,242,244,250,252,254,256] : List ℕ) := by
  let residues : List ℕ := [1,2,4,130,132,194,196,226,228,242,244,250,252,254,256]
  have table : ∀ u : Fin 8, ∀ t : Fin 257, (t.val + 2 ^ (u.val + 1)) % 257 = 1 →
      t.val ∈ residues ∧ (t.val + 2) % 257 ∈ residues := by decide +kernel
  have h := charged_index hk hnode hcharge
  have red : (k % 257 + 2 ^ (j + 1)) % 257 = 1 := by simpa using h
  obtain ⟨h₀, h₂⟩ := table ⟨j, hj⟩ ⟨k % 257, Nat.mod_lt _ (by decide)⟩ red
  rcases hindex with rfl | rfl
  · exact h₀
  · change (k + 2) % 257 ∈ residues
    simpa using h₂

end OMA.Z257ChargeResidues

namespace OMA.Z257BoundSetup

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one prime_dvd_prime_pow exists_quot_mod)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

set_option maxRecDepth 2048 in
theorem index_source {a l : ℕ} (ha : a % 16 = 8) (hl : l.Prime) (hd : l ∣ a / 8) :
    (256 ^ l + 1) / 257 ∣ 2 ^ a + 1 ∧ (l ≠ 257 → ¬257 ∣ (256 ^ l + 1) / 257) := by
  have hm : Odd (a / 8) := ⟨a / 16, by omega⟩
  obtain ⟨k, hk⟩ := hd
  rw [hk] at hm
  obtain ⟨hol, hok⟩ := Nat.odd_mul.mp hm
  obtain ⟨Q, hQ, hmod⟩ := exists_quot_mod (z := 256) hol
  have hdiv : (256 ^ l + 1) / 257 = Q := by
    rw [Nat.add_comm (256 ^ l) 1, hQ]
    exact Nat.mul_div_cancel_left _ (by decide : 0 < 257)
  rw [hdiv]
  constructor
  · have ha' : a = 8 * (l * k) := by omega
    have hpow : (2 : ℕ) ^ a = (256 ^ l) ^ k := by rw [ha', pow_mul, pow_mul]; rfl
    have hlayer : 256 ^ l + 1 ∣ (256 ^ l) ^ k + 1 := by
      simpa only [one_pow] using hok.nat_add_dvd_pow_add_pow (256 ^ l) 1
    have hQd : Q ∣ 256 ^ l + 1 := by rw [Nat.add_comm (256 ^ l) 1, hQ]; exact dvd_mul_left _ _
    rw [hpow]
    exact hQd.trans hlayer
  · intro hne hdQ
    have hQl : 257 ∣ l := Nat.dvd_of_mod_eq_zero (hmod.symm.trans (Nat.mod_eq_zero_of_dvd hdQ))
    exact hne ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 257) hl).mp hQl).symm

set_option maxRecDepth 2048 in
theorem supply {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257) (ha : padicValNat 2 n % 16 = 8) :
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
    let a := padicValNat 2 n
    (∀ p, p ∈ P ↔ p.Prime ∧ p ∣ n ∧ p ≠ 2 ∧ p ≠ 257) ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, c ∣ p+1 → c ∈ P) ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ¬c^2 ∣ p+1) ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 2^a+1 → c ∈ P) ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 257 → ¬c^2 ∣ 2^a+1) ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 257 → ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q) ∧
    (∀ c, c.Prime → c ≠ 2 → c ≠ 257 → c ∣ 2^a+1 → ∀ p ∈ P, ¬c ∣ p+1) ∧
    Odd (a / 8) ∧
    ∀ l, l.Prime → l ∣ a / 8 → (256 ^ l + 1) / 257 ∣ 2 ^ a + 1 ∧
      (l ≠ 257 → ¬257 ∣ (256 ^ l + 1) / 257) := by
  dsimp only
  have h257 : Nat.Prime 257 := by decide
  obtain ⟨hd257, hs⟩ := simple_of_unique_repeated hn.2.ne' only
  have hpf := Nat.mem_primeFactors.mpr ⟨h257, hd257, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn hpf (by decide : (257 : ℕ) ≠ 2) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨closure, root, unique, disjoint, rootSq, sq, _, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 257) h257) E
  have out {c : ℕ} (hc : c ≠ 257) : c ∉ ({257} : Finset ℕ) := fun h => hc (Finset.mem_singleton.mp h)
  refine ⟨?_, fun c hc h2 hz => closure c hc h2 (out hz), ?_,
    fun c hc h2 hz => root c hc h2 (out hz), ?_, fun c hc h2 hz => unique c hc h2 (out hz),
    fun c hc h2 hz => disjoint c hc h2 (out hz), ⟨padicValNat 2 n / 16, by omega⟩,
    fun _ hl hd => index_source ha hl hd⟩
  · intro p
    simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨h2, hp, hd, -⟩, hz⟩
      exact ⟨hp, hd, h2, hz⟩
    · rintro ⟨hp, hd, h2, hz⟩
      exact ⟨⟨h2, hp, hd, hn.2.ne'⟩, hz⟩
  · intro c hc h2 hz p hp
    simpa only [pow_two] using sq c hc h2 (out hz) p hp
  · intro c hc h2 hz
    simpa only [pow_two] using rootSq c hc h2 (out hz)

end OMA.Z257BoundSetup

namespace OMA.Z257LocalDichotomy

theorem nearby_split (F : ℕ → ℕ) (Q : ℕ → ℕ → ℕ)
    (fLaw : ∀ k, F k = (256^k+1)/257) (qLaw : ∀ k j, Q k j = 1+(F k-1)/2^j)
    {ℓ : ℕ} {P : Finset ℕ} (hl : ℓ.Prime) (hlarge : 257 < ℓ) (h257 : ¬257 ∣ F ℓ)
    (hroot : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → r ∣ F ℓ → r ∈ P)
    (hrootSq : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ 257 → ¬ r*r ∣ F ℓ)
    (hclose : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ x ∈ P, q ∣ x+1 → q ∈ P)
    (hsquare : ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 257 → ∀ x ∈ P, ¬ q*q ∣ x+1) :
    (∃ k j, (k = ℓ ∨ k = ℓ-2) ∧ j ≤ 7 ∧ Q k j ∈ P ∧ 257 ∣ Q k j+1) ∨
    (∃ r ∈ P, ∃ s ∈ P, r ≠ s ∧ r ∣ F ℓ ∧ s ∣ F ℓ) ∨
    (∃ k j, (k = ℓ ∨ k = ℓ-2) ∧ j ≤ 7 ∧ Q k j ∈ P ∧
      ∃ r ∈ P, ∃ s ∈ P, r ≠ s ∧ r ∣ Q k j+1 ∧ s ∣ Q k j+1) := by
  classical
  by_contra absent
  have oddIndex := hl.odd_of_ne_two (by omega)
  have uniqueRoot : ∀ r ∈ P, ∀ s ∈ P, r ∣ F ℓ → s ∣ F ℓ → r = s := by
    intro r hr s hs hdr hds
    by_contra ne
    exact absent (Or.inr (Or.inl ⟨r, hr, s, hs, ne, hdr, hds⟩))
  have bigOdd {k : ℕ} (odd : Odd k) (big : 3 ≤ k) : 1 < F k ∧ Odd (F k) := by
    rw [fLaw]
    exact OMA.Z257IndexSlide.quotient_large_odd odd big
  obtain ⟨_, start⟩ := OMA.Z257LocalStep.prime_ordinary_source hroot hrootSq
    (bigOdd oddIndex (by omega)).1 (bigOdd oddIndex (by omega)).2 h257 uniqueRoot
  have descend {k : ℕ} (odd : Odd k) (big : 5 ≤ k) (hw : k = ℓ ∨ k = ℓ-2) (hF : F k ∈ P) :
      (F (k-2)).Prime ∧ F (k-2) ∈ P := by
    have singleStep {j b m : ℕ} (hj : j ≤ 7) (hQ : Q k j ∈ P)
        (factor : Q k j + 1 = 2 ^ b * m) (hm : 1 < m ∧ Odd m) : m.Prime ∧ m ∈ P := by
      apply OMA.Z257LocalStep.prime_odd_part hclose hsquare hQ factor hm.1 hm.2
      · intro hc
        have hd : m ∣ Q k j+1 := by rw [factor]; exact dvd_mul_left _ _
        exact absent (Or.inl ⟨k, j, hw, hj, hQ, hc.trans hd⟩)
      · intro x hx y hy hdx hdy
        by_contra ne
        exact absent (Or.inr (Or.inr ⟨k, j, hw, hj, hQ, x, hx, y, hy, ne, hdx, hdy⟩))
    have chain (j : ℕ) : j ≤ 7 → Q k j ∈ P := by
      induction j with
      | zero =>
        intro _
        have hpos := (bigOdd odd (by omega)).1
        have eq : Q k 0 = F k := by rw [qLaw]; simp only [pow_zero, Nat.div_one]; omega
        exact eq.symm ▸ hF
      | succ j ih =>
        intro hj
        have p := ih (by omega)
        have factor : Q k j + 1 = 2^1 * Q k (j+1) := by
          simpa only [qLaw, fLaw, pow_one] using OMA.Z257IndexSlide.half_step odd (by omega) (by omega : j < 8)
        have hm : 1 < Q k (j+1) ∧ Odd (Q k (j+1)) := by
          simpa only [qLaw, fLaw] using OMA.Z257IndexSlide.half_large_odd odd big hj
        exact (singleStep (by omega) p factor hm).2
    have oddPrev : Odd (k-2) := by obtain ⟨t, ht⟩ := odd; exact ⟨t-1, by omega⟩
    have factor : Q k 7 + 1 = 2^9 * F (k-2) := by
      simpa only [qLaw, fLaw, show (2:ℕ)^9 = 512 by decide] using OMA.Z257IndexSlide.seven_half_steps odd (by omega)
    exact singleStep (by decide : 7 ≤ 7) (chain 7 (by decide)) factor (bigOdd oddPrev (by omega))
  have impossible {k : ℕ} (cong : k % 6 = 3) (h : (F k).Prime ∧ F k ∈ P) : False := by
    have hd : 97 ∣ F k := by rw [fLaw]; exact OMA.Z257IndexSlide.divisor_97 cong
    have eq := (Nat.prime_dvd_prime_iff_eq (by norm_num : Nat.Prime 97) h.1).mp hd
    exact OMA.Z257LocalStep.not97 hsquare (eq ▸ h.2)
  have noThree : ¬3 ∣ ℓ := by
    intro hd
    have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hl).mp hd
    omega
  have residue : ℓ % 6 = 5 ∨ ℓ % 6 = 1 := by obtain ⟨t, ht⟩ := oddIndex; omega
  have first := descend oddIndex (by omega) (Or.inl rfl) start
  rcases residue with h5 | h1
  · exact impossible (by omega : (ℓ-2)%6=3) first
  · have oddPrev : Odd (ℓ-2) := by obtain ⟨t, ht⟩ := oddIndex; exact ⟨t-1, by omega⟩
    exact impossible (by omega : ((ℓ-2)-2)%6=3)
      (descend oddPrev (by omega) (Or.inr rfl) first.2)

end OMA.Z257LocalDichotomy


namespace OMA.Z257IndexOrder

/-- Raising a product of primes to an exponent which kills the residue of
each of its prime factors also kills the residue of the product. -/
private theorem power_one_of_prime_factors (d : ℕ) :
    ∀ u : ℕ, 0 < u → (∀ p : ℕ, p.Prime → p ∣ u → (p : ZMod 257) ^ d = 1) →
      (u : ZMod 257) ^ d = 1 := by
  intro u
  induction u using Nat.strong_induction_on with
  | h u ih =>
    intro hu all
    by_cases h1 : u = 1
    · simp [h1]
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd h1
    obtain ⟨v, hv⟩ := hd
    have vpos : 0 < v := by
      by_contra! hz
      simp [show v = 0 by omega] at hv
      omega
    have vlt : v < u := by
      rw [hv]
      nlinarith [hp.one_lt, Nat.mul_le_mul_right v hp.two_le]
    have vd : v ∣ u := ⟨p, hv.trans (Nat.mul_comm ..)⟩
    have hsmall := ih v vlt vpos (fun q hq hqv => all q hq (hqv.trans vd))
    have hprime := all p hp ⟨v, hv⟩
    rw [hv, Nat.cast_mul, mul_pow, hprime, hsmall, one_mul]

/-- The nonzero residues modulo 257 have orders dividing 256. Their
orders are therefore linearly ordered by divisibility. In particular an
ordinary prime factor witnesses an order divisible by the order of the
entire product, even when the product has many prime factors. -/
theorem prime_carries_order {u : ℕ} (hu : 1 < u) (hnd : ¬257 ∣ u) :
    ∃ r : ℕ, r.Prime ∧ r ∣ u ∧ r ≠ 257 ∧
      orderOf (u : ZMod 257) ∣ orderOf (r : ZMod 257) := by
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  let o (p : ℕ) := orderOf (p : ZMod 257)
  obtain ⟨r, hr, maxr⟩ :=
    Finset.exists_max_image u.primeFactors o (Nat.nonempty_primeFactors.mpr hu)
  have exponent (p : ℕ) (hp : p ∈ u.primeFactors) : ∃ i ≤ 8, o p = 2 ^ i := by
    have pd := Nat.dvd_of_mem_primeFactors hp
    have nz : (p : ZMod 257) ≠ 0 := fun hz =>
      hnd (((ZMod.natCast_eq_zero_iff ..).mp hz).trans pd)
    exact (Nat.dvd_prime_pow Nat.prime_two).mp
      (show o p ∣ 2 ^ 8 from orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  have all (p : ℕ) (pp : p.Prime) (pd : p ∣ u) : (p : ZMod 257) ^ o r = 1 := by
    have hp := Nat.mem_primeFactors.mpr ⟨pp, pd, by omega⟩
    obtain ⟨i, _, hi⟩ := exponent p hp
    obtain ⟨j, _, hj⟩ := exponent r hr
    have hle := maxr p hp
    rw [hi, hj] at hle
    have hij := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
    apply orderOf_dvd_iff_pow_eq_one.mp
    change o p ∣ o r
    rw [hi, hj]
    exact pow_dvd_pow 2 hij
  obtain ⟨rp, rd, _⟩ := Nat.mem_primeFactors.mp hr
  exact ⟨r, rp, rd, fun eq => hnd (eq ▸ rd),
    orderOf_dvd_of_pow_eq_one (power_one_of_prime_factors (o r) u (by omega) all)⟩

/-- A witness at a quadratic-nonresidue index has maximal order. -/
theorem order_full_if_power_128_ne_one {l r : ℕ}
    (hl : (l : ZMod 257) ^ 128 ≠ 1) (hr : ¬257 ∣ r)
    (hord : orderOf (l : ZMod 257) ∣ orderOf (r : ZMod 257)) :
    orderOf (r : ZMod 257) = 256 := by
  let : Fact (Nat.Prime 257) := ⟨by norm_num⟩
  have nz : (r : ZMod 257) ≠ 0 := fun h => hr ((ZMod.natCast_eq_zero_iff ..).mp h)
  obtain ⟨i, hi, h⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (show orderOf (r : ZMod 257) ∣ 2 ^ 8 from
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz))
  have he : i = 8 := by
    by_contra ne
    have hdiv : orderOf (r : ZMod 257) ∣ 128 := h ▸ (pow_dvd_pow 2 (by omega : i ≤ 7))
    exact hl (orderOf_dvd_iff_pow_eq_one.mp (hord.trans hdiv))
  rw [h, he]
  decide

/-- A witness at an index outside the two square roots of one cannot
be minus one. Its successor is thus free of the repeated prime 257. -/
theorem no_repeated_successor {l r : ℕ} (hl : (l : ZMod 257) ^ 2 ≠ 1)
    (hord : orderOf (l : ZMod 257) ∣ orderOf (r : ZMod 257)) :
    ¬257 ∣ r + 1 := by
  intro hd
  have hz := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hz
  have hm : (r : ZMod 257) = -1 := by linear_combination hz
  have hpow : (r : ZMod 257) ^ 2 = 1 := by rw [hm]; norm_num
  exact hl (orderOf_dvd_iff_pow_eq_one.mp (hord.trans (orderOf_dvd_of_pow_eq_one hpow)))

end OMA.Z257IndexOrder


/- # Orders of prime divisors of the Fermat quotient at 257 -/

namespace OMA.Z257CyclotomicOrder

/-- Away from the linear factor 257, each prime divisor at a prime index
has the full possible order for the base 2. -/
theorem prime_factor_order {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hne : r ≠ 257)
    (hd : r ∣ 256^l+1) : orderOf (2 : ZMod r) = 16*l ∧ 16*l ∣ r-1 := by
  have hlpos := hl.pos
  have hlarge : 2 < r := by
    by_contra! h
    have : r = 2 := le_antisymm h hr.two_le
    subst r
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hlpos.ne'
    rw [pow_succ] at hd
    omega
  let : Fact r.Prime := ⟨hr⟩
  let : Fact (2 < r) := ⟨hlarge⟩
  let x : ZMod r := 2
  have hcast := (ZMod.natCast_eq_zero_iff (256^l+1) r).mpr hd
  push_cast at hcast
  have hneg : (256 : ZMod r)^l = -1 := add_eq_zero_iff_eq_neg.mp hcast
  have hx8 : x^8 = 256 := by norm_num [x]
  have h8 : (x^l)^8 = -1 := by
    rw [←pow_mul, Nat.mul_comm, pow_mul, hx8]
    exact hneg
  have h16 : (x^l)^16 = 1 := by
    rw [show (16 : ℕ) = 8*2 by decide, pow_mul, h8]
    norm_num
  have hord : orderOf (x^l) = 16 :=
    orderOf_eq_prime_pow (p := 2) (n := 3) (h8 ▸ ZMod.neg_one_ne_one) h16
  have hd₁ : 16 ∣ orderOf x := hord ▸ (orderOf_pow_dvd (x := x) l)
  have hd₂ : orderOf x ∣ 16*l := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul, h16]
  obtain ⟨k, hk⟩ := hd₁
  have hkdiv : k ∣ l := by
    rw [hk] at hd₂
    exact Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16) hd₂
  have hnot : k ≠ 1 := by
    intro hk1
    have hp16 := pow_orderOf_eq_one x
    rw [hk, hk1, mul_one] at hp16
    have hs : (256 : ZMod r)^2 = 1 := by
      rw [←hx8, ←pow_mul]
      exact hp16
    rcases sq_eq_one_iff.mp hs with h | h
    · rw [h, one_pow] at hneg
      exact ZMod.neg_one_ne_one hneg.symm
    · have hzero : ((257 : ℕ) : ZMod r) = 0 := by
        calc
          ((257 : ℕ) : ZMod r) = (256 : ZMod r)+1 := by norm_num
          _ = 0 := by rw [h]; simp
      have hdr := (ZMod.natCast_eq_zero_iff 257 r).mp hzero
      exact hne ((Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 257)).mp hdr)
  have horder : orderOf x = 16*l := hk.trans (by rw [((Nat.dvd_prime hl).mp hkdiv).resolve_left hnot])
  have hx : x ≠ 0 := by
    intro hx0
    rw [hx0, zero_pow hlpos.ne', zero_pow (by decide : 16 ≠ 0)] at h16
    exact zero_ne_one h16
  exact ⟨horder, horder ▸ ZMod.orderOf_dvd_card_sub_one hx⟩

theorem shifted_valuation {l r : ℕ} (hl : l.Prime) (hr : r.Prime) (hne : r ≠ 257)
    (hd : r ∣ 256^l+1) : padicValNat 2 (r+1) = 1 := by
  have hd16 : 16 ∣ r-1 := (dvd_mul_right 16 l).trans (prime_factor_order hl hr hne hd).2
  have hr2 := hr.two_le
  have hlow : 2^1 ∣ r+1 := by norm_num; omega
  have hhigh : ¬ 2^2 ∣ r+1 := by norm_num; omega
  have h₁ := (padicValNat_dvd_iff_le (p := 2) (by omega : r+1 ≠ 0)).mp hlow
  have h₂ := mt (padicValNat_dvd_iff_le (p := 2) (by omega : r+1 ≠ 0)).mpr hhigh
  omega

end OMA.Z257CyclotomicOrder


/- Odd squarefree halves of ordinary binary-source successors for 257. -/

namespace OMA.Z257OrdinaryHalf

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

/-- An ordinary binary source has a squarefree odd successor half. Its
prime divisors remain ordinary, and the half is one modulo eight times the index. -/
theorem ordinary_half {n ℓ r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (hℓ : ℓ.Prime) (hindex : ℓ ∣ padicValNat 2 n / 8)
    (hr : r.Prime) (hr257 : r ≠ 257) (hroot : r ∣ 256^ℓ+1)
    (horder : 16*ℓ ∣ r-1) (hres : r%257 ≠ 256) :
    r ∣ n ∧ ∃ u : ℕ, u=(r+1)/2 ∧ 1<u ∧ Odd u ∧ Squarefree u ∧ u%(8*ℓ)=1 ∧
      ∀ s : ℕ, s.Prime → s ∣ u → s ≠ 2 ∧ s ≠ 257 ∧ s ∣ n := by
  let a := padicValNat 2 n
  have ha' : a % 16 = 8 := ha
  change ℓ ∣ a / 8 at hindex
  obtain ⟨t, ht⟩ := hindex
  have hao : Odd (a/8) := ⟨a/16, by omega⟩
  rw [ht] at hao
  have hodd := (Nat.odd_mul.mp hao).2
  have hae : a = 8*ℓ*t := by
    calc a = 8*(a/8) := by omega
         _ = 8*ℓ*t := by rw [ht]; ring
  have hd : 256^ℓ+1 ∣ 2^a+1 := by
    rw [hae,pow_mul,pow_mul,show (2:ℕ)^8=256 by decide]
    simpa using hodd.nat_add_dvd_pow_add_pow (256^ℓ) 1
  obtain ⟨k,hk⟩ := horder
  have hrl := hr.two_le
  have hrform : r = 16*ℓ*k+1 := by omega
  have hr2 : r ≠ 2 := by
    intro H
    have : r = 16*(ℓ*k)+1 := by rw [hrform]; ring
    omega
  have h257 : Nat.Prime 257 := by norm_num1
  obtain ⟨hn257,hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  obtain ⟨hp, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨h257,hn257,hn.2.ne'⟩) (by decide : (257:ℕ)≠2) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨next,root,_,_,_,square,_,_⟩ := facts hp (prime_dvd_prime_pow h257) E
  obtain hrP := root r hr hr2 (by simpa using hr257) (hroot.trans hd)
  have dvdn {p : ℕ} (h : p ∈ (n.primeFactors.erase 2).filter (fun q => q ∉ ({257} : Finset ℕ))) :
      p ∣ n := Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).2
  let u := 8*ℓ*k+1
  have hu : r+1 = 2*u := by dsimp [u]; rw [hrform]; ring
  have ud : u ∣ r+1 := ⟨2, by rw [hu]; ring⟩
  have uodd : Odd u := ⟨4*ℓ*k, by dsimp [u]; ring⟩
  have un257 : ¬ 257 ∣ u := by
    intro h
    have hmod := Nat.mod_eq_zero_of_dvd (h.trans ud)
    omega
  have ordinary (s : ℕ) (hs : s.Prime) (hd : s ∣ u) :
      s ≠ 2 ∧ s ≠ 257 ∧ s ∣ n := by
    have hs2 : s ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr uodd) (even_iff_two_dvd.mpr hd)
    have hsz : s ≠ 257 := fun h => un257 (h ▸ hd)
    exact ⟨hs2,hsz,dvdn (next s hs hs2 (by simpa using hsz) r hrP (hd.trans ud))⟩
  have usq : Squarefree u := by
    apply Nat.squarefree_iff_prime_squarefree.mpr
    intro s hs hdiv
    have ssu : s*s ∣ u := by simpa [pow_two] using hdiv
    obtain ⟨h2,hz,_⟩ := ordinary s hs ((dvd_mul_right s s).trans ssu)
    exact square s hs h2 (by simpa using hz) r hrP (ssu.trans ud)
  have hmod : u % (8*ℓ) = 1 := by
    have hpos := hℓ.two_le
    have h1 : 1 % (8*ℓ) = 1 := Nat.mod_eq_of_lt (by omega)
    simp [u,Nat.add_mod,h1]
  exact ⟨dvdn hrP,u,by omega,by omega,uodd,usq,hmod,ordinary⟩

/-- Every prime dividing the binary source divides the unitary perfect number. -/
theorem ordinary_root {n ℓ r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (hindex : ℓ ∣ padicValNat 2 n / 8)
    (hr : r.Prime) (hroot : r ∣ 256^ℓ+1) : r ∣ n := by
  let a := padicValNat 2 n
  have ha' : a % 16 = 8 := ha
  change ℓ ∣ a / 8 at hindex
  obtain ⟨t, ht⟩ := hindex
  have hao : Odd (a/8) := ⟨a/16, by omega⟩
  rw [ht] at hao
  have hodd := (Nat.odd_mul.mp hao).2
  have hae : a = 8*ℓ*t := by
    calc a = 8*(a/8) := by omega
         _ = 8*ℓ*t := by rw [ht]; ring
  have hd : 256^ℓ+1 ∣ 2^a+1 := by
    rw [hae,pow_mul,pow_mul,show (2:ℕ)^8=256 by decide]
    simpa using hodd.nat_add_dvd_pow_add_pow (256^ℓ) 1
  have h257 : Nat.Prime 257 := by norm_num1
  obtain ⟨hn257,hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  by_cases hr257 : r = 257
  · subst r
    exact hn257
  have hr2 : r ≠ 2 := by
    rintro rfl
    have htwo := dvd_pow_self 2 (show a ≠ 0 by omega)
    have hbad := hroot.trans hd
    omega
  obtain ⟨hp, E⟩ := kernel_balance_one hn
    (Nat.mem_primeFactors.mpr ⟨h257,hn257,hn.2.ne'⟩) (by decide : (257:ℕ)≠2) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  obtain ⟨_,root,_,_,_,_,_,_⟩ := facts hp (prime_dvd_prime_pow h257) E
  obtain hmem := root r hr hr2 (by simpa using hr257) (hroot.trans hd)
  exact Nat.dvd_of_mem_primeFactors (Finset.mem_erase.mp (Finset.mem_filter.mp hmem).1).2

end OMA.Z257OrdinaryHalf


namespace OMA.Z257IndexWitness

/-- For each ordinary prime index, one prime divisor of the alternating
quotient simultaneously detects its index modulo 257 and has exact
binary order. It has full order modulo 257 at a quadratic nonresidue. -/
theorem quotient_root {l : ℕ} (hl : l.Prime) (ho : Odd l) (hneq : l ≠ 257) :
    ∃ r : ℕ, r.Prime ∧ r ∣ (256^l+1)/257 ∧ r ≠ 257 ∧ r ∣ 256^l+1 ∧
      orderOf (2 : ZMod r) = 16*l ∧ 16*l ∣ r-1 ∧
      orderOf (l : ZMod 257) ∣ orderOf (r : ZMod 257) ∧
      ((l : ZMod 257)^128 ≠ 1 → orderOf (r : ZMod 257) = 256) ∧
      ((l : ZMod 257)^2 ≠ 1 → ¬257 ∣ r+1) := by
  let F := (256^l+1)/257
  have exactF : 257*F = 256^l+1 := Z257Quotient.quotient_exact ho
  have large := Nat.pow_le_pow_right (by decide : 0<256) hl.two_le
  norm_num at large
  have Flarge : 1<F := by omega
  have res : F%257 = l%257 := Z257Quotient.index_congruence ho
  have p257 : Nat.Prime 257 := by norm_num
  have lnz : ¬257 ∣ l := fun h => hneq ((Nat.prime_dvd_prime_iff_eq p257 hl).mp h).symm
  have Fnz : ¬257 ∣ F := by
    intro h
    apply lnz
    apply Nat.dvd_of_mod_eq_zero
    rw [←res]
    exact Nat.mod_eq_zero_of_dvd h
  obtain ⟨r, hr, hrF, hr257, hreg⟩ := Z257IndexOrder.prime_carries_order Flarge Fnz
  have cast_res : (F : ZMod 257) = (l : ZMod 257) := by
    calc (F : ZMod 257) = ((F%257 : ℕ) : ZMod 257) := (ZMod.natCast_mod ..).symm
         _ = ((l%257 : ℕ) : ZMod 257) := by rw [res]
         _ = (l : ZMod 257) := ZMod.natCast_mod ..
  rw [cast_res] at hreg
  have hroot : r ∣ 256^l+1 := hrF.trans (by rw [←exactF]; exact dvd_mul_left ..)
  obtain ⟨hor, hd⟩ := Z257CyclotomicOrder.prime_factor_order hl hr hr257 hroot
  have rnz : ¬257 ∣ r := fun h => hr257 ((Nat.prime_dvd_prime_iff_eq p257 hr).mp h).symm
  exact ⟨r,hr,hrF,hr257,hroot,hor,hd,hreg,
    fun h => Z257IndexOrder.order_full_if_power_128_ne_one h rnz hreg,
    fun h => Z257IndexOrder.no_repeated_successor h hreg⟩

/-- On the assigned binary branch, each prime index other than the
exceptional repeated prime forces an actual ordinary root carrying both
orders. Away from the two square roots of one modulo 257 its successor
has a squarefree odd half whose prime divisors are again ordinary. -/
theorem index_witness {n l : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257)
    (ha : padicValNat 2 n % 16 = 8) (hl : l.Prime)
    (hidx : l ∣ padicValNat 2 n / 8) (hl257 : l ≠ 257) :
    ∃ r : ℕ, r.Prime ∧ r ≠ 257 ∧ r ∣ n ∧ r ∣ (256^l+1)/257 ∧
      orderOf (2 : ZMod r) = 16*l ∧ 16*l ∣ r-1 ∧ padicValNat 2 (r+1) = 1 ∧
      orderOf (l : ZMod 257) ∣ orderOf (r : ZMod 257) ∧
      ((l : ZMod 257)^128 ≠ 1 → orderOf (r : ZMod 257) = 256) ∧
      ((l : ZMod 257)^2 ≠ 1 → ¬257 ∣ r+1 ∧
        ∃ u : ℕ, u = (r+1)/2 ∧ 1<u ∧ Odd u ∧ Squarefree u ∧ u%(8*l)=1 ∧
          ∀ s : ℕ, s.Prime → s ∣ u → s ≠ 2 ∧ s ≠ 257 ∧ s ∣ n) := by
  have ho : Odd (padicValNat 2 n / 8) := ⟨padicValNat 2 n / 16, by omega⟩
  have hlodd := (Nat.odd_mul.mp (hidx.choose_spec ▸ ho)).1
  obtain ⟨r,hr,hrF,hr257,hroot,hor,hd,hreg,hfull,hsucc⟩ := quotient_root hl hlodd hl257
  have hnroot := Z257OrdinaryHalf.ordinary_root hn hS ha hidx hr hroot
  have hvaluation := Z257CyclotomicOrder.shifted_valuation hl hr hr257 hroot
  refine ⟨r,hr,hr257,hnroot,hrF,hor,hd,hvaluation,hreg,hfull,fun h => ⟨hsucc h,?_⟩⟩
  have hres : r%257 ≠ 256 := by
    intro he
    apply hsucc h
    exact Nat.dvd_of_mod_eq_zero (by omega)
  exact (Z257OrdinaryHalf.ordinary_half hn hS ha hl hidx hr hr257 hroot hd hres).2

end OMA.Z257IndexWitness


namespace OMA.Fixed257AdditionalLayers
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts S_sq kernel_balance_one prime_dvd_prime_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

private theorem period (b a d t : ℕ) (ht : 1<t) (h : b^d%t=1) :
    b^a%t=b^(a%d)%t := by
  conv_lhs => rw [←Nat.mod_add_div a d,pow_add,pow_mul]
  rw [Nat.mul_mod,Nat.pow_mod (b^d) (a/d) t,h,one_pow,Nat.one_mod_eq_one.mpr (by omega),
    Nat.mul_one,Nat.mod_mod]

private lemma root_free {K : ℕ} {P : Finset ℕ} (hK : K%12=2) (h257 : ¬257∣K)
    (root : ∀ p, p.Prime → p≠2 → p≠257 → p∣K → p∈P)
    (sq : ∀ p, p.Prime → p≠2 → p≠257 → ¬p*p∣K)
    (uniq : ∀ p∈P, ∀ q∈P, 3∣p+1 → 3∣q+1 → p=q) :
    ∀ d : ℕ, d%2=1 → d%3=2 → ¬d∣K := by
  intro d hdo hdr hd
  obtain ⟨p,hp,hpd,hr⟩ := exists_prime_mod3 d hdr
  have hpK := hpd.trans hd
  have h2 : p≠2 := by intro h; subst p; omega
  have hp257 : p≠257 := fun h => h257 (h ▸ hpK)
  have hcop := (Nat.coprime_primes Nat.prime_two hp).mpr h2.symm
  obtain ⟨s,hs⟩ := hcop.mul_dvd_of_dvd_of_dvd (show 2∣K by omega) hpK
  have h2p : (2*p)%3=1 := by rw [Nat.mul_mod,hr]
  have hmod : (2*p*s)%3=s%3 := by rw [Nat.mul_mod,h2p,one_mul,Nat.mod_mod]
  have hs3 : s%3=2 := by omega
  obtain ⟨q,hq,hqs,hq3⟩ := exists_prime_mod3 s hs3
  have hqK : q∣K := hs ▸ hqs.trans (dvd_mul_left ..)
  have hq2 : q≠2 := by
    rintro rfl
    obtain ⟨t,ht⟩ := hqs
    have hh : 4∣K := ⟨p*t,by rw [hs,ht];ring⟩
    omega
  have hq257 : q≠257 := fun h => h257 (h ▸ hqK)
  have e := uniq p (root p hp h2 hp257 hpK) q (root q hq hq2 hq257 hqK) (by omega) (by omega)
  subst q
  obtain ⟨t,ht⟩ := hqs
  exact sq p hp h2 hp257 ⟨2*t,by rw [hs,ht];ring⟩

private theorem dyadic {b d k : ℕ}
    (h : (fun r : ℕ => r^2%d)^[k] (b%d)+1=d) : d ∣ b^(2^k)+1 := by
  have it (j : ℕ) : (fun r : ℕ => r^2%d)^[j] (b%d)=b^(2^j)%d := by
    induction j with
    | zero => simp
    | succ j ih => rw [Function.iterate_succ_apply',ih,←Nat.pow_mod,←pow_mul,←pow_succ]
  rw [it] at h
  have H := Nat.div_add_mod (b^(2^k)) d
  refine ⟨b^(2^k)/d+1,?_⟩
  rw [Nat.mul_add,Nat.mul_one]; omega

private theorem seed {e k s t d : ℕ} (he : e = 2^k*s*t) (ht : Odd t)
    (cert : (fun r : ℕ => r^2%d)^[k] (257^s%d) + 1 = d) : d ∣ 1+257^e := by
  have hd := dyadic cert
  rw [← pow_mul, Nat.mul_comm s (2^k)] at hd
  apply hd.trans
  rw [he, pow_mul 257 (2^k*s) t, Nat.add_comm 1]
  simpa only [one_pow] using ht.nat_add_dvd_pow_add_pow (257^(2^k*s)) 1

theorem exclude {n k s t : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=257)
    (he : n.factorization 257 = 2^k*s*t) (ht : Odd t)
    (hc : (k=10 ∧ (s=71 ∨ s=73 ∨ s=79)) ∨ (k=118 ∧ s=1)) : False := by
  let e := n.factorization 257
  have hz : Nat.Prime 257 := by norm_num
  obtain ⟨hzn,hsimple⟩ := simple_of_unique_repeated hn.2.ne' hs
  obtain ⟨hP,E⟩ := kernel_balance_one hn (Nat.mem_primeFactors.mpr ⟨hz,hzn,hn.2.ne'⟩) (by decide) hsimple
  have hK := prime_dvd_prime_pow (e:=e) hz
  obtain ⟨step,-,unique,-,-,-,kern,-⟩ := facts hP hK E
  let K := 1+257^e
  have ev : e%2=0 := by
    change n.factorization 257%2=0
    rw [he]
    rcases hc with ⟨rfl,_⟩ | ⟨rfl,_⟩ <;> simp [Nat.mul_mod]
  have hK12 : K%12=2 := by
    dsimp only [K]
    rw [Nat.add_mod,period 257 e 2 12 (by decide) (by decide),ev]; decide
  have hnot : ¬257∣K := by
    have hepos := hz.factorization_pos_of_dvd hn.2.ne' hzn
    have hd : 257∣257^e := dvd_pow_self _ hepos.ne'
    dsimp only [K]; omega
  have free := root_free hK12 hnot
    (fun p hp hp2 hp257 => kern p hp hp2 (by simpa using hp257))
    (fun p hp hp2 hp257 h => S_sq hP hK E hp hp2 (by simpa using hp257) ((h.mul_left _).mul_right _))
    (unique 3 (by decide) (by decide) (by decide))
  have collision (d p q : ℕ) (dprime : d.Prime) (hd2 : d≠2) (hdz : d≠257)
      (pp : p.Prime) (p2 : p≠2) (pz : p≠257) (hp : p∣d+1)
      (qp : q.Prime) (q2 : q≠2) (qz : q≠257) (hq : q∣d+1)
      (hp3 : 3∣p+1) (hq3 : 3∣q+1) (ne : p≠q) (dd : d∣K) : False := by
    have md := kern d dprime hd2 (by simpa using hdz) dd
    have mp := step p pp p2 (by simpa using pz) d md hp
    have mq := step q qp q2 (by simpa using qz) d md hq
    exact ne (unique 3 (by decide) (by decide) (by decide) p mp q mq hp3 hq3)
  rcases hc with ⟨rfl,rfl|rfl|rfl⟩ | ⟨rfl,rfl⟩
  · exact free 2243645441 (by decide) (by decide) (seed he ht (by decide +kernel))
  · exact collision 1345537 41 269 (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (seed he ht (by decide +kernel))
  · exact collision 143185921 11 653 (by norm_num) (by decide) (by decide) (by norm_num) (by decide)
      (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (seed he ht (by decide +kernel))
  · exact free 1917411383919741146663741684454397050881 (by decide) (by decide)
      (seed he ht (by decide +kernel))

end OMA.Fixed257AdditionalLayers

namespace OMA.Fixed257AdditionalLayers

/-- Four excluded families of exponents for the sole repeated odd prime 257. -/
theorem exponent_restrictions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (only : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257) :
    ∀ t : ℕ, Odd t → n.factorization 257 ≠ 2^118 * t ∧
      ∀ s ∈ ([71, 73, 79] : List ℕ), n.factorization 257 ≠ 1024 * s * t := by
  intro t ht
  constructor
  · intro he
    exact OMA.Fixed257AdditionalLayers.exclude (k := 118) (s := 1) hn only
      (by simpa only [mul_one] using he) ht (Or.inr ⟨rfl, rfl⟩)
  · intro s hs he
    have hcases : s = 71 ∨ s = 73 ∨ s = 79 := by
      simpa only [List.mem_cons, List.not_mem_nil, or_false] using hs
    exact OMA.Fixed257AdditionalLayers.exclude (k := 10) (s := s) hn only
      (by simpa only [show (2:ℕ)^10 = 1024 by decide] using he) ht (Or.inl ⟨rfl, hcases⟩)

end OMA.Fixed257AdditionalLayers

namespace OMA.Z257ShiftPrimeSieve

/-- These primes cannot divide a successor at any of the first eight depths. -/
theorem shift_avoids {p k j : ℕ}
    (hp : p ∈ ([3,5,17,31,43,89,109,113,151,229,241,269,293,331,353,397,401] : List ℕ))
    (hj : j ≤ 7) : (256^k + 257*2^(j+1)) % p ≠ 256 % p := by
  let rows : List (ℕ × ℕ) :=
    [(3,1),(5,1),(17,1),(31,5),(43,7),(89,11),(109,9),(113,7),(151,15),
      (229,19),(241,3),(269,67),(293,73),(331,15),(353,11),(397,11),(401,25)]
  have table : rows.all (fun (p,t) => decide
      (0 < t ∧ 256^t ≡ 1 [MOD p] ∧ ∀ a : Fin t, ∀ b : Fin 8,
        (256^a.val + 257*2^(b.val+1)) % p ≠ 256 % p)) = true := by
    decide +kernel
  have hrow : p ∈ rows.map Prod.fst := hp
  obtain ⟨⟨r,t⟩, hr, rfl⟩ := List.mem_map.mp hrow
  obtain ⟨ht, hper, htest⟩ := of_decide_eq_true ((List.all_eq_true.mp table) _ hr)
  have hpow : 256^k ≡ 256^(k%t) [MOD r] := calc
    256^k = 256^(k%t) * (256^t)^(k/t) := by
      rw [←pow_mul, ←pow_add, Nat.mod_add_div]
    _ ≡ 256^(k%t) [MOD r] := by
      simpa only [one_pow, mul_one] using (hper.pow (k/t)).mul_left (256^(k%t))
  exact fun h => htest ⟨k%t, Nat.mod_lt _ ht⟩ ⟨j, by omega⟩
    ((hpow.add_right (257*2^(j+1))).symm.trans h)

end OMA.Z257ShiftPrimeSieve

namespace OMA.Z257ForkCongruence

/-- Each divisor of an early successor satisfies a congruence in the original odd index. -/
theorem shift_congruence {k j q p : ℕ} (hk : Odd k) (hlarge : 3 ≤ k) (hj : j ≤ 7)
    (hq : q = 1 + ((256^k+1)/257-1)/2^j) (hd : p ∣ q+1) :
    (256^k + 257*2^(j+1)) % p = 256 % p := by
  let f := (256^k+1)/257
  have hf : 257*f = 256^k+1 := OMA.Z257Quotient.quotient_exact hk
  have hfpos : 1 < f := (OMA.Z257IndexSlide.quotient_large_odd hk hlarge).1
  have hqpos : 1 ≤ q := hq ▸ Nat.le_add_right 1 _
  have node : 2^j*(q-1) = f-1 := by rw [hq]; exact OMA.Z257IndexSlide.q_index hk hlarge (by omega)
  have hnode : 2^j*(q-1)+1 = f := by omega
  have scaled := congrArg (fun x : ℕ => 257*x) hnode
  change 257*(2^j*(q-1)+1) = 257*f at scaled
  rw [hf] at scaled
  have eq : 256^k + 257*2^(j+1) = 257*2^j*(q+1) + 256 := by
    rw [show q+1 = (q-1)+2 by omega, pow_succ]
    nlinarith only [scaled]
  rw [eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd (hd.mul_left (257*2^j)), zero_add, Nat.mod_mod]

/-- None of the seventeen tested primes can occur on either side of an early fork. -/
theorem avoid_list {k j q p : ℕ} (hk : Odd k) (hlarge : 3 ≤ k) (hj : j ≤ 7)
    (hq : q = 1 + ((256^k+1)/257-1)/2^j)
    (hp : p ∈ ([3,5,17,31,43,89,109,113,151,229,241,269,293,331,353,397,401] : List ℕ)) :
    ¬p ∣ q+1 := fun hd => OMA.Z257ShiftPrimeSieve.shift_avoids hp hj
      (shift_congruence hk hlarge hj hq hd)

end OMA.Z257ForkCongruence

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R2

/-- Bound a prime index for which an ordinary prime on one of the first two quotient rows
uses 257 in its successor. The row determines the indicated residue of the index. -/
def H1 : Prop :=
  ∀ E : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → n.factorization 257 ≤ E →
    ∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n / 8 → 257 < l →
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
    let F := fun k : ℕ => (256^k + 1) / 257
    let Q := fun k j : ℕ => 1 + (F k - 1) / 2^j
    (∀ t : ℕ, Odd t → n.factorization 257 ≠ 2^118*t ∧
      ∀ s ∈ ([71,73,79] : List ℕ), n.factorization 257 ≠ 1024*s*t) →
    (∃ r : ℕ, r.Prime ∧ r ≠ 257 ∧ r ∣ n ∧ r ∣ F l ∧ orderOf (2 : ZMod r) = 16*l ∧
      orderOf (l : ZMod 257) ∣ orderOf (r : ZMod 257) ∧
      ((l : ZMod 257)^128 ≠ 1 → orderOf (r : ZMod 257) = 256) ∧
      ((l : ZMod 257)^2 ≠ 1 → ¬257 ∣ r+1)) →
    (∃ k j : ℕ, (k = l ∨ k = l-2) ∧ j ≤ 7 ∧ Q k j ∈ P ∧ 257 ∣ Q k j + 1) →
    l % 257 ∈ ([1,2,4,130,132,194,196,226,228,242,244,250,252,254,256] : List ℕ) → l ≤ L

/-- In the absence of a 257-divisible successor in the two rows, bound an index with
two distinct ordinary prime factors at the source or together in a single row successor. -/
def H2 : Prop :=
  ∀ E : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) → n.factorization 257 ≤ E →
    ∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n / 8 → 257 < l →
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
    let F := fun k : ℕ => (256^k + 1) / 257
    let Q := fun k j : ℕ => 1 + (F k - 1) / 2^j
    (∀ t : ℕ, Odd t → n.factorization 257 ≠ 2^118*t ∧
      ∀ s ∈ ([71,73,79] : List ℕ), n.factorization 257 ≠ 1024*s*t) →
    (∃ r : ℕ, r.Prime ∧ r ≠ 257 ∧ r ∣ n ∧ r ∣ F l ∧ orderOf (2 : ZMod r) = 16*l ∧
      orderOf (l : ZMod 257) ∣ orderOf (r : ZMod 257) ∧
      ((l : ZMod 257)^128 ≠ 1 → orderOf (r : ZMod 257) = 256) ∧
      ((l : ZMod 257)^2 ≠ 1 → ¬257 ∣ r+1)) →
    (∀ k j p : ℕ, (k = l ∨ k = l-2) → j ≤ 7 →
      p ∈ ([3,5,17,31,43,89,109,113,151,229,241,269,293,331,353,397,401] : List ℕ) → ¬ p ∣ Q k j + 1) →
    ¬ (∃ k j : ℕ, (k = l ∨ k = l-2) ∧ j ≤ 7 ∧ Q k j ∈ P ∧ 257 ∣ Q k j + 1) →
    ((∃ r ∈ P, ∃ s ∈ P, r ≠ s ∧ r ∣ F l ∧ s ∣ F l) ∨
      (∃ k j : ℕ, (k = l ∨ k = l-2) ∧ j ≤ 7 ∧ Q k j ∈ P ∧
        ∃ r ∈ P, ∃ s ∈ P, r ≠ s ∧ r ∣ Q k j + 1 ∧ s ∣ Q k j + 1)) → l ≤ L

theorem close_from_window
  (split : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 257) →
    padicValNat 2 n % 16 = 8 → Even (n.factorization 257) →
    ∀ l : ℕ, l.Prime → l ∣ padicValNat 2 n / 8 → 257 < l →
    let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
    let F := fun k : ℕ => (256^k + 1) / 257
    let Q := fun k j : ℕ => 1 + (F k - 1) / 2^j
    let A := (∃ k j : ℕ, (k = l ∨ k = l-2) ∧ j ≤ 7 ∧ Q k j ∈ P ∧ 257 ∣ Q k j + 1)
    (A ∧ l % 257 ∈ ([1,2,4,130,132,194,196,226,228,242,244,250,252,254,256] : List ℕ)) ∨
    (¬ A ∧ ((∃ r ∈ P, ∃ s ∈ P, r ≠ s ∧ r ∣ F l ∧ s ∣ F l) ∨
      (∃ k j : ℕ, (k = l ∨ k = l-2) ∧ j ≤ 7 ∧ Q k j ∈ P ∧
        ∃ r ∈ P, ∃ s ∈ P, r ≠ s ∧ r ∣ Q k j + 1 ∧ s ∣ Q k j + 1))))
  (charged : H1) (forked : H2) : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2.H2 := by
  intro E
  obtain ⟨C, hC⟩ := charged E
  obtain ⟨B, hB⟩ := forked E
  refine ⟨max 257 (max C B), ?_⟩
  intro n hn sole ha even he l hl hd
  by_cases hsmall : l ≤ 257
  · exact hsmall.trans (le_max_left _ _)
  have large := Nat.lt_of_not_ge hsmall
  have restrictions := OMA.Fixed257AdditionalLayers.exponent_restrictions hn sole
  obtain ⟨r, prime, nr, rn, rf, twoOrder, _, _, order, full, uncharged⟩ :=
    OMA.Z257IndexWitness.index_witness hn sole ha hl hd (by omega)
  have rootWitness : ∃ r : ℕ, r.Prime ∧ r ≠ 257 ∧ r ∣ n ∧ r ∣ (256^l+1)/257 ∧
      orderOf (2 : ZMod r) = 16*l ∧ orderOf (l : ZMod 257) ∣ orderOf (r : ZMod 257) ∧
      ((l : ZMod 257)^128 ≠ 1 → orderOf (r : ZMod 257) = 256) ∧
      ((l : ZMod 257)^2 ≠ 1 → ¬257 ∣ r+1) :=
    ⟨r, prime, nr, rn, rf, twoOrder, order, full, fun h => (uncharged h).1⟩
  rcases split n hn sole ha even l hl hd large with ⟨a, r⟩ | ⟨a, b⟩
  · exact ((hC n hn sole ha even he l hl hd large restrictions rootWitness a r).trans (le_max_left _ _)).trans (le_max_right _ _)
  · have sieve (k j p : ℕ) (hk : k = l ∨ k = l-2) (hj : j ≤ 7)
        (hp : p ∈ ([3,5,17,31,43,89,109,113,151,229,241,269,293,331,353,397,401] : List ℕ)) :
        ¬ p ∣ (1 + ((256^k+1)/257-1)/2^j) + 1 := by
      have oddIndex := hl.odd_of_ne_two (by omega)
      have odd : Odd k := by
        rcases hk with rfl | rfl
        · exact oddIndex
        · obtain ⟨t, ht⟩ := oddIndex
          exact ⟨t-1, by omega⟩
      have big : 3 ≤ k := by rcases hk with rfl | rfl <;> omega
      exact OMA.Z257ForkCongruence.avoid_list odd big hj rfl hp
    exact ((hB n hn sole ha even he l hl hd large restrictions rootWitness sieve a b).trans
      (le_max_right _ _)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2.H2 := by
  apply close_from_window
  intro n hn sole ha _ l hl hd large
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ ({257} : Finset ℕ))
  let F := fun k : ℕ => (256^k+1)/257
  let Q := fun k j : ℕ => 1+(F k-1)/2^j
  let A := ∃ k j : ℕ, (k=l ∨ k=l-2) ∧ j≤7 ∧ Q k j∈P ∧ 257 ∣ Q k j+1
  by_cases charged : A
  · refine Or.inl ⟨charged, ?_⟩
    obtain ⟨k, j, idx, depth, _, charge⟩ := charged
    have oi := hl.odd_of_ne_two (by omega)
    have relation : l=k ∨ l=k+2 := by omega
    have ok : Odd k := by
      obtain ⟨u,hu⟩ := oi
      rcases relation with eq | eq
      · exact ⟨u,by omega⟩
      · exact ⟨u-1,by omega⟩
    exact OMA.Z257ChargeResidues.charged_residue ok (by omega) relation
      (OMA.Z257IndexSlide.q_index ok (by omega) (depth.trans (by decide))) charge
  · refine Or.inr ⟨charged,?_⟩
    obtain ⟨_, close, sq, root, rootSq, _, _, _, source⟩ := OMA.Z257BoundSetup.supply hn sole ha
    obtain ⟨dF, no257⟩ := source l hl hd
    exact Or.resolve_left (OMA.Z257LocalDichotomy.nearby_split F Q (fun _ => rfl)
      (fun _ _ => rfl) hl large (no257 (by omega))
      (fun p pp p2 pz hp => root p pp p2 pz (hp.trans dF))
      (fun p pp p2 pz hp => rootSq p pp p2 pz (by simpa only [pow_two] using hp.trans dF))
      close (fun p pp p2 pz q hq => by simpa only [pow_two] using sq p pp p2 pz q hq)) charged

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R2_H1_R3_H2_R2_H2_R2

