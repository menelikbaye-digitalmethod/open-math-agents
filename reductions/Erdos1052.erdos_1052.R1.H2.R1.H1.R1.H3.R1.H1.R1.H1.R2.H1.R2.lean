import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2

/-!
# Two uniform estimates for the ternary forcing table

Let a be the binary exponent, K its successor 2^a+1, and R the ordinary
odd prime divisors of K. Write D for the product of q+1 over R and L for
its ordinary odd prime divisors. The first remaining estimate bounds the
large repeated-prime part of K together with the repeated-prime part of D.
The second bounds the primes in L. Both estimates may depend on the bounded
companion in the table. A finite maximum removes that dependence.

The proof controls small repeated-prime factors of K by a constant times a
via lifting the exponent. A separate product estimate controls R by the
odd parts of its successors, with an explicit correction for 11. The residue
rows also give 59 verified collision clauses. Disjoint clauses bound the size
of the repeated support on eight progressions, and the two-prime support
case leaves 42 possible row and companion pairs.

The bounded companion comes from @PetrouilFan (#41187). The table-level
analysis of simultaneous rows is due to @luigir86 (desk #273059 and #273083).
Earlier related cases include #40224 and #70483 and the large-companion
refinement #89605. Desk #242472 and #242473 by @Qwer2077 record prior
analysis of the exceptional companion.
-/

/- A Lucas certificate with one modular exponentiation per distinct prime divisor. -/

namespace OMA.ElevenLucasCompact

theorem lucas {n g : ℕ} (factors : List (ℕ × ℕ))
    (factor : n-1 = (factors.map (fun z => z.1^z.2)).prod)
    (primes : ∀z∈factors,z.1.Prime) :
    let step := fun (b : Bool) (_ y : ℕ) => if b then y*y*g%n else y*y%n
    let power := Nat.binaryRec (motive:=fun _ => ℕ) 1 step
    (power (n-1) : ZMod n) = 1 →
      (∀z∈factors,(power ((n-1)/z.1) : ZMod n) ≠ 1) → n.Prime := by
  intro step power full tests
  have spec (k : ℕ) : (power k : ZMod n) = (g:ZMod n)^k := by
    induction k using Nat.binaryRec' with
    | zero => simp only [power,Nat.binaryRec_zero,Nat.cast_one,pow_zero]
    | bit b k nonzero ih =>
      rw [show power (Nat.bit b k) = step b k (power k) from Nat.binaryRec_eq b k (Or.inr nonzero)]
      cases b <;> simp [step,Nat.bit,Nat.two_mul,pow_add,ZMod.natCast_mod,ih,mul_assoc]
  apply lucas_primality n (g:ZMod n) (by rwa [←spec])
  intro q hq dv
  have contains (L : List (ℕ×ℕ)) (hp : ∀z∈L,z.1.Prime)
      (hit : q∣(L.map (fun z => z.1^z.2)).prod) : ∃z∈L,z.1=q := by
    induction L with
    | nil => exact False.elim (hq.not_dvd_one hit)
    | cons z l ih =>
      simp only [List.map_cons,List.prod_cons] at hit
      rcases hq.dvd_mul.mp hit with atHead | tail
      · exact ⟨z,List.mem_cons_self,
          ((Nat.prime_dvd_prime_iff_eq hq (hp z List.mem_cons_self)).mp
            (hq.dvd_of_dvd_pow atHead)).symm⟩
      · obtain ⟨w,hw,eq⟩ := ih (fun w hw => hp w (List.mem_cons_of_mem _ hw)) tail
        exact ⟨w,List.mem_cons_of_mem _ hw,eq⟩
  obtain ⟨z,hz,eq⟩ := contains factors primes (factor ▸ dv)
  simpa only [spec,eq] using tests z hz

end OMA.ElevenLucasCompact

/- A path out of the divisor 3^d+1 of the ternary successor propagates
through ordinary prime factors of a unitary perfect number. A square inside
one successor or a shared child of two successors requires a repeated prime. -/
namespace OMA.Companion12Paths
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

theorem graph {n d : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3 % (2*d)=d) :
    let shift := fun p : ℕ => if p=3 then 3^d+1 else p+1
    ∃V : Finset ℕ, 3∈V ∧
      (∀p∈V,∀q : ℕ,q.Prime → 3<q → q∉S → q∣shift p → q∈V) ∧
      (∀p∈V,∀q : ℕ,q.Prime → 3<q → q∉S → q*q∣shift p → False) ∧
      (∀p∈V,∀r∈V,p≠r → ∀q : ℕ,q.Prime → 3<q → q∉S → q∣shift p → q∣shift r → False) := by
  classical
  intro shift
  let V := n.primeFactors.filter (fun p => p=3 ∨ 3<p ∧ p∉S)
  let u := fun p : ℕ => 1+p^n.factorization p
  have h0 : n≠0 := hn.2.ne'
  have base : 3∈V := by
    have h3n := (dvd_pow_self 3 (by decide : (2:ℕ)≠0)).trans ((hs 3).mp h3).2.2
    exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3n,h0⟩,Or.inl rfl⟩
  have simple (p : ℕ) (hp : p∈n.primeFactors) (big : 3<p) (notS : p∉S) : n.factorization p = 1 := by
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
    have pos := prime.factorization_pos_of_dvd h0 dv
    have ns : ¬ 2≤n.factorization p := fun h => notS ((hs p).mpr
      ⟨prime,by omega,(prime.pow_dvd_iff_le_factorization h0).mpr h⟩)
    omega
  have dvu (p : ℕ) (hp : p∈V) : shift p∣u p := by
    obtain ⟨hnp,h⟩ := mem_filter.mp hp
    rcases h with h | ⟨big,notS⟩
    · subst p
      simpa [shift,u,add_comm] using one_add_pow_dvd_of_odd_mul (z:=3) active
    · have ne : p≠3 := by omega
      simp [shift,u,ne,simple p hnp big notS,add_comm]
  have eq : (∏p∈n.primeFactors,u p)=2*n := prod_eq_two_mul hn
  have spend (p : ℕ) (hp : p∈V) : shift p∣2*n := by
    rw [←eq]
    exact (dvu p hp).trans (dvd_prod_of_mem u (mem_filter.mp hp).1)
  have noSq (q : ℕ) (prime : q.Prime) (big : 3<q) (notS : q∉S) : ¬ q*q∣2*n := by
    intro h
    have cp : q.Coprime 2 := prime.coprime_iff_not_dvd.mpr
      (fun hd => (by omega : q≠2) ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp hd))
    have hh := (cp.mul_left cp).dvd_of_dvd_mul_left h
    exact notS ((hs q).mpr ⟨prime,by omega,by simpa [pow_two] using hh⟩)
  refine ⟨V,base,?_,?_,?_⟩
  · intro p hp q prime big notS hd
    rcases prime.dvd_mul.mp (hd.trans (spend p hp)) with h | h
    · have eq2 := (Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h
      omega
    · exact mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨prime,h,h0⟩,Or.inr ⟨big,notS⟩⟩
  · intro p hp q prime big notS hd
    exact noSq q prime big notS (hd.trans (spend p hp))
  · intro p hp r hr ne q prime big notS h1 h2
    apply noSq q prime big notS
    rw [←eq]
    have sub : ({p,r}:Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [mem_insert,mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (mem_filter.mp hp).1
      · exact (mem_filter.mp hr).1
    have dv := Finset.prod_dvd_prod_of_subset _ _ u sub
    rw [prod_pair ne] at dv
    exact (mul_dvd_mul (h1.trans (dvu p hp)) (h2.trans (dvu r hr))).trans dv

end OMA.Companion12Paths

/- Primality certificates for the companion clauses and their successor paths. -/

namespace OMA.Companion12Primes

private theorem prime_2 : Nat.Prime 2 := by
  decide +kernel

private theorem prime_3 : Nat.Prime 3 := by
  decide +kernel

theorem prime_5 : Nat.Prime 5 := by
  decide +kernel

theorem prime_7 : Nat.Prime 7 := by
  decide +kernel

theorem prime_11 : Nat.Prime 11 := by
  decide +kernel

theorem prime_13 : Nat.Prime 13 := by
  decide +kernel

theorem prime_17 : Nat.Prime 17 := by
  decide +kernel

theorem prime_19 : Nat.Prime 19 := by
  decide +kernel

theorem prime_23 : Nat.Prime 23 := by
  decide +kernel

theorem prime_29 : Nat.Prime 29 := by
  decide +kernel

theorem prime_31 : Nat.Prime 31 := by
  decide +kernel

theorem prime_37 : Nat.Prime 37 := by
  decide +kernel

theorem prime_41 : Nat.Prime 41 := by
  decide +kernel

theorem prime_43 : Nat.Prime 43 := by
  decide +kernel

private theorem prime_53 : Nat.Prime 53 := by
  decide +kernel

theorem prime_59 : Nat.Prime 59 := by
  decide +kernel

theorem prime_61 : Nat.Prime 61 := by
  decide +kernel

theorem prime_67 : Nat.Prime 67 := by
  decide +kernel

theorem prime_73 : Nat.Prime 73 := by
  decide +kernel

theorem prime_79 : Nat.Prime 79 := by
  decide +kernel

theorem prime_83 : Nat.Prime 83 := by
  decide +kernel

private theorem prime_89 : Nat.Prime 89 := by
  decide +kernel

theorem prime_97 : Nat.Prime 97 := by
  decide +kernel

theorem prime_103 : Nat.Prime 103 := by
  decide +kernel

private theorem prime_107 : Nat.Prime 107 := by
  decide +kernel

theorem prime_137 : Nat.Prime 137 := by
  decide +kernel

theorem prime_139 : Nat.Prime 139 := by
  decide +kernel

private theorem prime_149 : Nat.Prime 149 := by
  decide +kernel

theorem prime_151 : Nat.Prime 151 := by
  decide +kernel

theorem prime_157 : Nat.Prime 157 := by
  decide +kernel

theorem prime_193 : Nat.Prime 193 := by
  decide +kernel

theorem prime_223 : Nat.Prime 223 := by
  decide +kernel

theorem prime_227 : Nat.Prime 227 := by
  decide +kernel

private theorem prime_229 : Nat.Prime 229 := by
  decide +kernel

theorem prime_239 : Nat.Prime 239 := by
  decide +kernel

theorem prime_271 : Nat.Prime 271 := by
  decide +kernel

private theorem prime_293 : Nat.Prime 293 := by
  decide +kernel

theorem prime_307 : Nat.Prime 307 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,2),(17,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_17
  · decide +kernel
  · decide +kernel

theorem prime_331 : Nat.Prime 331 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(5,1),(11,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_11
  · decide +kernel
  · decide +kernel

theorem prime_353 : Nat.Prime 353 := by
  let f : List (ℕ × ℕ) := [(2,5),(11,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_397 : Nat.Prime 397 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,2),(11,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_11
  · decide +kernel
  · decide +kernel

theorem prime_401 : Nat.Prime 401 := by
  let f : List (ℕ × ℕ) := [(2,4),(5,2)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_5
  · decide +kernel
  · decide +kernel

theorem prime_461 : Nat.Prime 461 := by
  let f : List (ℕ × ℕ) := [(2,2),(5,1),(23,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_23
  · decide +kernel
  · decide +kernel

private theorem prime_463 : Nat.Prime 463 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(7,1),(11,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_11
  · decide +kernel
  · decide +kernel

theorem prime_547 : Nat.Prime 547 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(7,1),(13,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_13
  · decide +kernel
  · decide +kernel

theorem prime_617 : Nat.Prime 617 := by
  let f : List (ℕ × ℕ) := [(2,3),(7,1),(11,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_11
  · decide +kernel
  · decide +kernel

theorem prime_661 : Nat.Prime 661 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,1),(5,1),(11,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_769 : Nat.Prime 769 := by
  let f : List (ℕ × ℕ) := [(2,8),(3,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_3
  · decide +kernel
  · decide +kernel

private theorem prime_821 : Nat.Prime 821 := by
  let f : List (ℕ × ℕ) := [(2,2),(5,1),(41,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_41
  · decide +kernel
  · decide +kernel

private theorem prime_823 : Nat.Prime 823 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(137,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_137
  · decide +kernel
  · decide +kernel

private theorem prime_857 : Nat.Prime 857 := by
  let f : List (ℕ × ℕ) := [(2,3),(107,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_107
  · decide +kernel
  · decide +kernel

private theorem prime_883 : Nat.Prime 883 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,2),(7,2)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7
  · decide +kernel
  · decide +kernel

theorem prime_1021 : Nat.Prime 1021 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,1),(5,1),(17,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=10) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_1291 : Nat.Prime 1291 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(5,1),(43,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_1423 : Nat.Prime 1423 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,2),(79,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_79
  · decide +kernel
  · decide +kernel

theorem prime_1721 : Nat.Prime 1721 := by
  let f : List (ℕ × ℕ) := [(2,3),(5,1),(43,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_2017 : Nat.Prime 2017 := by
  let f : List (ℕ × ℕ) := [(2,5),(3,2),(7,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7
  · decide +kernel
  · decide +kernel

theorem prime_2243 : Nat.Prime 2243 := by
  let f : List (ℕ × ℕ) := [(2,1),(19,1),(59,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_19 | exact prime_59
  · decide +kernel
  · decide +kernel

theorem prime_2269 : Nat.Prime 2269 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,4),(7,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7
  · decide +kernel
  · decide +kernel

private theorem prime_2381 : Nat.Prime 2381 := by
  let f : List (ℕ × ℕ) := [(2,2),(5,1),(7,1),(17,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_7 | exact prime_17
  · decide +kernel
  · decide +kernel

private theorem prime_2593 : Nat.Prime 2593 := by
  let f : List (ℕ × ℕ) := [(2,5),(3,4)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_3
  · decide +kernel
  · decide +kernel

theorem prime_2749 : Nat.Prime 2749 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,1),(229,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_229
  · decide +kernel
  · decide +kernel

theorem prime_2851 : Nat.Prime 2851 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(5,2),(19,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_19
  · decide +kernel
  · decide +kernel

theorem prime_2887 : Nat.Prime 2887 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(13,1),(37,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_13 | exact prime_37
  · decide +kernel
  · decide +kernel

theorem prime_3067 : Nat.Prime 3067 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(7,1),(73,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_73
  · decide +kernel
  · decide +kernel

theorem prime_3121 : Nat.Prime 3121 := by
  let f : List (ℕ × ℕ) := [(2,4),(3,1),(5,1),(13,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_13
  · decide +kernel
  · decide +kernel

private theorem prime_3851 : Nat.Prime 3851 := by
  let f : List (ℕ × ℕ) := [(2,1),(5,2),(7,1),(11,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_7 | exact prime_11
  · decide +kernel
  · decide +kernel

theorem prime_5501 : Nat.Prime 5501 := by
  let f : List (ℕ × ℕ) := [(2,2),(5,3),(11,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_11
  · decide +kernel
  · decide +kernel

theorem prime_6353 : Nat.Prime 6353 := by
  let f : List (ℕ × ℕ) := [(2,4),(397,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_397
  · decide +kernel
  · decide +kernel

private theorem prime_6373 : Nat.Prime 6373 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,3),(59,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_59
  · decide +kernel
  · decide +kernel

theorem prime_6481 : Nat.Prime 6481 := by
  let f : List (ℕ × ℕ) := [(2,4),(3,4),(5,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5
  · decide +kernel
  · decide +kernel

theorem prime_6709 : Nat.Prime 6709 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,1),(13,1),(43,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_13 | exact prime_43
  · decide +kernel
  · decide +kernel

private theorem prime_6857 : Nat.Prime 6857 := by
  let f : List (ℕ × ℕ) := [(2,3),(857,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_857
  · decide +kernel
  · decide +kernel

theorem prime_6883 : Nat.Prime 6883 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(31,1),(37,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_31 | exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_7369 : Nat.Prime 7369 := by
  let f : List (ℕ × ℕ) := [(2,3),(3,1),(307,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_307
  · decide +kernel
  · decide +kernel

private theorem prime_7691 : Nat.Prime 7691 := by
  let f : List (ℕ × ℕ) := [(2,1),(5,1),(769,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_769
  · decide +kernel
  · decide +kernel

private theorem prime_8069 : Nat.Prime 8069 := by
  let f : List (ℕ × ℕ) := [(2,2),(2017,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_2017
  · decide +kernel
  · decide +kernel

theorem prime_8539 : Nat.Prime 8539 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(1423,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_1423
  · decide +kernel
  · decide +kernel

theorem prime_8821 : Nat.Prime 8821 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,2),(5,1),(7,2)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7
  · decide +kernel
  · decide +kernel

theorem prime_8941 : Nat.Prime 8941 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,1),(5,1),(149,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_149
  · decide +kernel
  · decide +kernel

theorem prime_10141 : Nat.Prime 10141 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,1),(5,1),(13,2)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_13
  · decide +kernel
  · decide +kernel

theorem prime_10259 : Nat.Prime 10259 := by
  let f : List (ℕ × ℕ) := [(2,1),(23,1),(223,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_23 | exact prime_223
  · decide +kernel
  · decide +kernel

private theorem prime_10453 : Nat.Prime 10453 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,1),(13,1),(67,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_13 | exact prime_67
  · decide +kernel
  · decide +kernel

theorem prime_16493 : Nat.Prime 16493 := by
  let f : List (ℕ × ℕ) := [(2,2),(7,1),(19,1),(31,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_19 | exact prime_31
  · decide +kernel
  · decide +kernel

theorem prime_18427 : Nat.Prime 18427 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(37,1),(83,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_37 | exact prime_83
  · decide +kernel
  · decide +kernel

theorem prime_25411 : Nat.Prime 25411 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(5,1),(7,1),(11,2)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7 | exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_26713 : Nat.Prime 26713 := by
  let f : List (ℕ × ℕ) := [(2,3),(3,2),(7,1),(53,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=10) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_53
  · decide +kernel
  · decide +kernel

private theorem prime_27967 : Nat.Prime 27967 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(59,1),(79,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_59 | exact prime_79
  · decide +kernel
  · decide +kernel

private theorem prime_33769 : Nat.Prime 33769 := by
  let f : List (ℕ × ℕ) := [(2,3),(3,2),(7,1),(67,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_67
  · decide +kernel
  · decide +kernel

private theorem prime_38039 : Nat.Prime 38039 := by
  let f : List (ℕ × ℕ) := [(2,1),(7,1),(11,1),(13,1),(19,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_11 | exact prime_13 | exact prime_19
  · decide +kernel
  · decide +kernel

theorem prime_38239 : Nat.Prime 38239 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(6373,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=13) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_6373
  · decide +kernel
  · decide +kernel

theorem prime_53831 : Nat.Prime 53831 := by
  let f : List (ℕ × ℕ) := [(2,1),(5,1),(7,1),(769,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_7 | exact prime_769
  · decide +kernel
  · decide +kernel

private theorem prime_60607 : Nat.Prime 60607 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,2),(7,1),(13,1),(37,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_13 | exact prime_37
  · decide +kernel
  · decide +kernel

private theorem prime_63113 : Nat.Prime 63113 := by
  let f : List (ℕ × ℕ) := [(2,3),(7,3),(23,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_23
  · decide +kernel
  · decide +kernel

theorem prime_68311 : Nat.Prime 68311 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,3),(5,1),(11,1),(23,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_11 | exact prime_23
  · decide +kernel
  · decide +kernel

theorem prime_98519 : Nat.Prime 98519 := by
  let f : List (ℕ × ℕ) := [(2,1),(7,1),(31,1),(227,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_31 | exact prime_227
  · decide +kernel
  · decide +kernel

theorem prime_107671 : Nat.Prime 107671 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(5,1),(37,1),(97,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_37 | exact prime_97
  · decide +kernel
  · decide +kernel

theorem prime_126227 : Nat.Prime 126227 := by
  let f : List (ℕ × ℕ) := [(2,1),(63113,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_63113
  · decide +kernel
  · decide +kernel

private theorem prime_161873 : Nat.Prime 161873 := by
  let f : List (ℕ × ℕ) := [(2,4),(67,1),(151,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_67 | exact prime_151
  · decide +kernel
  · decide +kernel

private theorem prime_162119 : Nat.Prime 162119 := by
  let f : List (ℕ × ℕ) := [(2,1),(11,1),(7369,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_11 | exact prime_7369
  · decide +kernel
  · decide +kernel

theorem prime_176419 : Nat.Prime 176419 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,6),(11,2)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_11
  · decide +kernel
  · decide +kernel

private theorem prime_267131 : Nat.Prime 267131 := by
  let f : List (ℕ × ℕ) := [(2,1),(5,1),(26713,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_26713
  · decide +kernel
  · decide +kernel

private theorem prime_324239 : Nat.Prime 324239 := by
  let f : List (ℕ × ℕ) := [(2,1),(162119,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_162119
  · decide +kernel
  · decide +kernel

theorem prime_398581 : Nat.Prime 398581 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,1),(5,1),(7,1),(13,1),(73,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7 | exact prime_13 | exact prime_73
  · decide +kernel
  · decide +kernel

theorem prime_430697 : Nat.Prime 430697 := by
  let f : List (ℕ × ℕ) := [(2,3),(7,1),(7691,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_7691
  · decide +kernel
  · decide +kernel

theorem prime_570461 : Nat.Prime 570461 := by
  let f : List (ℕ × ℕ) := [(2,2),(5,1),(11,1),(2593,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_11 | exact prime_2593
  · decide +kernel
  · decide +kernel

theorem prime_956353 : Nat.Prime 956353 := by
  let f : List (ℕ × ℕ) := [(2,6),(3,1),(17,1),(293,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_17 | exact prime_293
  · decide +kernel
  · decide +kernel

theorem prime_1823963 : Nat.Prime 1823963 := by
  let f : List (ℕ × ℕ) := [(2,1),(7,1),(19,1),(6857,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_7 | exact prime_19 | exact prime_6857
  · decide +kernel
  · decide +kernel

private theorem prime_2157187 : Nat.Prime 2157187 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(151,1),(2381,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_151 | exact prime_2381
  · decide +kernel
  · decide +kernel

theorem prime_2692999 : Nat.Prime 2692999 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,2),(7,1),(11,1),(29,1),(67,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_11 | exact prime_29 | exact prime_67
  · decide +kernel
  · decide +kernel

theorem prime_5301533 : Nat.Prime 5301533 := by
  let f : List (ℕ × ℕ) := [(2,2),(19,1),(79,1),(883,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_19 | exact prime_79 | exact prime_883
  · decide +kernel
  · decide +kernel

theorem prime_5385997 : Nat.Prime 5385997 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,2),(7,1),(11,1),(29,1),(67,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_7 | exact prime_11 | exact prime_29 | exact prime_67
  · decide +kernel
  · decide +kernel

theorem prime_7878911 : Nat.Prime 7878911 := by
  let f : List (ℕ × ℕ) := [(2,1),(5,1),(13,1),(60607,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=17) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_13 | exact prime_60607
  · decide +kernel
  · decide +kernel

theorem prime_10630441 : Nat.Prime 10630441 := by
  let f : List (ℕ × ℕ) := [(2,3),(3,4),(5,1),(17,1),(193,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_17 | exact prime_193
  · decide +kernel
  · decide +kernel

private theorem prime_17163827 : Nat.Prime 17163827 := by
  let f : List (ℕ × ℕ) := [(2,1),(821,1),(10453,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_821 | exact prime_10453
  · decide +kernel
  · decide +kernel

theorem prime_21260881 : Nat.Prime 21260881 := by
  let f : List (ℕ × ℕ) := [(2,4),(3,4),(5,1),(17,1),(193,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=21) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_17 | exact prime_193
  · decide +kernel
  · decide +kernel

theorem prime_21523361 : Nat.Prime 21523361 := by
  let f : List (ℕ × ℕ) := [(2,5),(5,1),(17,1),(41,1),(193,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=6) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_17 | exact prime_41 | exact prime_193
  · decide +kernel
  · decide +kernel

theorem prime_22996651 : Nat.Prime 22996651 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(5,2),(19,1),(8069,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_19 | exact prime_8069
  · decide +kernel
  · decide +kernel

theorem prime_42521761 : Nat.Prime 42521761 := by
  let f : List (ℕ × ℕ) := [(2,5),(3,4),(5,1),(17,1),(193,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_17 | exact prime_193
  · decide +kernel
  · decide +kernel

theorem prime_56737873 : Nat.Prime 56737873 := by
  let f : List (ℕ × ℕ) := [(2,4),(3,2),(23,1),(37,1),(463,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_23 | exact prime_37 | exact prime_463
  · decide +kernel
  · decide +kernel

theorem prime_74480363 : Nat.Prime 74480363 := by
  let f : List (ℕ × ℕ) := [(2,1),(11,1),(89,1),(38039,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_11 | exact prime_89 | exact prime_38039
  · decide +kernel
  · decide +kernel

theorem prime_174383117 : Nat.Prime 174383117 := by
  let f : List (ℕ × ℕ) := [(2,2),(1291,1),(33769,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_1291 | exact prime_33769
  · decide +kernel
  · decide +kernel

theorem prime_266442959 : Nat.Prime 266442959 := by
  let f : List (ℕ × ℕ) := [(2,1),(823,1),(161873,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=31) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_823 | exact prime_161873
  · decide +kernel
  · decide +kernel

private theorem prime_280434311 : Nat.Prime 280434311 := by
  let f : List (ℕ × ℕ) := [(2,1),(5,1),(13,1),(2157187,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=19) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_13 | exact prime_2157187
  · decide +kernel
  · decide +kernel

private theorem prime_335268397 : Nat.Prime 335268397 := by
  let f : List (ℕ × ℕ) := [(2,2),(3,4),(37,1),(27967,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_37 | exact prime_27967
  · decide +kernel
  · decide +kernel

theorem prime_1743831169 : Nat.Prime 1743831169 := by
  let f : List (ℕ × ℕ) := [(2,7),(3,1),(17,1),(267131,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_17 | exact prime_267131
  · decide +kernel
  · decide +kernel

theorem prime_2243474489 : Nat.Prime 2243474489 := by
  let f : List (ℕ × ℕ) := [(2,3),(280434311,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=3) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl
    all_goals first | exact prime_2 | exact prime_280434311
  · decide +kernel
  · decide +kernel

theorem prime_4795973261 : Nat.Prime 4795973261 := by
  let f : List (ℕ × ℕ) := [(2,2),(5,1),(13,2),(89,1),(107,1),(149,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_13 | exact prime_89 | exact prime_107 | exact prime_149
  · decide +kernel
  · decide +kernel

theorem prime_22434744889 : Nat.Prime 22434744889 := by
  let f : List (ℕ × ℕ) := [(2,3),(3,2),(31,2),(324239,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_31 | exact prime_324239
  · decide +kernel
  · decide +kernel

theorem prime_23535794707 : Nat.Prime 23535794707 := by
  let f : List (ℕ × ℕ) := [(2,1),(3,1),(23,1),(67,1),(661,1),(3851,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=5) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_23 | exact prime_67 | exact prime_661 | exact prime_3851
  · decide +kernel
  · decide +kernel

theorem prime_25480398173 : Nat.Prime 25480398173 := by
  let f : List (ℕ × ℕ) := [(2,2),(19,1),(335268397,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=2) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_19 | exact prime_335268397
  · decide +kernel
  · decide +kernel

theorem prime_374857981681 : Nat.Prime 374857981681 := by
  let f : List (ℕ × ℕ) := [(2,4),(3,1),(5,1),(7,1),(13,1),(17163827,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=11) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_3 | exact prime_5 | exact prime_7 | exact prime_13 | exact prime_17163827
  · decide +kernel
  · decide +kernel

theorem prime_926510094425921 : Nat.Prime 926510094425921 := by
  let f : List (ℕ × ℕ) := [(2,6),(5,1),(17,1),(41,1),(193,1),(21523361,1)]
  apply OMA.ElevenLucasCompact.lucas (g:=7) f (by decide)
  · intro z hz
    simp only [f,List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first | exact prime_2 | exact prime_5 | exact prime_17 | exact prime_41 | exact prime_193 | exact prime_21523361
  · decide +kernel
  · decide +kernel

end OMA.Companion12Primes

/- Exact prime-successor paths out of an odd-multiple exponent of three.
Each listed clause contains a repeated prime of the unitary perfect number. -/
namespace OMA.Companion12Clauses
open OMA.Companion12Primes

theorem clause_6_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*6)=6) :
    ∃q∈([5,19,37,73]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h73 : 73∈V := step 3 h3v 73 prime_73 (by decide) (miss 73 (by decide)) (by decide +kernel)
  have h37 : 37∈V := step 73 h73 37 prime_37 (by decide) (miss 37 (by decide)) (by decide +kernel)
  have h19 : 19∈V := step 37 h37 19 prime_19 (by decide) (miss 19 (by decide)) (by decide +kernel)
  exact collide 3 h3v 19 h19 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_8_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*8)=8) :
    ∃q∈([7,97,193]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h193 : 193∈V := step 3 h3v 193 prime_193 (by decide) (miss 193 (by decide)) (by decide +kernel)
  have h97 : 97∈V := step 193 h193 97 prime_97 (by decide) (miss 97 (by decide)) (by decide +kernel)
  exact square 97 h97 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel)

theorem clause_9_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*9)=9) :
    ∃q∈([19,37]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h37 : 37∈V := step 3 h3v 37 prime_37 (by decide) (miss 37 (by decide)) (by decide +kernel)
  exact collide 3 h3v 37 h37 (by decide) 19 prime_19 (by decide) (miss 19 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_10_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*10)=10) :
    ∃q∈([5]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  exact square 3 h3v 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel)

theorem clause_12_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*12)=12) :
    ∃q∈([7,41,6481]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h41 : 41∈V := step 3 h3v 41 prime_41 (by decide) (miss 41 (by decide)) (by decide +kernel)
  have h6481 : 6481∈V := step 3 h3v 6481 prime_6481 (by decide) (miss 6481 (by decide)) (by decide +kernel)
  exact collide 41 h41 6481 h6481 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_14_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*14)=14) :
    ∃q∈([5,29]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h29 : 29∈V := step 3 h3v 29 prime_29 (by decide) (miss 29 (by decide)) (by decide +kernel)
  exact collide 3 h3v 29 h29 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_14_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*14)=14) :
    ∃q∈([5,2749,16493]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h16493 : 16493∈V := step 3 h3v 16493 prime_16493 (by decide) (miss 16493 (by decide)) (by decide +kernel)
  have h2749 : 2749∈V := step 16493 h16493 2749 prime_2749 (by decide) (miss 2749 (by decide)) (by decide +kernel)
  exact square 2749 h2749 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel)

theorem clause_15_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*15)=15) :
    ∃q∈([31,61]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h61 : 61∈V := step 3 h3v 61 prime_61 (by decide) (miss 61 (by decide)) (by decide +kernel)
  exact collide 3 h3v 61 h61 (by decide) 31 prime_31 (by decide) (miss 31 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_16_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*16)=16) :
    ∃q∈([31,61,21523361]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h21523361 : 21523361∈V := step 3 h3v 21523361 prime_21523361 (by decide) (miss 21523361 (by decide)) (by decide +kernel)
  have h61 : 61∈V := step 21523361 h21523361 61 prime_61 (by decide) (miss 61 (by decide)) (by decide +kernel)
  exact collide 21523361 h21523361 61 h61 (by decide) 31 prime_31 (by decide) (miss 31 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_17_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*17)=17) :
    ∃q∈([7,307,1021]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h307 : 307∈V := step 3 h3v 307 prime_307 (by decide) (miss 307 (by decide)) (by decide +kernel)
  have h1021 : 1021∈V := step 3 h3v 1021 prime_1021 (by decide) (miss 1021 (by decide)) (by decide +kernel)
  exact collide 307 h307 1021 h1021 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_17_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*17)=17) :
    ∃q∈([7,13,103,307]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h307 : 307∈V := step 3 h3v 307 prime_307 (by decide) (miss 307 (by decide)) (by decide +kernel)
  have h103 : 103∈V := step 3 h3v 103 prime_103 (by decide) (miss 103 (by decide)) (by decide +kernel)
  have h13 : 13∈V := step 103 h103 13 prime_13 (by decide) (miss 13 (by decide)) (by decide +kernel)
  exact collide 307 h307 13 h13 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_17_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*17)=17) :
    ∃q∈([7,13,103,1021]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h1021 : 1021∈V := step 3 h3v 1021 prime_1021 (by decide) (miss 1021 (by decide)) (by decide +kernel)
  have h103 : 103∈V := step 3 h3v 103 prime_103 (by decide) (miss 103 (by decide)) (by decide +kernel)
  have h13 : 13∈V := step 103 h103 13 prime_13 (by decide) (miss 13 (by decide)) (by decide +kernel)
  exact collide 1021 h1021 13 h13 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_20_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*20)=20) :
    ∃q∈([7,41,139,10630441,21260881,42521761]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h41 : 41∈V := step 3 h3v 41 prime_41 (by decide) (miss 41 (by decide)) (by decide +kernel)
  have h42521761 : 42521761∈V := step 3 h3v 42521761 prime_42521761 (by decide) (miss 42521761 (by decide)) (by decide +kernel)
  have h21260881 : 21260881∈V := step 42521761 h42521761 21260881 prime_21260881 (by decide) (miss 21260881 (by decide)) (by decide +kernel)
  have h10630441 : 10630441∈V := step 21260881 h21260881 10630441 prime_10630441 (by decide) (miss 10630441 (by decide)) (by decide +kernel)
  have h139 : 139∈V := step 10630441 h10630441 139 prime_139 (by decide) (miss 139 (by decide)) (by decide +kernel)
  exact collide 41 h41 139 h139 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_20_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*20)=20) :
    ∃q∈([5,139,38239,10630441,21260881,42521761]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h42521761 : 42521761∈V := step 3 h3v 42521761 prime_42521761 (by decide) (miss 42521761 (by decide)) (by decide +kernel)
  have h21260881 : 21260881∈V := step 42521761 h42521761 21260881 prime_21260881 (by decide) (miss 21260881 (by decide)) (by decide +kernel)
  have h10630441 : 10630441∈V := step 21260881 h21260881 10630441 prime_10630441 (by decide) (miss 10630441 (by decide)) (by decide +kernel)
  have h139 : 139∈V := step 10630441 h10630441 139 prime_139 (by decide) (miss 139 (by decide)) (by decide +kernel)
  have h38239 : 38239∈V := step 10630441 h10630441 38239 prime_38239 (by decide) (miss 38239 (by decide)) (by decide +kernel)
  exact collide 139 h139 38239 h38239 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_20_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*20)=20) :
    ∃q∈([5,239,38239,10630441,21260881,42521761]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h42521761 : 42521761∈V := step 3 h3v 42521761 prime_42521761 (by decide) (miss 42521761 (by decide)) (by decide +kernel)
  have h21260881 : 21260881∈V := step 42521761 h42521761 21260881 prime_21260881 (by decide) (miss 21260881 (by decide)) (by decide +kernel)
  have h10630441 : 10630441∈V := step 21260881 h21260881 10630441 prime_10630441 (by decide) (miss 10630441 (by decide)) (by decide +kernel)
  have h38239 : 38239∈V := step 10630441 h10630441 38239 prime_38239 (by decide) (miss 38239 (by decide)) (by decide +kernel)
  have h239 : 239∈V := step 38239 h38239 239 prime_239 (by decide) (miss 239 (by decide)) (by decide +kernel)
  exact collide 38239 h38239 239 h239 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_21_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*21)=21) :
    ∃q∈([7]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  exact square 3 h3v 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel)

theorem clause_21_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*21)=21) :
    ∃q∈([5,19,227,2269]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h2269 : 2269∈V := step 3 h3v 2269 prime_2269 (by decide) (miss 2269 (by decide)) (by decide +kernel)
  have h227 : 227∈V := step 2269 h2269 227 prime_227 (by decide) (miss 227 (by decide)) (by decide +kernel)
  have h19 : 19∈V := step 227 h227 19 prime_19 (by decide) (miss 19 (by decide)) (by decide +kernel)
  exact collide 2269 h2269 19 h19 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_22_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*22)=22) :
    ∃q∈([5,59,3067,570461]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h570461 : 570461∈V := step 3 h3v 570461 prime_570461 (by decide) (miss 570461 (by decide)) (by decide +kernel)
  have h3067 : 3067∈V := step 570461 h570461 3067 prime_3067 (by decide) (miss 3067 (by decide)) (by decide +kernel)
  have h59 : 59∈V := step 3067 h3067 59 prime_59 (by decide) (miss 59 (by decide)) (by decide +kernel)
  exact collide 3 h3v 59 h59 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_22_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*22)=22) :
    ∃q∈([7,13,3067,5501,570461]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h5501 : 5501∈V := step 3 h3v 5501 prime_5501 (by decide) (miss 5501 (by decide)) (by decide +kernel)
  have h570461 : 570461∈V := step 3 h3v 570461 prime_570461 (by decide) (miss 570461 (by decide)) (by decide +kernel)
  have h3067 : 3067∈V := step 570461 h570461 3067 prime_3067 (by decide) (miss 3067 (by decide)) (by decide +kernel)
  have h13 : 13∈V := step 3067 h3067 13 prime_13 (by decide) (miss 13 (by decide)) (by decide +kernel)
  exact collide 5501 h5501 13 h13 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_23_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*23)=23) :
    ∃q∈([5,79,98519,74480363,23535794707]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h23535794707 : 23535794707∈V := step 3 h3v 23535794707 prime_23535794707 (by decide) (miss 23535794707 (by decide)) (by decide +kernel)
  have h79 : 79∈V := step 23535794707 h23535794707 79 prime_79 (by decide) (miss 79 (by decide)) (by decide +kernel)
  have h74480363 : 74480363∈V := step 23535794707 h23535794707 74480363 prime_74480363 (by decide) (miss 74480363 (by decide)) (by decide +kernel)
  have h98519 : 98519∈V := step 74480363 h74480363 98519 prime_98519 (by decide) (miss 98519 (by decide)) (by decide +kernel)
  exact collide 79 h79 98519 h98519 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_25_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*25)=25) :
    ∃q∈([7,223,22996651]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h22996651 : 22996651∈V := step 3 h3v 22996651 prime_22996651 (by decide) (miss 22996651 (by decide)) (by decide +kernel)
  have h223 : 223∈V := step 22996651 h22996651 223 prime_223 (by decide) (miss 223 (by decide)) (by decide +kernel)
  exact collide 22996651 h22996651 223 h223 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_25_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*25)=25) :
    ∃q∈([5,19,29,151,22996651]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h151 : 151∈V := step 3 h3v 151 prime_151 (by decide) (miss 151 (by decide)) (by decide +kernel)
  have h19 : 19∈V := step 151 h151 19 prime_19 (by decide) (miss 19 (by decide)) (by decide +kernel)
  have h22996651 : 22996651∈V := step 3 h3v 22996651 prime_22996651 (by decide) (miss 22996651 (by decide)) (by decide +kernel)
  have h29 : 29∈V := step 22996651 h22996651 29 prime_29 (by decide) (miss 29 (by decide)) (by decide +kernel)
  exact collide 19 h19 29 h29 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_26_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*26)=26) :
    ∃q∈([5,266442959,4795973261]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h4795973261 : 4795973261∈V := step 3 h3v 4795973261 prime_4795973261 (by decide) (miss 4795973261 (by decide)) (by decide +kernel)
  have h266442959 : 266442959∈V := step 4795973261 h4795973261 266442959 prime_266442959 (by decide) (miss 266442959 (by decide)) (by decide +kernel)
  exact collide 3 h3v 266442959 h266442959 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_28_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*28)=28) :
    ∃q∈([7,41,3121,430697]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h41 : 41∈V := step 3 h3v 41 prime_41 (by decide) (miss 41 (by decide)) (by decide +kernel)
  have h430697 : 430697∈V := step 3 h3v 430697 prime_430697 (by decide) (miss 430697 (by decide)) (by decide +kernel)
  have h3121 : 3121∈V := step 430697 h430697 3121 prime_3121 (by decide) (miss 3121 (by decide)) (by decide +kernel)
  exact collide 41 h41 3121 h3121 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_28_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*28)=28) :
    ∃q∈([7,223,3121,430697]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h430697 : 430697∈V := step 3 h3v 430697 prime_430697 (by decide) (miss 430697 (by decide)) (by decide +kernel)
  have h3121 : 3121∈V := step 430697 h430697 3121 prime_3121 (by decide) (miss 3121 (by decide)) (by decide +kernel)
  have h223 : 223∈V := step 3121 h3121 223 prime_223 (by decide) (miss 223 (by decide)) (by decide +kernel)
  exact collide 3121 h3121 223 h223 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_29_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*29)=29) :
    ∃q∈([5,2692999,5385997]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h5385997 : 5385997∈V := step 3 h3v 5385997 prime_5385997 (by decide) (miss 5385997 (by decide)) (by decide +kernel)
  have h2692999 : 2692999∈V := step 5385997 h5385997 2692999 prime_2692999 (by decide) (miss 2692999 (by decide)) (by decide +kernel)
  exact square 2692999 h2692999 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel)

theorem clause_31_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*31)=31) :
    ∃q∈([5,2243474489,22434744889]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h22434744889 : 22434744889∈V := step 3 h3v 22434744889 prime_22434744889 (by decide) (miss 22434744889 (by decide)) (by decide +kernel)
  have h2243474489 : 2243474489∈V := step 22434744889 h22434744889 2243474489 prime_2243474489 (by decide) (miss 2243474489 (by decide)) (by decide +kernel)
  exact collide 22434744889 h22434744889 2243474489 h2243474489 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_31_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*31)=31) :
    ∃q∈([7,41,1721,6883]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h6883 : 6883∈V := step 3 h3v 6883 prime_6883 (by decide) (miss 6883 (by decide)) (by decide +kernel)
  have h1721 : 1721∈V := step 6883 h6883 1721 prime_1721 (by decide) (miss 1721 (by decide)) (by decide +kernel)
  have h41 : 41∈V := step 1721 h1721 41 prime_41 (by decide) (miss 41 (by decide)) (by decide +kernel)
  exact collide 1721 h1721 41 h41 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_31_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*31)=31) :
    ∃q∈([41,1721,6883,2243474489,22434744889]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h6883 : 6883∈V := step 3 h3v 6883 prime_6883 (by decide) (miss 6883 (by decide)) (by decide +kernel)
  have h1721 : 1721∈V := step 6883 h6883 1721 prime_1721 (by decide) (miss 1721 (by decide)) (by decide +kernel)
  have h22434744889 : 22434744889∈V := step 3 h3v 22434744889 prime_22434744889 (by decide) (miss 22434744889 (by decide)) (by decide +kernel)
  have h2243474489 : 2243474489∈V := step 22434744889 h22434744889 2243474489 prime_2243474489 (by decide) (miss 2243474489 (by decide)) (by decide +kernel)
  exact collide 1721 h1721 2243474489 h2243474489 (by decide) 41 prime_41 (by decide) (miss 41 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_31_3 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*31)=31) :
    ∃q∈([17,8941,1823963,2243474489,22434744889]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h22434744889 : 22434744889∈V := step 3 h3v 22434744889 prime_22434744889 (by decide) (miss 22434744889 (by decide)) (by decide +kernel)
  have h2243474489 : 2243474489∈V := step 22434744889 h22434744889 2243474489 prime_2243474489 (by decide) (miss 2243474489 (by decide)) (by decide +kernel)
  have h1823963 : 1823963∈V := step 2243474489 h2243474489 1823963 prime_1823963 (by decide) (miss 1823963 (by decide)) (by decide +kernel)
  have h8941 : 8941∈V := step 1823963 h1823963 8941 prime_8941 (by decide) (miss 8941 (by decide)) (by decide +kernel)
  exact collide 1823963 h1823963 8941 h8941 (by decide) 17 prime_17 (by decide) (miss 17 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_32_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*32)=32) :
    ∃q∈([5,2243474489,22434744889,926510094425921]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h926510094425921 : 926510094425921∈V := step 3 h3v 926510094425921 prime_926510094425921 (by decide) (miss 926510094425921 (by decide)) (by decide +kernel)
  have h22434744889 : 22434744889∈V := step 926510094425921 h926510094425921 22434744889 prime_22434744889 (by decide) (miss 22434744889 (by decide)) (by decide +kernel)
  have h2243474489 : 2243474489∈V := step 22434744889 h22434744889 2243474489 prime_2243474489 (by decide) (miss 2243474489 (by decide)) (by decide +kernel)
  exact collide 22434744889 h22434744889 2243474489 h2243474489 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_32_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*32)=32) :
    ∃q∈([7,41,1721,6883,926510094425921]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h926510094425921 : 926510094425921∈V := step 3 h3v 926510094425921 prime_926510094425921 (by decide) (miss 926510094425921 (by decide)) (by decide +kernel)
  have h6883 : 6883∈V := step 926510094425921 h926510094425921 6883 prime_6883 (by decide) (miss 6883 (by decide)) (by decide +kernel)
  have h1721 : 1721∈V := step 6883 h6883 1721 prime_1721 (by decide) (miss 1721 (by decide)) (by decide +kernel)
  have h41 : 41∈V := step 1721 h1721 41 prime_41 (by decide) (miss 41 (by decide)) (by decide +kernel)
  exact collide 1721 h1721 41 h41 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_32_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*32)=32) :
    ∃q∈([41,1721,6883,2243474489,22434744889,926510094425921]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h926510094425921 : 926510094425921∈V := step 3 h3v 926510094425921 prime_926510094425921 (by decide) (miss 926510094425921 (by decide)) (by decide +kernel)
  have h6883 : 6883∈V := step 926510094425921 h926510094425921 6883 prime_6883 (by decide) (miss 6883 (by decide)) (by decide +kernel)
  have h1721 : 1721∈V := step 6883 h6883 1721 prime_1721 (by decide) (miss 1721 (by decide)) (by decide +kernel)
  have h22434744889 : 22434744889∈V := step 926510094425921 h926510094425921 22434744889 prime_22434744889 (by decide) (miss 22434744889 (by decide)) (by decide +kernel)
  have h2243474489 : 2243474489∈V := step 22434744889 h22434744889 2243474489 prime_2243474489 (by decide) (miss 2243474489 (by decide)) (by decide +kernel)
  exact collide 1721 h1721 2243474489 h2243474489 (by decide) 41 prime_41 (by decide) (miss 41 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_32_3 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*32)=32) :
    ∃q∈([17,8941,1823963,2243474489,22434744889,926510094425921]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h926510094425921 : 926510094425921∈V := step 3 h3v 926510094425921 prime_926510094425921 (by decide) (miss 926510094425921 (by decide)) (by decide +kernel)
  have h22434744889 : 22434744889∈V := step 926510094425921 h926510094425921 22434744889 prime_22434744889 (by decide) (miss 22434744889 (by decide)) (by decide +kernel)
  have h2243474489 : 2243474489∈V := step 22434744889 h22434744889 2243474489 prime_2243474489 (by decide) (miss 2243474489 (by decide)) (by decide +kernel)
  have h1823963 : 1823963∈V := step 2243474489 h2243474489 1823963 prime_1823963 (by decide) (miss 1823963 (by decide)) (by decide +kernel)
  have h8941 : 8941∈V := step 1823963 h1823963 8941 prime_8941 (by decide) (miss 8941 (by decide)) (by decide +kernel)
  exact collide 1823963 h1823963 8941 h8941 (by decide) 17 prime_17 (by decide) (miss 17 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_33_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*33)=33) :
    ∃q∈([7,83,331,661]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h661 : 661∈V := step 3 h3v 661 prime_661 (by decide) (miss 661 (by decide)) (by decide +kernel)
  have h331 : 331∈V := step 661 h661 331 prime_331 (by decide) (miss 331 (by decide)) (by decide +kernel)
  have h83 : 83∈V := step 331 h331 83 prime_83 (by decide) (miss 83 (by decide)) (by decide +kernel)
  exact collide 3 h3v 83 h83 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_33_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*33)=33) :
    ∃q∈([67,401,8821,176419]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h176419 : 176419∈V := step 3 h3v 176419 prime_176419 (by decide) (miss 176419 (by decide)) (by decide +kernel)
  have h8821 : 8821∈V := step 176419 h176419 8821 prime_8821 (by decide) (miss 8821 (by decide)) (by decide +kernel)
  have h401 : 401∈V := step 8821 h8821 401 prime_401 (by decide) (miss 401 (by decide)) (by decide +kernel)
  exact collide 3 h3v 401 h401 (by decide) 67 prime_67 (by decide) (miss 67 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_33_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*33)=33) :
    ∃q∈([5,59,353,6353,25411,176419]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h176419 : 176419∈V := step 3 h3v 176419 prime_176419 (by decide) (miss 176419 (by decide)) (by decide +kernel)
  have h25411 : 25411∈V := step 3 h3v 25411 prime_25411 (by decide) (miss 25411 (by decide)) (by decide +kernel)
  have h6353 : 6353∈V := step 25411 h25411 6353 prime_6353 (by decide) (miss 6353 (by decide)) (by decide +kernel)
  have h353 : 353∈V := step 6353 h6353 353 prime_353 (by decide) (miss 353 (by decide)) (by decide +kernel)
  have h59 : 59∈V := step 353 h353 59 prime_59 (by decide) (miss 59 (by decide)) (by decide +kernel)
  exact collide 176419 h176419 59 h59 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_34_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*34)=34) :
    ∃q∈([5,1743831169]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h1743831169 : 1743831169∈V := step 3 h3v 1743831169 prime_1743831169 (by decide) (miss 1743831169 (by decide)) (by decide +kernel)
  exact collide 3 h3v 1743831169 h1743831169 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_34_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*34)=34) :
    ∃q∈([5,8539,68311,956353]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h956353 : 956353∈V := step 3 h3v 956353 prime_956353 (by decide) (miss 956353 (by decide)) (by decide +kernel)
  have h68311 : 68311∈V := step 956353 h956353 68311 prime_68311 (by decide) (miss 68311 (by decide)) (by decide +kernel)
  have h8539 : 8539∈V := step 68311 h68311 8539 prime_8539 (by decide) (miss 8539 (by decide)) (by decide +kernel)
  exact collide 3 h3v 8539 h8539 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_34_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*34)=34) :
    ∃q∈([7,8539,68311,956353]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h956353 : 956353∈V := step 3 h3v 956353 prime_956353 (by decide) (miss 956353 (by decide)) (by decide +kernel)
  have h68311 : 68311∈V := step 956353 h956353 68311 prime_68311 (by decide) (miss 68311 (by decide)) (by decide +kernel)
  have h8539 : 8539∈V := step 68311 h68311 8539 prime_8539 (by decide) (miss 8539 (by decide)) (by decide +kernel)
  exact collide 956353 h956353 8539 h8539 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_34_3 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*34)=34) :
    ∃q∈([7,956353,174383117,1743831169]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h956353 : 956353∈V := step 3 h3v 956353 prime_956353 (by decide) (miss 956353 (by decide)) (by decide +kernel)
  have h1743831169 : 1743831169∈V := step 3 h3v 1743831169 prime_1743831169 (by decide) (miss 1743831169 (by decide)) (by decide +kernel)
  have h174383117 : 174383117∈V := step 1743831169 h1743831169 174383117 prime_174383117 (by decide) (miss 174383117 (by decide)) (by decide +kernel)
  exact collide 956353 h956353 174383117 h174383117 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_34_4 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*34)=34) :
    ∃q∈([7,13,174383117,1743831169]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h1743831169 : 1743831169∈V := step 3 h3v 1743831169 prime_1743831169 (by decide) (miss 1743831169 (by decide)) (by decide +kernel)
  have h174383117 : 174383117∈V := step 1743831169 h1743831169 174383117 prime_174383117 (by decide) (miss 174383117 (by decide)) (by decide +kernel)
  have h13 : 13∈V := step 174383117 h174383117 13 prime_13 (by decide) (miss 13 (by decide)) (by decide +kernel)
  exact collide 174383117 h174383117 13 h13 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_35_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*35)=35) :
    ∃q∈([61,6709,374857981681]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h374857981681 : 374857981681∈V := step 3 h3v 374857981681 prime_374857981681 (by decide) (miss 374857981681 (by decide)) (by decide +kernel)
  have h6709 : 6709∈V := step 374857981681 h374857981681 6709 prime_6709 (by decide) (miss 6709 (by decide)) (by decide +kernel)
  exact collide 3 h3v 6709 h6709 (by decide) 61 prime_61 (by decide) (miss 61 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_35_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*35)=35) :
    ∃q∈([31,61,2851,374857981681]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h61 : 61∈V := step 3 h3v 61 prime_61 (by decide) (miss 61 (by decide)) (by decide +kernel)
  have h374857981681 : 374857981681∈V := step 3 h3v 374857981681 prime_374857981681 (by decide) (miss 374857981681 (by decide)) (by decide +kernel)
  have h2851 : 2851∈V := step 374857981681 h374857981681 2851 prime_2851 (by decide) (miss 2851 (by decide)) (by decide +kernel)
  exact collide 61 h61 2851 h2851 (by decide) 31 prime_31 (by decide) (miss 31 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_35_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*35)=35) :
    ∃q∈([5,239,6709,374857981681]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h374857981681 : 374857981681∈V := step 3 h3v 374857981681 prime_374857981681 (by decide) (miss 374857981681 (by decide)) (by decide +kernel)
  have h239 : 239∈V := step 374857981681 h374857981681 239 prime_239 (by decide) (miss 239 (by decide)) (by decide +kernel)
  have h6709 : 6709∈V := step 374857981681 h374857981681 6709 prime_6709 (by decide) (miss 6709 (by decide)) (by decide +kernel)
  exact collide 239 h239 6709 h6709 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_35_3 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*35)=35) :
    ∃q∈([23,137,547,2851,374857981681]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h547 : 547∈V := step 3 h3v 547 prime_547 (by decide) (miss 547 (by decide)) (by decide +kernel)
  have h137 : 137∈V := step 547 h547 137 prime_137 (by decide) (miss 137 (by decide)) (by decide +kernel)
  have h374857981681 : 374857981681∈V := step 3 h3v 374857981681 prime_374857981681 (by decide) (miss 374857981681 (by decide)) (by decide +kernel)
  have h2851 : 2851∈V := step 374857981681 h374857981681 2851 prime_2851 (by decide) (miss 2851 (by decide)) (by decide +kernel)
  exact collide 137 h137 2851 h2851 (by decide) 23 prime_23 (by decide) (miss 23 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_37_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*37)=37) :
    ∃q∈([17,271,18427]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h18427 : 18427∈V := step 3 h3v 18427 prime_18427 (by decide) (miss 18427 (by decide)) (by decide +kernel)
  have h271 : 271∈V := step 18427 h18427 271 prime_271 (by decide) (miss 271 (by decide)) (by decide +kernel)
  exact collide 18427 h18427 271 h271 (by decide) 17 prime_17 (by decide) (miss 17 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_37_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*37)=37) :
    ∃q∈([17,18427,56737873]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h18427 : 18427∈V := step 3 h3v 18427 prime_18427 (by decide) (miss 18427 (by decide)) (by decide +kernel)
  have h56737873 : 56737873∈V := step 3 h3v 56737873 prime_56737873 (by decide) (miss 56737873 (by decide)) (by decide +kernel)
  exact collide 18427 h18427 56737873 h56737873 (by decide) 17 prime_17 (by decide) (miss 17 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_37_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*37)=37) :
    ∃q∈([17,2243,53831,56737873]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h56737873 : 56737873∈V := step 3 h3v 56737873 prime_56737873 (by decide) (miss 56737873 (by decide)) (by decide +kernel)
  have h53831 : 53831∈V := step 56737873 h56737873 53831 prime_53831 (by decide) (miss 53831 (by decide)) (by decide +kernel)
  have h2243 : 2243∈V := step 53831 h53831 2243 prime_2243 (by decide) (miss 2243 (by decide)) (by decide +kernel)
  exact collide 56737873 h56737873 2243 h2243 (by decide) 17 prime_17 (by decide) (miss 17 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_37_3 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*37)=37) :
    ∃q∈([11,43,2243,53831,107671,56737873]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h107671 : 107671∈V := step 3 h3v 107671 prime_107671 (by decide) (miss 107671 (by decide)) (by decide +kernel)
  have h43 : 43∈V := step 107671 h107671 43 prime_43 (by decide) (miss 43 (by decide)) (by decide +kernel)
  have h56737873 : 56737873∈V := step 3 h3v 56737873 prime_56737873 (by decide) (miss 56737873 (by decide)) (by decide +kernel)
  have h53831 : 53831∈V := step 56737873 h56737873 53831 prime_53831 (by decide) (miss 53831 (by decide)) (by decide +kernel)
  have h2243 : 2243∈V := step 53831 h53831 2243 prime_2243 (by decide) (miss 2243 (by decide)) (by decide +kernel)
  exact collide 43 h43 2243 h2243 (by decide) 11 prime_11 (by decide) (miss 11 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_38_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*38)=38) :
    ∃q∈([7,25480398173]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h25480398173 : 25480398173∈V := step 3 h3v 25480398173 prime_25480398173 (by decide) (miss 25480398173 (by decide)) (by decide +kernel)
  exact square 25480398173 h25480398173 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel)

theorem clause_38_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*38)=38) :
    ∃q∈([5,10259,7878911,25480398173]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h25480398173 : 25480398173∈V := step 3 h3v 25480398173 prime_25480398173 (by decide) (miss 25480398173 (by decide)) (by decide +kernel)
  have h7878911 : 7878911∈V := step 25480398173 h25480398173 7878911 prime_7878911 (by decide) (miss 7878911 (by decide)) (by decide +kernel)
  have h10259 : 10259∈V := step 7878911 h7878911 10259 prime_10259 (by decide) (miss 10259 (by decide)) (by decide +kernel)
  exact collide 3 h3v 10259 h10259 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_38_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*38)=38) :
    ∃q∈([5,79,157,126227,5301533]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h5301533 : 5301533∈V := step 3 h3v 5301533 prime_5301533 (by decide) (miss 5301533 (by decide)) (by decide +kernel)
  have h126227 : 126227∈V := step 5301533 h5301533 126227 prime_126227 (by decide) (miss 126227 (by decide)) (by decide +kernel)
  have h157 : 157∈V := step 126227 h126227 157 prime_157 (by decide) (miss 157 (by decide)) (by decide +kernel)
  have h79 : 79∈V := step 157 h157 79 prime_79 (by decide) (miss 79 (by decide)) (by decide +kernel)
  exact collide 3 h3v 79 h79 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_39_0 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*39)=39) :
    ∃q∈([79,157]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h157 : 157∈V := step 3 h3v 157 prime_157 (by decide) (miss 157 (by decide)) (by decide +kernel)
  exact collide 3 h3v 157 h157 (by decide) 79 prime_79 (by decide) (miss 79 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_39_1 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*39)=39) :
    ∃q∈([19,2887]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h2887 : 2887∈V := step 3 h3v 2887 prime_2887 (by decide) (miss 2887 (by decide)) (by decide +kernel)
  exact square 2887 h2887 19 prime_19 (by decide) (miss 19 (by decide)) (by decide +kernel)

theorem clause_39_2 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*39)=39) :
    ∃q∈([7,461,10141]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h10141 : 10141∈V := step 3 h3v 10141 prime_10141 (by decide) (miss 10141 (by decide)) (by decide +kernel)
  have h461 : 461∈V := step 10141 h10141 461 prime_461 (by decide) (miss 461 (by decide)) (by decide +kernel)
  exact collide 3 h3v 461 h461 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_39_3 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*39)=39) :
    ∃q∈([11,461,10141]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h10141 : 10141∈V := step 3 h3v 10141 prime_10141 (by decide) (miss 10141 (by decide)) (by decide +kernel)
  have h461 : 461∈V := step 10141 h10141 461 prime_461 (by decide) (miss 461 (by decide)) (by decide +kernel)
  exact collide 10141 h10141 461 h461 (by decide) 11 prime_11 (by decide) (miss 11 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_39_4 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*39)=39) :
    ∃q∈([5,19,79,398581]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h79 : 79∈V := step 3 h3v 79 prime_79 (by decide) (miss 79 (by decide)) (by decide +kernel)
  have h398581 : 398581∈V := step 3 h3v 398581 prime_398581 (by decide) (miss 398581 (by decide)) (by decide +kernel)
  have h19 : 19∈V := step 398581 h398581 19 prime_19 (by decide) (miss 19 (by decide)) (by decide +kernel)
  exact collide 79 h79 19 h19 (by decide) 5 prime_5 (by decide) (miss 5 (by decide)) (by decide +kernel) (by decide +kernel)

theorem clause_39_5 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*39)=39) :
    ∃q∈([7,13,103,617,398581]:List ℕ),q∈S := by
  classical
  by_contra! miss
  obtain ⟨V,h3v,step,square,collide⟩ := OMA.Companion12Paths.graph hn hs h3 active
  have h398581 : 398581∈V := step 3 h3v 398581 prime_398581 (by decide) (miss 398581 (by decide)) (by decide +kernel)
  have h617 : 617∈V := step 398581 h398581 617 prime_617 (by decide) (miss 617 (by decide)) (by decide +kernel)
  have h103 : 103∈V := step 617 h617 103 prime_103 (by decide) (miss 103 (by decide)) (by decide +kernel)
  have h13 : 13∈V := step 103 h103 13 prime_13 (by decide) (miss 13 (by decide)) (by decide +kernel)
  exact collide 3 h3v 13 h13 (by decide) 7 prime_7 (by decide) (miss 7 (by decide)) (by decide +kernel) (by decide +kernel)

end OMA.Companion12Clauses

/- Disjoint lists of forced repeated primes give independent contributions to the cardinality. -/

namespace OMA.Companion12Disjoint

theorem count {S : Finset ℕ} (B : List (List ℕ)) (three : 3∈S)
    (clean : B.all (fun l => !l.contains 3) = true)
    (separation : B.Pairwise (fun l r => l.all (fun z => !r.contains z) = true))
    (hit : ∀l∈B,∃z∈l,z∈S) : B.length+1 ≤ S.card := by
  classical
  induction B generalizing S with
  | nil =>
    simpa using (Finset.card_pos.mpr ⟨3,three⟩)
  | cons l tail ih =>
    obtain ⟨x,hx,member⟩ := hit l List.mem_cons_self
    have lclean : 3∉l := by simpa using (List.all_eq_true.mp clean l List.mem_cons_self)
    have neq : 3≠x := by rintro rfl; exact lclean hx
    obtain ⟨apart,rest⟩ := List.pairwise_cons.mp separation
    have small : tail.length+1≤(S.erase x).card := by
      apply ih (S:=S.erase x)
      · exact Finset.mem_erase.mpr ⟨neq,three⟩
      · exact List.all_eq_true.mpr (fun r hr => List.all_eq_true.mp clean r (List.mem_cons_of_mem _ hr))
      · exact rest
      · intro r hr
        obtain ⟨y,hy,memY⟩ := hit r (List.mem_cons_of_mem _ hr)
        have notX : x∉r := by simpa using List.all_eq_true.mp (apart r hr) x hx
        exact ⟨y,hy,Finset.mem_erase.mpr ⟨by rintro rfl; exact notX hy,memY⟩⟩
    have sizes := Finset.card_erase_add_one member
    simp only [List.length_cons]
    omega

theorem reduce {e m d : ℕ} (active : e%(2*m)=m) (modulus : 2*d∣2*m)
    (residue : m%(2*d)=d) : e%(2*d)=d := by
  rw [←Nat.mod_mod_of_dvd e modulus,active,residue]

end OMA.Companion12Disjoint

/- Independent collision witnesses from the ordinary successor factors of 3^d+1. -/

namespace OMA.Companion12Rank

theorem at_21 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*21)=21) : 3≤S.card := by
  apply Companion12Disjoint.count [[7],
      [5,19,227,2269]] h3 (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨Companion12Clauses.clause_21_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_21_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide))⟩

theorem at_39 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*39)=39) : 5≤S.card := by
  apply Companion12Disjoint.count [[19,2887],
      [79,157],
      [11,461,10141],
      [7,13,103,617,398581]] h3 (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨Companion12Clauses.clause_39_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_5 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide))⟩

theorem at_195 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*195)=195) : 6≤S.card := by
  apply Companion12Disjoint.count [[19,2887],
      [31,61],
      [79,157],
      [11,461,10141],
      [7,13,103,617,398581]] h3 (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨Companion12Clauses.clause_39_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_15_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_5 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide))⟩

theorem at_1365 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*1365)=1365) : 7≤S.card := by
  apply Companion12Disjoint.count [[7],
      [19,2887],
      [31,61],
      [79,157],
      [11,461,10141],
      [5,239,6709,374857981681]] h3 (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨Companion12Clauses.clause_21_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_15_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_35_2 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide))⟩

theorem at_15015 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*15015)=15015) : 8≤S.card := by
  apply Companion12Disjoint.count [[7],
      [19,2887],
      [31,61],
      [79,157],
      [11,461,10141],
      [5,239,6709,374857981681],
      [67,401,8821,176419]] h3 (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨Companion12Clauses.clause_21_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_15_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_35_2 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_33_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide))⟩

theorem at_435435 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*435435)=435435) : 9≤S.card := by
  apply Companion12Disjoint.count [[7],
      [19,2887],
      [31,61],
      [79,157],
      [5,2692999,5385997],
      [11,461,10141],
      [67,401,8821,176419],
      [23,137,547,2851,374857981681]] h3 (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨Companion12Clauses.clause_21_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_15_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_29_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_33_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_35_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide))⟩

theorem at_13498485 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*13498485)=13498485) : 10≤S.card := by
  apply Companion12Disjoint.count [[7],
      [19,2887],
      [31,61],
      [79,157],
      [5,2692999,5385997],
      [11,461,10141],
      [67,401,8821,176419],
      [17,8941,1823963,2243474489,22434744889],
      [23,137,547,2851,374857981681]] h3 (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨Companion12Clauses.clause_21_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_15_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_29_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_33_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_31_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_35_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide))⟩

theorem at_499443945 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%(2*499443945)=499443945) : 11≤S.card := by
  apply Companion12Disjoint.count [[7],
      [19,2887],
      [31,61],
      [79,157],
      [5,2692999,5385997],
      [11,461,10141],
      [17,271,18427],
      [67,401,8821,176419],
      [23,137,547,2851,374857981681],
      [41,1721,6883,2243474489,22434744889]] h3 (by decide +kernel) (by decide +kernel)
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,forall_const,and_true]
  exact ⟨Companion12Clauses.clause_21_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_15_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_29_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_39_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_37_0 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_33_1 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_35_3 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide)),
    Companion12Clauses.clause_31_2 hn hs h3 (Companion12Disjoint.reduce active (by decide) (by decide))⟩

end OMA.Companion12Rank

/- Bounds for the first four repeated odd primes other than three when
the exponent of three is an odd multiple of 39. -/
namespace OMA.Companion12Sizes
open Finset
open OMA.Companion12Clauses

private theorem below {S : Finset ℕ} (X : ℕ) (B : List (List ℕ))
    (h3 : 3∈S) (hx : 3≤X)
    (clean : B.all (fun l => !l.contains 3) = true)
    (sep : B.Pairwise (fun l r => l.all (fun z => !r.contains z) = true))
    (cap : B.all (fun l => l.all (fun q => decide (q≤X))) = true)
    (hit : ∀l∈B,∃p∈l,p∈S) :
    B.length ≤ ((S.filter (fun p => p≤X)).erase 3).card := by
  let W := S.filter (fun p => p≤X)
  have thr : 3∈W := mem_filter.mpr ⟨h3,hx⟩
  have cnt := OMA.Companion12Disjoint.count (S:=W) B thr clean sep (by
    intro l hl
    obtain ⟨p,hp,hm⟩ := hit l hl
    have pmax := List.all_eq_true.mp (List.all_eq_true.mp cap l hl) p hp
    exact ⟨p,hp,mem_filter.mpr ⟨hm,of_decide_eq_true pmax⟩⟩)
  have drop := card_erase_add_one thr
  change B.length≤(W.erase 3).card
  omega

theorem bounds_39 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (active : n.factorization 3%78=39) :
    1 ≤ ((S.filter (fun p => p≤157)).erase 3).card ∧
    2 ≤ ((S.filter (fun p => p≤2887)).erase 3).card ∧
    3 ≤ ((S.filter (fun p => p≤10141)).erase 3).card ∧
    4 ≤ ((S.filter (fun p => p≤398581)).erase 3).card := by
  have a := clause_39_0 hn hs h3 active
  have b := clause_39_1 hn hs h3 active
  have c := clause_39_3 hn hs h3 active
  have d := clause_39_5 hn hs h3 active
  refine ⟨?_,?_,?_,?_⟩
  · apply below 157 [[79,157]] h3 (by decide) (by decide) (by decide) (by decide)
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl
    exact a
  · apply below 2887 [[79,157],[19,2887]] h3 (by decide) (by decide) (by decide) (by decide)
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl <;> assumption
  · apply below 10141 [[79,157],[19,2887],[11,461,10141]] h3 (by decide) (by decide) (by decide) (by decide)
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl <;> assumption
  · apply below 398581 [[79,157],[19,2887],[11,461,10141],[7,13,103,617,398581]] h3 (by decide) (by decide) (by decide) (by decide)
    intro l hl
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;> assumption

end OMA.Companion12Sizes

/- A two-prime repeated support leaves 42 possible exponent-row and companion pairs. -/

namespace OMA.Companion12PairProfile
open Finset OMA.Companion12Clauses

private theorem extract {S : Finset ℕ} {c : ℕ} {L : List ℕ}
    (sub : S⊆{3,c}) (n3 : 3∉L) (hit : ∃q∈L,q∈S) : c∈L := by
  obtain ⟨q,hm,hq⟩ := hit
  rcases mem_insert.mp (sub hq) with eq | rest
  · exact False.elim (n3 (eq ▸ hm))
  · exact (mem_singleton.mp rest) ▸ hm

section
variable {n c : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀q,q∈S ↔ q.Prime ∧ q≠2 ∧ q^2∣n)
    (h3 : 3∈S) (sub : S⊆{3,c})
include hn hs h3 sub

theorem row_6 (active : n.factorization 3%(2*6)=6) :
    c∈([5,19,37,73]:List ℕ) := by
  exact extract sub (by decide) (clause_6_0 hn hs h3 active)

theorem row_8 (active : n.factorization 3%(2*8)=8) :
    c∈([7,97,193]:List ℕ) := by
  exact extract sub (by decide) (clause_8_0 hn hs h3 active)

theorem row_9 (active : n.factorization 3%(2*9)=9) :
    c∈([19,37]:List ℕ) := by
  exact extract sub (by decide) (clause_9_0 hn hs h3 active)

theorem row_10 (active : n.factorization 3%(2*10)=10) :
    c∈([5]:List ℕ) := by
  exact extract sub (by decide) (clause_10_0 hn hs h3 active)

theorem row_12 (active : n.factorization 3%(2*12)=12) :
    c∈([7,41,6481]:List ℕ) := by
  exact extract sub (by decide) (clause_12_0 hn hs h3 active)

theorem row_14 (active : n.factorization 3%(2*14)=14) :
    c∈([5]:List ℕ) := by
  have intersect : ∀q∈([5,29]:List ℕ), q∈([5,2749,16493]:List ℕ) → q∈([5]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_14_0 hn hs h3 active))
    (extract sub (by decide) (clause_14_1 hn hs h3 active))

theorem row_15 (active : n.factorization 3%(2*15)=15) :
    c∈([31,61]:List ℕ) := by
  exact extract sub (by decide) (clause_15_0 hn hs h3 active)

theorem row_16 (active : n.factorization 3%(2*16)=16) :
    c∈([31,61,21523361]:List ℕ) := by
  exact extract sub (by decide) (clause_16_0 hn hs h3 active)

theorem row_17 (active : n.factorization 3%(2*17)=17) :
    c∈([7]:List ℕ) := by
  have intersect : ∀q∈([7,307,1021]:List ℕ), q∈([7,13,103,307]:List ℕ) → q∈([7,13,103,1021]:List ℕ) → q∈([7]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_17_0 hn hs h3 active))
    (extract sub (by decide) (clause_17_1 hn hs h3 active))
    (extract sub (by decide) (clause_17_2 hn hs h3 active))

theorem row_20 (active : n.factorization 3%(2*20)=20) :
    c∈([10630441,21260881,42521761]:List ℕ) := by
  have intersect : ∀q∈([7,41,139,10630441,21260881,42521761]:List ℕ), q∈([5,139,38239,10630441,21260881,42521761]:List ℕ) → q∈([5,239,38239,10630441,21260881,42521761]:List ℕ) → q∈([10630441,21260881,42521761]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_20_0 hn hs h3 active))
    (extract sub (by decide) (clause_20_1 hn hs h3 active))
    (extract sub (by decide) (clause_20_2 hn hs h3 active))

theorem row_21 (active : n.factorization 3%(2*21)=21) :
    c∈([]:List ℕ) := by
  have intersect : ∀q∈([7]:List ℕ), q∈([5,19,227,2269]:List ℕ) → q∈([]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_21_0 hn hs h3 active))
    (extract sub (by decide) (clause_21_1 hn hs h3 active))

theorem row_22 (active : n.factorization 3%(2*22)=22) :
    c∈([3067,570461]:List ℕ) := by
  have intersect : ∀q∈([5,59,3067,570461]:List ℕ), q∈([7,13,3067,5501,570461]:List ℕ) → q∈([3067,570461]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_22_0 hn hs h3 active))
    (extract sub (by decide) (clause_22_1 hn hs h3 active))

theorem row_23 (active : n.factorization 3%(2*23)=23) :
    c∈([5,79,98519,74480363,23535794707]:List ℕ) := by
  exact extract sub (by decide) (clause_23_0 hn hs h3 active)

theorem row_25 (active : n.factorization 3%(2*25)=25) :
    c∈([22996651]:List ℕ) := by
  have intersect : ∀q∈([7,223,22996651]:List ℕ), q∈([5,19,29,151,22996651]:List ℕ) → q∈([22996651]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_25_0 hn hs h3 active))
    (extract sub (by decide) (clause_25_1 hn hs h3 active))

theorem row_26 (active : n.factorization 3%(2*26)=26) :
    c∈([5,266442959,4795973261]:List ℕ) := by
  exact extract sub (by decide) (clause_26_0 hn hs h3 active)

theorem row_28 (active : n.factorization 3%(2*28)=28) :
    c∈([7,3121,430697]:List ℕ) := by
  have intersect : ∀q∈([7,41,3121,430697]:List ℕ), q∈([7,223,3121,430697]:List ℕ) → q∈([7,3121,430697]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_28_0 hn hs h3 active))
    (extract sub (by decide) (clause_28_1 hn hs h3 active))

theorem row_29 (active : n.factorization 3%(2*29)=29) :
    c∈([5,2692999,5385997]:List ℕ) := by
  exact extract sub (by decide) (clause_29_0 hn hs h3 active)

theorem row_31 (active : n.factorization 3%(2*31)=31) :
    c∈([]:List ℕ) := by
  have intersect : ∀q∈([5,2243474489,22434744889]:List ℕ), q∈([7,41,1721,6883]:List ℕ) → q∈([41,1721,6883,2243474489,22434744889]:List ℕ) → q∈([17,8941,1823963,2243474489,22434744889]:List ℕ) → q∈([]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_31_0 hn hs h3 active))
    (extract sub (by decide) (clause_31_1 hn hs h3 active))
    (extract sub (by decide) (clause_31_2 hn hs h3 active))
    (extract sub (by decide) (clause_31_3 hn hs h3 active))

theorem row_32 (active : n.factorization 3%(2*32)=32) :
    c∈([926510094425921]:List ℕ) := by
  have intersect : ∀q∈([5,2243474489,22434744889,926510094425921]:List ℕ), q∈([7,41,1721,6883,926510094425921]:List ℕ) → q∈([41,1721,6883,2243474489,22434744889,926510094425921]:List ℕ) → q∈([17,8941,1823963,2243474489,22434744889,926510094425921]:List ℕ) → q∈([926510094425921]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_32_0 hn hs h3 active))
    (extract sub (by decide) (clause_32_1 hn hs h3 active))
    (extract sub (by decide) (clause_32_2 hn hs h3 active))
    (extract sub (by decide) (clause_32_3 hn hs h3 active))

theorem row_33 (active : n.factorization 3%(2*33)=33) :
    c∈([]:List ℕ) := by
  have intersect : ∀q∈([7,83,331,661]:List ℕ), q∈([67,401,8821,176419]:List ℕ) → q∈([5,59,353,6353,25411,176419]:List ℕ) → q∈([]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_33_0 hn hs h3 active))
    (extract sub (by decide) (clause_33_1 hn hs h3 active))
    (extract sub (by decide) (clause_33_2 hn hs h3 active))

theorem row_34 (active : n.factorization 3%(2*34)=34) :
    c∈([]:List ℕ) := by
  have intersect : ∀q∈([5,1743831169]:List ℕ), q∈([5,8539,68311,956353]:List ℕ) → q∈([7,8539,68311,956353]:List ℕ) → q∈([7,956353,174383117,1743831169]:List ℕ) → q∈([7,13,174383117,1743831169]:List ℕ) → q∈([]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_34_0 hn hs h3 active))
    (extract sub (by decide) (clause_34_1 hn hs h3 active))
    (extract sub (by decide) (clause_34_2 hn hs h3 active))
    (extract sub (by decide) (clause_34_3 hn hs h3 active))
    (extract sub (by decide) (clause_34_4 hn hs h3 active))

theorem row_35 (active : n.factorization 3%(2*35)=35) :
    c∈([374857981681]:List ℕ) := by
  have intersect : ∀q∈([61,6709,374857981681]:List ℕ), q∈([31,61,2851,374857981681]:List ℕ) → q∈([5,239,6709,374857981681]:List ℕ) → q∈([23,137,547,2851,374857981681]:List ℕ) → q∈([374857981681]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_35_0 hn hs h3 active))
    (extract sub (by decide) (clause_35_1 hn hs h3 active))
    (extract sub (by decide) (clause_35_2 hn hs h3 active))
    (extract sub (by decide) (clause_35_3 hn hs h3 active))

theorem row_37 (active : n.factorization 3%(2*37)=37) :
    c∈([]:List ℕ) := by
  have intersect : ∀q∈([17,271,18427]:List ℕ), q∈([17,18427,56737873]:List ℕ) → q∈([17,2243,53831,56737873]:List ℕ) → q∈([11,43,2243,53831,107671,56737873]:List ℕ) → q∈([]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_37_0 hn hs h3 active))
    (extract sub (by decide) (clause_37_1 hn hs h3 active))
    (extract sub (by decide) (clause_37_2 hn hs h3 active))
    (extract sub (by decide) (clause_37_3 hn hs h3 active))

theorem row_38 (active : n.factorization 3%(2*38)=38) :
    c∈([]:List ℕ) := by
  have intersect : ∀q∈([7,25480398173]:List ℕ), q∈([5,10259,7878911,25480398173]:List ℕ) → q∈([5,79,157,126227,5301533]:List ℕ) → q∈([]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_38_0 hn hs h3 active))
    (extract sub (by decide) (clause_38_1 hn hs h3 active))
    (extract sub (by decide) (clause_38_2 hn hs h3 active))

theorem row_39 (active : n.factorization 3%(2*39)=39) :
    c∈([]:List ℕ) := by
  have intersect : ∀q∈([79,157]:List ℕ), q∈([19,2887]:List ℕ) → q∈([7,461,10141]:List ℕ) → q∈([11,461,10141]:List ℕ) → q∈([5,19,79,398581]:List ℕ) → q∈([7,13,103,617,398581]:List ℕ) → q∈([]:List ℕ) := by decide
  exact intersect c
    (extract sub (by decide) (clause_39_0 hn hs h3 active))
    (extract sub (by decide) (clause_39_1 hn hs h3 active))
    (extract sub (by decide) (clause_39_2 hn hs h3 active))
    (extract sub (by decide) (clause_39_3 hn hs h3 active))
    (extract sub (by decide) (clause_39_4 hn hs h3 active))
    (extract sub (by decide) (clause_39_5 hn hs h3 active))

theorem pair {d : ℕ} (hd : d∈([6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39]:List ℕ))
    (active : n.factorization 3%(2*d)=d) :
    (d,c)∈([(6,5),(6,19),(6,37),(6,73),(8,7),(8,97),(8,193),(9,19),(9,37),(10,5),(12,7),(12,41),(12,6481),(14,5),(15,31),(15,61),(16,31),(16,61),(16,21523361),(17,7),(20,10630441),(20,21260881),(20,42521761),(22,3067),(22,570461),(23,5),(23,79),(23,98519),(23,74480363),(23,23535794707),(25,22996651),(26,5),(26,266442959),(26,4795973261),(28,7),(28,3121),(28,430697),(29,5),(29,2692999),(29,5385997),(32,926510094425921),(35,374857981681)]:List (ℕ×ℕ)) := by
  let P : List (ℕ×ℕ) := [(6,5),(6,19),(6,37),(6,73),(8,7),(8,97),(8,193),(9,19),(9,37),(10,5),(12,7),(12,41),(12,6481),(14,5),(15,31),(15,61),(16,31),(16,61),(16,21523361),(17,7),(20,10630441),(20,21260881),(20,42521761),(22,3067),(22,570461),(23,5),(23,79),(23,98519),(23,74480363),(23,23535794707),(25,22996651),(26,5),(26,266442959),(26,4795973261),(28,7),(28,3121),(28,430697),(29,5),(29,2692999),(29,5385997),(32,926510094425921),(35,374857981681)]
  change (d,c)∈P
  have mapRow (u : ℕ) (L : List ℕ) (test : ∀q∈L,(u,q)∈P) (hit : c∈L) :
      (u,c)∈P := test c hit
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact mapRow 6 [5,19,37,73] (by decide) (row_6 hn hs h3 sub active)
  · exact mapRow 8 [7,97,193] (by decide) (row_8 hn hs h3 sub active)
  · exact mapRow 9 [19,37] (by decide) (row_9 hn hs h3 sub active)
  · exact mapRow 10 [5] (by decide) (row_10 hn hs h3 sub active)
  · exact mapRow 12 [7,41,6481] (by decide) (row_12 hn hs h3 sub active)
  · exact mapRow 14 [5] (by decide) (row_14 hn hs h3 sub active)
  · exact mapRow 15 [31,61] (by decide) (row_15 hn hs h3 sub active)
  · exact mapRow 16 [31,61,21523361] (by decide) (row_16 hn hs h3 sub active)
  · exact mapRow 17 [7] (by decide) (row_17 hn hs h3 sub active)
  · exact mapRow 20 [10630441,21260881,42521761] (by decide) (row_20 hn hs h3 sub active)
  · exact mapRow 21 [] (by decide) (row_21 hn hs h3 sub active)
  · exact mapRow 22 [3067,570461] (by decide) (row_22 hn hs h3 sub active)
  · exact mapRow 23 [5,79,98519,74480363,23535794707] (by decide) (row_23 hn hs h3 sub active)
  · exact mapRow 25 [22996651] (by decide) (row_25 hn hs h3 sub active)
  · exact mapRow 26 [5,266442959,4795973261] (by decide) (row_26 hn hs h3 sub active)
  · exact mapRow 28 [7,3121,430697] (by decide) (row_28 hn hs h3 sub active)
  · exact mapRow 29 [5,2692999,5385997] (by decide) (row_29 hn hs h3 sub active)
  · exact mapRow 31 [] (by decide) (row_31 hn hs h3 sub active)
  · exact mapRow 32 [926510094425921] (by decide) (row_32 hn hs h3 sub active)
  · exact mapRow 33 [] (by decide) (row_33 hn hs h3 sub active)
  · exact mapRow 34 [] (by decide) (row_34 hn hs h3 sub active)
  · exact mapRow 35 [374857981681] (by decide) (row_35 hn hs h3 sub active)
  · exact mapRow 37 [] (by decide) (row_37 hn hs h3 sub active)
  · exact mapRow 38 [] (by decide) (row_38 hn hs h3 sub active)
  · exact mapRow 39 [] (by decide) (row_39 hn hs h3 sub active)

end
end OMA.Companion12PairProfile

/- First-layer ordinary children and the joint repeated-prime valuation. -/

/- The binary component and the shifts of its ordinary prime divisors all
occur at distinct indices in the unitary divisor sum. -/

namespace OMA.ThreeJointSource
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect prod_eq_two_mul)

theorem source {n a : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (ha : a = padicValNat 2 n) :
    let K := 2^a+1
    let R := (K.primeFactors.erase 2) \ S
    let D := ∏ q∈R,(q+1)
    0<a ∧ Odd K ∧ (∀q∈R,q.Prime ∧ q≠2 ∧ q∣K ∧ q∈n.primeFactors ∧
        n.factorization q=1) ∧ K*D∣2*n := by
  intro K R D
  have af : a = n.factorization 2 := by rwa [Nat.factorization_def n Nat.prime_two]
  have dn := two_dvd_of_isUnitaryPerfect hn
  have two : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,dn,hn.2.ne'⟩
  have apos : 0<a := af ▸ Nat.prime_two.factorization_pos_of_dvd hn.2.ne' dn
  have ep : 2∣2^a := dvd_pow_self _ apos.ne'
  have kodd : Odd K := by
    obtain ⟨t,ht⟩ := ep
    exact ⟨t,by dsimp [K]; omega⟩
  have evenTerm : K ∣ 2*n := by
    rw [←prod_eq_two_mul hn]
    simpa only [K,af,Nat.add_comm 1] using
      (dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) two)
  have roots (q : ℕ) (hq : q∈R) : q.Prime ∧ q≠2 ∧ q∣K ∧ q∈n.primeFactors ∧
      n.factorization q=1 := by
    obtain ⟨hq',outside⟩ := mem_sdiff.mp hq
    obtain ⟨no2,mem⟩ := mem_erase.mp hq'
    obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have nodiv : ¬q∣2 := fun h => no2 ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h)
    have qn := (pr.dvd_mul.mp (dv.trans evenTerm)).resolve_left nodiv
    have positive := pr.factorization_pos_of_dvd hn.2.ne' qn
    have upper : ¬2≤n.factorization q := fun hi => outside ((hS q).mpr
      ⟨pr,no2,(pr.pow_dvd_iff_le_factorization hn.2.ne').mpr hi⟩)
    exact ⟨pr,no2,dv,Nat.mem_primeFactors.mpr ⟨pr,qn,hn.2.ne'⟩,by omega⟩
  refine ⟨apos,kodd,roots,?_⟩
  have disj : 2∉R := fun h => (roots _ h).2.1 rfl
  have sub : insert 2 R ⊆ n.primeFactors := insert_subset two (fun q hq => (roots q hq).2.2.2.1)
  have all := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [prod_eq_two_mul hn,prod_insert disj,←af] at all
  have eqn : (∏q∈R,(1+q^n.factorization q)) = D := by
    apply prod_congr rfl
    intro q hq
    simp [(roots q hq).2.2.2.2,Nat.add_comm]
  rw [eqn] at all
  simpa only [K,Nat.add_comm 1] using all

end OMA.ThreeJointSource

/- The joint contribution of two factors to an odd prime-power core. -/

open Finset

namespace OMA.ThreeJointValuations

theorem joint {K D n : ℕ} {S : Finset ℕ}
    (hK : 0 < K) (hD : 0 < D) (hn : 0 < n) (h : K * D ∣ 2 * n)
    (hs : ∀ z ∈ S, z.Prime ∧ z ≠ 2) :
    (∏ z ∈ S, z ^ (K*D).factorization z) =
      Nat.gcd (K*D) (∏ z ∈ S, z ^ n.factorization z) ∧
    (∏ z ∈ S, z ^ (K*D).factorization z) =
      (∏ z ∈ S, z ^ K.factorization z) * (∏ z ∈ S, z ^ D.factorization z) := by
  have pos (e : ℕ → ℕ) : 0 < ∏ z ∈ S, z ^ e z :=
    Finset.prod_pos fun z hz => pow_pos (hs z hz).1.pos _
  have val (e : ℕ → ℕ) {r : ℕ} (hr : r.Prime) :
      (∏ z ∈ S, z ^ e z).factorization r = if r ∈ S then e r else 0 := by
    rw [Nat.factorization_prod_apply (fun z hz => pow_ne_zero _ (hs z hz).1.ne_zero)]
    have off {z : ℕ} (hz : z ∈ S) (hneq : z ≠ r) : (z ^ e z).factorization r = 0 :=
      Nat.factorization_eq_zero_of_not_dvd fun hit => hneq
        ((Nat.prime_dvd_prime_iff_eq hr (hs z hz).1).mp (hr.dvd_of_dvd_pow hit)).symm
    by_cases mem : r ∈ S
    · rw [if_pos mem, Finset.sum_eq_single_of_mem r mem (fun z hz hneq => off hz hneq),
        Nat.factorization_pow_self hr]
    · rw [if_neg mem]
      exact Finset.sum_eq_zero fun z hz => off hz (fun hzr => mem (hzr ▸ hz))
  constructor
  · apply Nat.eq_of_factorization_eq (pos _).ne' (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hK hD)).ne'
    intro r
    rw [Nat.factorization_gcd (Nat.mul_pos hK hD).ne' (pos _).ne', Finsupp.inf_apply]
    by_cases hr : r.Prime
    · rw [val _ hr, val _ hr]
      by_cases hin : r ∈ S
      · simp only [if_pos hin]
        have le := (Nat.factorization_le_iff_dvd (Nat.mul_pos hK hD).ne'
          (Nat.mul_pos (by decide : 0 < 2) hn).ne').2 h r
        have dz : ¬r ∣ 2 := fun hit => (hs r hin).2
          ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp hit)
        rw [Nat.factorization_mul (by decide : 2 ≠ 0) hn.ne', Finsupp.add_apply,
          Nat.factorization_eq_zero_of_not_dvd dz, zero_add] at le
        exact (min_eq_left le).symm
      · simp [hin]
    · simp [Nat.factorization_eq_zero_of_not_prime _ hr]
  · rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro z hz
    rw [Nat.factorization_mul hK.ne' hD.ne', Finsupp.add_apply, pow_add]

end OMA.ThreeJointValuations

/- Bounds on binary seed roots in terms of the odd parts of their successors. -/

namespace OMA.ThreeRootOddPart
open Finset

private theorem odd_root_mod_eight {a q : ℕ} (ha : Odd a) (hp : q.Prime) (h5 : 5 ≤ q)
    (hd : q ∣ 2 ^ a + 1) : q % 8 = 1 ∨ q % 8 = 3 := by
  let _ : Fact q.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  apply (ZMod.exists_sq_eq_neg_two_iff (by omega : q ≠ 2)).mp
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ (2*k+1) + 1) q).mpr hd
  push_cast at hz
  refine ⟨(2 : ZMod q) ^ (k+1), ?_⟩
  rw [← pow_add, show k+1+(k+1)=2*k+1+1 by omega, pow_succ]
  linear_combination -2 * hz

private theorem factor_of_mod_four {q : ℕ} (h5 : 5 ≤ q) (hm : q % 4 = 1) :
    q ≤ ((q+1) / 2 ^ ((q+1).factorization 2)) ^ 2 := by
  have val : (q+1).factorization 2 = 1 := by
    have lo := Nat.prime_two.factorization_pos_of_dvd (by omega : q+1≠0)
      (by omega : 2 ∣ q+1)
    have hi : ¬ 2 ≤ (q+1).factorization 2 := fun h =>
      (by omega : ¬ 4 ∣ q+1) ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mpr h)
    omega
  rw [val, pow_one, pow_two]
  have bigger : 2 ≤ (q+1)/2 := by omega
  have cross := Nat.mul_le_mul_right ((q+1)/2) bigger
  omega

private theorem factor_of_mod_eight {q : ℕ} (h5 : 5 ≤ q) (h11 : q ≠ 11)
    (hm : q % 8 = 3) : q ≤ ((q+1) / 2 ^ ((q+1).factorization 2)) ^ 2 := by
  have val : (q+1).factorization 2 = 2 := by
    have lo : 2 ≤ (q+1).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mp (by omega : 4 ∣ q+1)
    have hi : ¬ 3 ≤ (q+1).factorization 2 := fun h =>
      (by omega : ¬ 8 ∣ q+1) ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : q+1≠0)).mpr h)
    omega
  rw [val, show (2:ℕ)^2=4 by decide, pow_two]
  have bigger : 4 ≤ (q+1)/4 := by omega
  have cross := Nat.mul_le_mul_right ((q+1)/4) bigger
  omega

/-- Except for eleven at odd exponents, each root is at most the square of the
odd part of its successor. -/
theorem exact_bound {a : ℕ} (R : Finset ℕ)
    (roots : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ q ∣ 2 ^ a + 1)
    (branch : Even a ∨ 11 ∉ R) :
    (∏ q ∈ R, q) ≤ (∏ q ∈ R, (q+1) / 2 ^ ((q+1).factorization 2)) ^ 2 := by
  rw [pow_two, ← prod_mul_distrib]
  apply prod_le_prod'
  intro q hq
  obtain ⟨pq, q5, hd⟩ := roots q hq
  rw [← pow_two]
  rcases Nat.even_or_odd a with even | odd
  · apply factor_of_mod_four q5
    exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.mod_four_of_dvd_one_add_pow_even pq
      (by omega) even (by simpa only [Nat.add_comm 1] using hd)
  · have neven : ¬ Even a := by
      rintro ⟨u, hu⟩
      obtain ⟨v, hv⟩ := odd
      omega
    have exc := branch.resolve_left neven
    have neq : q ≠ 11 := fun h => exc (h ▸ hq)
    rcases odd_root_mod_eight odd pq q5 hd with h | h
    · exact factor_of_mod_four q5 (by omega)
    · exact factor_of_mod_eight q5 neq h

/-- Eleven has successor with odd part three, producing the sole possible loss. -/
theorem universal {a : ℕ} (R : Finset ℕ)
    (roots : ∀ q ∈ R, q.Prime ∧ 5 ≤ q ∧ q ∣ 2 ^ a + 1) :
    9 * (∏ q ∈ R, q) ≤ 11 * (∏ q ∈ R, (q+1) / 2 ^ ((q+1).factorization 2)) ^ 2 := by
  let y (q : ℕ) := (q+1) / 2 ^ ((q+1).factorization 2)
  change 9*(∏ q ∈ R,q) ≤ 11*(∏ q ∈ R,y q)^2
  by_cases h11 : 11 ∈ R
  · have rest : (∏ q ∈ R.erase 11,q) ≤ (∏ q ∈ R.erase 11,y q)^2 :=
      exact_bound (R.erase 11) (fun q hq => roots q (mem_of_mem_erase hq))
        (Or.inr (notMem_erase 11 R))
    have px : 11*(∏ q ∈ R.erase 11,q) = (∏ q ∈ R,q) := mul_prod_erase R id h11
    have py := mul_prod_erase R y h11
    have eleven : y 11 = 3 := by decide +kernel
    rw [← px, ← py, eleven]
    calc
      9*(11*(∏ q ∈ R.erase 11,q)) = 99*(∏ q ∈ R.erase 11,q) := by ring
      _ ≤ 99*(∏ q ∈ R.erase 11,y q)^2 := Nat.mul_le_mul_left _ rest
      _ = _ := by ring
  · exact Nat.mul_le_mul (by decide) (exact_bound R roots (Or.inr h11))

end OMA.ThreeRootOddPart

/- Split any divisor of twice the number into its dyadic, repeated, and
ordinary factors. The odd-part map commutes with finite products. -/

namespace OMA.ThreeRootOddProduct
open Finset

theorem split {n N : ℕ} {S : Finset ℕ} (hn : 0<n) (hN : 0<N)
    (hdiv : N∣2*n) (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    N = 2^N.factorization 2 * (∏z∈S,z^N.factorization z) *
      ∏p∈(N.primeFactors.erase 2)\S,p := by
  let O := (N.primeFactors.erase 2)\S
  have no2 : 2∉S := fun h => ((hS _).mp h).2.1 rfl
  have ds : Disjoint (insert 2 S) O := by
    refine disjoint_left.mpr fun p hp ho => ?_
    obtain ⟨her,hS'⟩ := mem_sdiff.mp ho
    rcases mem_insert.mp hp with hit | hit
    · exact (mem_erase.mp her).1 hit
    · exact hS' hit
  have cover : N.primeFactors ⊆ insert 2 S ∪ O := by
    intro p hp
    by_cases h2 : p=2
    · exact mem_union_left _ (mem_insert.mpr (Or.inl h2))
    by_cases hs : p∈S
    · exact mem_union_left _ (mem_insert.mpr (Or.inr hs))
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_erase.mpr ⟨h2,hp⟩,hs⟩)
  have simple (p : ℕ) (hp : p∈O) : N.factorization p=1 := by
    obtain ⟨her,out⟩ := mem_sdiff.mp hp
    obtain ⟨p2,mem⟩ := mem_erase.mp her
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp mem
    have np2 : ¬p∣2 := fun h => p2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
    have cap := (Nat.factorization_le_iff_dvd hN.ne' (by positivity : 2*n≠0)).mpr hdiv p
    rw [Nat.factorization_mul (by decide) hn.ne', Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd np2, zero_add] at cap
    have nonrep : ¬2≤n.factorization p := fun h => out
      ((hS p).mpr ⟨prime,p2,(prime.pow_dvd_iff_le_factorization hn.ne').mpr h⟩)
    have positive := prime.factorization_pos_of_dvd hN.ne' dv
    omega
  calc
    N = ∏p∈N.primeFactors,p^N.factorization p := Nat.prod_primeFactors_pow_factorization hN.ne'
    _ = ∏p∈insert 2 S ∪ O,p^N.factorization p := by
      apply prod_subset cover
      intro p _ hp
      have hz : N.factorization p=0 := Finsupp.notMem_support_iff.mp (by simpa using hp)
      rw [hz,pow_zero]
    _ = _ := by
      rw [prod_union ds, prod_insert no2]
      congr 1
      exact prod_congr rfl (fun p hp => by rw [simple p hp, pow_one])

theorem oddPart {n N : ℕ} {S : Finset ℕ} (hn : 0<n) (hN : 0<N) (hdiv : N∣2*n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) :
    N / 2^N.factorization 2 = (∏z∈S,z^N.factorization z) *
      ∏p∈(N.primeFactors.erase 2)\S,p := by
  have e := split hn hN hdiv hS
  rw [mul_assoc] at e
  exact Nat.div_eq_of_eq_mul_right (by positivity) e

theorem odd {n N : ℕ} {S : Finset ℕ} (hn : 0<n) (hN : 0<N) (hdiv : N∣2*n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hodd : Odd N) :
    N = (∏z∈S,z^N.factorization z) * ∏p∈N.primeFactors\S,p := by
  have no2 : ¬2∣N := by obtain ⟨k,hk⟩ := hodd; omega
  have out : 2∉N.primeFactors := fun h => no2 (Nat.mem_primeFactors.mp h).2.1
  simpa [Nat.factorization_eq_zero_of_not_dvd no2, erase_eq_of_notMem out] using split hn hN hdiv hS

theorem stripped (R : Finset ℕ) :
    (∏q∈R,(q+1)/2^((q+1).factorization 2)) =
      (∏q∈R,(q+1))/2^((∏q∈R,(q+1)).factorization 2) := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert q R hq ih => rw [prod_insert hq, prod_insert hq, Nat.ordCompl_mul, ih]

end OMA.ThreeRootOddProduct

/- The ternary binary factor absorbs the single exceptional ratio 11/9. -/
namespace OMA.ThreeJointNumerics

theorem combine {a roots y seed charge child joint : ℕ} {exceptional : Prop}
    (factor : 2^a+1=seed*roots) (cost : y=charge*child) (paid : joint=seed*charge)
    (rough : 9*roots ≤ 11*y^2) (sharp : (Even a ∨ ¬exceptional) → roots ≤ y^2)
    (ternary : Odd a → 3 ≤ seed) :
    (9*2^a  <  11*seed*(charge*child)^2) ∧
    ((Even a ∨ ¬exceptional) → 2^a  <  seed*(charge*child)^2) ∧
    2^a  <  (joint*child)^2 := by
  subst y
  subst joint
  let w := (charge*child)^2
  change 9*roots ≤ 11*w at rough
  change (Even a ∨ ¬exceptional) → roots ≤ w at sharp
  have weighted := Nat.mul_le_mul_left seed rough
  have precise1 : 9*2^a  <  11*seed*w := by nlinarith only [weighted,factor]
  have precise2 (h : Even a ∨ ¬exceptional) : 2^a  <  seed*w := by
    have sm := Nat.mul_le_mul_left seed (sharp h)
    omega
  refine ⟨precise1,precise2,?_⟩
  have seedpos : 0 < seed := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at factor
  have up : 2^a  <  seed^2*w := by
    rcases Nat.even_or_odd a with even|odd
    · have one : seed ≤ seed^2 := by nlinarith [Nat.mul_le_mul_left seed seedpos]
      exact (precise2 (Or.inl even)).trans_le (Nat.mul_le_mul_right _ one)
    · have floor := ternary odd
      have cmp : 11*seed ≤ 9*seed^2 := by nlinarith only [Nat.mul_le_mul_left seed floor]
      have scaled := Nat.mul_le_mul_right w cmp
      nlinarith only [precise1,scaled]
  simpa only [w,mul_pow,mul_assoc] using up

end OMA.ThreeJointNumerics

/- Bounds for the binary exponent in terms of its immediate ordinary children
and the portions of repeated prime powers spent at the binary component and
at its ordinary prime divisors. -/

namespace OMA.ThreeJointBound
open Finset

theorem actual {n a : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S)
    (ha : a=padicValNat 2 n) :
    let K := 2^a+1
    let R := (K.primeFactors.erase 2) \ S
    let D := ∏q∈R,(q+1)
    let L := (D.primeFactors.erase 2) \ S
    let M₀ := ∏z∈S,z^(K.factorization z)
    let M₁ := ∏z∈S,z^(D.factorization z)
    let J := Nat.gcd (K*D) (∏z∈S,z^(n.factorization z))
    (9*2^a < 11*M₀*(M₁*(∏p∈L,p))^2) ∧
    ((Even a ∨ 11∉R) → 2^a < M₀*(M₁*(∏p∈L,p))^2) ∧
    J=M₀*M₁ ∧ 2^a < (J*(∏p∈L,p))^2 := by
  intro K R D L M₀ M₁ J
  obtain ⟨_,ok,roots,all⟩ := OMA.ThreeJointSource.source hn hS ha
  have kpos : 0<K := Nat.succ_pos _
  have dpos : 0<D := prod_pos fun q _ => Nat.succ_pos q
  have kd : K∣2*n := (dvd_mul_right K D).trans all
  have dd : D∣2*n := (dvd_mul_left D K).trans all
  have nod2 : ¬2∣K := by obtain ⟨t,ht⟩ := ok; omega
  have seed : 2^a+1=M₀*(∏q∈R,q) := by
    simpa only [Nat.factorization_eq_zero_of_not_dvd nod2,pow_zero,one_mul] using
      OMA.ThreeRootOddProduct.split hn.2 kpos kd hS
  have cost : (∏q∈R,(q+1)/2^((q+1).factorization 2))=M₁*(∏p∈L,p) :=
    (OMA.ThreeRootOddProduct.stripped R).trans (OMA.ThreeRootOddProduct.oddPart hn.2 dpos dd hS)
  obtain ⟨gcdEq,factors⟩ := OMA.ThreeJointValuations.joint kpos dpos hn.2 all
    (fun z (hz : z∈S) => ⟨((hS z).mp hz).1, ((hS z).mp hz).2.1⟩)
  have joint : J=M₀*M₁ := gcdEq.symm.trans factors
  have rat (q : ℕ) (hq : q∈R) : q.Prime ∧ 5≤q ∧ q∣2^a+1 := by
    obtain ⟨p,n2,div,_,_⟩ := roots q hq
    have out := (mem_sdiff.mp hq).2
    have no3 : q≠3 := fun e => out (e ▸ h3)
    have no4 : q≠4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) p
    have low := p.two_le
    exact ⟨p,by omega,div⟩
  have ternary (odd : Odd a) : 3 ≤ M₀ := by
    have div : 3∣K := by simpa only [one_pow, Nat.reduceAdd] using odd.nat_add_dvd_pow_add_pow 2 1
    have v := Nat.prime_three.factorization_pos_of_dvd kpos.ne' div
    have d : 3∣M₀ := (dvd_pow_self 3 v.ne').trans
      (dvd_prod_of_mem (fun z : ℕ => z^(K.factorization z)) h3)
    exact Nat.le_of_dvd (prod_pos fun z hz => pow_pos ((hS z).mp hz).1.pos _) d
  obtain ⟨h1,h2,h4⟩ := OMA.ThreeJointNumerics.combine (exceptional:=11∈R) seed cost joint
    (OMA.ThreeRootOddPart.universal R rat) (OMA.ThreeRootOddPart.exact_bound R rat) ternary
  exact ⟨h1,h2,joint,h4⟩

end OMA.ThreeJointBound

/- A divisibility and linear bound for the odd-prime component of a binary shift. -/

namespace OMA.FinitePrimePowerCutoff
open Finset

theorem restricted {a : ℕ} (F : Finset ℕ) (ha : 0 < a) :
    (∏ p ∈ F, p ^ a.factorization p) ∣ a := by
  let T := F ∪ a.primeFactors
  have hF : F ⊆ T := subset_union_left
  have hA : a.primeFactors ⊆ T := subset_union_right
  have extend : (∏ p ∈ a.primeFactors, p ^ a.factorization p) =
      ∏ p ∈ T, p ^ a.factorization p := by
    apply prod_subset hA
    intro p _ hp
    have hz : a.factorization p = 0 := Finsupp.notMem_support_iff.mp
      (show p ∉ a.factorization.support by simpa only [Nat.support_factorization] using hp)
    rw [hz,pow_zero]
  have identity := (Nat.prod_primeFactors_pow_factorization ha.ne').trans extend
  exact (prod_dvd_prod_of_subset F T (fun p => p^a.factorization p) hF).trans (dvd_of_eq identity.symm)

theorem bound {N a : ℕ} (F : Finset ℕ) (k : ℕ → ℕ) (ha : 0 < a)
    (primes : ∀ p ∈ F, p.Prime)
    (caps : ∀ p ∈ F, N.factorization p ≤ a.factorization p + k p) :
    (∏ p ∈ F, p ^ N.factorization p) ∣ a * (∏ p ∈ F, p ^ k p) ∧
    (∏ p ∈ F, p ^ N.factorization p) ≤ a * (∏ p ∈ F, p ^ k p) := by
  have cutoff := restricted F ha
  have point (p : ℕ) (hp : p ∈ F) : p ^ N.factorization p ∣ p ^ a.factorization p * p ^ k p := by
    rw [← pow_add]
    exact pow_dvd_pow p (caps p hp)
  have first := prod_dvd_prod_of_dvd (fun p => p ^ N.factorization p)
    (fun p => p^a.factorization p * p^k p) point
  rw [prod_mul_distrib] at first
  have d := first.trans (mul_dvd_mul cutoff (dvd_refl _))
  exact ⟨d,Nat.le_of_dvd (Nat.mul_pos ha (prod_pos (fun p hp => pow_pos (primes p hp).pos _))) d⟩

end OMA.FinitePrimePowerCutoff

namespace OMA.ThreeBinaryLTE
open Finset

theorem prime_bound {p a : ℕ} (hp : p.Prime) (odd : p≠2) (ha : 0<a) :
    (2^a+1 : ℕ).factorization p ≤
      a.factorization p + (2^(p-1)-1 : ℕ).factorization p := by
  let _ : Fact p.Prime := ⟨hp⟩
  let x : ℕ := 2^(p-1)
  have cop : (2:ℕ).Coprime p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm odd)
  have not2 : ¬p∣2 := hp.coprime_iff_not_dvd.mp cop.symm
  have notX : ¬p∣x := fun hit => not2 (hp.dvd_of_dvd_pow hit)
  have x1 : 1<x := Nat.one_lt_pow (show p-1≠0 by have := hp.one_lt; omega) (by decide)
  have flt : 1 ≡ x [MOD p] := by simpa [x,Nat.totient_prime hp] using (Nat.ModEq.pow_totient cop).symm
  have divides : p∣x-1 := (Nat.modEq_iff_dvd' x1.le).mp flt
  have ha2 : 0<2*a := by omega
  have topPos : 1<x^(2*a) := Nat.one_lt_pow ha2.ne' x1
  have seed : 2^a+1 ∣ x^(2*a)-1 := by
    calc
      2^a+1 ∣ (2^a)^2-1^2 := by rw [Nat.pow_two_sub_pow_two]; exact dvd_mul_right ..
      _ = 2^(a*2)-1 := by rw [pow_mul,one_pow]
      _ ∣ x^(2*a)-1 := by
        dsimp only [x]
        rw [←pow_mul]
        apply Nat.pow_sub_one_dvd_pow_sub_one
        exact ⟨p-1,by ring⟩
  have mono := (Nat.factorization_le_iff_dvd (show (2^a+1:ℕ)≠0 by positivity)
    (Nat.sub_ne_zero_of_lt topPos)).mpr seed p
  have lte := padicValNat.pow_sub_pow (hp.odd_of_ne_two odd) x1 divides notX ha2.ne'
  simp only [one_pow,←Nat.factorization_def _ hp] at lte
  rw [Nat.factorization_mul (by decide : (2:ℕ)≠0) ha.ne',Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd not2,Nat.zero_add] at lte
  exact mono.trans (lte.trans (Nat.add_comm ..)).le

theorem finite {a : ℕ} (F : Finset ℕ) (ha : 0<a) (primes : ∀p∈F,p.Prime ∧ p≠2) :
    (∏p∈F,p^((2^a+1 : ℕ).factorization p)) ∣
        a*(∏p∈F,p^((2^(p-1)-1 : ℕ).factorization p)) ∧
    (∏p∈F,p^((2^a+1 : ℕ).factorization p)) ≤
        a*(∏p∈F,p^((2^(p-1)-1 : ℕ).factorization p)) :=
  OMA.FinitePrimePowerCutoff.bound F _ ha (fun p h => (primes p h).1)
    (fun p h => prime_bound (primes p h).1 (primes p h).2 ha)

theorem cutoff (B : ℕ) {a : ℕ} (ha : 0<a) :
    let F := (Finset.range (B+1)).filter (fun p : ℕ => p.Prime ∧ p≠2)
    (∏p∈F,p^((2^a+1 : ℕ).factorization p)) ∣
        a*(∏p∈F,p^((2^(p-1)-1 : ℕ).factorization p)) ∧
    (∏p∈F,p^((2^a+1 : ℕ).factorization p)) ≤
        a*(∏p∈F,p^((2^(p-1)-1 : ℕ).factorization p)) := by
  intro F
  exact finite F ha (fun _ h => (Finset.mem_filter.mp h).2)

end OMA.ThreeBinaryLTE

/- Absorbing the small-prime contribution to a binary shift. -/
namespace OMA.ThreeChargeTransport
open Finset

theorem fourth_le {a : ℕ} (ha : 16≤a) : a^4≤2^a := by
  induction a,ha using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have step : (k+1)^4 ≤ 2*k^4 := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hk
      ring_nf
      omega
    exact step.trans (by simpa [pow_succ,Nat.mul_comm] using Nat.mul_le_mul_left 2 ih)

theorem absorb {a Z : ℕ} (h : 2^a < (a*Z)^2) :
    a ≤ max 15 (4*(Z.log2+1)) := by
  by_cases large : 16≤a
  · have pos : 0<2^a := by positivity
    have square : (2^a)^2 < (a*Z)^4 := by
      simpa only [←pow_mul] using (Nat.pow_lt_pow_left h (by decide : (2:ℕ)≠0))
    have comp : 2^a*2^a < 2^a*Z^4 := by
      calc
        _ = (2^a)^2 := (pow_two _).symm
        _ < (a*Z)^4 := square
        _ = a^4*Z^4 := mul_pow a Z 4
        _ ≤ _ := Nat.mul_le_mul_right _ (fourth_le large)
    have strict : 2^a<Z^4 := Nat.lt_of_mul_lt_mul_left comp
    have size : Z^4 ≤ 2^(4*(Z.log2+1)) := by
      calc
        _ ≤ ((2:ℕ)^(Z.log2+1))^4 := Nat.pow_le_pow_left Nat.lt_log2_self.le 4
        _ = _ := by rw [←pow_mul,Nat.mul_comm]
    exact ((Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp (strict.trans_le size)).le.trans
      (le_max_right ..)
  · exact (show a≤15 by omega).trans (le_max_left ..)

theorem uniform {a C W X : ℕ} (L : Finset ℕ)
    (growth : 2^a < (a*C*W*(∏p∈L,p))^2)
    (children : ∀p∈L,p.Prime ∧ p≤X) :
    a ≤ max 15 (4*((C*W*X^((range (X+1)).filter Nat.Prime).card).log2+1)) := by
  have sub : L ⊆ (range (X+1)).filter Nat.Prime := fun p hp =>
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (children p hp).2),(children p hp).1⟩
  by_cases xzero : X=0
  · have empty : L=∅ := eq_empty_iff_forall_notMem.mpr fun p hp => by
      have lt := (children p hp).1.two_le
      have le := (children p hp).2
      omega
    subst X
    have zero : ((range (0+1)).filter Nat.Prime).card=0 := by decide
    rw [zero,pow_zero,mul_one]
    rw [empty,prod_empty,mul_one] at growth
    apply absorb
    simpa only [Nat.mul_assoc] using growth
  · have cap : (∏p∈L,p) ≤ X^((range (X+1)).filter Nat.Prime).card := calc
      _ ≤ ∏_p∈L,X := prod_le_prod' fun p hp => (children p hp).2
      _ = X^L.card := prod_const ..
      _ ≤ _ := Nat.pow_le_pow_right (Nat.pos_of_ne_zero xzero) (card_le_card sub)
    apply absorb
    refine growth.trans_le (Nat.pow_le_pow_left ?_ _)
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (a*C*W) cap

end OMA.ThreeChargeTransport

/- Removing all small-base contributions to the binary shift before bounding the exponent. -/
namespace OMA.ThreeChargeEndpoint
open Finset

theorem local_growth {n a B : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (h3 : 3∈S) (ha : a=padicValNat 2 n) :
    let K := 2^a+1
    let R := (K.primeFactors.erase 2) \ S
    let D := ∏q∈R,(q+1)
    let L := (D.primeFactors.erase 2) \ S
    let F := (range (B+1)).filter (fun p : ℕ => p.Prime ∧ p≠2)
    let C := ∏p∈F,p^((2^(p-1)-1 : ℕ).factorization p)
    let W := (∏z∈S.filter (fun z => B<z),z^(K.factorization z)) * (∏z∈S,z^(D.factorization z))
    2^a < (a*C*W*(∏p∈L,p))^2 := by
  classical
  intro K R D L F C W
  obtain ⟨_,_,gcdEq,up⟩ := OMA.ThreeJointBound.actual hn hS h3 ha
  let U := S.filter (fun z => z≤B)
  let V := S.filter (fun z => B<z)
  have ap := (OMA.ThreeJointSource.source hn hS ha).1
  have sub : U⊆F := by
    intro z hz
    obtain ⟨mem,le⟩ := mem_filter.mp hz
    have zprop := (hS z).mp mem
    exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le le),zprop.1,zprop.2.1⟩
  have pos : 0 < ∏z∈F,z^(K.factorization z) :=
    prod_pos fun z hz => Nat.pow_pos ((mem_filter.mp hz).2.1.pos)
  have small : (∏z∈U,z^(K.factorization z)) ≤ a*C := by
    have part := prod_dvd_prod_of_subset U F (fun z : ℕ => z^(K.factorization z)) sub
    exact (Nat.le_of_dvd pos part).trans (OMA.ThreeBinaryLTE.cutoff B ap).2
  have divide : (∏z∈U,z^(K.factorization z))*(∏z∈V,z^(K.factorization z)) =
      ∏z∈S,z^(K.factorization z) := by
    simpa only [U,V,not_le] using prod_filter_mul_prod_filter_not S
      (fun z => z≤B) (fun z => z^(K.factorization z))
  rw [gcdEq,←divide] at up
  refine up.trans_le (Nat.pow_le_pow_left ?_ 2)
  dsimp only [W,V]
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_right (∏p∈L,p)
    (Nat.mul_le_mul_right (∏z∈S,z^(D.factorization z))
      (Nat.mul_le_mul_right (∏z∈V,z^(K.factorization z)) small))

theorem uniform (B Y X : ℕ) :
    ∃ A : ℕ, ∀(n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
      (∀p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 3∈S →
      let a := padicValNat 2 n
      let K := 2^a+1
      let R := (K.primeFactors.erase 2) \ S
      let D := ∏q∈R,(q+1)
      let L := (D.primeFactors.erase 2) \ S
      ((∏z∈S.filter (fun z => B<z),z^(K.factorization z))*(∏z∈S,z^(D.factorization z))≤Y) →
        (∀p∈L,p≤X) → a≤A := by
  classical
  let F := (range (B+1)).filter (fun p : ℕ => p.Prime ∧ p≠2)
  let C := ∏p∈F,p^((2^(p-1)-1 : ℕ).factorization p)
  refine ⟨max 15 (4*((C*Y*X^((range (X+1)).filter Nat.Prime).card).log2+1)),?_⟩
  intro n S hn hS h3 a K R D L cap small
  have growth := local_growth (B:=B) hn hS h3 (a:=a) rfl
  apply OMA.ThreeChargeTransport.uniform (L:=L) _ (fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (mem_of_mem_erase (mem_sdiff.mp hp).1),small p hp⟩)
  refine growth.trans_le (Nat.pow_le_pow_left ?_ 2)
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left (a*C) cap)

end OMA.ThreeChargeEndpoint

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2

open Finset

/-- For each bounded repeated companion, bound the repeated prime powers
contributed by large roots of the binary shift and by the successors of its ordinary roots. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ U : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2≤S.card → 3∈S →
    (∃d∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ), n.factorization 3%(2*d)=d) →
    c∈S → 5≤c → c≤926510094425921 →
    (n.factorization 3%78=39 → 5≤S.card) →
    (n.factorization 3%998887890=499443945 → 11≤S.card) →
    let K := 2^(padicValNat 2 n)+1
    let R := (K.primeFactors.erase 2) \ S
    let D := ∏q∈R,(q+1)
    (∏z∈S.filter (fun z => 926510094425921<z),z^K.factorization z) *
      (∏z∈S,z^D.factorization z) ≤ U

/-- For each bounded repeated companion, bound the ordinary primes dividing the
successor of an ordinary root of the binary shift. -/
def H2 : Prop :=
  ∀ c : ℕ, ∃ U : ℕ, ∀ (n : ℕ) (S : Finset ℕ), Erdos1052.IsUnitaryPerfect n →
    (∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) → 2≤S.card → 3∈S →
    (∃d∈({6,8,9,10,12,14,15,16,17,20,21,22,23,25,26,28,29,31,32,33,34,35,37,38,39} : Finset ℕ), n.factorization 3%(2*d)=d) →
    c∈S → 5≤c → c≤926510094425921 →
    (n.factorization 3%78=39 → 5≤S.card) →
    (n.factorization 3%998887890=499443945 → 11≤S.card) →
    let K := 2^(padicValNat 2 n)+1
    let R := (K.primeFactors.erase 2) \ S
    let D := ∏q∈R,(q+1)
    ∀p∈(D.primeFactors.erase 2) \ S,p≤U

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2.H1 := by
  classical
  intro h₁ h₂
  choose y charge using h₁
  choose x children using h₂
  let T := Icc 5 926510094425921
  obtain ⟨A,bound⟩ := OMA.ThreeChargeEndpoint.uniform 926510094425921 (T.sup y) (T.sup x)
  refine ⟨A,?_⟩
  intro n hn S hS size _ h3 active _ _ _ witness
  push Not at active
  obtain ⟨c,hc,lo,hi⟩ := witness
  have hcT : c∈T := mem_Icc.mpr ⟨lo,hi⟩
  have rank₅ (h : n.factorization 3%78=39) : 5≤S.card :=
    OMA.Companion12Rank.at_39 hn hS h3 h
  have rank₁₁ (h : n.factorization 3%998887890=499443945) : 11≤S.card :=
    OMA.Companion12Rank.at_499443945 hn hS h3 h
  exact bound n S hn hS h3
    ((charge c n S hn hS size h3 active hc lo hi rank₅ rank₁₁).trans
      (Finset.le_sup (f:=y) hcT))
    (fun p hp => (children c n S hn hS size h3 active hc lo hi rank₅ rank₁₁ p hp).trans
      (Finset.le_sup (f:=x) hcT))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R2
