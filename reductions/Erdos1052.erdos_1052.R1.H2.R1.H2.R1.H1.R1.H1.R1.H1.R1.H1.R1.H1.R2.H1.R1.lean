import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2
import Mathlib.NumberTheory.LucasPrimality

/-!
# Finite successor obstructions for the second repeated prime

In the two-prime kernel {65537,q}, every odd prime outside it has multiplicity
one. The simple source components at 5, 19, 223 and 607 exhaust the valuations
at 3, 5, 7 and 19. Consequently every simple prime factor r of a component
from a base at least 2100 either lies in {31,223,607}, or is at least 2100
and forces its successor r+1. A second hit on a simple prime also gives a
contradiction.

The finite paths below certify all 3837 primes 2735 ≤ q < 40422. Every
q²+1 and q⁴+1 has a path ending in one of these contradictions. For q+1
only 3967, 7933, 8191, 16381, 19423 and 37633 survive. Since q^k+1 divides
the unitary component at q whenever its exponent is k times an odd integer,
the residual exponents are odd at one of these six bases, or divisible by 8.
An additional 19 paths exclude the odd exponent factors 3, 5, 7 and also
37 at 8191. Since 4096271 divides 8191^37+1 and 3 divides 4096272, this
last exclusion handles the sole remaining residue for a nonlinear 223 supply.
Every odd supplier of 223 has exponent one and satisfies 223 | p+1.

Small primes are tested against all primes up to 251 using the least-factor bound.
Larger intermediate primes use Lucas
certificates and binary modular exponentiation, all replayed by the kernel.
The multiplicity collision uses the same two-component product argument
as @Pixelstorm44 in the sibling large-exponent reduction. The formulation of the two-prime
kernel and the seed restrictions comes from lettucrisp in #64335.
-/

namespace OMA.PairComponentCheck

/-- Finite arithmetic on a binary modular exponent, evaluated by repeated squaring. -/
theorem binary_power {p a : ℕ} (e : ℕ) :
    ((e.bits.foldr (fun b acc => if b then (acc*acc%p)*a%p else acc*acc%p) 1 : ℕ) : ZMod p)
      = (a:ZMod p)^e := by
  induction e using Nat.binaryRec with
  | zero => simp
  | bit b e ih =>
    by_cases nz : e=0 ∧ b=false
    · obtain ⟨rfl,rfl⟩ := nz
      simp
    · have split : (Nat.bit b e).bits = b::e.bits := by
        apply Nat.bits_append_bit
        intro h
        cases b
        · exact (nz ⟨h,rfl⟩).elim
        · rfl
      rw [split,List.foldr_cons]
      cases b <;> simp only [Bool.false_eq_true,if_false,if_true,Nat.bit_false,Nat.bit_true,
        ZMod.natCast_mod,Nat.cast_mul,ih]
      · rw [two_mul,pow_add]
      · rw [pow_succ,two_mul,pow_add]

theorem union_prime {A B : List ℕ} (ha : ∀ r ∈ A,r.Prime) (hb : ∀ r ∈ B,r.Prime) :
    ∀ r ∈ A++B,r.Prime := by
  intro r hr
  exact (List.mem_append.mp hr).elim (ha r) (hb r)

theorem sub_prime {A B : List ℕ} (good : ∀ r∈B,r.Prime)
    (check : A.all (fun r => decide (r∈B))=true) : ∀ r∈A,r.Prime := by
  intro r mem
  exact good r (of_decide_eq_true (List.all_eq_true.mp check r mem))

private theorem tiny_primes : ∀ r < 256, r.Prime → r ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ) := by
  decide +kernel

theorem small_batch (want : List ℕ) (check : want.all (fun p =>
    decide (2 ≤ p ∧ p < 65536) &&
      ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ).all (fun r => decide (r=p ∨ p%r≠0)))=true) :
    ∀ p ∈ want,p.Prime := by
  intro p pm
  have ok := List.all_eq_true.mp check p pm
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨lower,upper⟩,tests⟩ := ok
  by_contra np
  have sq := Nat.minFac_sq_le_self (by omega : 0<p) np
  have bound : p.minFac < 256 := by
    by_contra! ge
    have big := Nat.pow_le_pow_left ge 2
    omega
  have pr := Nat.minFac_prime (by omega : p≠1)
  have v := tests _ (tiny_primes _ bound pr)
  have divided := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p)
  exact v.elim (fun eq => np (eq ▸ pr)) (fun no => no divided)

theorem arithmetic_batch (rows : List (ℕ×ℕ×List ℕ)) (want known : List ℕ)
    (good : ∀ r∈known,r.Prime)
    (values : rows.map Prod.fst = want)
    (check : rows.all (fun row =>
      let p := row.1
      let g := row.2.1
      let fac := row.2.2
      let powm := fun e : ℕ => e.bits.foldr
        (fun b acc => if b then (acc*acc%p)*g%p else acc*acc%p) 1
      (fac.eraseDups.all (fun r => decide (if r<32 then r.Prime else r∈known))) &&
        decide (fac.prod=p-1) && decide (powm (p-1)%p=1%p) &&
        fac.eraseDups.all (fun r => decide (powm ((p-1)/r)%p≠1%p))) = true) :
    ∀ p ∈ want,p.Prime := by
  intro p pm
  rw [←values] at pm
  obtain ⟨⟨p,g,fac⟩,mem,rfl⟩ := List.mem_map.mp pm
  have ok := List.all_eq_true.mp check _ mem
  simp only [Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨pr,product⟩,one⟩,proper⟩ := ok
  apply lucas_primality p (g:ZMod p)
  · have eq := (ZMod.natCast_eq_natCast_iff _ 1 p).mpr one
    simpa only [Nat.cast_one,binary_power] using eq
  · intro r rp dv
    rw [←product] at dv
    obtain ⟨s,sm,div⟩ := (Prime.dvd_prod_iff rp.prime).mp dv
    have key := List.mem_eraseDups.mpr sm
    have sp : s.Prime := by
      have opt := pr s key
      split at opt
      · exact opt
      · exact good s opt
    obtain rfl := (Nat.prime_dvd_prime_iff_eq rp sp).mp div
    intro bad
    apply proper _ key
    apply (ZMod.natCast_eq_natCast_iff _ 1 p).mp
    simpa only [Nat.cast_one,binary_power] using bad

theorem validated_range (lo width : ℕ)
    (rows : List (ℕ×List ℕ×List ℕ×List ℕ)) (known : List ℕ)
    (prime : ∀ r∈known,r.Prime)
    (cover : (List.range width).all (fun j => let p := lo+j
      ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251] : List ℕ).any (fun r => decide (1<r ∧ r<p ∧ r∣p)) || (rows.map Prod.fst).contains p) = true)
    (valid : rows.all (fun row =>
      let q := row.1
      let hit := fun (path : List ℕ) (V : ℕ) =>
        path.foldr (fun r tail W => decide (r∈known ∧ r≠2 ∧ r≠q ∧ r≠65537 ∧ r∣W) &&
          (decide (r<2100 ∧ r∉([31,223,607]:List ℕ)) || decide (r^2∣W) ||
          (decide (2100 ≤ r) && tail (r+1)))) (fun _ => false) V
      (decide (q∈([3967,7933,8191,16381,19423,37633]:List ℕ)) || hit row.2.1 (q+1)) &&
      hit row.2.2.1 (q^2+1) && hit row.2.2.2 (q^4+1)) = true) :
    ∀ q, lo ≤ q → q<lo+width → q.Prime → ∀ P : ℕ→Prop,
    (∀ V, P V → ∀ r, r.Prime → r≠2 → r∣V → r<2100 → r∈[31,223,607]) →
    (∀ V, P V → ∀ r, r.Prime → r≠2 → r≠q → r≠65537 → ¬r^2∣V) →
    (∀ V, P V → ∀ r, r.Prime → 2100 ≤ r → r≠q → r≠65537 → r∣V → P (r+1)) →
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  intro q lower upper qp P sm sq desc
  have found := List.all_eq_true.mp cover (q-lo) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lower] at found
  simp only [Bool.or_eq_true] at found
  have covered := found.resolve_left (by
    intro hits
    obtain ⟨r,_,ok⟩ := List.any_eq_true.mp hits
    obtain ⟨lower,upper,dvd⟩ := of_decide_eq_true ok
    exact (Nat.prime_def_lt'.mp qp).2 r lower upper dvd)
  obtain ⟨⟨z,w1,w2,w4⟩,mem,rfl⟩ := List.mem_map.mp (List.contains_iff_mem.mp covered)
  have ok := List.all_eq_true.mp valid _ mem
  simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨first,second⟩,fourth⟩ := ok
  have reject (path : List ℕ) (V : ℕ) (pv : P V)
      (cert : path.foldr (fun r tail W =>
        decide (r∈known ∧ r≠2 ∧ r≠z ∧ r≠65537 ∧ r∣W) &&
          (decide (r<2100 ∧ r∉([31,223,607]:List ℕ)) || decide (r^2∣W) ||
          (decide (2100 ≤ r) && tail (r+1)))) (fun _ => false) V = true) : False := by
    induction path generalizing V with
    | nil => simp at cert
    | cons r tail ih =>
      simp only [List.foldr_cons,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
      obtain ⟨⟨present,h2,hq,hf,dvd⟩,(hs|hs)|⟨big,more⟩⟩ := cert
      · exact hs.2 (sm V pv r (prime r present) h2 dvd hs.1)
      · exact sq V pv r (prime r present) h2 hq hf hs
      · exact ih _ (desc V pv r (prime r present) big hq hf dvd) more
  exact ⟨fun pv => first.elim id (fun h => (reject w1 _ pv h).elim),
    fun pv => reject w2 _ pv second,fun pv => reject w4 _ pv fourth⟩

private theorem rejects_known {q : ℕ} (known : List ℕ) (prime : ∀ r∈known,r.Prime)
    (P : ℕ→Prop)
    (sm : ∀ V, P V → ∀ r, r.Prime → r≠2 → r∣V → r<2100 → r∈[31,223,607])
    (sq : ∀ V, P V → ∀ r, r.Prime → r≠2 → r≠q → r≠65537 → ¬r^2∣V)
    (desc : ∀ V, P V → ∀ r, r.Prime → 2100 ≤ r → r≠q → r≠65537 → r∣V → P (r+1))
    (path : List ℕ) (V : ℕ) (pv : P V)
      (cert : path.foldr (fun r tail W =>
        decide (r∈known ∧ r≠2 ∧ r≠q ∧ r≠65537 ∧ r∣W) &&
          (decide (r<2100 ∧ r∉([31,223,607]:List ℕ)) || decide (r^2∣W) ||
          (decide (2100 ≤ r) && tail (r+1)))) (fun _ => false) V = true) : False := by
    induction path generalizing V with
    | nil => simp at cert
    | cons r tail ih =>
      simp only [List.foldr_cons,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at cert
      obtain ⟨⟨present,h2,hq,hf,dvd⟩,(hs|hs)|⟨big,more⟩⟩ := cert
      · exact hs.2 (sm V pv r (prime r present) h2 dvd hs.1)
      · exact sq V pv r (prime r present) h2 hq hf hs
      · exact ih _ (desc V pv r (prime r present) big hq hf dvd) more

private theorem oddPrimes0 : ∀ p ∈ ([2,3,5,7,11,29,37,43,71,193,197,619,661,1171,1973,3631,3967,7933,11071,27983,37633] : List ℕ), p.Prime := by
  exact small_batch _ (by decide +kernel)

private theorem oddPrimes1 : ∀ p ∈ ([3525859,4096271,5247019,62924557,1416205057] : List ℕ), p.Prime := by
  exact arithmetic_batch [(3525859,2,[2,3,3,7,27983]),(4096271,7,[2,5,37,11071]),(5247019,10,[2,3,3,3,3,7,7,661]),(62924557,5,[2,2,3,661,7933]),(1416205057,5,[2,2,2,2,2,2,2,2,3,7,7,37633])] _ _ oddPrimes0 (by decide +kernel) (by decide +kernel)

private theorem oddPrimes2 : ∀ p ∈ ([3896401840682879646343] : List ℕ), p.Prime := by
  exact arithmetic_batch [(3896401840682879646343,5,[2,3,3,7,619,661,3631,3967,5247019])] _ _ (union_prime oddPrimes0 oddPrimes1) (by decide +kernel) (by decide +kernel)

theorem six_odd_prime_factors {q k : ℕ} (qm : q∈([3967,7933,8191,16381,19423,37633] : List ℕ)) (km : k∈([3,5,7]:List ℕ) ∨ q=8191 ∧ k=37)
    (P : ℕ→Prop)
    (sm : ∀ V, P V → ∀ r, r.Prime → r≠2 → r∣V → r<2100 → r∈[31,223,607])
    (sq : ∀ V, P V → ∀ r, r.Prime → r≠2 → r≠q → r≠65537 → ¬r^2∣V)
    (desc : ∀ V, P V → ∀ r, r.Prime → 2100 ≤ r → r≠q → r≠65537 → r∣V → P (r+1)) :
    ¬ P (q^k+1) := by
  let known : List ℕ := [3,5,7,11,29,37,43,71,193,197,1171,1973,3525859,4096271,62924557,1416205057,3896401840682879646343]
  have good : ∀ p∈known,p.Prime := sub_prime (union_prime (union_prime oddPrimes0 oddPrimes1) oddPrimes2) (by decide +kernel)
  let rows : List (ℕ×ℕ×List ℕ) := [(3967,3,[7]),(3967,5,[11]),(3967,7,[3896401840682879646343,1973]),(7933,3,[62924557,197]),(7933,5,[11]),(7933,7,[3525859,5]),(8191,3,[193]),(8191,5,[11]),(8191,7,[29]),(8191,37,[4096271,3]),(16381,3,[37]),(16381,5,[11]),(16381,7,[71]),(19423,3,[7]),(19423,5,[11]),(19423,7,[29]),(37633,3,[1416205057,1171]),(37633,5,[11]),(37633,7,[43])]
  let hit := fun (b : ℕ) (path : List ℕ) (V : ℕ) => path.foldr (fun r tail W => decide (r∈known ∧ r≠2 ∧ r≠b ∧ r≠65537 ∧ r∣W) &&
      (decide (r<2100 ∧ r∉([31,223,607]:List ℕ)) || decide (r^2∣W) ||
      (decide (2100 ≤ r) && tail (r+1)))) (fun _ => false) V
  let tests := fun (b : ℕ) => if b=8191 then ([3,5,7,37] : List ℕ) else [3,5,7]
  have kmem : k ∈ tests q := by
    rcases km with mem|⟨rfl,rfl⟩
    · by_cases h : q=8191 <;> simp only [tests,h,if_true,if_false]
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
        tauto
      · exact mem
    · decide
  have checked : ([3967,7933,8191,16381,19423,37633] : List ℕ).all (fun b => (tests b).all (fun t =>
      rows.any (fun row => decide (row.1=b ∧ row.2.1=t) && hit b row.2.2 (b^t+1)))) = true := by
    decide +kernel
  have present := List.all_eq_true.mp (List.all_eq_true.mp checked q qm) k kmem
  obtain ⟨row,_,ok⟩ := List.any_eq_true.mp present
  simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
  exact fun pv => rejects_known known good P sm sq desc row.2.2 _ pv ok.2

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)

private theorem component {n p : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (div : p∣n) : p^(n.factorization p)+1 ∣ 2*n := by
  rw [←prod_eq_two_mul h,add_comm]
  exact Finset.dvd_prod_of_mem (fun r => 1+r^n.factorization r)
    (Nat.mem_primeFactors.mpr ⟨hp,div,h.2.ne'⟩)

private theorem consumes {n x y r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (xp : x.Prime) (xd : x∣n) (yp : y.Prime) (yd : y∣n) (ne : x≠y)
    (rp : r.Prime) (r2 : r≠2) (sqr : ¬r^2∣n)
    (used : r∣y^n.factorization y+1) : ¬r∣x^n.factorization x+1 := by
  intro hit
  have sub : ({x,y} : Finset ℕ) ⊆ n.primeFactors := by
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact Nat.mem_primeFactors.mpr ⟨xp,xd,hn.2.ne'⟩
    · exact Nat.mem_primeFactors.mpr ⟨yp,yd,hn.2.ne'⟩
  have product := Finset.prod_dvd_prod_of_subset ({x,y}:Finset ℕ) n.primeFactors
    (fun t => 1+t^n.factorization t) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at product
  have double : r^2∣2*n := by
    rw [pow_two]
    exact (Nat.mul_dvd_mul (by simpa only [Nat.add_comm] using hit : r∣1+x^n.factorization x)
      (by simpa only [Nat.add_comm] using used : r∣1+y^n.factorization y)).trans product
  exact sqr ((((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2).dvd_of_dvd_mul_left double)

set_option maxRecDepth 4096 in
theorem component_state {q n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ r, r.Prime → r≠2 → r^2∣n → r=65537 ∨ r=q) (qlo : 2735≤q)
    (hd5 : 5∣n) (hd19 : 19∣n) (hd223 : 223∣n) (hd607 : 607∣n)
    (gap : ∀ r : ℕ, r.Prime → r∣n → r<2100 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607) :
    ∃ P : ℕ→Prop,
      (∀ x V : ℕ, x.Prime → x∣n → 2100 ≤ x → V∣x^n.factorization x+1 → P V) ∧
      (∀ V, P V → ∀ r : ℕ, r.Prime → r≠2 → r∣V → r<2100 → r∈[31,223,607]) ∧
      (∀ V, P V → ∀ r : ℕ, r.Prime → r≠2 → r≠q → r≠65537 → ¬r^2∣V) ∧
      (∀ V, P V → ∀ r : ℕ, r.Prime → 2100 ≤ r → r≠q → r≠65537 → r∣V → P (r+1)) := by
  let P := fun V : ℕ => ∃ x, x.Prime ∧ x∣n ∧ 2100 ≤ x ∧ V∣x^n.factorization x+1
  have no {r : ℕ} (rp : r.Prime) (r2 : r≠2) (rq : r≠q) (rf : r≠65537) : ¬r^2∣n := by
    intro d
    exact (rep r rp r2 d).elim rf rq
  have simple {r : ℕ} (rp : r.Prime) (rd : r∣n) (r2 : r≠2) (rq : r≠q) (rf : r≠65537) :
      n.factorization r=1 := by
    have lower := rp.factorization_pos_of_dvd hn.2.ne' rd
    have upper := mt (rp.pow_dvd_iff_le_factorization hn.2.ne').mpr (no rp r2 rq rf)
    omega
  have all {V : ℕ} (ok : P V) : V∣2*n := by
    obtain ⟨x,xp,xd,_,part⟩ := ok
    exact part.trans (component hn xp xd)
  have transfer {V r : ℕ} (ok : P V) (rp : r.Prime) (r2 : r≠2) (d : r∣V) : r∣n :=
    ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left (d.trans (all ok))
  have e5 := simple (by decide : Nat.Prime 5) hd5 (by decide) (by omega) (by decide)
  have e19 := simple (by decide : Nat.Prime 19) hd19 (by decide) (by omega) (by decide)
  have e223 := simple (by decide : Nat.Prime 223) hd223 (by decide) (by omega) (by decide)
  have e607 := simple (by decide : Nat.Prime 607) hd607 (by decide) (by omega) (by decide)
  refine ⟨P,(fun x V pr dx big h => ⟨x,pr,dx,big,h⟩),?_,?_,?_⟩
  · intro V ok r rp r2 d rsmall
    have elig := gap r rp (transfer ok rp r2 d) rsmall
    obtain ⟨x,xp,xd,xlo,part⟩ := ok
    rcases elig with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (r2 rfl).elim
    · exact (consumes hn xp xd (by decide) hd5 (by omega) rp r2
        (no rp r2 (by omega) (by decide)) (by rw [e5]; decide) (d.trans part)).elim
    · exact (consumes hn xp xd (by decide) hd19 (by omega) rp r2
        (no rp r2 (by omega) (by decide)) (by rw [e19]; decide) (d.trans part)).elim
    · exact (consumes hn xp xd (by decide) hd223 (by omega) rp r2
        (no rp r2 (by omega) (by decide)) (by rw [e223]; decide) (d.trans part)).elim
    · exact (consumes hn xp xd (by decide) hd607 (by omega) rp r2
        (no rp r2 (by omega) (by decide)) (by rw [e607]; decide) (d.trans part)).elim
    · decide
    · decide
    · decide
  · intro V ok r rp r2 rq rf sq
    exact no rp r2 rq rf ((((Nat.coprime_primes rp Nat.prime_two).mpr r2).pow_left 2).dvd_of_dvd_mul_left
      (sq.trans (all ok)))
  · intro V ok r rp big rq rf d
    have rd := transfer ok rp (by omega) d
    exact ⟨r,rp,rd,big,by rw [simple rp rd (by omega) rq rf,pow_one]⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet0 : ∀ r ∈ ([2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet1 : ∀ r ∈ ([227,229,233,239,241,251,257,263,269,271,277,281,283,293,307,311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499,503] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet2 : ∀ r ∈ ([509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709,719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet3 : ∀ r ∈ ([829,839,853,857,859,863,877,881,883,887,907,911,919,929,937,941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153,1163] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet4 : ∀ r ∈ ([1171,1181,1187,1193,1201,1213,1217,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409,1423,1427,1429,1433,1439,1451,1453,1459,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet5 : ∀ r ∈ ([1549,1553,1559,1567,1571,1579,1597,1601,1607,1609,1613,1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873,1877,1879,1889,1901,1907,1913] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet6 : ∀ r ∈ ([1931,1933,1949,1951,1973,1979,1987,1993,1999,2003,2011,2017,2027,2029,2039,2053,2069,2081,2087,2089,2099,2111,2113,2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet7 : ∀ r ∈ ([2333,2339,2341,2351,2357,2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647,2657,2659,2663,2671,2677,2683,2689,2693,2699,2707,2711] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet8 : ∀ r ∈ ([2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2801,2803,2819,2833,2837,2843,2851,2857,2861,2879,2887,2897,2903,2909,2917,2939,2953,2957,2969,2971,2999,3001,3011,3019,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163,3169] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet9 : ∀ r ∈ ([3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3301,3307,3313,3319,3323,3329,3331,3347,3359,3361,3373,3389,3391,3407,3433,3449,3457,3463,3469,3491,3499,3511,3517,3527,3529,3533,3541,3557,3571,3581,3583,3593,3607,3617,3623,3631,3637] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet10 : ∀ r ∈ ([3643,3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3769,3779,3793,3797,3821,3823,3833,3847,3863,3877,3881,3889,3907,3911,3917,3919,3923,3929,3931,3943,3947,3967,3989,4001,4007,4013,4019,4021,4027,4049,4051,4057,4073,4091,4093] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet11 : ∀ r ∈ ([4099,4111,4127,4129,4153,4159,4177,4201,4211,4219,4229,4231,4241,4243,4253,4261,4271,4273,4289,4297,4337,4339,4349,4357,4373,4391,4409,4421,4441,4447,4457,4463,4481,4483,4493,4507,4513,4517,4519,4567,4591,4597,4603,4621,4637,4639,4649,4657] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet12 : ∀ r ∈ ([4673,4721,4723,4729,4759,4793,4799,4801,4813,4817,4831,4861,4871,4877,4909,4919,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009,5011,5021,5051,5081,5087,5099,5101,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5237] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet13 : ∀ r ∈ ([5273,5281,5297,5303,5309,5347,5381,5387,5407,5417,5419,5431,5441,5449,5471,5479,5501,5507,5521,5531,5557,5573,5581,5591,5653,5657,5659,5669,5683,5689,5693,5701,5717,5737,5741,5749,5783,5801,5807,5813,5827,5839,5843,5849,5851,5861,5881,5897] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet14 : ∀ r ∈ ([5903,5939,5953,6007,6011,6037,6047,6053,6073,6079,6089,6113,6121,6131,6143,6151,6173,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6301,6311,6323,6329,6337,6353,6359,6361,6367,6379,6397,6421,6427,6449,6469,6473,6481,6521,6529] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet15 : ∀ r ∈ ([6547,6551,6553,6563,6569,6577,6581,6637,6653,6659,6661,6673,6679,6689,6691,6701,6709,6719,6733,6737,6761,6781,6791,6793,6803,6827,6833,6841,6857,6869,6871,6899,6907,6911,6947,6949,6961,6967,6971,6977,6983,6997,7013,7039,7043,7069,7079,7103] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet16 : ∀ r ∈ ([7121,7129,7151,7177,7193,7211,7219,7237,7243,7247,7283,7297,7307,7321,7349,7369,7393,7411,7417,7451,7457,7481,7487,7489,7507,7523,7537,7547,7561,7573,7577,7591,7607,7621,7639,7649,7673,7681,7687,7691,7699,7703,7753,7759,7789,7793,7817,7841] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet17 : ∀ r ∈ ([7853,7867,7873,7879,7883,7907,7927,7933,7951,8017,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147,8161,8167,8209,8221,8243,8273,8287,8297,8317,8329,8369,8387,8389,8419,8461,8501,8513,8521,8527,8537,8539,8543,8573,8597,8599,8627,8629,8647] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet18 : ∀ r ∈ ([8663,8669,8681,8689,8693,8699,8737,8741,8753,8761,8807,8831,8863,8867,8893,8929,8933,8941,8951,8963,8969,9001,9007,9029,9041,9049,9067,9091,9109,9127,9137,9151,9157,9161,9173,9181,9187,9199,9209,9239,9241,9277,9281,9293,9311,9319,9341,9371] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet19 : ∀ r ∈ ([9377,9397,9413,9433,9437,9461,9473,9479,9491,9497,9521,9547,9551,9619,9629,9643,9677,9679,9689,9697,9721,9733,9739,9743,9781,9791,9859,9883,9887,9901,9907,9931,9949,9967,10069,10177,10181,10193,10267,10289,10321,10333,10357,10399,10429,10433,10501,10529] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet20 : ∀ r ∈ ([10531,10567,10589,10597,10613,10639,10657,10691,10729,10789,10831,10837,10861,10909,10939,10949,10993,11047,11057,11069,11093,11117,11251,11261,11273,11287,11311,11329,11369,11393,11437,11447,11489,11497,11527,11551,11587,11617,11657,11743,11777,11779,11783,11801,11813,11839,11887,11909] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet21 : ∀ r ∈ ([11941,11953,11959,11969,12041,12049,12109,12157,12161,12203,12211,12241,12269,12289,12373,12377,12391,12409,12421,12437,12457,12473,12497,12517,12577,12589,12613,12619,12637,12641,12697,12713,12721,12781,12799,12809,12821,12829,12841,12889,12959,12967,12973,12983,13001,13009,13049,13093] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet22 : ∀ r ∈ ([13147,13159,13177,13219,13249,13297,13309,13313,13327,13337,13381,13411,13417,13441,13457,13477,13537,13577,13619,13627,13633,13669,13681,13721,13729,13789,13877,13913,13997,13999,14009,14011,14029,14057,14149,14173,14197,14249,14401,14407,14419,14449,14461,14551,14593,14633,14699,14713] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet23 : ∀ r ∈ ([14737,14753,14821,14879,14897,15053,15073,15091,15121,15217,15259,15277,15289,15299,15307,15319,15331,15349,15377,15391,15401,15427,15467,15497,15541,15601,15619,15629,15641,15661,15667,15671,15679,15727,15737,15739,15749,15773,15787,15817,15923,15937,15991,16073,16087,16097,16189,16249] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet24 : ∀ r ∈ ([16253,16267,16273,16301,16349,16417,16433,16447,16453,16519,16529,16651,16657,16673,16693,16729,16747,16811,16879,16889,16937,16981,17029,17053,17093,17107,17137,17183,17189,17191,17257,17351,17393,17449,17471,17491,17497,17659,17713,17737,17761,17839,17881,17977,17987,17989,18049,18121] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet25 : ∀ r ∈ ([18169,18217,18229,18253,18257,18289,18329,18379,18397,18439,18451,18457,18521,18637,18661,18679,18713,18787,18859,18869,18913,18917,18979,19037,19141,19231,19417,19421,19477,19489,19553,19559,19609,19687,19697,19699,19709,19751,19753,19763,19841,19867,19889,19913,20029,20047,20089,20101] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet26 : ∀ r ∈ ([20107,20113,20143,20161,20269,20297,20341,20431,20521,20549,20719,20743,20789,20897,21001,21059,21101,21379,21401,21433,21569,21617,21649,22129,22153,22193,22369,22381,22409,22531,22679,22769,22937,23041,23201,23291,23369,23417,23473,23537,23561,23581,23599,23627,23669,23747,23761,23833] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet27 : ∀ r ∈ ([23857,23869,23917,23977,24049,24107,24337,24547,24697,25073,25097,25121,25219,25447,25457,25577,25609,25913,25939,25969,26041,26227,26357,26393,26449,26633,26641,26669,26681,26693,26729,26737,26777,26849,26993,27109,27361,27397,27427,27551,27617,27793,28001,28069,28297,28439,28621,28657] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet28 : ∀ r ∈ ([28687,28729,28871,29009,29251,29389,29569,29669,29837,30013,30059,30109,30137,30161,30181,30313,30727,30977,31321,31337,31531,31601,31769,32003,32057,32077,32363,32531,32533,33211,33289,33403,33601,33647,33721,33739,33749,33757,33893,33941,33961,34171,34369,34381,34673,35317,35401,35569] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet29 : ∀ r ∈ ([35753,35923,36017,36473,36497,36697,37021,37039,37097,37409,37483,37489,38177,38189,38231,38609,38749,38767,38833,38953,39041,39097,39157,39163,39733,40639,40813,40961,41047,41161,41341,41641,41647,41761,41777,41849,41941,42181,42209,42257,42373,42509,42569,42649,42737,42841,42929,43177] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet30 : ∀ r ∈ ([43457,43541,43591,43649,43669,43721,43933,44017,44273,44449,44533,44729,44753,44953,45077,45281,45697,45817,46093,46477,46559,46933,47297,47407,47419,47623,47681,47711,47881,48049,48473,48781,49201,49279,50077,50581,50909,50951,50969,51217,51229,51473,51521,51769,52147,52153,52289,52301] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet31 : ∀ r ∈ ([52697,52937,53189,53437,53777,54293,54521,55079,55339,55589,55849,56489,56897,56921,57041,57557,57587,57679,57793,57917,58073,58129,59417,59419,59441,60661,60689,60889,61129,62761,62969,63179,63649,63667,64153] : List ℕ), r.Prime := by
  exact small_batch _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet32 : ∀ r ∈ ([65729,66721,67121,67141,67499,67567,68161,68213,68521,69481,69593,69691,69737,69761,70529,71153,72161,72313,73013,73037,73291,74017,74929,74941] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (65729,3,[2,2,2,2,2,2,13,79]),
    (66721,13,[2,2,2,2,2,3,5,139]),
    (67121,6,[2,2,2,2,5,839]),
    (67141,2,[2,2,3,3,5,373]),
    (67499,2,[2,33749]),
    (67567,3,[2,3,11261]),
    (68161,13,[2,2,2,2,2,2,3,5,71]),
    (68213,2,[2,2,17053]),
    (68521,7,[2,2,2,3,5,571]),
    (69481,7,[2,2,2,3,3,5,193]),
    (69593,3,[2,2,2,8699]),
    (69691,2,[2,3,5,23,101]),
    (69737,3,[2,2,2,23,379]),
    (69761,3,[2,2,2,2,2,2,2,5,109]),
    (70529,3,[2,2,2,2,2,2,2,19,29]),
    (71153,3,[2,2,2,2,4447]),
    (72161,6,[2,2,2,2,2,5,11,41]),
    (72313,5,[2,2,2,3,23,131]),
    (73013,2,[2,2,18253]),
    (73037,2,[2,2,19,31,31]),
    (73291,3,[2,3,5,7,349]),
    (74017,7,[2,2,2,2,2,3,3,257]),
    (74929,17,[2,2,2,2,3,7,223]),
    (74941,6,[2,2,3,5,1249])]
  let known : List ℕ := [41,71,79,101,109,131,139,193,223,257,349,373,379,571,839,1249,4447,8699,11261,17053,18253,33749]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 (union_prime primeSet18 primeSet2))) (union_prime (union_prime primeSet20 (union_prime primeSet24 primeSet25)) (union_prime primeSet28 (union_prime primeSet3 primeSet4)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet33 : ∀ r ∈ ([75217,75689,75833,76001,76463,76961,77081,77201,77369,77513,77551,78233,78737,79349,79481,80173,80231,80701,81077,81457,82913,83389,83969,84089] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (75217,5,[2,2,2,2,3,1567]),
    (75689,3,[2,2,2,9461]),
    (75833,3,[2,2,2,9479]),
    (76001,3,[2,2,2,2,2,5,5,5,19]),
    (76463,5,[2,38231]),
    (76961,3,[2,2,2,2,2,5,13,37]),
    (77081,3,[2,2,2,5,41,47]),
    (77201,3,[2,2,2,2,5,5,193]),
    (77369,3,[2,2,2,19,509]),
    (77513,3,[2,2,2,9689]),
    (77551,6,[2,3,5,5,11,47]),
    (78233,3,[2,2,2,7,11,127]),
    (78737,3,[2,2,2,2,7,19,37]),
    (79349,2,[2,2,83,239]),
    (79481,6,[2,2,2,5,1987]),
    (80173,6,[2,2,3,3,17,131]),
    (80231,7,[2,5,71,113]),
    (80701,2,[2,2,3,5,5,269]),
    (81077,2,[2,2,20269]),
    (81457,5,[2,2,2,2,3,1697]),
    (82913,3,[2,2,2,2,2,2591]),
    (83389,2,[2,2,3,6949]),
    (83969,3,[2,2,2,2,2,2,2,2,2,2,2,41]),
    (84089,3,[2,2,2,23,457])]
  let known : List ℕ := [37,41,47,71,83,113,127,131,193,239,269,457,509,1567,1697,1987,2591,6949,9461,9479,9689,20269,38231]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet15 (union_prime primeSet19 primeSet2))) (union_prime (union_prime primeSet26 primeSet29) (union_prime primeSet5 (union_prime primeSet6 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet34 : ∀ r ∈ ([84697,86137,86269,87187,87313,87641,87793,88037,89017,89963,90217,90529,91033,91097,91121,91129,91433,91513,92353,92863,93701,93937,94837,95801] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (84697,11,[2,2,2,3,3529]),
    (86137,5,[2,2,2,3,37,97]),
    (86269,6,[2,2,3,7,13,79]),
    (87187,3,[2,3,11,1321]),
    (87313,5,[2,2,2,2,3,17,107]),
    (87641,3,[2,2,2,5,7,313]),
    (87793,5,[2,2,2,2,3,31,59]),
    (88037,2,[2,2,13,1693]),
    (89017,5,[2,2,2,3,3709]),
    (89963,2,[2,31,1451]),
    (90217,22,[2,2,2,3,3,7,179]),
    (90529,7,[2,2,2,2,2,3,23,41]),
    (91033,5,[2,2,2,3,3793]),
    (91097,3,[2,2,2,59,193]),
    (91121,6,[2,2,2,2,5,17,67]),
    (91129,7,[2,2,2,3,3797]),
    (91433,3,[2,2,2,11,1039]),
    (91513,10,[2,2,2,3,3,31,41]),
    (92353,5,[2,2,2,2,2,2,3,13,37]),
    (92863,6,[2,3,3,7,11,67]),
    (93701,2,[2,2,5,5,937]),
    (93937,15,[2,2,2,2,3,19,103]),
    (94837,2,[2,2,3,7,1129]),
    (95801,3,[2,2,2,5,5,479])]
  let known : List ℕ := [37,41,59,67,79,97,103,107,179,193,313,479,937,1039,1129,1321,1451,1693,3529,3709,3793,3797]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet3 primeSet4) (union_prime primeSet5 primeSet9))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet35 : ∀ r ∈ ([95989,96281,96329,96401,96457,97301,97931,98897,99793,99881,100459,100801,101281,101833,102001,103349,104089,104561,105037,105449,105769,106219,107053,107927] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (95989,6,[2,2,3,19,421]),
    (96281,3,[2,2,2,5,29,83]),
    (96329,3,[2,2,2,12041]),
    (96401,3,[2,2,2,2,5,5,241]),
    (96457,5,[2,2,2,3,4019]),
    (97301,2,[2,2,5,5,7,139]),
    (97931,2,[2,5,7,1399]),
    (98897,3,[2,2,2,2,7,883]),
    (99793,5,[2,2,2,2,3,3,3,3,7,11]),
    (99881,6,[2,2,2,5,11,227]),
    (100459,2,[2,3,3,5581]),
    (100801,11,[2,2,2,2,2,2,3,3,5,5,7]),
    (101281,14,[2,2,2,2,2,3,5,211]),
    (101833,5,[2,2,2,3,4243]),
    (102001,31,[2,2,2,2,3,5,5,5,17]),
    (103349,3,[2,2,7,3691]),
    (104089,7,[2,2,2,3,4337]),
    (104561,6,[2,2,2,2,5,1307]),
    (105037,5,[2,2,3,8753]),
    (105449,6,[2,2,2,7,7,269]),
    (105769,7,[2,2,2,3,3,13,113]),
    (106219,7,[2,3,3,3,7,281]),
    (107053,5,[2,2,3,11,811]),
    (107927,5,[2,7,13,593])]
  let known : List ℕ := [83,113,139,211,227,241,269,281,421,593,811,883,1307,1399,3691,4019,4243,4337,5581,8753,12041]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet11 primeSet13))) (union_prime (union_prime primeSet18 primeSet2) (union_prime primeSet21 (union_prime primeSet3 primeSet4)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet36 : ∀ r ∈ ([108301,108457,109357,109937,110569,110681,112097,112153,112223,112979,113453,113957,114749,114769,115777,118673,119849,119953,121169,121493,121937,122033,122393,123377] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (108301,6,[2,2,3,5,5,19,19]),
    (108457,5,[2,2,2,3,4519]),
    (109357,11,[2,2,3,13,701]),
    (109937,3,[2,2,2,2,6871]),
    (110569,29,[2,2,2,3,17,271]),
    (110681,3,[2,2,2,5,2767]),
    (112097,3,[2,2,2,2,2,31,113]),
    (112153,7,[2,2,2,3,4673]),
    (112223,5,[2,11,5101]),
    (112979,2,[2,56489]),
    (113453,2,[2,2,113,251]),
    (113957,2,[2,2,31,919]),
    (114749,2,[2,2,28687]),
    (114769,11,[2,2,2,2,3,3,797]),
    (115777,10,[2,2,2,2,2,2,3,3,3,67]),
    (118673,3,[2,2,2,2,7417]),
    (119849,3,[2,2,2,71,211]),
    (119953,5,[2,2,2,2,3,3,7,7,17]),
    (121169,3,[2,2,2,2,7573]),
    (121493,2,[2,2,7,4339]),
    (121937,3,[2,2,2,2,7621]),
    (122033,3,[2,2,2,2,29,263]),
    (122393,3,[2,2,2,15299]),
    (123377,3,[2,2,2,2,11,701])]
  let known : List ℕ := [67,71,113,211,251,263,271,701,797,919,2767,4339,4519,4673,5101,6871,7417,7573,7621,15299,28687,56489]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet12 (union_prime primeSet15 primeSet16))) (union_prime (union_prime primeSet2 (union_prime primeSet23 primeSet28)) (union_prime primeSet3 (union_prime primeSet31 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet37 : ∀ r ∈ ([124633,127669,131489,133417,134081,135029,138041,138493,139121,139123,139663,139753,141223,141269,141497,141511,142057,142537,143401,144569,145399,145721,145969,146449] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (124633,5,[2,2,2,3,3,3,577]),
    (127669,2,[2,2,3,10639]),
    (131489,3,[2,2,2,2,2,7,587]),
    (133417,5,[2,2,2,3,3,17,109]),
    (134081,6,[2,2,2,2,2,2,5,419]),
    (135029,2,[2,2,33757]),
    (138041,3,[2,2,2,5,7,17,29]),
    (138493,2,[2,2,3,3,3847]),
    (139121,3,[2,2,2,2,5,37,47]),
    (139123,2,[2,3,3,59,131]),
    (139663,5,[2,3,3,7759]),
    (139753,5,[2,2,2,3,3,3,647]),
    (141223,3,[2,3,23537]),
    (141269,2,[2,2,35317]),
    (141497,3,[2,2,2,23,769]),
    (141511,3,[2,3,5,53,89]),
    (142057,5,[2,2,2,3,3,1973]),
    (142537,5,[2,2,2,3,5939]),
    (143401,13,[2,2,2,3,5,5,239]),
    (144569,3,[2,2,2,17,1063]),
    (145399,6,[2,3,11,2203]),
    (145721,3,[2,2,2,5,3643]),
    (145969,13,[2,2,2,2,3,3041]),
    (146449,11,[2,2,2,2,3,3,3,3,113])]
  let known : List ℕ := [37,47,53,59,89,109,113,131,239,419,577,587,647,769,1063,1973,2203,3041,3643,3847,5939,7759,10639,23537,33757,35317]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet14 (union_prime primeSet16 primeSet2))) (union_prime (union_prime primeSet20 (union_prime primeSet26 primeSet28)) (union_prime primeSet3 (union_prime primeSet6 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet38 : ∀ r ∈ ([146701,146941,147073,147089,147229,148157,150769,152429,152617,153529,154873,155069,155777,156671,157271,159737,160073,161233,163109,164581,165103,166781,166849,167047] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (146701,2,[2,2,3,3,5,5,163]),
    (146941,6,[2,2,3,5,31,79]),
    (147073,5,[2,2,2,2,2,2,2,3,383]),
    (147089,3,[2,2,2,2,29,317]),
    (147229,6,[2,2,3,12269]),
    (148157,2,[2,2,37039]),
    (150769,13,[2,2,2,2,3,3,3,349]),
    (152429,2,[2,2,53,719]),
    (152617,7,[2,2,2,3,6359]),
    (153529,7,[2,2,2,3,6397]),
    (154873,7,[2,2,2,3,3,3,3,239]),
    (155069,2,[2,2,38767]),
    (155777,3,[2,2,2,2,2,2,2,1217]),
    (156671,7,[2,5,15667]),
    (157271,7,[2,5,15727]),
    (159737,3,[2,2,2,41,487]),
    (160073,5,[2,2,2,11,17,107]),
    (161233,5,[2,2,2,2,3,3359]),
    (163109,2,[2,2,11,11,337]),
    (164581,10,[2,2,3,5,13,211]),
    (165103,5,[2,3,7,3931]),
    (166781,2,[2,2,5,31,269]),
    (166849,17,[2,2,2,2,2,2,3,11,79]),
    (167047,3,[2,3,11,2531])]
  let known : List ℕ := [41,53,79,107,163,211,239,269,317,337,349,383,487,719,1217,2531,3359,3931,6359,6397,12269,15667,15727,37039,38767]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet14 primeSet2))) (union_prime (union_prime primeSet21 (union_prime primeSet23 primeSet29)) (union_prime primeSet4 (union_prime primeSet7 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet39 : ∀ r ∈ ([172433,172553,172993,174481,174901,175069,175303,175601,175961,176329,178289,179897,181201,181813,182209,182261,182713,187349,187633,188473,189523,190321,195049,195809] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (172433,3,[2,2,2,2,13,829]),
    (172553,3,[2,2,2,21569]),
    (172993,5,[2,2,2,2,2,2,3,17,53]),
    (174481,7,[2,2,2,2,3,5,727]),
    (174901,6,[2,2,3,5,5,11,53]),
    (175069,2,[2,2,3,3,3,1621]),
    (175303,5,[2,3,3,9739]),
    (175601,3,[2,2,2,2,5,5,439]),
    (175961,3,[2,2,2,5,53,83]),
    (176329,14,[2,2,2,3,3,31,79]),
    (178289,3,[2,2,2,2,11,1013]),
    (179897,3,[2,2,2,113,199]),
    (181201,13,[2,2,2,2,3,5,5,151]),
    (181813,2,[2,2,3,109,139]),
    (182209,14,[2,2,2,2,2,2,3,13,73]),
    (182261,2,[2,2,5,13,701]),
    (182713,13,[2,2,2,3,23,331]),
    (187349,2,[2,2,7,6691]),
    (187633,5,[2,2,2,2,3,3,1303]),
    (188473,5,[2,2,2,3,7853]),
    (189523,3,[2,3,3,10529]),
    (190321,14,[2,2,2,2,3,5,13,61]),
    (195049,11,[2,2,2,3,3,3,3,7,43]),
    (195809,3,[2,2,2,2,2,29,211])]
  let known : List ℕ := [43,53,61,73,79,83,109,113,139,151,199,211,331,439,701,727,829,1013,1303,1621,6691,7853,9739,10529,21569]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet15 (union_prime primeSet17 primeSet19))) (union_prime (union_prime primeSet2 primeSet26) (union_prime primeSet3 (union_prime primeSet4 primeSet5)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet40 : ∀ r ∈ ([198953,199721,199729,201151,202717,204641,204857,206177,210601,212161,213881,215471,216233,217979,219389,219599,219829,221737,222361,223241,223313,224177,224911,225697] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (198953,3,[2,2,2,13,1913]),
    (199721,3,[2,2,2,5,4993]),
    (199729,7,[2,2,2,2,3,3,19,73]),
    (201151,3,[2,3,3,3,5,5,149]),
    (202717,6,[2,2,3,3,3,1877]),
    (204641,3,[2,2,2,2,2,5,1279]),
    (204857,3,[2,2,2,29,883]),
    (206177,3,[2,2,2,2,2,17,379]),
    (210601,7,[2,2,2,3,3,3,3,5,5,13]),
    (212161,7,[2,2,2,2,2,2,3,5,13,17]),
    (213881,3,[2,2,2,5,5347]),
    (215471,7,[2,5,29,743]),
    (216233,3,[2,2,2,151,179]),
    (217979,2,[2,73,1493]),
    (219389,2,[2,2,13,4219]),
    (219599,7,[2,59,1861]),
    (219829,2,[2,2,3,7,2617]),
    (221737,5,[2,2,2,3,9239]),
    (222361,23,[2,2,2,3,5,17,109]),
    (223241,6,[2,2,2,5,5581]),
    (223313,3,[2,2,2,2,17,821]),
    (224177,3,[2,2,2,2,14011]),
    (224911,3,[2,3,3,3,5,7,7,17]),
    (225697,5,[2,2,2,2,2,3,2351])]
  let known : List ℕ := [59,73,109,149,151,179,379,743,821,883,1279,1493,1861,1877,1913,2351,2617,4219,4993,5347,5581,9239,14011]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet12 (union_prime primeSet13 primeSet18))) (union_prime (union_prime primeSet2 (union_prime primeSet22 primeSet3)) (union_prime primeSet4 (union_prime primeSet5 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet41 : ∀ r ∈ ([226201,230969,231017,232153,232891,237157,237733,238921,239017,240473,242633,243917,248569,248627,249311,251233,251609,252641,252761,252869,252881,253553,254489,260713] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (226201,7,[2,2,2,3,5,5,13,29]),
    (230969,3,[2,2,2,28871]),
    (231017,3,[2,2,2,67,431]),
    (232153,5,[2,2,2,3,17,569]),
    (232891,2,[2,3,5,7,1109]),
    (237157,2,[2,2,3,19763]),
    (237733,2,[2,2,3,11,1801]),
    (238921,23,[2,2,2,3,5,11,181]),
    (239017,5,[2,2,2,3,23,433]),
    (240473,3,[2,2,2,30059]),
    (242633,3,[2,2,2,13,2333]),
    (243917,2,[2,2,17,17,211]),
    (248569,7,[2,2,2,3,10357]),
    (248627,2,[2,7,7,43,59]),
    (249311,29,[2,5,107,233]),
    (251233,5,[2,2,2,2,2,3,2617]),
    (251609,6,[2,2,2,7,4493]),
    (252641,3,[2,2,2,2,2,5,1579]),
    (252761,6,[2,2,2,5,71,89]),
    (252869,2,[2,2,7,11,821]),
    (252881,3,[2,2,2,2,5,29,109]),
    (253553,3,[2,2,2,2,13,23,53]),
    (254489,3,[2,2,2,13,2447]),
    (260713,5,[2,2,2,3,3,3,17,71])]
  let known : List ℕ := [43,53,59,67,71,89,107,109,181,211,233,431,433,569,821,1109,1579,1801,2333,2447,2617,4493,10357,19763,28871,30059]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 (union_prime primeSet19 primeSet2))) (union_prime (union_prime primeSet25 primeSet28) (union_prime primeSet3 (union_prime primeSet5 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet42 : ∀ r ∈ ([265423,268529,269473,269561,269701,269761,270913,271849,272693,274951,276049,277549,277993,281833,285697,289241,289297,293651,295187,295219,295517,295601,302273,302629] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (265423,5,[2,3,31,1427]),
    (268529,3,[2,2,2,2,13,1291]),
    (269473,5,[2,2,2,2,2,3,7,401]),
    (269561,7,[2,2,2,5,23,293]),
    (269701,7,[2,2,3,5,5,29,31]),
    (269761,13,[2,2,2,2,2,2,3,5,281]),
    (270913,7,[2,2,2,2,2,2,3,17,83]),
    (271849,11,[2,2,2,3,47,241]),
    (272693,2,[2,2,7,9739]),
    (274951,3,[2,3,3,5,5,13,47]),
    (276049,13,[2,2,2,2,3,3,3,3,3,71]),
    (277549,2,[2,2,3,101,229]),
    (277993,5,[2,2,2,3,3,3,3,3,11,13]),
    (281833,5,[2,2,2,3,11743]),
    (285697,5,[2,2,2,2,2,2,2,2,2,2,3,3,31]),
    (289241,3,[2,2,2,5,7,1033]),
    (289297,5,[2,2,2,2,3,3,7,7,41]),
    (293651,6,[2,5,5,7,839]),
    (295187,5,[2,37,3989]),
    (295219,3,[2,3,3,3,7,11,71]),
    (295517,2,[2,2,13,5683]),
    (295601,3,[2,2,2,2,5,5,739]),
    (302273,3,[2,2,2,2,2,2,4723]),
    (302629,2,[2,2,3,25219])]
  let known : List ℕ := [37,41,47,71,83,101,229,241,281,293,401,739,839,1033,1291,1427,3989,4723,5683,9739,11743,25219]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet12 primeSet13))) (union_prime (union_prime primeSet19 (union_prime primeSet2 primeSet20)) (union_prime primeSet27 (union_prime primeSet3 primeSet4)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet43 : ∀ r ∈ ([302873,304009,309121,316201,317323,321301,324073,329683,331889,336041,336221,337121,338321,340073,343901,351497,354253,358279,362851,364747,366161,367369,368633,369013] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (302873,3,[2,2,2,17,17,131]),
    (304009,7,[2,2,2,3,53,239]),
    (309121,13,[2,2,2,2,2,2,2,3,5,7,23]),
    (316201,11,[2,2,2,3,5,5,17,31]),
    (317323,2,[2,3,3,17,17,61]),
    (321301,2,[2,2,3,3,3,5,5,7,17]),
    (324073,5,[2,2,2,3,3,7,643]),
    (329683,2,[2,3,23,2389]),
    (331889,3,[2,2,2,2,20743]),
    (336041,3,[2,2,2,5,31,271]),
    (336221,2,[2,2,5,16811]),
    (337121,6,[2,2,2,2,2,5,7,7,43]),
    (338321,3,[2,2,2,2,5,4229]),
    (340073,3,[2,2,2,42509]),
    (343901,2,[2,2,5,5,19,181]),
    (351497,3,[2,2,2,53,829]),
    (354253,2,[2,2,3,53,557]),
    (358279,3,[2,3,211,283]),
    (362851,3,[2,3,5,5,41,59]),
    (364747,3,[2,3,31,37,53]),
    (366161,3,[2,2,2,2,5,23,199]),
    (367369,11,[2,2,2,3,15307]),
    (368633,3,[2,2,2,11,59,71]),
    (369013,6,[2,2,3,7,23,191])]
  let known : List ℕ := [37,41,43,53,59,61,71,131,181,191,199,211,239,271,283,557,643,829,2389,4229,15307,16811,20743,42509]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 (union_prime primeSet2 primeSet23))) (union_prime (union_prime primeSet24 primeSet26) (union_prime primeSet29 (union_prime primeSet3 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet44 : ∀ r ∈ ([372049,372241,381629,382709,383633,387137,387437,391801,393577,394721,397297,397897,398273,403061,407153,412457,413689,417617,426917,428161,429361,429413,430691,431369] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (372049,13,[2,2,2,2,3,23,337]),
    (372241,19,[2,2,2,2,3,3,5,11,47]),
    (381629,3,[2,2,13,41,179]),
    (382709,2,[2,2,241,397]),
    (383633,3,[2,2,2,2,23977]),
    (387137,3,[2,2,2,2,2,2,23,263]),
    (387437,2,[2,2,7,101,137]),
    (391801,13,[2,2,2,3,5,5,653]),
    (393577,5,[2,2,2,3,23,23,31]),
    (394721,3,[2,2,2,2,2,5,2467]),
    (397297,5,[2,2,2,2,3,3,31,89]),
    (397897,7,[2,2,2,3,59,281]),
    (398273,3,[2,2,2,2,2,2,7,7,127]),
    (403061,3,[2,2,5,7,2879]),
    (407153,3,[2,2,2,2,25447]),
    (412457,3,[2,2,2,11,43,109]),
    (413689,14,[2,2,2,3,11,1567]),
    (417617,3,[2,2,2,2,43,607]),
    (426917,2,[2,2,7,79,193]),
    (428161,22,[2,2,2,2,2,2,2,3,5,223]),
    (429361,19,[2,2,2,2,3,5,1789]),
    (429413,2,[2,2,31,3463]),
    (430691,2,[2,5,13,3313]),
    (431369,3,[2,2,2,7,7703])]
  let known : List ℕ := [41,43,47,59,79,89,101,109,127,137,179,193,223,241,263,281,337,397,607,653,1567,1789,2467,2879,3313,3463,7703,23977,25447]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet16 primeSet2)) (union_prime (union_prime primeSet27 primeSet5) (union_prime primeSet7 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet45 : ∀ r ∈ ([432857,433207,433513,433861,437881,445741,449093,449797,451901,455201,457609,460181,465781,468137,475621,477941,480209,481577,484361,487049,487489,488441,492641,492853] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (432857,3,[2,2,2,61,887]),
    (433207,5,[2,3,3,41,587]),
    (433513,10,[2,2,2,3,3,3,3,3,223]),
    (433861,2,[2,2,3,5,7,1033]),
    (437881,7,[2,2,2,3,5,41,89]),
    (445741,10,[2,2,3,5,17,19,23]),
    (449093,2,[2,2,7,43,373]),
    (449797,2,[2,2,3,37483]),
    (451901,2,[2,2,5,5,4519]),
    (455201,3,[2,2,2,2,2,5,5,569]),
    (457609,7,[2,2,2,3,23,829]),
    (460181,3,[2,2,5,7,19,173]),
    (465781,11,[2,2,3,5,7,1109]),
    (468137,3,[2,2,2,163,359]),
    (475621,6,[2,2,3,5,7927]),
    (477941,2,[2,2,5,23,1039]),
    (480209,3,[2,2,2,2,30013]),
    (481577,3,[2,2,2,17,3541]),
    (484361,3,[2,2,2,5,12109]),
    (487049,3,[2,2,2,23,2647]),
    (487489,13,[2,2,2,2,2,2,3,2539]),
    (488441,3,[2,2,2,5,12211]),
    (492641,6,[2,2,2,2,2,5,3079]),
    (492853,2,[2,2,3,67,613])]
  let known : List ℕ := [41,43,61,67,89,163,173,223,359,373,569,587,613,829,887,1033,1039,1109,2539,2647,3079,3541,4519,7927,12109,12211,30013,37483]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet17 (union_prime primeSet2 primeSet21))) (union_prime (union_prime primeSet28 (union_prime primeSet29 primeSet3)) (union_prime primeSet7 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet46 : ∀ r ∈ ([500809,501133,501617,503753,504197,505409,506173,510889,515969,517087,517217,520529,530209,536749,540697,548657,553073,555097,555593,557033,570659,571477,572069,572687] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (500809,17,[2,2,2,3,7,11,271]),
    (501133,2,[2,2,3,41761]),
    (501617,3,[2,2,2,2,107,293]),
    (503753,3,[2,2,2,62969]),
    (504197,2,[2,2,7,11,1637]),
    (505409,3,[2,2,2,2,2,2,53,149]),
    (506173,2,[2,2,3,42181]),
    (510889,26,[2,2,2,3,7,3041]),
    (515969,3,[2,2,2,2,2,2,2,29,139]),
    (517087,3,[2,3,3,23,1249]),
    (517217,3,[2,2,2,2,2,7,2309]),
    (520529,3,[2,2,2,2,32533]),
    (530209,19,[2,2,2,2,2,3,3,7,263]),
    (536749,6,[2,2,3,44729]),
    (540697,5,[2,2,2,3,13,1733]),
    (548657,3,[2,2,2,2,53,647]),
    (553073,3,[2,2,2,2,13,2659]),
    (555097,5,[2,2,2,3,101,229]),
    (555593,3,[2,2,2,37,1877]),
    (557033,3,[2,2,2,7,7,7,7,29]),
    (570659,2,[2,11,25939]),
    (571477,2,[2,2,3,47623]),
    (572069,2,[2,2,7,20431]),
    (572687,5,[2,37,71,109])]
  let known : List ℕ := [37,53,71,101,107,109,139,149,229,263,271,293,647,1249,1637,1733,1877,2309,2659,3041,20431,25939,32533,41761,42181,44729,47623,62969]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet2)) (union_prime (union_prime primeSet26 primeSet27) (union_prime primeSet28 primeSet29))) (union_prime (union_prime primeSet30 (union_prime primeSet31 primeSet4)) (union_prime (union_prime primeSet5 primeSet6) (union_prime primeSet7 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet47 : ∀ r ∈ ([573737,576221,583273,586801,589481,598123,600949,605947,608011,617677,621473,623041,624649,629113,638269,647261,648181,648931,649073,653117,653929,671161,675221,690553] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (573737,3,[2,2,2,29,2473]),
    (576221,2,[2,2,5,47,613]),
    (583273,5,[2,2,2,3,3,8101]),
    (586801,7,[2,2,2,2,3,3,5,5,163]),
    (589481,3,[2,2,2,5,14737]),
    (598123,2,[2,3,3,7,47,101]),
    (600949,2,[2,2,3,3,16693]),
    (605947,3,[2,3,11,9181]),
    (608011,3,[2,3,5,13,1559]),
    (617677,2,[2,2,3,51473]),
    (621473,3,[2,2,2,2,2,19421]),
    (623041,7,[2,2,2,2,2,2,3,5,11,59]),
    (624649,23,[2,2,2,3,17,1531]),
    (629113,10,[2,2,2,3,11,2383]),
    (638269,2,[2,2,3,53189]),
    (647261,2,[2,2,5,32363]),
    (648181,2,[2,2,3,3,5,13,277]),
    (648931,3,[2,3,5,97,223]),
    (649073,3,[2,2,2,2,113,359]),
    (653117,2,[2,2,67,2437]),
    (653929,7,[2,2,2,3,11,2477]),
    (671161,31,[2,2,2,3,5,7,17,47]),
    (675221,3,[2,2,5,7,7,13,53]),
    (690553,5,[2,2,2,3,3,3,23,139])]
  let known : List ℕ := [47,53,59,67,97,101,113,139,163,223,277,359,613,1531,1559,2383,2437,2473,2477,8101,9181,14737,16693,19421,32363,51473,53189]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet17)) (union_prime (union_prime primeSet18 primeSet2) (union_prime primeSet23 primeSet24))) (union_prime (union_prime primeSet25 (union_prime primeSet28 primeSet30)) (union_prime (union_prime primeSet31 primeSet4) (union_prime primeSet5 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet48 : ∀ r ∈ ([704441,711397,735073,742993,754073,754337,768073,788897,791933,802589,807113,835001,845069,850897,856733,859669,870871,873049,877543,878197,885529,886969,891481,896633] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (704441,3,[2,2,2,5,11,1601]),
    (711397,5,[2,2,3,3,3,7,941]),
    (735073,5,[2,2,2,2,2,3,13,19,31]),
    (742993,10,[2,2,2,2,3,23,673]),
    (754073,3,[2,2,2,11,11,19,41]),
    (754337,3,[2,2,2,2,2,11,2143]),
    (768073,5,[2,2,2,3,32003]),
    (788897,3,[2,2,2,2,2,89,277]),
    (791933,3,[2,2,29,6827]),
    (802589,2,[2,2,283,709]),
    (807113,3,[2,2,2,233,433]),
    (835001,3,[2,2,2,5,5,5,5,167]),
    (845069,3,[2,2,7,30181]),
    (850897,5,[2,2,2,2,3,3,19,311]),
    (856733,2,[2,2,17,43,293]),
    (859669,2,[2,2,3,71,1009]),
    (870871,11,[2,3,5,7,11,13,29]),
    (873049,19,[2,2,2,3,11,3307]),
    (877543,7,[2,3,23,6359]),
    (878197,2,[2,2,3,11,6653]),
    (885529,13,[2,2,2,3,3,7,7,251]),
    (886969,11,[2,2,2,3,3,97,127]),
    (891481,11,[2,2,2,3,5,17,19,23]),
    (896633,3,[2,2,2,11,23,443])]
  let known : List ℕ := [41,43,71,89,97,127,167,233,251,277,283,293,311,433,443,673,709,941,1009,1601,2143,3307,6359,6653,6827,30181,32003]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet14 (union_prime primeSet15 primeSet2))) (union_prime (union_prime primeSet28 primeSet3) (union_prime primeSet5 (union_prime primeSet6 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet49 : ∀ r ∈ ([904489,909037,913853,915769,919817,922897,927961,929897,929977,935687,939769,941971,949213,954133,961633,971561,985867,989873,996857,999217,1007161,1018673,1020631,1022209] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (904489,14,[2,2,2,3,13,13,223]),
    (909037,5,[2,2,3,3,3,19,443]),
    (913853,2,[2,2,17,89,151]),
    (915769,11,[2,2,2,3,3,7,23,79]),
    (919817,3,[2,2,2,23,4999]),
    (922897,5,[2,2,2,2,3,3,13,17,29]),
    (927961,7,[2,2,2,3,5,11,19,37]),
    (929897,3,[2,2,2,11,10567]),
    (929977,10,[2,2,2,3,38749]),
    (935687,5,[2,23,20341]),
    (939769,11,[2,2,2,3,39157]),
    (941971,3,[2,3,5,17,1847]),
    (949213,2,[2,2,3,3,3,11,17,47]),
    (954133,2,[2,2,3,23,3457]),
    (961633,5,[2,2,2,2,2,3,3,3,3,7,53]),
    (971561,3,[2,2,2,5,107,227]),
    (985867,3,[2,3,7,23473]),
    (989873,3,[2,2,2,2,13,4759]),
    (996857,3,[2,2,2,7,7,2543]),
    (999217,5,[2,2,2,2,3,3,3,3,3,257]),
    (1007161,53,[2,2,2,3,5,7,11,109]),
    (1018673,3,[2,2,2,2,63667]),
    (1020631,3,[2,3,5,13,2617]),
    (1022209,7,[2,2,2,2,2,2,2,2,3,11,11,11])]
  let known : List ℕ := [37,47,53,79,89,107,109,151,223,227,257,443,1847,2543,2617,3457,4759,4999,10567,20341,23473,38749,39157,63667]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet12 (union_prime primeSet20 primeSet26))) (union_prime (union_prime primeSet29 primeSet31) (union_prime primeSet5 (union_prime primeSet7 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet50 : ∀ r ∈ ([1024421,1025537,1036027,1036261,1052537,1055809,1056481,1061897,1068409,1069819,1071181,1097081,1122133,1127969,1128811,1129561,1134977,1143113,1166441,1167697,1196813,1203421,1207429,1216021] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (1024421,2,[2,2,5,17,23,131]),
    (1025537,3,[2,2,2,2,2,2,2,2,2,2003]),
    (1036027,3,[2,3,3,57557]),
    (1036261,2,[2,2,3,3,3,5,19,101]),
    (1052537,3,[2,2,2,149,883]),
    (1055809,7,[2,2,2,2,2,2,3,3,3,13,47]),
    (1056481,7,[2,2,2,2,2,3,5,31,71]),
    (1061897,3,[2,2,2,11,11,1097]),
    (1068409,7,[2,2,2,3,3,11,19,71]),
    (1069819,2,[2,3,37,61,79]),
    (1071181,7,[2,2,3,3,5,11,541]),
    (1097081,3,[2,2,2,5,27427]),
    (1122133,2,[2,2,3,11,8501]),
    (1127969,3,[2,2,2,2,2,101,349]),
    (1128811,10,[2,3,5,191,197]),
    (1129561,29,[2,2,2,3,5,9413]),
    (1134977,3,[2,2,2,2,2,2,2,8867]),
    (1143113,3,[2,2,2,43,3323]),
    (1166441,3,[2,2,2,5,11,11,241]),
    (1167697,7,[2,2,2,2,3,3,3,3,17,53]),
    (1196813,2,[2,2,433,691]),
    (1203421,6,[2,2,3,5,31,647]),
    (1207429,2,[2,2,3,239,421]),
    (1216021,2,[2,2,3,5,13,1559])]
  let known : List ℕ := [37,43,47,53,61,71,79,101,131,149,191,197,239,241,349,421,433,541,647,691,883,1097,1559,2003,3323,8501,8867,9413,27427,57557]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet17)) (union_prime primeSet18 (union_prime primeSet19 primeSet2))) (union_prime (union_prime primeSet27 (union_prime primeSet3 primeSet31)) (union_prime primeSet5 (union_prime primeSet6 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet51 : ∀ r ∈ ([1222097,1226857,1240361,1246249,1256009,1256737,1257953,1275227,1276603,1286657,1306519,1323689,1359641,1362209,1377349,1379813,1389697,1421317,1432801,1441681,1473529,1487359,1504417,1511977] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (1222097,3,[2,2,2,2,17,4493]),
    (1226857,5,[2,2,2,3,17,31,97]),
    (1240361,3,[2,2,2,5,11,2819]),
    (1246249,23,[2,2,2,3,3,19,911]),
    (1256009,3,[2,2,2,13,13,929]),
    (1256737,5,[2,2,2,2,2,3,13,19,53]),
    (1257953,3,[2,2,2,2,2,19,2069]),
    (1275227,2,[2,59,101,107]),
    (1276603,2,[2,3,263,809]),
    (1286657,5,[2,2,2,2,2,2,2,2,2,7,359]),
    (1306519,3,[2,3,17,12809]),
    (1323689,3,[2,2,2,17,9733]),
    (1359641,3,[2,2,2,5,19,1789]),
    (1362209,3,[2,2,2,2,2,42569]),
    (1377349,6,[2,2,3,7,19,863]),
    (1379813,2,[2,2,7,49279]),
    (1389697,5,[2,2,2,2,2,2,2,3,7,11,47]),
    (1421317,2,[2,2,3,3,13,3037]),
    (1432801,7,[2,2,2,2,2,3,3,5,5,199]),
    (1441681,11,[2,2,2,2,3,5,6007]),
    (1473529,13,[2,2,2,3,7,7,7,179]),
    (1487359,3,[2,3,3,19,4349]),
    (1504417,7,[2,2,2,2,2,3,15671]),
    (1511977,7,[2,2,2,3,73,863])]
  let known : List ℕ := [47,53,59,73,97,101,107,179,199,263,359,809,863,911,929,1789,2069,2819,3037,4349,4493,6007,9733,12809,15671,42569,49279]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime (union_prime primeSet14 primeSet19) (union_prime primeSet2 primeSet21))) (union_prime (union_prime primeSet23 (union_prime primeSet29 primeSet3)) (union_prime (union_prime primeSet30 primeSet5) (union_prime primeSet6 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet52 : ∀ r ∈ ([1517921,1518589,1524377,1527577,1534289,1539721,1563137,1567999,1573709,1603601,1605761,1607513,1622431,1637371,1658977,1666417,1684169,1698913,1713769,1724741,1736797,1740359,1741741,1744733] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (1517921,3,[2,2,2,2,2,5,53,179]),
    (1518589,6,[2,2,3,3,3,3,43,109]),
    (1524377,3,[2,2,2,7,163,167]),
    (1527577,5,[2,2,2,3,63649]),
    (1534289,3,[2,2,2,2,7,7,19,103]),
    (1539721,19,[2,2,2,3,3,5,7,13,47]),
    (1563137,3,[2,2,2,2,2,2,2,2,2,43,71]),
    (1567999,3,[2,3,3,3,3,9679]),
    (1573709,2,[2,2,397,991]),
    (1603601,3,[2,2,2,2,5,5,19,211]),
    (1605761,3,[2,2,2,2,2,2,2,5,13,193]),
    (1607513,3,[2,2,2,43,4673]),
    (1622431,3,[2,3,3,3,3,5,2003]),
    (1637371,2,[2,3,3,5,7,23,113]),
    (1658977,5,[2,2,2,2,2,3,11,1571]),
    (1666417,5,[2,2,2,2,3,149,233]),
    (1684169,6,[2,2,2,31,6791]),
    (1698913,5,[2,2,2,2,2,3,3,17,347]),
    (1713769,11,[2,2,2,3,7,101,101]),
    (1724741,2,[2,2,5,83,1039]),
    (1736797,5,[2,2,3,101,1433]),
    (1740359,11,[2,17,17,3011]),
    (1741741,2,[2,2,3,5,7,11,13,29]),
    (1744733,2,[2,2,11,19,2087])]
  let known : List ℕ := [43,47,53,71,83,101,103,109,113,149,163,167,179,193,211,233,347,397,991,1039,1433,1571,2003,2087,3011,4673,6791,9679,63649]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet12 (union_prime primeSet15 primeSet19))) (union_prime (union_prime primeSet3 (union_prime primeSet31 primeSet4)) (union_prime primeSet5 (union_prime primeSet6 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet53 : ∀ r ∈ ([1745459,1782167,1782961,1814737,1840723,1848593,1853879,1870951,1897729,1928561,1955417,1961929,1972777,1977581,2003201,2012033,2031937,2032021,2045753,2060161,2070569,2075257,2092369,2098609] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (1745459,2,[2,11,13,17,359]),
    (1782167,5,[2,29,30727]),
    (1782961,7,[2,2,2,2,3,5,17,19,23]),
    (1814737,13,[2,2,2,2,3,7,11,491]),
    (1840723,2,[2,3,13,23599]),
    (1848593,3,[2,2,2,2,31,3727]),
    (1853879,11,[2,13,113,631]),
    (1870951,11,[2,3,5,5,12473]),
    (1897729,13,[2,2,2,2,2,2,2,2,3,7,353]),
    (1928561,3,[2,2,2,2,5,24107]),
    (1955417,3,[2,2,2,61,4007]),
    (1961929,22,[2,2,2,3,3,3,31,293]),
    (1972777,5,[2,2,2,3,13,6323]),
    (1977581,2,[2,2,5,11,89,101]),
    (2003201,3,[2,2,2,2,2,2,2,2,5,5,313]),
    (2012033,3,[2,2,2,2,2,2,2,11,1429]),
    (2031937,5,[2,2,2,2,2,2,3,19,557]),
    (2032021,2,[2,2,3,3,3,5,53,71]),
    (2045753,3,[2,2,2,31,73,113]),
    (2060161,7,[2,2,2,2,2,2,2,3,5,29,37]),
    (2070569,6,[2,2,2,67,3863]),
    (2075257,10,[2,2,2,3,3,19,37,41]),
    (2092369,7,[2,2,2,2,3,43591]),
    (2098609,13,[2,2,2,2,3,43721])]
  let known : List ℕ := [37,41,53,61,67,71,73,89,101,113,293,313,353,359,491,557,631,1429,3727,3863,4007,6323,12473,23599,24107,30727,43591,43721]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet14 primeSet2))) (union_prime (union_prime primeSet21 (union_prime primeSet26 primeSet27)) (union_prime primeSet28 (union_prime primeSet30 primeSet4)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet54 : ∀ r ∈ ([2109101,2117561,2119913,2141917,2171929,2198617,2248013,2256931,2271337,2277211,2318153,2358617,2417923,2425249,2426833,2432041,2453713,2511413,2521817,2529619,2531761,2532209,2533009,2552833] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (2109101,2,[2,2,5,5,7,23,131]),
    (2117561,3,[2,2,2,5,167,317]),
    (2119913,3,[2,2,2,193,1373]),
    (2141917,2,[2,2,3,7,43,593]),
    (2171929,29,[2,2,2,3,11,19,433]),
    (2198617,13,[2,2,2,3,7,23,569]),
    (2248013,2,[2,2,13,17,2543]),
    (2256931,31,[2,3,3,3,5,13,643]),
    (2271337,7,[2,2,2,3,17,19,293]),
    (2277211,19,[2,3,5,13,5839]),
    (2318153,3,[2,2,2,19,101,151]),
    (2358617,3,[2,2,2,13,22679]),
    (2417923,3,[2,3,3,13,10333]),
    (2425249,11,[2,2,2,2,2,3,3,3,7,401]),
    (2426833,5,[2,2,2,2,3,3,19,887]),
    (2432041,7,[2,2,2,3,5,13,1559]),
    (2453713,10,[2,2,2,2,3,17,31,97]),
    (2511413,3,[2,2,37,71,239]),
    (2521817,5,[2,2,2,11,28657]),
    (2529619,2,[2,3,7,13,41,113]),
    (2531761,13,[2,2,2,2,3,5,7,11,137]),
    (2532209,3,[2,2,2,2,7,23,983]),
    (2533009,7,[2,2,2,2,3,113,467]),
    (2552833,5,[2,2,2,2,2,2,2,2,2,2,3,3,277])]
  let known : List ℕ := [37,41,43,71,97,101,113,131,137,151,167,193,239,277,293,317,401,433,467,569,593,643,887,983,1373,1559,2543,5839,10333,22679,28657]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet13 (union_prime primeSet19 primeSet2))) (union_prime (union_prime primeSet26 (union_prime primeSet27 primeSet3)) (union_prime primeSet4 (union_prime primeSet5 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet55 : ∀ r ∈ ([2571497,2600341,2620129,2635949,2639353,2662399,2680753,2686273,2723789,2744881,2788529,2841109,2872853,2874721,2889841,2890369,2895449,2902609,2922097,2938097,2949953,2990677,3021001,3032593] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (2571497,3,[2,2,2,127,2531]),
    (2600341,6,[2,2,3,5,19,2281]),
    (2620129,11,[2,2,2,2,2,3,7,7,557]),
    (2635949,2,[2,2,7,47,2003]),
    (2639353,5,[2,2,2,3,17,6469]),
    (2662399,3,[2,3,3,211,701]),
    (2680753,5,[2,2,2,2,3,55849]),
    (2686273,10,[2,2,2,2,2,2,3,17,823]),
    (2723789,2,[2,2,521,1307]),
    (2744881,11,[2,2,2,2,3,5,11437]),
    (2788529,3,[2,2,2,2,397,439]),
    (2841109,7,[2,2,3,17,19,733]),
    (2872853,2,[2,2,139,5167]),
    (2874721,14,[2,2,2,2,2,3,5,53,113]),
    (2889841,13,[2,2,2,2,3,5,12041]),
    (2890369,7,[2,2,2,2,2,2,2,3,3,13,193]),
    (2895449,3,[2,2,2,19,43,443]),
    (2902609,11,[2,2,2,2,3,3,3,6719]),
    (2922097,11,[2,2,2,2,3,17,3581]),
    (2938097,3,[2,2,2,2,7,37,709]),
    (2949953,3,[2,2,2,2,2,2,46093]),
    (2990677,2,[2,2,3,13,19,1009]),
    (3021001,23,[2,2,2,3,5,5,5,19,53]),
    (3032593,10,[2,2,2,2,3,63179])]
  let known : List ℕ := [37,43,47,53,113,127,139,193,211,397,439,443,521,557,701,709,733,823,1009,1307,2003,2281,2531,3581,5167,6469,6719,11437,12041,46093,55849,63179]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet12)) (union_prime (union_prime primeSet14 primeSet15) (union_prime primeSet2 primeSet20))) (union_prime (union_prime (union_prime primeSet21 primeSet3) (union_prime primeSet30 primeSet31)) (union_prime (union_prime primeSet4 primeSet6) (union_prime primeSet7 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet56 : ∀ r ∈ ([3079441,3123173,3142729,3213377,3229649,3427513,3483481,3512233,3597017,3667273,3669709,3685273,3732221,3751421,3762631,3795457,3889261,3898001,3930841,3973381,3978031,4037531,4042111,4047929] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (3079441,17,[2,2,2,2,3,3,5,7,13,47]),
    (3123173,2,[2,2,13,17,3533]),
    (3142729,11,[2,2,2,3,3,43649]),
    (3213377,3,[2,2,2,2,2,2,23,37,59]),
    (3229649,3,[2,2,2,2,71,2843]),
    (3427513,10,[2,2,2,3,11,12983]),
    (3483481,31,[2,2,2,3,5,7,11,13,29]),
    (3512233,10,[2,2,2,3,3,48781]),
    (3597017,3,[2,2,2,23,113,173]),
    (3667273,5,[2,2,2,3,7,83,263]),
    (3669709,2,[2,2,3,7,7,79,79]),
    (3685273,10,[2,2,2,3,43,3571]),
    (3732221,2,[2,2,5,181,1031]),
    (3751421,3,[2,2,5,107,1753]),
    (3762631,6,[2,3,3,5,97,431]),
    (3795457,5,[2,2,2,2,2,2,2,2,2,3,7,353]),
    (3889261,2,[2,2,3,3,5,17,31,41]),
    (3898001,3,[2,2,2,2,5,5,5,1949]),
    (3930841,7,[2,2,2,3,3,5,61,179]),
    (3973381,2,[2,2,3,5,47,1409]),
    (3978031,6,[2,3,5,7,19,997]),
    (4037531,7,[2,5,7,57679]),
    (4042111,3,[2,3,5,67,2011]),
    (4047929,3,[2,2,2,53,9547])]
  let known : List ℕ := [37,41,43,47,53,59,61,67,71,79,83,97,107,113,173,179,181,263,353,431,997,1031,1409,1753,1949,2011,2843,3533,3571,9547,12983,43649,48781,57679]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet19)) (union_prime primeSet21 (union_prime primeSet3 primeSet30))) (union_prime (union_prime primeSet31 (union_prime primeSet4 primeSet5)) (union_prime primeSet6 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet57 : ∀ r ∈ ([4081657,4086457,4090507,4100177,4200451,4292161,4350889,4399001,4480013,4503001,4528721,4536761,4590877,4633361,4648201,4696537,4742809,4782301,4800661,4832941,4864081,4904233,4908329,4925573] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (4081657,5,[2,2,2,3,19,8951]),
    (4086457,10,[2,2,2,3,11,23,673]),
    (4090507,3,[2,3,7,17,17,337]),
    (4100177,3,[2,2,2,2,61,4201]),
    (4200451,2,[2,3,5,5,41,683]),
    (4292161,7,[2,2,2,2,2,2,3,5,17,263]),
    (4350889,19,[2,2,2,3,3,3,20143]),
    (4399001,3,[2,2,2,5,5,5,53,83]),
    (4480013,2,[2,2,179,6257]),
    (4503001,7,[2,2,2,3,5,5,5,19,79]),
    (4528721,3,[2,2,2,2,5,7,8087]),
    (4536761,3,[2,2,2,5,29,3911]),
    (4590877,2,[2,2,3,191,2003]),
    (4633361,3,[2,2,2,2,5,57917]),
    (4648201,7,[2,2,2,3,5,5,61,127]),
    (4696537,7,[2,2,2,3,13,15053]),
    (4742809,26,[2,2,2,3,7,7,37,109]),
    (4782301,2,[2,2,3,5,5,19,839]),
    (4800661,7,[2,2,3,5,29,31,89]),
    (4832941,6,[2,2,3,5,7,37,311]),
    (4864081,7,[2,2,2,2,3,5,13,1559]),
    (4904233,5,[2,2,2,3,127,1609]),
    (4908329,3,[2,2,2,59,10399]),
    (4925573,2,[2,2,67,18379])]
  let known : List ℕ := [37,41,53,59,61,67,79,83,89,109,127,179,191,263,311,337,673,683,839,1559,1609,2003,3911,4201,6257,8087,8951,10399,15053,18379,20143,57917]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 primeSet11)) (union_prime (union_prime primeSet14 primeSet17) (union_prime primeSet18 primeSet19))) (union_prime (union_prime (union_prime primeSet2 primeSet23) (union_prime primeSet25 primeSet26)) (union_prime (union_prime primeSet3 primeSet31) (union_prime primeSet5 primeSet6)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet58 : ∀ r ∈ ([5033599,5035777,5045461,5091241,5200681,5223377,5246993,5280661,5290651,5297209,5468999,5501189,5501371,5541121,5560279,5571961,5704121,5732141,5749441,5863577,5898817,5931661,5981441,6040663] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (5033599,3,[2,3,17,61,809]),
    (5035777,10,[2,2,2,2,2,2,2,2,3,79,83]),
    (5045461,2,[2,2,3,5,7,41,293]),
    (5091241,46,[2,2,2,3,5,7,11,19,29]),
    (5200681,17,[2,2,2,3,5,19,2281]),
    (5223377,3,[2,2,2,2,31,10531]),
    (5246993,3,[2,2,2,2,353,929]),
    (5280661,6,[2,2,3,3,3,5,7,11,127]),
    (5290651,2,[2,3,3,3,5,5,3919]),
    (5297209,23,[2,2,2,3,7,31531]),
    (5468999,7,[2,19,43,3347]),
    (5501189,2,[2,2,7,11,53,337]),
    (5501371,3,[2,3,5,7,17,23,67]),
    (5541121,14,[2,2,2,2,2,2,2,2,3,3,5,13,37]),
    (5560279,6,[2,3,59,113,139]),
    (5571961,11,[2,2,2,3,5,59,787]),
    (5704121,3,[2,2,2,5,59,2417]),
    (5732141,2,[2,2,5,29,9883]),
    (5749441,7,[2,2,2,2,2,2,3,5,53,113]),
    (5863577,3,[2,2,2,139,5273]),
    (5898817,5,[2,2,2,2,2,2,3,3,7,7,11,19]),
    (5931661,13,[2,2,3,5,7,29,487]),
    (5981441,6,[2,2,2,2,2,2,2,2,5,4673]),
    (6040663,5,[2,3,139,7243])]
  let known : List ℕ := [37,41,43,53,59,61,67,79,83,113,127,139,293,337,353,487,787,809,929,2281,2417,3347,3919,4673,5273,7243,9883,10531,31531]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet12 primeSet13) (union_prime primeSet16 primeSet19))) (union_prime (union_prime primeSet2 (union_prime primeSet20 primeSet28)) (union_prime (union_prime primeSet3 primeSet6) (union_prime primeSet7 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet59 : ∀ r ∈ ([6093541,6119933,6121501,6165017,6181057,6183829,6190259,6226921,6262261,6376021,6402953,6416177,6485081,6518137,6545489,6598313,6610249,6634241,6811741,6832649,6848701,6878341,6931429,6962377] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (6093541,10,[2,2,3,3,5,97,349]),
    (6119933,2,[2,2,7,13,17,23,43]),
    (6121501,2,[2,2,3,5,5,5,7,11,53]),
    (6165017,5,[2,2,2,11,13,17,317]),
    (6181057,19,[2,2,2,2,2,2,3,3,3,7,7,73]),
    (6183829,2,[2,2,3,3,7,53,463]),
    (6190259,2,[2,1553,1993]),
    (6226921,31,[2,2,2,3,3,5,7,7,353]),
    (6262261,7,[2,2,3,5,29,59,61]),
    (6376021,2,[2,2,3,5,7,17,19,47]),
    (6402953,3,[2,2,2,83,9643]),
    (6416177,3,[2,2,2,2,13,109,283]),
    (6485081,3,[2,2,2,5,7,19,23,53]),
    (6518137,7,[2,2,2,3,101,2689]),
    (6545489,3,[2,2,2,2,577,709]),
    (6598313,3,[2,2,2,7,17,29,239]),
    (6610249,11,[2,2,2,3,3,3,3,101,101]),
    (6634241,3,[2,2,2,2,2,2,2,2,5,71,73]),
    (6811741,6,[2,2,3,3,5,13,41,71]),
    (6832649,3,[2,2,2,31,27551]),
    (6848701,2,[2,2,3,5,5,37,617]),
    (6878341,13,[2,2,3,3,5,7,53,103]),
    (6931429,2,[2,2,3,7,19,43,101]),
    (6962377,10,[2,2,2,3,23,12613])]
  let known : List ℕ := [37,41,43,47,53,59,61,71,73,83,97,101,103,109,239,283,317,349,353,463,577,617,709,1553,1993,2689,9643,12613,27551]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet19 primeSet2)) (union_prime (union_prime primeSet21 primeSet27) (union_prime primeSet5 (union_prime primeSet6 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet60 : ∀ r ∈ ([6966961,6977261,7156777,7282577,7288601,7415101,7436509,7482689,7482961,7525261,7668757,7679281,7911331,7956061,8051213,8084221,8197201,8319121,8400901,8558551,8572117,8789497,8824201,8854759] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (6966961,57,[2,2,2,2,3,5,7,11,13,29]),
    (6977261,3,[2,2,5,167,2089]),
    (7156777,5,[2,2,2,3,11,27109]),
    (7282577,3,[2,2,2,2,7,7,7,1327]),
    (7288601,13,[2,2,2,5,5,11,3313]),
    (7415101,2,[2,2,3,3,5,5,7,11,107]),
    (7436509,10,[2,2,3,467,1327]),
    (7482689,3,[2,2,2,2,2,2,43,2719]),
    (7482961,7,[2,2,2,2,3,3,5,19,547]),
    (7525261,6,[2,2,3,3,5,97,431]),
    (7668757,7,[2,2,3,3,3,3,23669]),
    (7679281,17,[2,2,2,2,3,5,7,7,653]),
    (7911331,7,[2,3,5,7,101,373]),
    (7956061,6,[2,2,3,5,7,19,997]),
    (8051213,2,[2,2,13,19,29,281]),
    (8084221,7,[2,2,3,5,67,2011]),
    (8197201,17,[2,2,2,2,3,3,3,3,5,5,11,23]),
    (8319121,7,[2,2,2,2,3,5,17,2039]),
    (8400901,2,[2,2,3,5,5,41,683]),
    (8558551,6,[2,3,3,5,5,7,11,13,19]),
    (8572117,5,[2,2,3,7,19,41,131]),
    (8789497,5,[2,2,2,3,23,15923]),
    (8824201,17,[2,2,2,3,5,5,7,11,191]),
    (8854759,6,[2,3,3,3,3,11,4969])]
  let known : List ℕ := [41,43,67,97,101,107,131,167,191,281,373,431,467,547,653,683,997,1327,2011,2039,2089,2719,3313,4969,15923,23669,27109]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet12)) (union_prime primeSet2 (union_prime primeSet23 primeSet26))) (union_prime (union_prime primeSet27 (union_prime primeSet3 primeSet4)) (union_prime primeSet6 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet61 : ∀ r ∈ ([8950681,8993041,9197761,9305551,9383281,9456901,9567881,9576439,9586069,9594391,9606901,9764921,9846593,9853169,9929089,9985057,10239913,10294337,10398761,10401361,10476929,10503001,10595839,10735849] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (8950681,7,[2,2,2,3,3,5,23,23,47]),
    (8993041,19,[2,2,2,2,3,5,7,53,101]),
    (9197761,23,[2,2,2,2,2,2,3,5,11,13,67]),
    (9305551,6,[2,3,3,3,5,5,61,113]),
    (9383281,11,[2,2,2,2,3,5,39097]),
    (9456901,2,[2,2,3,5,5,29,1087]),
    (9567881,6,[2,2,2,5,7,34171]),
    (9576439,3,[2,3,29,47,1171]),
    (9586069,6,[2,2,3,31,73,353]),
    (9594391,3,[2,3,5,13,73,337]),
    (9606901,2,[2,2,3,5,5,31,1033]),
    (9764921,3,[2,2,2,5,11,22193]),
    (9846593,5,[2,2,2,2,2,2,7,31,709]),
    (9853169,3,[2,2,2,2,13,127,373]),
    (9929089,31,[2,2,2,2,2,2,2,3,3,3,13,13,17]),
    (9985057,5,[2,2,2,2,2,3,47,2213]),
    (10239913,15,[2,2,2,3,3,3,47407]),
    (10294337,3,[2,2,2,2,2,2,13,12373]),
    (10398761,3,[2,2,2,5,23,89,127]),
    (10401361,7,[2,2,2,2,3,5,19,2281]),
    (10476929,6,[2,2,2,2,2,2,2,7,11,1063]),
    (10503001,7,[2,2,2,3,3,3,5,5,5,389]),
    (10595839,6,[2,3,11,37,4339]),
    (10735849,13,[2,2,2,3,3,3,23,2161])]
  let known : List ℕ := [37,47,53,61,67,73,89,101,113,127,337,353,373,389,709,1033,1063,1087,1171,2161,2213,2281,4339,12373,22193,34171,39097,47407]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet2 (union_prime primeSet21 primeSet26))) (union_prime (union_prime primeSet28 (union_prime primeSet29 primeSet3)) (union_prime primeSet30 (union_prime primeSet4 primeSet6)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet62 : ∀ r ∈ ([10760161,10815901,10932881,11002741,11012317,11143921,11297057,11324041,11338373,11515201,11524801,11594521,11805889,11863321,11899051,11914033,11961797,11981117,12148711,12358769,12492691,12495001,12504601,12545041] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (10760161,17,[2,2,2,2,2,3,5,29,773]),
    (10815901,2,[2,2,3,5,5,31,1163]),
    (10932881,6,[2,2,2,2,5,7,7,2789]),
    (11002741,2,[2,2,3,5,7,17,23,67]),
    (11012317,5,[2,2,3,7,31,4229]),
    (11143921,19,[2,2,2,2,3,5,59,787]),
    (11297057,3,[2,2,2,2,2,53,6661]),
    (11324041,23,[2,2,2,3,5,7,13,17,61]),
    (11338373,2,[2,2,421,6733]),
    (11515201,14,[2,2,2,2,2,2,3,5,5,2399]),
    (11524801,11,[2,2,2,2,2,2,3,5,5,7,7,7,7]),
    (11594521,17,[2,2,2,3,3,5,7,43,107]),
    (11805889,11,[2,2,2,2,2,2,3,17,3617]),
    (11863321,26,[2,2,2,3,5,7,29,487]),
    (11899051,3,[2,3,5,5,23,3449]),
    (11914033,5,[2,2,2,2,3,13,61,313]),
    (11961797,2,[2,2,7,11,71,547]),
    (11981117,2,[2,2,7,449,953]),
    (12148711,3,[2,3,5,7,17,41,83]),
    (12358769,3,[2,2,2,2,139,5557]),
    (12492691,3,[2,3,5,7,19,31,101]),
    (12495001,23,[2,2,2,3,5,5,5,5,7,7,17]),
    (12504601,11,[2,2,2,3,3,5,5,6947]),
    (12545041,13,[2,2,2,2,3,5,167,313])]
  let known : List ℕ := [41,43,53,59,61,67,71,83,101,107,139,167,313,421,449,487,547,773,787,953,1163,2399,2789,3449,3617,4229,5557,6661,6733,6947]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 (union_prime primeSet13 primeSet15))) (union_prime (union_prime primeSet2 primeSet3) (union_prime primeSet7 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet63 : ∀ r ∈ ([12552233,12605221,12641371,12716887,12739637,12904481,13023979,13076797,13094447,13151269,13224797,13231901,13532669,13893829,13929961,13933921,13944481,14021281,14053393,14076649,14233643,14281913,14398231,14488937] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (12552233,3,[2,2,2,7,7,11,41,71]),
    (12605221,2,[2,2,3,3,3,3,5,31,251]),
    (12641371,7,[2,3,5,7,17,3541]),
    (12716887,7,[2,3,7,13,23291]),
    (12739637,2,[2,2,7,13,31,1129]),
    (12904481,3,[2,2,2,2,2,5,59,1367]),
    (13023979,2,[2,3,11,41,4813]),
    (13076797,2,[2,2,3,29,53,709]),
    (13094447,5,[2,43,107,1423]),
    (13151269,6,[2,2,3,3,3,13,17,19,29]),
    (13224797,2,[2,2,13,41,6203]),
    (13231901,2,[2,2,5,5,11,23,523]),
    (13532669,2,[2,2,1163,2909]),
    (13893829,2,[2,2,3,13,13,13,17,31]),
    (13929961,7,[2,2,2,3,5,11,61,173]),
    (13933921,17,[2,2,2,2,2,3,5,7,11,13,29]),
    (13944481,7,[2,2,2,2,2,3,5,11,19,139]),
    (14021281,11,[2,2,2,2,2,3,3,5,7,13,107]),
    (14053393,5,[2,2,2,2,3,3,3,32531]),
    (14076649,14,[2,2,2,3,3,193,1013]),
    (14233643,2,[2,23,41,7547]),
    (14281913,3,[2,2,2,127,14057]),
    (14398231,3,[2,3,5,7,11,23,271]),
    (14488937,3,[2,2,2,7,11,43,547])]
  let known : List ℕ := [41,43,53,59,61,71,107,127,139,173,193,251,271,523,547,709,1013,1129,1163,1367,1423,2909,3541,4813,6203,7547,14057,23291,32531]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet12)) (union_prime primeSet14 (union_prime primeSet16 primeSet2))) (union_prime (union_prime primeSet22 (union_prime primeSet26 primeSet28)) (union_prime (union_prime primeSet3 primeSet4) (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet64 : ∀ r ∈ ([14574601,14689561,14747881,14802241,14873017,14965921,15050521,15100861,15295981,15323311,15629641,15966901,16009841,16068781,16167553,16307761,16337617,17046961,17105401,17117101,17281321,17341657,17516857,17578993] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (14574601,13,[2,2,2,3,3,3,5,5,2699]),
    (14689561,11,[2,2,2,3,5,163,751]),
    (14747881,13,[2,2,2,3,5,7,97,181]),
    (14802241,14,[2,2,2,2,2,2,3,5,17,907]),
    (14873017,5,[2,2,2,3,467,1327]),
    (14965921,7,[2,2,2,2,2,3,3,5,19,547]),
    (15050521,7,[2,2,2,3,3,5,97,431]),
    (15100861,2,[2,2,3,5,109,2309]),
    (15295981,2,[2,2,3,5,7,79,461]),
    (15323311,6,[2,3,3,3,5,19,29,103]),
    (15629641,7,[2,2,2,3,5,13,43,233]),
    (15966901,2,[2,2,3,3,5,5,113,157]),
    (16009841,3,[2,2,2,2,5,7,11,23,113]),
    (16068781,6,[2,2,3,3,3,3,5,7,13,109]),
    (16167553,7,[2,2,2,2,2,2,2,3,71,593]),
    (16307761,13,[2,2,2,2,3,5,7,17,571]),
    (16337617,10,[2,2,2,2,3,107,3181]),
    (17046961,23,[2,2,2,2,3,5,7,73,139]),
    (17105401,14,[2,2,2,3,3,5,5,13,17,43]),
    (17117101,26,[2,2,3,3,5,5,7,11,13,19]),
    (17281321,11,[2,2,2,3,5,7,7,2939]),
    (17341657,10,[2,2,2,3,199,3631]),
    (17516857,10,[2,2,2,3,7,127,821]),
    (17578993,10,[2,2,2,2,3,23,15923])]
  let known : List ℕ := [43,71,73,79,97,103,107,109,113,127,139,157,163,181,199,233,431,461,467,547,571,593,751,821,907,1327,2309,2699,2939,3181,3631,15923]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet2 (union_prime primeSet23 primeSet3))) (union_prime (union_prime primeSet4 primeSet6) (union_prime primeSet7 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet65 : ∀ r ∈ ([17867669,17877289,17907121,18174421,18484889,18610913,18611101,18693601,19005241,19117433,19188781,19213801,19246013,19267711,19297181,19350421,19496537,19545481,19761697,19851301,20028121,20216641,20218441,20231161] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (17867669,2,[2,2,7,13,191,257]),
    (17877289,14,[2,2,2,3,11,13,5209]),
    (17907121,13,[2,2,2,2,3,3,5,7,11,17,19]),
    (18174421,10,[2,2,3,3,5,11,67,137]),
    (18484889,3,[2,2,2,541,4271]),
    (18610913,3,[2,2,2,2,2,31,73,257]),
    (18611101,2,[2,2,3,3,3,5,5,61,113]),
    (18693601,17,[2,2,2,2,2,3,5,5,7789]),
    (19005241,13,[2,2,2,3,5,109,1453]),
    (19117433,3,[2,2,2,277,8627]),
    (19188781,6,[2,2,3,5,13,73,337]),
    (19213801,19,[2,2,2,3,5,5,31,1033]),
    (19246013,2,[2,2,19,73,3469]),
    (19267711,3,[2,3,5,7,11,19,439]),
    (19297181,2,[2,2,5,7,7,7,29,97]),
    (19350421,6,[2,2,3,5,17,61,311]),
    (19496537,3,[2,2,2,349,6983]),
    (19545481,11,[2,2,2,3,3,5,54293]),
    (19761697,5,[2,2,2,2,2,3,3,59,1163]),
    (19851301,11,[2,2,3,3,5,5,7,23,137]),
    (20028121,23,[2,2,2,3,5,7,113,211]),
    (20216641,17,[2,2,2,2,2,2,3,5,21059]),
    (20218441,14,[2,2,2,3,5,11,17,17,53]),
    (20231161,7,[2,2,2,3,5,53,3181])]
  let known : List ℕ := [53,59,61,67,73,97,109,113,137,191,211,257,277,311,337,349,439,541,1033,1163,1453,3181,3469,4271,5209,6983,7789,8627,21059,54293]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet12 (union_prime primeSet15 primeSet16))) (union_prime (union_prime primeSet17 (union_prime primeSet2 primeSet26)) (union_prime (union_prime primeSet3 primeSet31) (union_prime primeSet4 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet66 : ∀ r ∈ ([20288651,20984633,21089881,21115837,21654781,21720233,21723277,21728297,21765101,21853709,21905581,22361593,23189041,23204429,23317621,23399641,23469181,23521313,23605321,23752777,23798101,24220897,24297421,24692561] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (20288651,2,[2,5,5,17,23869]),
    (20984633,3,[2,2,2,29,29,3119]),
    (21089881,26,[2,2,2,3,3,5,7,8369]),
    (21115837,2,[2,2,3,3,3,7,17,31,53]),
    (21654781,2,[2,2,3,5,7,47,1097]),
    (21720233,3,[2,2,2,421,6449]),
    (21723277,2,[2,2,3,41,67,659]),
    (21728297,3,[2,2,2,151,17987]),
    (21765101,2,[2,2,5,5,7,17,31,59]),
    (21853709,2,[2,2,739,7393]),
    (21905581,6,[2,2,3,5,331,1103]),
    (22361593,5,[2,2,2,3,11,71,1193]),
    (23189041,11,[2,2,2,2,3,3,5,7,43,107]),
    (23204429,2,[2,2,13,293,1523]),
    (23317621,2,[2,2,3,5,569,683]),
    (23399641,7,[2,2,2,3,3,5,11,19,311]),
    (23469181,31,[2,2,3,5,7,17,19,173]),
    (23521313,3,[2,2,2,2,2,31,131,181]),
    (23605321,7,[2,2,2,3,5,229,859]),
    (23752777,7,[2,2,2,3,41,101,239]),
    (23798101,2,[2,2,3,5,5,23,3449]),
    (24220897,5,[2,2,2,2,2,3,7,7,19,271]),
    (24297421,6,[2,2,3,5,7,17,41,83]),
    (24692561,3,[2,2,2,2,5,257,1201])]
  let known : List ℕ := [41,43,47,53,59,67,71,83,101,107,131,151,173,181,229,239,257,271,293,311,331,421,569,659,683,739,859,1097,1103,1193,1201,1523,3119,3449,6449,7393,8369,17987,23869]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet14)) (union_prime primeSet16 (union_prime primeSet17 primeSet2))) (union_prime (union_prime primeSet24 (union_prime primeSet27 primeSet3)) (union_prime primeSet4 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet67 : ∀ r ∈ ([24738937,24985381,25164817,25266737,25625641,25654169,25766017,25889693,25999261,26619713,26951789,27040121,27168769,27758701,28042561,28433341,28552897,28569241,28681381,28796461,29008289,29145241,29498881,29619497] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (24738937,5,[2,2,2,3,59,17471]),
    (24985381,6,[2,2,3,5,7,19,31,101]),
    (25164817,7,[2,2,2,2,3,19,41,673]),
    (25266737,3,[2,2,2,2,11,11,31,421]),
    (25625641,7,[2,2,2,3,5,179,1193]),
    (25654169,3,[2,2,2,1453,2207]),
    (25766017,5,[2,2,2,2,2,2,2,3,17,3947]),
    (25889693,2,[2,2,29,83,2689]),
    (25999261,2,[2,2,3,5,7,103,601]),
    (26619713,3,[2,2,2,2,2,2,7,59419]),
    (26951789,2,[2,2,29,283,821]),
    (27040121,3,[2,2,2,5,43,79,199]),
    (27168769,14,[2,2,2,2,2,2,2,2,2,2,2,2,3,3,11,67]),
    (27758701,7,[2,2,3,3,3,3,5,5,23,149]),
    (28042561,22,[2,2,2,2,2,2,3,3,5,7,13,107]),
    (28433341,2,[2,2,3,3,5,13,29,419]),
    (28552897,5,[2,2,2,2,2,2,3,3,19,2609]),
    (28569241,22,[2,2,2,3,3,3,5,7,3779]),
    (28681381,14,[2,2,3,3,5,7,13,17,103]),
    (28796461,2,[2,2,3,5,7,11,23,271]),
    (29008289,3,[2,2,2,2,2,19,47711]),
    (29145241,14,[2,2,2,3,3,5,19,4261]),
    (29498881,7,[2,2,2,2,2,2,2,2,2,3,5,23,167]),
    (29619497,3,[2,2,2,71,52147])]
  let known : List ℕ := [41,43,59,67,71,79,83,101,103,107,149,167,179,199,271,283,419,421,601,673,821,1193,1453,2207,2609,2689,3779,3947,4261,17471,47711,52147,59419]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet11 primeSet2))) (union_prime (union_prime primeSet24 (union_prime primeSet30 primeSet31)) (union_prime primeSet4 (union_prime primeSet6 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet68 : ∀ r ∈ ([29961541,30101041,30393397,30646621,30817873,30878797,31242049,31623509,31780193,31916851,32072041,32554381,32715961,32894161,33072617,33171841,33185909,33683261,33874681,34066873,34188181,34401439,34605371,34686121] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (29961541,6,[2,2,3,3,5,7,7,43,79]),
    (30101041,14,[2,2,2,2,3,3,5,97,431]),
    (30393397,5,[2,2,3,3,11,23,47,71]),
    (30646621,2,[2,2,3,3,3,5,19,29,103]),
    (30817873,35,[2,2,2,2,3,3,17,12589]),
    (30878797,2,[2,2,3,13,131,1511]),
    (31242049,7,[2,2,2,2,2,2,3,29,31,181]),
    (31623509,2,[2,2,7,127,8893]),
    (31780193,3,[2,2,2,2,2,557,1783]),
    (31916851,2,[2,3,5,5,7,113,269]),
    (32072041,31,[2,2,2,3,3,5,7,11,13,89]),
    (32554381,6,[2,2,3,5,269,2017]),
    (32715961,7,[2,2,2,3,5,337,809]),
    (32894161,7,[2,2,2,2,3,5,13,13,811]),
    (33072617,3,[2,2,2,17,19,12799]),
    (33171841,7,[2,2,2,2,2,2,2,3,3,5,13,443]),
    (33185909,2,[2,2,7,911,1301]),
    (33683261,2,[2,2,5,13,353,367]),
    (33874681,19,[2,2,2,3,5,7,7,7,823]),
    (34066873,10,[2,2,2,3,3,3,7,22531]),
    (34188181,7,[2,2,3,5,13,53,827]),
    (34401439,3,[2,3,3,17,19,61,97]),
    (34605371,2,[2,5,17,251,811]),
    (34686121,13,[2,2,2,3,5,7,7,17,347])]
  let known : List ℕ := [43,47,53,61,71,79,89,97,103,113,127,131,181,251,269,337,347,353,367,431,443,557,809,811,823,827,911,1301,1511,1783,2017,8893,12589,12799,22531]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet18 (union_prime primeSet2 primeSet21))) (union_prime (union_prime primeSet26 primeSet3) (union_prime primeSet4 (union_prime primeSet5 primeSet6)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet69 : ∀ r ∈ ([35379781,35540881,35754421,35814241,35846917,36066031,37006217,37092329,37121603,37647641,38010481,38044081,38246933,38377561,38535421,38797181,38993281,39112973,39469769,39970741,40221481,40377877,40694993,40869841] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (35379781,2,[2,2,3,5,97,6079]),
    (35540881,21,[2,2,2,2,3,5,17,31,281]),
    (35754421,6,[2,2,3,5,13,23,1993]),
    (35814241,26,[2,2,2,2,2,3,3,5,7,11,17,19]),
    (35846917,5,[2,2,3,7,587,727]),
    (36066031,6,[2,3,5,7,11,13,1201]),
    (37006217,3,[2,2,2,13,37,59,163]),
    (37092329,3,[2,2,2,7,13,50951]),
    (37121603,2,[2,7,1523,1741]),
    (37647641,3,[2,2,2,5,31,97,313]),
    (38010481,7,[2,2,2,2,3,5,109,1453]),
    (38044081,14,[2,2,2,2,3,3,3,3,3,5,19,103]),
    (38246933,2,[2,2,31,41,7523]),
    (38377561,17,[2,2,2,3,5,13,73,337]),
    (38535421,6,[2,2,3,5,7,11,19,439]),
    (38797181,2,[2,2,5,43,197,229]),
    (38993281,11,[2,2,2,2,2,2,2,3,5,23,883]),
    (39112973,3,[2,2,23,43,9887]),
    (39469769,3,[2,2,2,13,191,1987]),
    (39970741,7,[2,2,3,5,17,149,263]),
    (40221481,7,[2,2,2,3,5,13,19,23,59]),
    (40377877,2,[2,2,3,7,11,89,491]),
    (40694993,3,[2,2,2,2,13,97,2017]),
    (40869841,14,[2,2,2,2,3,5,11,113,137])]
  let known : List ℕ := [37,41,43,59,73,89,97,103,109,113,137,149,163,191,197,229,263,281,313,337,439,491,587,727,883,1201,1453,1523,1741,1987,1993,2017,6079,7523,9887,50951]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet14 (union_prime primeSet16 primeSet19))) (union_prime (union_prime primeSet2 (union_prime primeSet3 primeSet30)) (union_prime primeSet4 (union_prime primeSet5 primeSet6)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet70 : ∀ r ∈ ([40942201,41486941,41658997,41770457,41870401,42369793,42698041,43421881,43877681,43934263,44171429,44358781,44482231,45271073,45353491,45496261,45723269,46126361,46262581,46298129,46358821,46378081,46709473,46938361] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (40942201,7,[2,2,2,3,5,5,13,29,181]),
    (41486941,2,[2,2,3,3,5,11,23,911]),
    (41658997,6,[2,2,3,211,16453]),
    (41770457,6,[2,2,2,7,13,181,317]),
    (41870401,7,[2,2,2,2,2,2,3,5,5,11,13,61]),
    (42369793,5,[2,2,2,2,2,2,2,2,3,43,1283]),
    (42698041,43,[2,2,2,3,5,7,11,4621]),
    (43421881,11,[2,2,2,3,5,233,1553]),
    (43877681,3,[2,2,2,2,5,7,11,17,419]),
    (43934263,3,[2,3,1789,4093]),
    (44171429,2,[2,2,7,19,79,1051]),
    (44358781,2,[2,2,3,5,17,157,277]),
    (44482231,6,[2,3,3,3,5,13,19,23,29]),
    (45271073,3,[2,2,2,2,2,7,11,19,967]),
    (45353491,2,[2,3,5,7,13,37,449]),
    (45496261,6,[2,2,3,3,5,19,53,251]),
    (45723269,2,[2,2,17,17,37,1069]),
    (46126361,6,[2,2,2,5,7,257,641]),
    (46262581,2,[2,2,3,5,7,13,37,229]),
    (46298129,3,[2,2,2,2,31,269,347]),
    (46358821,2,[2,2,3,3,5,29,83,107]),
    (46378081,11,[2,2,2,2,2,3,3,5,7,43,107]),
    (46709473,7,[2,2,2,2,2,3,17,28621]),
    (46938361,11,[2,2,2,3,5,7,17,19,173])]
  let known : List ℕ := [37,43,53,61,79,83,107,157,173,181,211,229,233,251,257,269,277,317,347,419,449,641,911,967,1051,1069,1283,1553,1789,4093,4621,16453,28621]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet11 primeSet2))) (union_prime (union_prime primeSet24 primeSet27) (union_prime primeSet3 (union_prime primeSet4 primeSet5)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet71 : ∀ r ∈ ([47248921,47931841,48521101,48744401,48762751,49755169,49908161,50238113,50692381,50994901,51399661,51521401,52746721,53261521,55429921,55540349,55740337,56063461,56190601,56231701,56524249,56934571,57362761,57478297] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (47248921,7,[2,2,2,3,3,3,3,3,5,4861]),
    (47931841,14,[2,2,2,2,2,2,3,3,5,11,17,89]),
    (48521101,6,[2,2,3,5,5,197,821]),
    (48744401,6,[2,2,2,2,5,5,31,3931]),
    (48762751,3,[2,3,5,5,5,79,823]),
    (49755169,17,[2,2,2,2,2,3,3,3,57587]),
    (49908161,3,[2,2,2,2,2,2,5,23,6781]),
    (50238113,3,[2,2,2,2,2,47,33403]),
    (50692381,6,[2,2,3,5,19,53,839]),
    (50994901,6,[2,2,3,3,3,5,5,11,17,101]),
    (51399661,2,[2,2,3,5,13,13,37,137]),
    (51521401,11,[2,2,2,3,3,3,5,5,7,29,47]),
    (52746721,28,[2,2,2,2,2,3,5,13,79,107]),
    (53261521,21,[2,2,2,2,3,5,13,43,397]),
    (55429921,11,[2,2,2,2,2,3,3,3,3,5,7,13,47]),
    (55540349,2,[2,2,43,137,2357]),
    (55740337,15,[2,2,2,2,3,61,19037]),
    (56063461,2,[2,2,3,5,353,2647]),
    (56190601,7,[2,2,2,3,3,5,5,19,31,53]),
    (56231701,2,[2,2,3,5,5,7,26777]),
    (56524249,14,[2,2,2,3,3,11,23,29,107]),
    (56934571,2,[2,3,5,7,7,7,11,503]),
    (57362761,38,[2,2,2,3,3,5,7,13,17,103]),
    (57478297,5,[2,2,2,3,197,12157])]
  let known : List ℕ := [37,43,47,53,61,79,89,101,103,107,137,197,353,397,503,821,823,839,2357,2647,3931,4861,6781,12157,19037,26777,33403,57587]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet12 (union_prime primeSet15 primeSet2))) (union_prime (union_prime primeSet21 (union_prime primeSet25 primeSet27)) (union_prime (union_prime primeSet28 primeSet3) (union_prime primeSet31 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet72 : ∀ r ∈ ([57663061,58772561,59131649,59306941,59599457,59707289,59940301,60714691,61320617,61929031,62085689,62395621,62935757,63157561,63210451,63405061,63833701,64173121,64284529,65551361,66343681,66672217,66712801,67523821] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (57663061,6,[2,2,3,5,7,13,59,179]),
    (58772561,3,[2,2,2,2,5,7,7,11,29,47]),
    (59131649,3,[2,2,2,2,2,2,2,2,19,12157]),
    (59306941,6,[2,2,3,3,5,7,11,11,389]),
    (59599457,3,[2,2,2,2,2,7,109,2441]),
    (59707289,3,[2,2,2,29,61,4219]),
    (59940301,10,[2,2,3,5,5,7,17,23,73]),
    (60714691,2,[2,3,5,19,29,3673]),
    (61320617,5,[2,2,2,7,29,61,619]),
    (61929031,3,[2,3,5,43,61,787]),
    (62085689,3,[2,2,2,7,89,12457]),
    (62395621,6,[2,2,3,5,7,7,19,1117]),
    (62935757,2,[2,2,13,193,6271]),
    (63157561,7,[2,2,2,3,5,281,1873]),
    (63210451,3,[2,3,5,5,53,7951]),
    (63405061,2,[2,2,3,5,563,1877]),
    (63833701,10,[2,2,3,5,5,7,113,269]),
    (64173121,7,[2,2,2,2,2,2,3,5,11,59,103]),
    (64284529,29,[2,2,2,2,3,7,11,17393]),
    (65551361,3,[2,2,2,2,2,2,2,2,2,2,5,7,31,59]),
    (66343681,7,[2,2,2,2,2,2,2,2,3,3,5,13,443]),
    (66672217,5,[2,2,2,3,3,13,19,23,163]),
    (66712801,17,[2,2,2,2,2,3,5,5,7,11,19,19]),
    (67523821,10,[2,2,3,5,7,13,83,149])]
  let known : List ℕ := [43,47,53,59,61,73,83,89,103,109,113,149,163,179,193,269,281,389,443,563,619,787,1117,1873,1877,2441,3673,4219,6271,7951,12157,12457,17393]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet11 (union_prime primeSet14 primeSet17))) (union_prime (union_prime primeSet2 (union_prime primeSet21 primeSet24)) (union_prime primeSet3 (union_prime primeSet5 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet73 : ∀ r ∈ ([68219341,68667481,69372421,69868021,69986281,70931669,71157661,71508841,71628481,72000989,72132061,72854521,72908851,73313941,73435081,73944961,74744671,74896561,75411481,75657301,76991641,77140621,77545541,77862721] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (68219341,2,[2,2,3,5,7,59,2753]),
    (68667481,23,[2,2,2,3,3,3,5,7,31,293]),
    (69372421,7,[2,2,3,5,13,19,31,151]),
    (69868021,2,[2,2,3,5,23,197,257]),
    (69986281,11,[2,2,2,3,5,7,13,13,17,29]),
    (70931669,2,[2,2,2663,6659]),
    (71157661,6,[2,2,3,5,7,19,37,241]),
    (71508841,7,[2,2,2,3,5,13,23,1993]),
    (71628481,29,[2,2,2,2,2,2,3,3,5,7,11,17,19]),
    (72000989,2,[2,2,2683,6709]),
    (72132061,2,[2,2,3,5,7,11,13,1201]),
    (72854521,21,[2,2,2,3,5,17,71,503]),
    (72908851,2,[2,3,5,5,7,23,3019]),
    (73313941,10,[2,2,3,5,7,173,1009]),
    (73435081,14,[2,2,2,3,5,73,83,101]),
    (73944961,7,[2,2,2,2,2,2,2,3,5,19,2027]),
    (74744671,7,[2,3,5,7,11,13,19,131]),
    (74896561,7,[2,2,2,2,3,3,5,17,29,211]),
    (75411481,7,[2,2,2,3,5,23,89,307]),
    (75657301,2,[2,2,3,5,5,41,6151]),
    (76991641,28,[2,2,2,3,5,11,17,47,73]),
    (77140621,6,[2,2,3,3,3,5,23,6211]),
    (77545541,2,[2,2,5,557,6961]),
    (77862721,7,[2,2,2,2,2,2,3,5,13,17,367])]
  let known : List ℕ := [37,41,47,59,71,73,83,89,101,131,151,173,197,211,241,257,293,307,367,503,557,1009,1201,1993,2027,2663,2683,2753,3019,6151,6211,6659,6709,6961]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet14 (union_prime primeSet15 primeSet2))) (union_prime (union_prime primeSet3 primeSet4) (union_prime primeSet6 (union_prime primeSet7 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet74 : ∀ r ∈ ([78613261,79664551,80121409,80960249,81676981,81789713,82035241,82036393,82673501,83270753,83988061,84140743,84766711,85838201,86760929,87768001,88964461,89179877,90335521,90592531,90706981,92265631,93147601,93209371] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (78613261,6,[2,2,3,5,11,19,6269]),
    (79664551,3,[2,3,5,5,7,17,4463]),
    (80121409,41,[2,2,2,2,2,2,3,17,24547]),
    (80960249,3,[2,2,2,619,16349]),
    (81676981,2,[2,2,3,3,5,7,11,71,83]),
    (81789713,3,[2,2,2,2,307,16651]),
    (82035241,11,[2,2,2,3,5,7,61,1601]),
    (82036393,7,[2,2,2,3,97,131,269]),
    (82673501,2,[2,2,5,5,5,7,13,23,79]),
    (83270753,3,[2,2,2,2,2,1009,2579]),
    (83988061,2,[2,2,3,5,13,29,47,79]),
    (84140743,3,[2,3,7,7,137,2089]),
    (84766711,15,[2,3,5,7,29,31,449]),
    (85838201,3,[2,2,2,5,5,7,7,19,461]),
    (86760929,3,[2,2,2,2,2,17,43,3709]),
    (87768001,7,[2,2,2,2,2,2,3,3,5,5,5,23,53]),
    (88964461,2,[2,2,3,3,3,5,13,19,23,29]),
    (89179877,2,[2,2,109,137,1493]),
    (90335521,35,[2,2,2,2,2,3,3,3,5,11,1901]),
    (90592531,2,[2,3,5,7,641,673]),
    (90706981,24,[2,2,3,5,7,13,37,449]),
    (92265631,3,[2,3,5,17,113,1601]),
    (93147601,22,[2,2,2,2,3,5,5,7,13,853]),
    (93209371,3,[2,3,5,1609,1931])]
  let known : List ℕ := [37,43,47,53,61,71,79,83,97,109,113,131,137,269,307,449,461,619,641,673,853,1009,1493,1601,1609,1901,1931,2089,2579,3709,4463,6269,16349,16651,24547]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet11 (union_prime primeSet14 primeSet2))) (union_prime (union_prime primeSet24 (union_prime primeSet27 primeSet3)) (union_prime (union_prime primeSet4 primeSet5) (union_prime primeSet6 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet75 : ∀ r ∈ ([93886411,94697753,95068261,95072251,95206201,95352833,95403193,95709797,95786641,96052681,96652249,96897121,97525501,97675001,97986001,98715301,100171297,100238641,101423141,101517001,102833737,103838461,103953781,104191831] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (93886411,3,[2,3,5,17,19,9689]),
    (94697753,3,[2,2,2,17,181,3847]),
    (95068261,2,[2,2,3,3,5,7,197,383]),
    (95072251,7,[2,3,5,5,5,7,7,13,199]),
    (95206201,7,[2,2,2,3,5,5,23,6899]),
    (95352833,3,[2,2,2,2,2,2,2,2,2,2,2,46559]),
    (95403193,5,[2,2,2,3,353,11261]),
    (95709797,3,[2,2,7,13,17,15467]),
    (95786641,13,[2,2,2,2,3,3,5,173,769]),
    (96052681,11,[2,2,2,3,3,5,251,1063]),
    (96652249,13,[2,2,2,3,7,11,52301]),
    (96897121,7,[2,2,2,2,2,3,5,29,6961]),
    (97525501,6,[2,2,3,5,5,5,79,823]),
    (97675001,3,[2,2,2,5,5,5,5,5,3907]),
    (97986001,31,[2,2,2,2,3,5,5,5,7,2333]),
    (98715301,2,[2,2,3,5,5,281,1171]),
    (100171297,5,[2,2,2,2,2,3,3,3,269,431]),
    (100238641,7,[2,2,2,2,3,5,59,7079]),
    (101423141,2,[2,2,5,7,7,13,19,419]),
    (101517001,14,[2,2,2,3,5,5,5,13,19,137]),
    (102833737,7,[2,2,2,3,23,241,773]),
    (103838461,2,[2,2,3,5,11,131,1201]),
    (103953781,2,[2,2,3,3,3,3,5,7,89,103]),
    (104191831,15,[2,3,3,5,401,2887])]
  let known : List ℕ := [59,79,89,103,131,137,173,181,197,199,241,251,269,281,353,383,401,419,431,769,773,823,1063,1171,1201,2333,2887,3847,3907,6899,6961,7079,9689,11261,15467,46559,52301]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet15 (union_prime primeSet19 primeSet2))) (union_prime (union_prime primeSet20 (union_prime primeSet23 primeSet3)) (union_prime (union_prime primeSet30 primeSet4) (union_prime primeSet7 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet76 : ∀ r ∈ ([104965561,105400681,105644501,105865801,109209421,110080303,110543581,110870941,112965481,113416861,113765329,113869141,115932721,116258633,116521231,116571181,116731561,117282271,117519781,119521261,120429821,120524801,121429381,123591973] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (104965561,11,[2,2,2,3,3,5,7,23,1811]),
    (105400681,31,[2,2,2,3,5,7,11,11,17,61]),
    (105644501,2,[2,2,5,5,5,13,16253]),
    (105865801,14,[2,2,2,3,5,5,17,97,107]),
    (109209421,2,[2,2,3,3,5,739,821]),
    (110080303,3,[2,3,2383,7699]),
    (110543581,40,[2,2,3,3,5,7,59,1487]),
    (110870941,6,[2,2,3,5,17,73,1489]),
    (112965481,13,[2,2,2,3,3,5,167,1879]),
    (113416861,2,[2,2,3,5,17,251,443]),
    (113765329,11,[2,2,2,2,3,3,829,953]),
    (113869141,6,[2,2,3,5,7,7,7,11,503]),
    (115932721,13,[2,2,2,2,3,5,29,16657]),
    (116258633,3,[2,2,2,7,73,28439]),
    (116521231,3,[2,3,5,7,17,127,257]),
    (116571181,2,[2,2,3,5,11,347,509]),
    (116731561,17,[2,2,2,3,5,11,191,463]),
    (117282271,14,[2,3,5,7,547,1021]),
    (117519781,6,[2,2,3,5,7,73,3833]),
    (119521261,6,[2,2,3,3,5,773,859]),
    (120429821,10,[2,2,5,7,37,67,347]),
    (120524801,3,[2,2,2,2,2,2,2,2,2,2,2,2,5,5,11,107]),
    (121429381,2,[2,2,3,5,19,29,3673]),
    (123591973,5,[2,2,3,7,17,23,53,71])]
  let known : List ℕ := [37,53,59,61,67,71,73,97,107,127,167,191,251,257,347,443,463,503,509,547,739,773,821,829,859,953,1021,1487,1489,1811,1879,2383,3673,3833,7699,16253,16657,28439]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet16 primeSet2))) (union_prime (union_prime primeSet24 (union_prime primeSet27 primeSet3)) (union_prime primeSet4 (union_prime primeSet5 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet77 : ∀ r ∈ ([123858061,123865771,125478893,126420901,129460141,130052449,130233661,130829033,132527753,133841161,136438681,136711381,137114137,139294741,139929721,141407689,142315321,142910071,144177181,145197841,145260077,145817701,147215641,148486411] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (123858061,6,[2,2,3,5,43,61,787]),
    (123865771,12,[2,3,5,7,31,53,359]),
    (125478893,2,[2,2,7,11,23,17713]),
    (126420901,7,[2,2,3,5,5,53,7951]),
    (129460141,7,[2,2,3,3,3,5,149,1609]),
    (130052449,11,[2,2,2,2,2,3,3,17,101,263]),
    (130233661,7,[2,2,3,5,269,8069]),
    (130829033,3,[2,2,2,41,569,701]),
    (132527753,3,[2,2,2,7,7,149,2269]),
    (133841161,7,[2,2,2,3,3,3,3,5,101,409]),
    (136438681,26,[2,2,2,3,5,7,59,2753]),
    (136711381,2,[2,2,3,5,13,53,3307]),
    (137114137,7,[2,2,2,3,3,367,5189]),
    (139294741,2,[2,2,3,5,13,107,1669]),
    (139929721,22,[2,2,2,3,5,7,17,41,239]),
    (141407689,7,[2,2,2,3,41,131,1097]),
    (142315321,47,[2,2,2,3,5,7,19,37,241]),
    (142910071,12,[2,3,5,43,139,797]),
    (144177181,2,[2,2,3,5,7,283,1213]),
    (145197841,11,[2,2,2,2,3,5,71,8521]),
    (145260077,2,[2,2,13,37,103,733]),
    (145817701,10,[2,2,3,5,5,7,23,3019]),
    (147215641,14,[2,2,2,3,5,11,13,23,373]),
    (148486411,13,[2,3,3,5,677,2437])]
  let known : List ℕ := [37,41,43,53,59,61,71,101,103,107,131,139,149,239,241,263,269,283,359,367,373,409,569,677,701,733,787,797,1097,1213,1609,1669,2269,2437,2753,3019,3307,5189,7951,8069,8521,17713]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet12)) (union_prime primeSet17 (union_prime primeSet2 primeSet24))) (union_prime (union_prime primeSet3 (union_prime primeSet4 primeSet5)) (union_prime (union_prime primeSet6 primeSet7) (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet78 : ∀ r ∈ ([149489341,149947073,151710781,152233801,153282541,155029513,155038441,156096781,159329101,160581121,161262841,161658181,161802061,166549501,167463301,167976121,168893821,169298401,169533421,171847261,175200481,175425181,175762501,177830941] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (149489341,6,[2,2,3,5,7,11,13,19,131]),
    (149947073,3,[2,2,2,2,2,2,11,11,17,17,67]),
    (151710781,7,[2,2,3,5,13,67,2903]),
    (152233801,23,[2,2,2,3,5,5,349,727]),
    (153282541,2,[2,2,3,5,17,103,1459]),
    (155029513,10,[2,2,2,3,11,19,31,997]),
    (155038441,11,[2,2,2,3,5,31,71,587]),
    (156096781,14,[2,2,3,5,7,19,31,631]),
    (159329101,2,[2,2,3,5,5,7,17,4463]),
    (160581121,19,[2,2,2,2,2,2,2,2,2,3,5,7,29,103]),
    (161262841,14,[2,2,2,3,5,41,73,449]),
    (161658181,18,[2,2,3,3,3,3,3,5,29,31,37]),
    (161802061,2,[2,2,3,5,7,257,1499]),
    (166549501,6,[2,2,3,3,3,5,5,5,13,13,73]),
    (167463301,6,[2,2,3,5,5,61,9151]),
    (167976121,17,[2,2,2,3,5,13,29,47,79]),
    (168893821,2,[2,2,3,3,5,919,1021]),
    (169298401,7,[2,2,2,2,2,3,5,5,23,3067]),
    (169533421,6,[2,2,3,5,7,29,31,449]),
    (171847261,2,[2,2,3,3,5,13,23,31,103]),
    (175200481,17,[2,2,2,2,2,3,3,5,7,7,13,191]),
    (175425181,2,[2,2,3,5,7,223,1873]),
    (175762501,11,[2,2,3,5,5,5,5,5,43,109]),
    (177830941,13,[2,2,3,5,7,23,41,449])]
  let known : List ℕ := [37,41,43,47,61,67,71,73,79,103,109,131,191,223,257,349,449,587,631,727,919,997,1021,1459,1499,1873,2903,3067,4463,9151]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 primeSet18)) (union_prime (union_prime primeSet2 primeSet3) (union_prime primeSet4 (union_prime primeSet5 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet79 : ∀ r ∈ ([178812961,179841511,180671041,181089481,181185061,181470301,182701171,183480571,184531261,185926861,186418741,187772821,188743021,190144501,190925341,191277241,191697871,193670881,194222341,195051001,195209041,197786161,198383281,200420221] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (178812961,7,[2,2,2,2,2,3,5,31,61,197]),
    (179841511,11,[2,3,3,5,149,13411]),
    (180671041,7,[2,2,2,2,2,2,3,3,3,5,11,1901]),
    (181089481,7,[2,2,2,3,5,11,13,61,173]),
    (181185061,2,[2,2,3,5,7,641,673]),
    (181470301,7,[2,2,3,5,5,11,127,433]),
    (182701171,3,[2,3,3,3,3,5,59,3823]),
    (183480571,12,[2,3,3,5,7,13,43,521]),
    (184531261,6,[2,2,3,5,17,113,1601]),
    (185926861,2,[2,2,3,3,3,5,7,101,487]),
    (186418741,2,[2,2,3,5,1609,1931]),
    (187772821,7,[2,2,3,5,17,19,9689]),
    (188743021,7,[2,2,3,5,29,67,1619]),
    (190144501,10,[2,2,3,5,5,5,7,7,13,199]),
    (190925341,2,[2,2,3,5,977,3257]),
    (191277241,17,[2,2,2,3,5,7,11,127,163]),
    (191697871,7,[2,3,5,7,13,23,43,71]),
    (193670881,21,[2,2,2,2,2,3,5,13,41,757]),
    (194222341,17,[2,2,3,3,3,5,13,73,379]),
    (195051001,7,[2,2,2,3,5,5,5,79,823]),
    (195209041,14,[2,2,2,2,3,5,13,19,37,89]),
    (197786161,14,[2,2,2,2,3,3,5,11,13,17,113]),
    (198383281,7,[2,2,2,2,3,5,23,83,433]),
    (200420221,2,[2,2,3,5,7,11,13,47,71])]
  let known : List ℕ := [37,41,43,47,59,61,67,71,73,79,83,89,101,113,127,149,163,173,197,199,379,433,487,521,641,673,757,823,977,1601,1609,1619,1901,1931,3257,3823,9689,13411]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet19 primeSet2))) (union_prime (union_prime primeSet22 primeSet3) (union_prime primeSet5 (union_prime primeSet6 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet80 : ∀ r ∈ ([204646681,205363231,206338861,207244441,208383661,209511151,212159401,213851881,219011521,219220861,220101181,228787441,231103501,231576721,231748921,231785401,233042461,233463121,234564541,236553001,238009921,240045961,240440521,242858761] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (204646681,19,[2,2,2,3,3,5,7,17,17,281]),
    (205363231,12,[2,3,5,17,281,1433]),
    (206338861,10,[2,2,3,3,3,5,7,13,13,17,19]),
    (207244441,7,[2,2,2,3,3,3,5,13,29,509]),
    (208383661,10,[2,2,3,3,5,401,2887]),
    (209511151,3,[2,3,5,5,193,7237]),
    (212159401,14,[2,2,2,3,5,5,103,3433]),
    (213851881,17,[2,2,2,3,3,3,5,11,47,383]),
    (219011521,17,[2,2,2,2,2,2,3,5,7,13,23,109]),
    (219220861,6,[2,2,3,5,19,19,29,349]),
    (220101181,19,[2,2,3,5,13,269,1049]),
    (228787441,58,[2,2,2,2,3,5,7,23,31,191]),
    (231103501,6,[2,2,3,5,5,5,43,3583]),
    (231576721,7,[2,2,2,2,3,5,17,211,269]),
    (231748921,14,[2,2,2,3,3,5,13,23,2153]),
    (231785401,17,[2,2,2,3,5,5,7,11,29,173]),
    (233042461,2,[2,2,3,5,7,17,127,257]),
    (233463121,14,[2,2,2,2,3,5,11,191,463]),
    (234564541,2,[2,2,3,5,7,547,1021]),
    (236553001,7,[2,2,2,3,5,5,5,29,2719]),
    (238009921,11,[2,2,2,2,2,2,3,5,41,6047]),
    (240045961,17,[2,2,2,3,5,7,11,83,313]),
    (240440521,11,[2,2,2,3,5,17,43,2741]),
    (242858761,11,[2,2,2,3,5,19,29,3673])]
  let known : List ℕ := [41,43,47,83,103,109,127,173,191,193,211,257,269,281,313,349,383,401,463,509,547,1021,1049,1433,2153,2719,2741,2887,3433,3583,3673,6047,7237]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet14 primeSet16))) (union_prime (union_prime primeSet2 (union_prime primeSet3 primeSet4)) (union_prime primeSet6 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet81 : ∀ r ∈ ([245776621,247731541,249595873,250186081,251988769,253147501,255809581,256464211,257168521,258121921,259213681,260580769,261541321,263603761,263973937,266135521,268976401,271277371,272354461,272728711,273422761,274714051,275211511,277042261] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (245776621,7,[2,2,3,5,23,241,739]),
    (247731541,11,[2,2,3,5,7,31,53,359]),
    (249595873,5,[2,2,2,2,2,3,89,131,223]),
    (250186081,7,[2,2,2,2,2,3,5,233,2237]),
    (251988769,11,[2,2,2,2,2,3,3,157,5573]),
    (253147501,2,[2,2,3,3,5,5,5,5,11251]),
    (255809581,2,[2,2,3,5,13,29,43,263]),
    (256464211,3,[2,3,5,17,157,3203]),
    (257168521,47,[2,2,2,3,3,3,3,5,7,17,23,29]),
    (258121921,13,[2,2,2,2,2,2,3,5,7,71,541]),
    (259213681,7,[2,2,2,2,3,3,5,11,23,1423]),
    (260580769,23,[2,2,2,2,2,3,7,241,1609]),
    (261541321,13,[2,2,2,3,5,953,2287]),
    (263603761,19,[2,2,2,2,3,5,7,41,43,89]),
    (263973937,5,[2,2,2,2,3,163,33739]),
    (266135521,26,[2,2,2,2,2,3,5,7,103,769]),
    (268976401,19,[2,2,2,2,3,5,5,7,11,41,71]),
    (271277371,7,[2,3,3,3,5,7,13,61,181]),
    (272354461,6,[2,2,3,5,7,389,1667]),
    (272728711,6,[2,3,3,5,23,359,367]),
    (273422761,11,[2,2,2,3,5,13,53,3307]),
    (274714051,2,[2,3,5,5,13,17,8287]),
    (275211511,12,[2,3,5,7,53,79,313]),
    (277042261,2,[2,2,3,5,11,107,3923])]
  let known : List ℕ := [41,43,53,61,71,79,89,103,107,131,157,163,181,223,233,241,263,313,359,367,389,541,739,769,953,1423,1609,1667,2237,2287,3203,3307,3923,5573,8287,11251,33739]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet13 (union_prime primeSet17 primeSet2))) (union_prime (union_prime primeSet20 (union_prime primeSet28 primeSet3)) (union_prime (union_prime primeSet4 primeSet5) (union_prime primeSet6 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet82 : ∀ r ∈ ([283958281,285820141,285864913,286298521,288024001,290188141,290911321,291635401,295307041,295950121,296680441,296972821,298192621,299365981,300100501,301867021,303343081,305267341,311662609,311716681,311975221,313275481,315382009,316739281] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (283958281,7,[2,2,2,3,3,5,331,2383]),
    (285820141,6,[2,2,3,5,43,139,797]),
    (285864913,5,[2,2,2,2,3,3,59,33647]),
    (286298521,13,[2,2,2,3,5,997,2393]),
    (288024001,29,[2,2,2,2,2,2,3,5,5,5,11,1091]),
    (290188141,2,[2,2,3,5,11,19,73,317]),
    (290911321,55,[2,2,2,3,3,5,7,67,1723]),
    (291635401,11,[2,2,2,3,5,5,7,23,3019]),
    (295307041,11,[2,2,2,2,2,3,5,7,179,491]),
    (295950121,7,[2,2,2,3,5,811,3041]),
    (296680441,13,[2,2,2,3,5,7,19,29,641]),
    (296972821,2,[2,2,3,3,5,677,2437]),
    (298192621,6,[2,2,3,5,11,37,12211]),
    (299365981,7,[2,2,3,5,2039,2447]),
    (300100501,6,[2,2,3,3,5,5,5,7,7,1361]),
    (301867021,14,[2,2,3,3,3,5,7,13,6143]),
    (303343081,11,[2,2,2,3,5,821,3079]),
    (305267341,2,[2,2,3,5,7,29,71,353]),
    (311662609,7,[2,2,2,2,3,1531,4241]),
    (311716681,17,[2,2,2,3,5,11,107,2207]),
    (311975221,6,[2,2,3,5,23,181,1249]),
    (313275481,11,[2,2,2,3,5,7,149,2503]),
    (315382009,7,[2,2,2,3,953,13789]),
    (316739281,43,[2,2,2,2,3,5,11,11,13,839])]
  let known : List ℕ := [37,43,59,67,71,73,107,139,149,179,181,317,331,353,491,641,677,797,811,821,839,953,997,1091,1249,1361,1531,1723,2039,2207,2383,2393,2437,2447,2503,3019,3041,3079,4241,6143,12211,13789,33647]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime (union_prime primeSet14 primeSet2) (union_prime primeSet21 primeSet22))) (union_prime (union_prime primeSet28 (union_prime primeSet3 primeSet4)) (union_prime (union_prime primeSet5 primeSet6) (union_prime primeSet7 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet83 : ∀ r ∈ ([317998981,319059061,320427901,321285901,322808641,326893681,327705601,328217821,329705521,331299541,335120161,335897281,336727201,337506181,338754421,339066841,342460621,343455841,351151501,353540641,356418301,357273181,359683021,360434401] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (317998981,10,[2,2,3,3,3,5,13,97,467]),
    (319059061,7,[2,2,3,5,17,421,743]),
    (320427901,6,[2,2,3,3,3,3,5,5,13,17,179]),
    (321285901,2,[2,2,3,5,5,13,13,6337]),
    (322808641,31,[2,2,2,2,2,2,3,5,7,11,11,397]),
    (326893681,23,[2,2,2,2,3,3,5,17,17,1571]),
    (327705601,14,[2,2,2,2,2,2,2,2,2,2,3,5,5,17,251]),
    (328217821,11,[2,2,3,5,7,23,61,557]),
    (329705521,7,[2,2,2,2,3,5,37,107,347]),
    (331299541,6,[2,2,3,3,5,11,13,61,211]),
    (335120161,17,[2,2,2,2,2,3,5,809,863]),
    (335897281,13,[2,2,2,2,2,2,3,3,3,3,5,12959]),
    (336727201,7,[2,2,2,2,2,3,5,5,173,811]),
    (337506181,6,[2,2,3,5,11,433,1181]),
    (338754421,6,[2,2,3,3,3,5,19,137,241]),
    (339066841,47,[2,2,2,3,5,7,29,31,449]),
    (342460621,10,[2,2,3,3,5,727,2617]),
    (343455841,31,[2,2,2,2,2,3,3,5,7,13,2621]),
    (351151501,2,[2,2,3,5,5,5,7,53,631]),
    (353540641,14,[2,2,2,2,2,3,5,277,2659]),
    (356418301,6,[2,2,3,5,5,7,89,1907]),
    (357273181,6,[2,2,3,3,3,3,3,5,11,41,163]),
    (359683021,2,[2,2,3,3,5,149,13411]),
    (360434401,7,[2,2,2,2,2,3,5,5,179,839])]
  let known : List ℕ := [37,41,53,61,89,97,107,137,149,163,173,179,211,241,251,277,347,397,421,433,449,467,557,631,727,743,809,811,839,863,1181,1571,1907,2617,2621,2659,6337,12959,13411]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet14 (union_prime primeSet2 primeSet21))) (union_prime (union_prime primeSet22 primeSet3) (union_prime primeSet4 (union_prime primeSet5 primeSet7)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet84 : ∀ r ∈ ([362370121,364079017,365402341,366961141,367448941,370981561,371526541,371853721,374635381,376723801,377544331,379253341,379528801,383395741,383672701,385059001,386670241,391797473,392532181,393429301,397930261,398022451,406096501,406432969] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (362370121,19,[2,2,2,3,5,7,641,673]),
    (364079017,5,[2,2,2,3,3,3,7,7,41,839]),
    (365402341,7,[2,2,3,3,3,3,5,59,3823]),
    (366961141,6,[2,2,3,3,5,7,13,43,521]),
    (367448941,6,[2,2,3,3,3,5,251,2711]),
    (370981561,7,[2,2,2,3,5,227,13619]),
    (371526541,2,[2,2,3,5,7,11,29,47,59]),
    (371853721,11,[2,2,2,3,3,3,5,7,101,487]),
    (374635381,10,[2,2,3,5,7,7,79,1613]),
    (376723801,7,[2,2,2,3,3,5,5,47,61,73]),
    (377544331,2,[2,3,3,5,17,29,67,127]),
    (379253341,6,[2,2,3,3,3,3,5,17,47,293]),
    (379528801,13,[2,2,2,2,2,3,5,5,7,19,29,41]),
    (383395741,31,[2,2,3,5,7,13,23,43,71]),
    (383672701,6,[2,2,3,3,3,3,3,3,5,5,19,277]),
    (385059001,7,[2,2,2,3,5,5,5,37,3469]),
    (386670241,23,[2,2,2,2,2,3,3,3,5,11,79,103]),
    (391797473,3,[2,2,2,2,2,11,593,1877]),
    (392532181,6,[2,2,3,5,467,14009]),
    (393429301,2,[2,2,3,5,5,11,17,7013]),
    (397930261,14,[2,2,3,5,7,13,31,2351]),
    (398022451,3,[2,3,5,5,7,19,71,281]),
    (406096501,6,[2,2,3,5,5,5,19,14249]),
    (406432969,13,[2,2,2,3,71,137,1741])]
  let known : List ℕ := [37,41,43,47,59,61,67,71,73,79,101,103,127,137,227,251,277,281,293,467,487,521,593,641,673,839,1613,1741,1877,2351,2711,3469,3823,7013,13619,14009,14249]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet15 primeSet2))) (union_prime (union_prime primeSet22 primeSet3) (union_prime primeSet5 (union_prime primeSet7 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet85 : ∀ r ∈ ([407522701,409523581,410726461,412677721,413753449,416420941,416767321,419022301,420761041,422212741,424307581,424390129,427810501,429567361,437517781,442263541,442799041,443692261,444586381,446437081,446443601,449670061,450870421,452734141] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (407522701,2,[2,2,3,3,5,5,13,61,571]),
    (409523581,6,[2,2,3,3,3,5,41,53,349]),
    (410726461,6,[2,2,3,5,17,281,1433]),
    (412677721,31,[2,2,2,3,3,3,5,7,13,13,17,19]),
    (413753449,11,[2,2,2,3,313,55079]),
    (416420941,2,[2,2,3,5,13,37,47,307]),
    (416767321,23,[2,2,2,3,3,5,401,2887]),
    (419022301,2,[2,2,3,5,5,193,7237]),
    (420761041,11,[2,2,2,2,3,5,7,7,37,967]),
    (422212741,10,[2,2,3,5,29,167,1453]),
    (424307581,2,[2,2,3,5,971,7283]),
    (424390129,29,[2,2,2,2,3,229,38609]),
    (427810501,2,[2,2,3,3,5,5,5,13,71,103]),
    (429567361,7,[2,2,2,2,2,2,2,3,5,229,977]),
    (437517781,11,[2,2,3,5,7,17,29,2113]),
    (442263541,2,[2,2,3,5,1487,4957]),
    (442799041,7,[2,2,2,2,2,2,3,5,31,14879]),
    (443692261,2,[2,2,3,3,5,11,331,677]),
    (444586381,6,[2,2,3,5,7,17,71,877]),
    (446437081,7,[2,2,2,3,3,5,67,83,223]),
    (446443601,3,[2,2,2,2,5,5,47,23747]),
    (449670061,2,[2,2,3,3,5,7,7,17,2999]),
    (450870421,6,[2,2,3,5,7,11,13,7507]),
    (452734141,6,[2,2,3,5,17,59,7523])]
  let known : List ℕ := [37,41,47,53,59,61,67,71,83,103,167,193,223,229,281,307,313,331,349,401,571,677,877,967,971,977,1433,1453,1487,2113,2887,2999,4957,7237,7283,7507,7523,14879,23747,38609,55079]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet12)) (union_prime primeSet16 (union_prime primeSet2 primeSet23))) (union_prime (union_prime primeSet26 (union_prime primeSet29 primeSet3)) (union_prime (union_prime primeSet31 primeSet4) (union_prime primeSet6 primeSet8)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet86 : ∀ r ∈ ([459620881,463570801,464179981,465399541,466926241,469129081,474633713,476818081,481089181,482952121,486127381,486376861,490502521,492320821,497417341,499472009,503364721,507179401,512288041,512928421,518065861,520063501,525820021,531738661] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (459620881,7,[2,2,2,2,3,5,31,163,379]),
    (463570801,17,[2,2,2,2,3,5,5,7,11,29,173]),
    (464179981,2,[2,2,3,5,11,277,2539]),
    (465399541,2,[2,2,3,3,3,5,29,113,263]),
    (466926241,13,[2,2,2,2,2,3,5,11,191,463]),
    (469129081,41,[2,2,2,3,5,7,547,1021]),
    (474633713,3,[2,2,2,2,7,41,41,2521]),
    (476818081,17,[2,2,2,2,2,3,5,193,5147]),
    (481089181,2,[2,2,3,5,11,13,47,1193]),
    (482952121,13,[2,2,2,3,5,7,37,41,379]),
    (486127381,2,[2,2,3,5,1559,5197]),
    (486376861,18,[2,2,3,5,23,113,3119]),
    (490502521,19,[2,2,2,3,3,3,5,29,15661]),
    (492320821,6,[2,2,3,5,29,523,541]),
    (497417341,6,[2,2,3,5,7,19,83,751]),
    (499472009,3,[2,2,2,7,47,109,1741]),
    (503364721,7,[2,2,2,2,3,5,19,167,661]),
    (507179401,17,[2,2,2,3,5,5,7,7,13,1327]),
    (512288041,7,[2,2,2,3,5,11,97,4001]),
    (512928421,2,[2,2,3,5,17,157,3203]),
    (518065861,2,[2,2,3,5,13,29,37,619]),
    (520063501,7,[2,2,3,5,5,5,11,43,733]),
    (525820021,2,[2,2,3,5,11,11,23,47,67]),
    (531738661,2,[2,2,3,5,31,263,1087])]
  let known : List ℕ := [37,41,43,47,67,83,97,109,113,157,163,167,173,191,193,263,277,379,463,523,541,547,619,661,733,751,1021,1087,1193,1327,1559,1741,2521,2539,3119,3203,4001,5147,5197,15661]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet12 (union_prime primeSet2 primeSet23))) (union_prime (union_prime primeSet3 (union_prime primeSet4 primeSet5)) (union_prime primeSet7 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet87 : ∀ r ∈ ([536248501,536969221,537952801,542488861,542554741,545457421,546845521,549428101,550423021,554078761,556077901,561828721,565118581,567137521,568552921,569565001,571591861,573622321,588279301,590614081,599653081,603399061,607226401,611135761] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (536248501,6,[2,2,3,5,5,5,131,2729]),
    (536969221,7,[2,2,3,5,29,113,2731]),
    (537952801,34,[2,2,2,2,2,3,5,5,7,11,41,71]),
    (542488861,7,[2,2,3,3,3,5,43,61,383]),
    (542554741,6,[2,2,3,3,3,5,7,13,61,181]),
    (545457421,10,[2,2,3,3,5,23,359,367]),
    (546845521,7,[2,2,2,2,3,5,13,53,3307]),
    (549428101,11,[2,2,3,5,5,13,17,8287]),
    (550423021,2,[2,2,3,5,7,53,79,313]),
    (554078761,14,[2,2,2,3,5,19,73,3329]),
    (556077901,6,[2,2,3,5,5,7,23,29,397]),
    (561828721,7,[2,2,2,2,3,5,37,151,419]),
    (565118581,7,[2,2,3,5,13,41,41,431]),
    (567137521,13,[2,2,2,2,3,3,5,421,1871]),
    (568552921,21,[2,2,2,3,5,13,281,1297]),
    (569565001,7,[2,2,2,3,3,3,5,5,5,5,4219]),
    (571591861,10,[2,2,3,5,7,7,23,79,107]),
    (573622321,7,[2,2,2,2,3,5,29,73,1129]),
    (588279301,6,[2,2,3,5,5,7,7,7,5717]),
    (590614081,13,[2,2,2,2,2,2,3,5,7,179,491]),
    (599653081,14,[2,2,2,3,3,5,13,37,3463]),
    (603399061,10,[2,2,3,3,5,11,193,1579]),
    (607226401,7,[2,2,2,2,2,3,3,5,5,11,11,17,41]),
    (611135761,21,[2,2,2,2,3,5,19,23,5827])]
  let known : List ℕ := [37,41,43,53,61,71,73,79,107,113,131,151,179,181,193,281,313,359,367,383,397,419,421,431,491,1129,1297,1579,1871,2729,2731,3307,3329,3463,4219,5717,5827,8287]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 (union_prime primeSet13 primeSet17))) (union_prime (union_prime primeSet3 primeSet4) (union_prime primeSet5 (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet88 : ∀ r ∈ ([611835181,614286301,616391161,617023321,618499621,622727341,623433361,627252781,632576881,639353041,640855801,641142241,644369101,654894241,656705041,662046787,662079661,668280241,672381121,673775341,674215921,675244501,675685561,676347421] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (611835181,2,[2,2,3,5,11,53,17491]),
    (614286301,6,[2,2,3,5,5,23,127,701]),
    (616391161,29,[2,2,2,3,5,7,11,19,3511]),
    (617023321,7,[2,2,2,3,5,1171,4391]),
    (618499621,6,[2,2,3,3,5,977,3517]),
    (622727341,10,[2,2,3,5,17,173,3529]),
    (623433361,14,[2,2,2,2,3,5,11,107,2207]),
    (627252781,6,[2,2,3,5,7,11,23,5903]),
    (632576881,22,[2,2,2,2,3,3,5,13,19,3557]),
    (639353041,7,[2,2,2,2,3,5,19,149,941]),
    (640855801,7,[2,2,2,3,3,3,3,5,5,13,17,179]),
    (641142241,14,[2,2,2,2,2,3,5,373,3581]),
    (644369101,2,[2,2,3,5,5,31,193,359]),
    (654894241,19,[2,2,2,2,2,3,5,7,11,13,29,47]),
    (656705041,7,[2,2,2,2,3,5,151,18121]),
    (662046787,5,[2,3,3,61,229,2633]),
    (662079661,2,[2,2,3,5,11,827,1213]),
    (668280241,7,[2,2,2,2,3,3,3,5,457,677]),
    (672381121,7,[2,2,2,2,2,2,3,5,19,191,193]),
    (673775341,6,[2,2,3,5,7,19,23,3671]),
    (674215921,31,[2,2,2,2,3,3,3,5,7,17,43,61]),
    (675244501,2,[2,2,3,5,5,5,7,7,9187]),
    (675685561,21,[2,2,2,3,5,11,557,919]),
    (676347421,2,[2,2,3,5,7,37,71,613])]
  let known : List ℕ := [37,43,47,53,61,71,107,127,149,151,173,179,191,193,229,359,373,457,557,613,677,701,827,919,941,977,1171,1213,2207,2633,3511,3517,3529,3557,3581,3671,4391,5903,9187,17491,18121]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet11 (union_prime primeSet14 primeSet18))) (union_prime (union_prime primeSet2 (union_prime primeSet24 primeSet3)) (union_prime (union_prime primeSet4 primeSet6) (union_prime primeSet7 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet89 : ∀ r ∈ ([681506281,681949381,686758861,689652661,690841621,691510861,703537561,706090621,706466461,708446353,710305741,713701981,714448201,717409321,719820433,729658201,730804681,731952061,732717481,738470881,746099821,746949901,749270761,749967721] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (681506281,19,[2,2,2,3,3,5,7,13,71,293]),
    (681949381,10,[2,2,3,5,7,1231,1319]),
    (686758861,2,[2,2,3,3,5,17,29,71,109]),
    (689652661,2,[2,2,3,5,31,599,619]),
    (690841621,2,[2,2,3,3,5,7,59,9293]),
    (691510861,2,[2,2,3,3,5,1033,3719]),
    (703537561,7,[2,2,2,3,3,5,11,11,31,521]),
    (706090621,6,[2,2,3,5,1879,6263]),
    (706466461,2,[2,2,3,5,7,179,9397]),
    (708446353,7,[2,2,2,2,3,283,52153]),
    (710305741,2,[2,2,3,3,3,5,349,3769]),
    (713701981,7,[2,2,3,3,5,1889,2099]),
    (714448201,7,[2,2,2,3,5,5,383,3109]),
    (717409321,7,[2,2,2,3,5,59,107,947]),
    (719820433,5,[2,2,2,2,3,3,3,3,3,3,3,3,6857]),
    (729658201,7,[2,2,2,3,5,5,191,6367]),
    (730804681,14,[2,2,2,3,3,3,3,5,59,3823]),
    (731952061,10,[2,2,3,5,7,911,1913]),
    (732717481,7,[2,2,2,3,5,11,29,19141]),
    (738470881,17,[2,2,2,2,2,3,3,5,7,61,1201]),
    (746099821,2,[2,2,3,3,5,29,37,3863]),
    (746949901,2,[2,2,3,5,5,773,3221]),
    (749270761,13,[2,2,2,3,5,7,7,79,1613]),
    (749967721,7,[2,2,2,3,5,47,103,1291])]
  let known : List ℕ := [37,47,59,61,71,79,103,107,109,179,191,283,293,349,383,521,599,619,773,911,947,1033,1201,1231,1291,1319,1613,1879,1889,1913,2099,3109,3221,3719,3769,3823,3863,6263,6367,6857,9293,9397,19141,52153]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 primeSet14)) (union_prime (union_prime primeSet15 primeSet18) (union_prime primeSet19 primeSet2))) (union_prime (union_prime (union_prime primeSet25 primeSet3) (union_prime primeSet30 primeSet4)) (union_prime (union_prime primeSet5 primeSet6) (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet90 : ∀ r ∈ ([753535021,754700101,755088661,765148081,768280801,769928041,786418141,792856021,796044901,799560061,806774281,809266681,852932671,872182393,929399857,1463136793,1472234549,1565149969,1946312297,3291335353,6273732097,10776549211,28631644669,29970983503] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (753535021,10,[2,2,3,5,7,47,59,647]),
    (754700101,2,[2,2,3,5,5,7,11,37,883]),
    (755088661,2,[2,2,3,3,5,17,29,67,127]),
    (765148081,7,[2,2,2,2,3,5,163,19559]),
    (768280801,11,[2,2,2,2,2,3,5,5,7,7,47,139]),
    (769928041,23,[2,2,2,3,3,5,7,109,2803]),
    (786418141,2,[2,2,3,5,79,251,661]),
    (792856021,2,[2,2,3,5,11,181,6637]),
    (796044901,2,[2,2,3,5,5,7,19,71,281]),
    (799560061,7,[2,2,3,5,13,31,43,769]),
    (806774281,14,[2,2,2,3,5,13,103,5021]),
    (809266681,7,[2,2,2,3,3,3,5,47,107,149]),
    (852932671,3,[2,3,5,17,263,6359]),
    (872182393,7,[2,2,2,3,61,73,8161]),
    (929399857,5,[2,2,2,2,3,7,7,11,35923]),
    (1463136793,7,[2,2,2,3,13,491,9551]),
    (1472234549,2,[2,2,14173,25969]),
    (1565149969,7,[2,2,2,2,3,3,593,18329]),
    (1946312297,3,[2,2,2,59,569,7247]),
    (3291335353,5,[2,2,2,3,3,41,967,1153]),
    (6273732097,15,[2,2,2,2,2,2,2,2,2,3,3,3,41,11069]),
    (10776549211,7,[2,3,5,7,4483,11447]),
    (28631644669,6,[2,2,3,3,3,11,23,23,29,1571]),
    (29970983503,5,[2,3,3,3,3,79,1279,1831])]
  let known : List ℕ := [37,41,43,47,59,61,67,71,73,79,103,107,109,127,139,149,163,181,251,263,281,491,569,593,647,661,769,883,967,1153,1279,1571,1831,2803,4483,5021,6359,6637,7247,8161,9551,11069,11447,14173,18329,19559,25969,35923]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 primeSet12)) (union_prime (union_prime primeSet14 primeSet15) (union_prime primeSet16 (union_prime primeSet17 primeSet19)))) (union_prime (union_prime (union_prime primeSet2 primeSet20) (union_prime primeSet22 (union_prime primeSet25 primeSet27))) (union_prime (union_prime primeSet29 primeSet3) (union_prime primeSet4 (union_prime primeSet5 primeSet8))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet91 : ∀ r ∈ ([41517307681,57263289337,68288629897,264401945161,386262225241,394536801313,679782576601,1706168997217,1942967290081,3099095568097,3885934580161,13141179670777,28720688711041,29309380625761,33033825748201,33499739936521,36200596007161,52625684652841,60673495204561,62447565285601,63803434067521,67326956295301,71908457116081,74020919361391] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (41517307681,7,[2,2,2,2,2,3,5,1699,50909]),
    (57263289337,5,[2,2,2,3,3,3,11,23,23,29,1571]),
    (68288629897,7,[2,2,2,3,3,43,61,229,1579]),
    (264401945161,33,[2,2,2,3,5,127,443,39163]),
    (386262225241,19,[2,2,2,3,5,193,2657,6277]),
    (394536801313,10,[2,2,2,2,2,3,3,17,229,293,1201]),
    (679782576601,11,[2,2,2,3,3,5,5,23,97,109,1553]),
    (1706168997217,5,[2,2,2,2,2,3,3,53,9697,11527]),
    (1942967290081,7,[2,2,2,2,2,3,5,19,71,127,23627]),
    (3099095568097,5,[2,2,2,2,2,3,11,79,2677,13877]),
    (3885934580161,22,[2,2,2,2,2,2,3,5,19,71,127,23627]),
    (13141179670777,5,[2,2,2,3,19,41,41,1619,10589]),
    (28720688711041,7,[2,2,2,2,2,2,2,3,3,3,3,5,17,43,509,1489]),
    (29309380625761,7,[2,2,2,2,2,3,5,17,29,173,461,1553]),
    (33033825748201,7,[2,2,2,3,5,5,19,23,31,457,8893]),
    (33499739936521,14,[2,2,2,3,3,3,5,11,13,41,53,173,577]),
    (36200596007161,14,[2,2,2,3,3,3,3,3,3,5,13,29,37,61,1459]),
    (52625684652841,7,[2,2,2,3,3,5,13,53,89,1489,1601]),
    (60673495204561,11,[2,2,2,2,3,5,7,17,79,83,281,1153]),
    (62447565285601,7,[2,2,2,2,2,3,5,5,11,19,101,557,2213]),
    (63803434067521,19,[2,2,2,2,2,2,3,5,7,37,41,41,293,521]),
    (67326956295301,11,[2,2,3,3,3,3,5,5,13,53,1013,11909]),
    (71908457116081,7,[2,2,2,2,3,5,13,29,433,577,3181]),
    (74020919361391,6,[2,3,3,5,137,601,2467,4049])]
  let known : List ℕ := [37,41,43,53,61,71,79,83,89,97,101,109,127,137,173,193,229,281,293,433,443,457,461,509,521,557,577,601,1013,1153,1201,1459,1489,1553,1571,1579,1601,1619,1699,2213,2467,2657,2677,3181,4049,6277,8893,9697,10589,11527,11909,13877,23627,39163,50909]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 primeSet14)) (union_prime (union_prime primeSet18 primeSet19) (union_prime primeSet2 (union_prime primeSet20 primeSet22)))) (union_prime (union_prime (union_prime primeSet26 primeSet29) (union_prime primeSet3 primeSet30)) (union_prime (union_prime primeSet4 primeSet5) (union_prime primeSet6 (union_prime primeSet7 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet92 : ∀ r ∈ ([80039702379001,82405696988161,88065679279801,90804535745041,91002582641521,97721891587321,134653912590601,140325624258601,148041838722781,158119127190961,159926614941241,166686940621921,180185667967801,185876186068081,191354095529521,217517423692561,220581676562161,250908874430761,262996126749721,263875895588401,290363573577481,296083677445561,297045182406481,301887881639401] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (80039702379001,22,[2,2,2,3,5,5,5,7,13,17,127,229,593]),
    (82405696988161,11,[2,2,2,2,2,2,2,2,2,2,3,3,5,7,13,17,37,157,199]),
    (88065679279801,14,[2,2,2,3,5,5,433,607,613,911]),
    (90804535745041,14,[2,2,2,2,3,3,3,5,13,17,29,61,293,367]),
    (91002582641521,7,[2,2,2,2,3,3,3,5,11,17,109,167,12377]),
    (97721891587321,31,[2,2,2,3,5,7,11,13,17,89,109,4933]),
    (134653912590601,11,[2,2,2,3,3,3,3,5,5,13,53,1013,11909]),
    (140325624258601,13,[2,2,2,3,5,5,11,17,23,31,89,19709]),
    (148041838722781,10,[2,2,3,3,5,137,601,2467,4049]),
    (158119127190961,11,[2,2,2,2,3,5,13,17,19,29,31,37,53,89]),
    (159926614941241,13,[2,2,2,3,3,5,7,17,47,151,229,2297]),
    (166686940621921,7,[2,2,2,2,2,3,5,41,89,2137,44533]),
    (180185667967801,13,[2,2,2,3,3,5,5,11,11,313,1213,2179]),
    (185876186068081,19,[2,2,2,2,3,3,5,29,61,401,439,829]),
    (191354095529521,41,[2,2,2,2,3,5,7,11,67,79,449,4357]),
    (217517423692561,14,[2,2,2,2,3,5,571,761,797,2617]),
    (220581676562161,7,[2,2,2,2,3,5,29,41,79,191,51229]),
    (250908874430761,22,[2,2,2,3,3,5,7,13,13,263,661,3389]),
    (262996126749721,11,[2,2,2,3,3,5,7,13,19,479,509,1733]),
    (263875895588401,13,[2,2,2,2,3,5,5,17,47,53,599,8669]),
    (290363573577481,7,[2,2,2,3,5,13,17,409,491,54521]),
    (296083677445561,14,[2,2,2,3,3,5,137,601,2467,4049]),
    (297045182406481,7,[2,2,2,2,3,5,73,173,193,617,823]),
    (301887881639401,17,[2,2,2,3,5,5,7,37,59,67,113,4349])]
  let known : List ℕ := [37,41,47,53,59,61,67,73,79,89,109,113,127,137,151,157,167,173,191,193,199,229,263,293,313,367,401,409,433,439,449,479,491,509,571,593,599,601,607,613,617,661,761,797,823,829,911,1013,1213,1733,2137,2179,2297,2467,2617,3389,4049,4349,4357,4933,8669,11909,12377,19709,44533,51229,54521]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 primeSet11)) (union_prime (union_prime primeSet12 primeSet18) (union_prime primeSet2 (union_prime primeSet20 primeSet21)))) (union_prime (union_prime (union_prime primeSet25 primeSet3) (union_prime primeSet30 primeSet31)) (union_prime (union_prime primeSet4 primeSet5) (union_prime primeSet6 (union_prime primeSet7 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet93 : ∀ r ∈ ([310753671571201,506284233808081,508441691977441,528170533481401,534124836879961,557674494389641,590006627222521,593234558157961,769306941539281,799213353474121,908566414160641,983118942141481,1227478418622721,1277038707985081,1290021770434321,1379123153171041,1383696091454041,1562714086384921,1653233619284161,1915166802258361,1924923108571321,2065463566649761,2109087644122681,2250700503367681] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (310753671571201,14,[2,2,2,2,2,2,2,2,3,5,5,11,13,41,227,12161]),
    (506284233808081,38,[2,2,2,2,3,5,7,13,31,47,53,89,3373]),
    (508441691977441,7,[2,2,2,2,2,3,5,13,13,353,941,18869]),
    (528170533481401,7,[2,2,2,3,5,5,19,29,53,97,109,2851]),
    (534124836879961,7,[2,2,2,3,5,137,953,1429,23857]),
    (557674494389641,7,[2,2,2,3,3,3,5,17,17,107,1193,13997]),
    (590006627222521,19,[2,2,2,3,5,17,113,293,977,8941]),
    (593234558157961,13,[2,2,2,3,3,5,17,163,409,587,2477]),
    (769306941539281,7,[2,2,2,2,3,3,3,5,29,31,101,1061,3697]),
    (799213353474121,21,[2,2,2,3,5,13,13,17,29,31,41,109,577]),
    (908566414160641,13,[2,2,2,2,2,2,2,2,3,5,17,653,2273,9377]),
    (983118942141481,7,[2,2,2,3,3,5,37,2417,3329,9173]),
    (1227478418622721,13,[2,2,2,2,2,2,2,2,3,3,5,11,17,23,593,41777]),
    (1277038707985081,7,[2,2,2,3,3,5,79,1777,2273,11117]),
    (1290021770434321,13,[2,2,2,2,3,3,3,3,5,7,11,17,73,509,4093]),
    (1379123153171041,13,[2,2,2,2,2,3,5,113,151,3623,46477]),
    (1383696091454041,11,[2,2,2,3,3,5,7,7,13,31,37,97,193,281]),
    (1562714086384921,11,[2,2,2,3,5,7,89,577,3739,9689]),
    (1653233619284161,13,[2,2,2,2,2,2,3,5,17,79,181,223,31769]),
    (1915166802258361,13,[2,2,2,3,3,5,7,17,19,23,53,281,6869]),
    (1924923108571321,7,[2,2,2,3,5,11,13,101,179,397,15629]),
    (2065463566649761,17,[2,2,2,2,2,3,5,19,167,211,241,26669]),
    (2109087644122681,11,[2,2,2,3,5,13,17,31,79,1013,32057]),
    (2250700503367681,19,[2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,7,13,41,101,8101])]
  let known : List ℕ := [37,41,47,53,73,79,89,97,101,107,109,113,137,151,163,167,179,181,193,211,223,227,241,281,293,353,397,409,509,577,587,593,653,941,953,977,1013,1061,1193,1429,1777,2273,2417,2477,2851,3329,3373,3623,3697,3739,4093,6869,8101,8941,9173,9377,9689,11117,12161,13997,15629,18869,23857,26669,31769,32057,41777,46477]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet15 (union_prime primeSet17 primeSet18))) (union_prime (union_prime primeSet19 (union_prime primeSet2 primeSet20)) (union_prime primeSet21 (union_prime primeSet22 primeSet23)))) (union_prime (union_prime (union_prime primeSet25 (union_prime primeSet27 primeSet28)) (union_prime primeSet29 (union_prime primeSet3 primeSet30))) (union_prime (union_prime primeSet4 (union_prime primeSet5 primeSet6)) (union_prime primeSet7 (union_prime primeSet8 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet94 : ∀ r ∈ ([2342189887957921,2452812076452961,2462204190454321,2658263686329721,2731226460455641,2772119068924441,2795321985115441,2905533969095161,2975373806052961,3379282250809561,3596001764936881,4384630176930121,4685693170329121,4777801923583681,4934325981852961,5334057667895881,5363510095413121,5753152807483801,5910272411592121,6343408229110681,6386552357910961,6610513984143721,7013979965208361,7642455616764961] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (2342189887957921,53,[2,2,2,2,2,3,5,7,11,13,41,47,197,12841]),
    (2452812076452961,7,[2,2,2,2,2,3,3,3,5,29,29,31,523,41641]),
    (2462204190454321,14,[2,2,2,2,3,5,13,17,59,71,113,281,349]),
    (2658263686329721,11,[2,2,2,3,5,7,61,601,1423,60661]),
    (2731226460455641,13,[2,2,2,3,5,7,307,1217,1433,6073]),
    (2772119068924441,14,[2,2,2,3,5,719,863,937,39733]),
    (2795321985115441,26,[2,2,2,2,3,5,11,23,47,131,277,26993]),
    (2905533969095161,17,[2,2,2,3,3,5,13,37,59,97,137,21401]),
    (2975373806052961,14,[2,2,2,2,2,3,3,5,13,41,41,61,353,4391]),
    (3379282250809561,13,[2,2,2,3,5,1511,1933,2267,4253]),
    (3596001764936881,7,[2,2,2,2,3,5,13,307,1151,1213,2689]),
    (4384630176930121,7,[2,2,2,3,5,13,17,41,59,1613,42373]),
    (4685693170329121,19,[2,2,2,2,2,3,5,17,41,1117,2549,4919]),
    (4777801923583681,7,[2,2,2,2,2,2,3,5,103,1777,4943,5501]),
    (4934325981852961,17,[2,2,2,2,2,3,5,7,11,89,151,373,26633]),
    (5334057667895881,31,[2,2,2,3,5,7,11,11,97,233,457,5081]),
    (5363510095413121,17,[2,2,2,2,2,2,2,3,5,7,41,53,157,727,1609]),
    (5753152807483801,7,[2,2,2,3,5,5,17,97,863,1301,5179]),
    (5910272411592121,7,[2,2,2,3,5,11,13,79,197,229,241,401]),
    (6343408229110681,23,[2,2,2,3,5,7,13,29,37,61,379,23417]),
    (6386552357910961,13,[2,2,2,2,3,5,29,73,443,1063,26693]),
    (6610513984143721,23,[2,2,2,3,5,7,17,137,383,1787,4937]),
    (7013979965208361,13,[2,2,2,3,5,907,1493,5441,7933]),
    (7642455616764961,7,[2,2,2,2,2,3,5,17,29,109,139,157,13577])]
  let known : List ℕ := [37,41,47,53,59,61,71,73,79,89,97,103,109,113,131,137,139,151,157,197,229,233,241,277,281,307,349,353,373,379,383,401,443,457,523,601,719,727,863,907,937,1063,1117,1151,1213,1217,1301,1423,1433,1493,1511,1609,1613,1777,1787,1933,2267,2549,2689,4253,4391,4919,4937,4943,5081,5179,5441,5501,6073,7933,12841,13577,21401,23417,26633,26693,26993,39733,41641,42373,60661]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 primeSet12)) (union_prime (union_prime primeSet13 primeSet14) (union_prime primeSet17 (union_prime primeSet2 primeSet21)))) (union_prime (union_prime (union_prime primeSet22 primeSet26) (union_prime primeSet27 (union_prime primeSet29 primeSet3))) (union_prime (union_prime primeSet31 primeSet4) (union_prime primeSet5 (union_prime primeSet6 primeSet7))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet95 : ∀ r ∈ ([7675501048251961,8300542910365201,9424009690635961,10036810828112641,10288354162394101,10721487611254201,11263053934587001,11947409209750561,12534493537154161,12751049928712681,13518502117695121,14819643154765441,16790348869318081,17090013057185641,17271726138399361,19367647191245641,19689925038728881,20197953209277121,20576708324788201,20797181450567761,20925630814002241,21112120367710921,21865696151655721,23341091652240601] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (7675501048251961,13,[2,2,2,3,5,7,11,11,17,23,37,53,149,661]),
    (8300542910365201,21,[2,2,2,2,3,5,5,11,29,43,227,701,3169]),
    (9424009690635961,13,[2,2,2,3,3,3,5,7,17,29,31,41,101,19697]),
    (10036810828112641,17,[2,2,2,2,2,2,2,2,3,5,11,13,31,541,653,1669]),
    (10288354162394101,6,[2,2,3,5,5,13,461,677,1187,7121]),
    (10721487611254201,13,[2,2,2,3,5,5,11,11,2017,4649,15749]),
    (11263053934587001,17,[2,2,2,3,5,5,5,7,7,13,1021,1129,5113]),
    (11947409209750561,11,[2,2,2,2,2,3,5,7,13,37,61,101,193,6217]),
    (12534493537154161,17,[2,2,2,2,3,3,3,5,11,11,13,73,89,233,2437]),
    (12751049928712681,14,[2,2,2,3,3,3,3,3,5,13,41,53,71,89,7349]),
    (13518502117695121,19,[2,2,2,2,3,5,7,13,229,1097,1153,2137]),
    (14819643154765441,13,[2,2,2,2,2,2,2,3,3,3,3,3,3,3,3,5,41,53,313,5189]),
    (16790348869318081,13,[2,2,2,2,2,2,3,3,5,7,47,449,967,40813]),
    (17090013057185641,35,[2,2,2,3,5,11,13,103,523,773,23917]),
    (17271726138399361,7,[2,2,2,2,2,2,2,3,5,17,71,229,277,293,401]),
    (19367647191245641,13,[2,2,2,3,5,7,17,23,37,61,101,167,1549]),
    (19689925038728881,22,[2,2,2,2,3,5,13,97,587,7043,15737]),
    (20197953209277121,13,[2,2,2,2,2,2,3,5,17,37,41,139,443,13249]),
    (20576708324788201,21,[2,2,2,3,5,5,13,461,677,1187,7121]),
    (20797181450567761,11,[2,2,2,2,3,5,7,17,37,73,97,193,14401]),
    (20925630814002241,13,[2,2,2,2,2,2,3,5,149,1297,7151,15773]),
    (21112120367710921,11,[2,2,2,3,3,5,17,41,173,241,947,2131]),
    (21865696151655721,11,[2,2,2,3,5,7,13,37,181,241,1033,1201]),
    (23341091652240601,26,[2,2,2,3,5,5,7,7,7349,10069,10729])]
  let known : List ℕ := [37,41,43,47,53,61,71,73,89,97,101,103,139,149,167,173,181,193,227,229,233,241,277,293,313,401,443,449,461,523,541,587,653,661,677,701,773,947,967,1021,1033,1097,1129,1153,1187,1201,1297,1549,1669,2017,2131,2137,2437,3169,4649,5113,5189,6217,7043,7121,7151,7349,10069,10729,13249,14401,15737,15749,15773,19697,23917,40813]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 (union_prime primeSet12 primeSet14))) (union_prime (union_prime primeSet15 primeSet16) (union_prime primeSet19 (union_prime primeSet2 primeSet20)))) (union_prime (union_prime (union_prime primeSet22 primeSet23) (union_prime primeSet25 (union_prime primeSet27 primeSet29))) (union_prime (union_prime primeSet3 (union_prime primeSet4 primeSet5)) (union_prime primeSet6 (union_prime primeSet7 primeSet8))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet96 : ∀ r ∈ ([24164797191362521,24432466123163281,24505579635349441,25197944927651761,26598550862505481,29619638362111201,29924580328228081,30077931268410121,30947617292962921,31057639186069081,32694334184675281,32825381642977201,33839582014899781,34890255177440041,36943373958263281,37321262191940641,38269461784221361,38880501960636601,40796190524863801,42224240735421841,43831934572280401,48864932246326561,54487151464989361,54751535040787681] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (24164797191362521,13,[2,2,2,3,5,7,11,337,353,1861,11813]),
    (24432466123163281,19,[2,2,2,2,3,5,7,13,17,421,2689,58129]),
    (24505579635349441,7,[2,2,2,2,2,2,3,5,17,31,43,173,1877,3469]),
    (25197944927651761,23,[2,2,2,2,3,5,11,227,1597,1873,14057]),
    (26598550862505481,11,[2,2,2,3,5,1733,2531,3797,13309]),
    (29619638362111201,11,[2,2,2,2,2,3,5,5,13,29,149,241,269,3389]),
    (29924580328228081,7,[2,2,2,2,3,3,5,11,17,23,79,2833,43177]),
    (30077931268410121,7,[2,2,2,3,3,3,5,17,29,41,191,257,28069]),
    (30947617292962921,7,[2,2,2,3,5,11,239,733,3943,33941]),
    (31057639186069081,7,[2,2,2,3,3,5,13,13,89,877,1657,3947]),
    (32694334184675281,7,[2,2,2,2,3,5,13,29,41,1493,1999,2953]),
    (32825381642977201,7,[2,2,2,2,3,5,5,23,29,53,151,1733,2957]),
    (33839582014899781,6,[2,2,3,5,7,23,29,137,139,269,23581]),
    (34890255177440041,26,[2,2,2,3,3,3,5,7,17,43,89,239,293,1013]),
    (36943373958263281,17,[2,2,2,2,3,3,5,229,1213,8243,22409]),
    (37321262191940641,13,[2,2,2,2,2,3,5,19,29,1033,3209,42569]),
    (38269461784221361,34,[2,2,2,2,3,3,3,5,7,11,181,353,433,8317]),
    (38880501960636601,7,[2,2,2,3,5,5,11,11,23,167,4673,29837]),
    (40796190524863801,14,[2,2,2,3,3,3,5,5,13,13,41,313,1249,2789]),
    (42224240735421841,11,[2,2,2,2,3,3,5,17,41,173,241,947,2131]),
    (43831934572280401,11,[2,2,2,2,3,3,5,5,7,13,173,239,1229,2633]),
    (48864932246326561,33,[2,2,2,2,2,3,5,7,13,17,421,2689,58129]),
    (54487151464989361,14,[2,2,2,2,3,5,13,17,17,23,79,757,43933]),
    (54751535040787681,7,[2,2,2,2,2,3,5,17,107,379,12637,13093])]
  let known : List ℕ := [41,43,53,79,89,107,137,139,149,151,167,173,181,191,227,229,239,241,257,269,293,313,337,353,379,421,433,733,757,877,947,1013,1033,1213,1229,1249,1493,1597,1657,1733,1861,1873,1877,1999,2131,2531,2633,2689,2789,2833,2953,2957,3209,3389,3469,3797,3943,3947,4673,8243,8317,11813,12637,13093,13309,14057,22409,23581,28069,29837,33941,42569,43177,43933,58129]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet12 primeSet17))) (union_prime (union_prime primeSet2 (union_prime primeSet20 primeSet21)) (union_prime primeSet22 (union_prime primeSet26 primeSet27)))) (union_prime (union_prime (union_prime primeSet28 primeSet29) (union_prime primeSet3 (union_prime primeSet30 primeSet31))) (union_prime (union_prime primeSet4 (union_prime primeSet5 primeSet6)) (union_prime primeSet7 (union_prime primeSet8 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet97 : ∀ r ∈ ([55137809048898721,55501793790548041,55567305512297041,56901394289631361,57723691462594561,57949492876619401,58478938798060201,63785990583592201,67679164029799561,68046869435252401,68387617789556161,71865926919932641,71954549982376921,75720623720605921,78996752805996481,80227050521683801,81433533430131121,82626504764061961,86577594720439201,91450492318822801,92638439795942041,94473699379000801,97481509679288281,98337911994976681] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (55137809048898721,7,[2,2,2,2,2,3,5,17,67,73,193,2357,3037]),
    (55501793790548041,14,[2,2,2,3,3,3,5,13,13,29,677,1697,9127]),
    (55567305512297041,13,[2,2,2,2,3,5,7,11,17,17,23,37,47,59,4409]),
    (56901394289631361,29,[2,2,2,2,2,2,2,3,5,7,41,3061,3449,9781]),
    (57723691462594561,7,[2,2,2,2,2,2,2,2,2,2,2,2,3,3,5,13,61,653,709,853]),
    (57949492876619401,11,[2,2,2,3,3,5,5,7,41,659,12721,13381]),
    (58478938798060201,17,[2,2,2,3,5,5,7,23,67,101,241,281,1321]),
    (63785990583592201,13,[2,2,2,3,3,3,5,5,7,11,61,593,859,4937]),
    (67679164029799561,11,[2,2,2,3,5,7,23,29,137,139,269,23581]),
    (68046869435252401,19,[2,2,2,2,3,3,5,5,7,7,7,7,11,97,1109,6653]),
    (68387617789556161,7,[2,2,2,2,2,2,3,5,17,433,601,641,25121]),
    (71865926919932641,13,[2,2,2,2,2,3,5,11,29,59,1217,1973,3313]),
    (71954549982376921,17,[2,2,2,3,3,5,541,2957,9739,12829]),
    (75720623720605921,11,[2,2,2,2,2,3,3,5,7,37,137,277,1409,3797]),
    (78996752805996481,47,[2,2,2,2,2,2,3,5,7,13,17,37,89,3323,4861]),
    (80227050521683801,11,[2,2,2,3,5,5,7,17,61,137,3967,33893]),
    (81433533430131121,26,[2,2,2,2,3,3,3,3,5,7,7,31,41,101,109,18329]),
    (82626504764061961,11,[2,2,2,3,3,3,3,5,13,19,37,631,1949,2269]),
    (86577594720439201,26,[2,2,2,2,2,3,5,5,7,17,29,31,47,2017,3557]),
    (91450492318822801,11,[2,2,2,2,3,5,5,29,53,277,4099,43669]),
    (92638439795942041,17,[2,2,2,3,5,7,11,13,19,23,29,41,653,2273]),
    (94473699379000801,7,[2,2,2,2,2,3,5,5,139,1303,7933,27397]),
    (97481509679288281,11,[2,2,2,3,5,7,13,17,19,29,79,103,173,677]),
    (98337911994976681,7,[2,2,2,3,3,3,3,5,13,17,17,37,89,233,10529])]
  let known : List ℕ := [37,41,47,53,59,61,67,73,79,89,97,101,103,109,137,139,173,193,233,241,269,277,281,433,541,593,601,631,641,653,659,677,709,853,859,1109,1217,1303,1321,1409,1697,1949,1973,2017,2269,2273,2357,2957,3037,3061,3313,3323,3449,3557,3797,3967,4099,4409,4861,4937,6653,7933,9127,9739,9781,10529,12721,12829,13381,18329,23581,25121,27397,33893,43669]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet11 (union_prime primeSet12 primeSet15))) (union_prime (union_prime primeSet17 (union_prime primeSet18 primeSet19)) (union_prime primeSet2 (union_prime primeSet21 primeSet22)))) (union_prime (union_prime (union_prime primeSet25 (union_prime primeSet26 primeSet27)) (union_prime primeSet28 (union_prime primeSet3 primeSet30))) (union_prime (union_prime primeSet4 (union_prime primeSet5 primeSet6)) (union_prime primeSet7 (union_prime primeSet8 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet98 : ∀ r ∈ ([100408707336843361,101513659472104921,103285016374528561,104929092957108421,111134611024594081,111667875710671321,112657403618905081,133676618486509321,134808915106711081,146582080920071161,151119023317476241,155181101375194441,160454101043367601,160777937161671481,165253009528123921,167246906578034401,170949184172209561,175403466773102881,176617427081440441,182900984637645601,200137821227840641,209858185914216841,220543919255601241,221297973463382401] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (100408707336843361,41,[2,2,2,2,2,3,3,3,5,7,7,13,17,29,73,269,3769]),
    (101513659472104921,7,[2,2,2,3,5,29,61,6473,6961,10613]),
    (103285016374528561,14,[2,2,2,2,3,5,11,13,17,19,41,5521,41161]),
    (104929092957108421,10,[2,2,3,3,5,7,11,13,17,89,101,829,4597]),
    (111134611024594081,13,[2,2,2,2,2,3,5,7,11,17,17,23,37,47,59,4409]),
    (111667875710671321,7,[2,2,2,3,5,17,41,181,1087,1873,3623]),
    (112657403618905081,14,[2,2,2,3,5,13,37,37,419,3631,34673]),
    (133676618486509321,7,[2,2,2,3,5,379,6637,11369,38953]),
    (134808915106711081,13,[2,2,2,3,3,3,5,41,181,211,6997,11393]),
    (146582080920071161,53,[2,2,2,3,5,7,13,17,179,277,1069,14897]),
    (151119023317476241,28,[2,2,2,2,3,5,13,17,17,19,617,977,14633]),
    (155181101375194441,17,[2,2,2,3,5,7,13,281,373,11489,11801]),
    (160454101043367601,19,[2,2,2,2,3,5,5,7,17,61,137,3967,33893]),
    (160777937161671481,19,[2,2,2,3,3,3,3,3,5,7,7,17,313,5953,10657]),
    (165253009528123921,7,[2,2,2,2,3,3,3,3,5,13,19,37,631,1949,2269]),
    (167246906578034401,14,[2,2,2,2,2,3,3,5,5,13,37,157,167,1237,1489]),
    (170949184172209561,7,[2,2,2,3,5,13,31,41,107,113,293,24337]),
    (175403466773102881,17,[2,2,2,2,2,3,3,5,13,13,43,283,3917,15121]),
    (176617427081440441,22,[2,2,2,3,5,17,23,53,239,10861,27361]),
    (182900984637645601,11,[2,2,2,2,2,3,5,5,29,53,277,4099,43669]),
    (200137821227840641,7,[2,2,2,2,2,2,2,3,5,89,131,641,1109,12577]),
    (209858185914216841,59,[2,2,2,3,3,5,7,11,13,17,89,101,829,4597]),
    (220543919255601241,7,[2,2,2,3,5,13,17,379,859,2333,10949]),
    (221297973463382401,7,[2,2,2,2,2,2,2,3,3,5,5,13,17,29,31,137,197,1433])]
  let known : List ℕ := [37,41,43,47,53,59,61,73,89,101,107,113,131,137,157,167,179,181,197,211,239,269,277,281,283,293,313,373,379,419,617,631,641,829,859,977,1069,1087,1109,1237,1433,1489,1873,1949,2269,2333,3623,3631,3769,3917,3967,4099,4409,4597,5521,5953,6473,6637,6961,6997,10613,10657,10861,10949,11369,11393,11489,11801,12577,14633,14897,15121,24337,27361,33893,34673,38953,41161,43669]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet11 primeSet13))) (union_prime (union_prime primeSet14 (union_prime primeSet15 primeSet2)) (union_prime primeSet20 (union_prime primeSet21 primeSet22)))) (union_prime (union_prime (union_prime primeSet23 primeSet27) (union_prime primeSet28 (union_prime primeSet29 primeSet3))) (union_prime (union_prime primeSet30 (union_prime primeSet4 primeSet5)) (union_prime primeSet6 (union_prime primeSet7 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet99 : ∀ r ∈ ([224056299226156321,239982484417095841,254753855930025961,268367855694277561,282190746106632481,294239469167334241,304745839816834681,319942473785595961,326600118768528841,343651048499924401,348836149693687801,373000350436424521,377283125075718721,396655018844497141,421834212808017001,423730344569895481,428554976190912121,432512320615103041,437984025799929601,443970118837572241,444548920819091401,452242269835527121,465525624137790481,482169432786644881] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (224056299226156321,13,[2,2,2,2,2,3,5,7,7,11,17,761,1381,48473]),
    (239982484417095841,13,[2,2,2,2,2,3,5,7,41,47,107,5689,60889]),
    (254753855930025961,19,[2,2,2,3,5,61,73,5417,6679,13177]),
    (268367855694277561,11,[2,2,2,3,5,13,67,101,347,6121,11969]),
    (282190746106632481,7,[2,2,2,2,2,3,5,13,571,641,2741,45077]),
    (294239469167334241,13,[2,2,2,2,2,3,5,11,17,293,577,1259,15401]),
    (304745839816834681,21,[2,2,2,3,5,11,37,127,1021,4657,10333]),
    (319942473785595961,21,[2,2,2,3,5,13,79,179,293,2357,21001]),
    (326600118768528841,21,[2,2,2,3,5,23,103,2843,9281,43541]),
    (343651048499924401,14,[2,2,2,2,3,5,5,59,61,337,4799,49201]),
    (348836149693687801,11,[2,2,2,3,5,5,17,17,29,389,4817,37021]),
    (373000350436424521,7,[2,2,2,3,5,17,29,31,79,613,1429,2939]),
    (377283125075718721,11,[2,2,2,2,2,2,3,5,307,4337,14737,20029]),
    (396655018844497141,18,[2,2,3,5,7,13,13,19,61,241,467,42841]),
    (421834212808017001,7,[2,2,2,3,5,5,5,17,17,5051,7577,12713]),
    (423730344569895481,7,[2,2,2,3,5,13,17,37,41,73,389,421,881]),
    (428554976190912121,13,[2,2,2,3,5,11,181,461,617,829,7607]),
    (432512320615103041,14,[2,2,2,2,2,2,3,5,13,17,23,953,3089,30109]),
    (437984025799929601,7,[2,2,2,2,2,2,2,2,3,5,5,37,101,239,5009,5099]),
    (443970118837572241,13,[2,2,2,2,3,5,1279,4649,15349,20269]),
    (444548920819091401,17,[2,2,2,3,3,5,5,13,853,1181,3697,5101]),
    (452242269835527121,7,[2,2,2,2,3,5,17,29,257,461,907,35569]),
    (465525624137790481,7,[2,2,2,2,3,5,11,17,31,167,353,373,15217]),
    (482169432786644881,13,[2,2,2,2,3,3,5,29,197,1741,3917,17189])]
  let known : List ℕ := [37,41,47,59,61,67,73,79,101,103,107,127,167,179,181,197,239,241,257,293,307,337,347,353,373,389,421,461,467,571,577,613,617,641,761,829,853,881,907,953,1021,1181,1259,1279,1381,1429,1741,2357,2741,2843,2939,3089,3697,3917,4337,4649,4657,4799,4817,5009,5051,5099,5101,5417,5689,6121,6679,7577,7607,9281,10333,11969,12713,13177,14737,15217,15349,15401,17189,20029,20269,21001,30109,35569,37021,42841,43541,45077,48473,49201,60889]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet11 (union_prime primeSet12 primeSet13))) (union_prime (union_prime primeSet14 (union_prime primeSet15 primeSet16)) (union_prime (union_prime primeSet18 primeSet19) (union_prime primeSet2 primeSet21)))) (union_prime (union_prime (union_prime primeSet22 (union_prime primeSet23 primeSet24)) (union_prime (union_prime primeSet25 primeSet26) (union_prime primeSet28 primeSet29))) (union_prime (union_prime primeSet3 (union_prime primeSet30 primeSet31)) (union_prime (union_prime primeSet4 primeSet5) (union_prime primeSet7 primeSet8))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet100 : ∀ r ∈ ([515108319223483081,528428976778884481,553928908236483001,559963422105626761,573020410293713761,595624313867035081,622204620437069881,648654806151495001,680595202188510601,697487607821247361,742880020008434881,743390824495653361,783520598654727961,793310037688994281,796892476916372761,835245038620154401,840461374536697201,846077378897011561,869972517192298561,895936450500113881,900057496263508441,902418753149861641,927091386952903801,993947638045307401] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (515108319223483081,7,[2,2,2,3,3,3,5,17,29,59,509,937,34381]),
    (528428976778884481,21,[2,2,2,2,2,2,2,3,5,13,17,23,41,167,2153,3673]),
    (553928908236483001,11,[2,2,2,3,5,5,5,13,37,5407,8111,8753]),
    (559963422105626761,14,[2,2,2,3,5,13,73,233,2393,2711,3253]),
    (573020410293713761,13,[2,2,2,2,2,3,5,7,19,41,409,9629,55589]),
    (595624313867035081,7,[2,2,2,3,5,41,101,2753,16519,26357]),
    (622204620437069881,34,[2,2,2,3,5,7,331,401,997,1973,2837]),
    (648654806151495001,14,[2,2,2,3,3,3,5,5,5,5,11,13,17,59,2957,11329]),
    (680595202188510601,14,[2,2,2,3,5,5,17,37,5693,8539,37097]),
    (697487607821247361,7,[2,2,2,2,2,2,2,3,5,13,37,41,53,113,179,17183]),
    (742880020008434881,7,[2,2,2,2,2,2,3,5,11,13,13,13,23,23,109,509,1091]),
    (743390824495653361,14,[2,2,2,2,3,3,5,13,17,79,97,20549,29669]),
    (783520598654727961,19,[2,2,2,3,5,13,17,29,53,61,5897,53437]),
    (793310037688994281,59,[2,2,2,3,5,7,13,13,19,61,241,467,42841]),
    (796892476916372761,31,[2,2,2,3,3,3,5,7,11,17,19,47,16529,38189]),
    (835245038620154401,13,[2,2,2,2,2,3,5,5,7,17,107,719,5801,6553]),
    (840461374536697201,31,[2,2,2,2,3,5,5,7,17,37,41,353,643,17093]),
    (846077378897011561,7,[2,2,2,3,5,13,13,71,101,127,6011,7621]),
    (869972517192298561,11,[2,2,2,2,2,2,3,5,227,6053,14897,44273]),
    (895936450500113881,14,[2,2,2,3,5,11,13,37,397,701,1663,3049]),
    (900057496263508441,7,[2,2,2,3,3,5,11,13,37,6277,8221,9157]),
    (902418753149861641,19,[2,2,2,3,5,7,7,11,17,41,53,101,149,25097]),
    (927091386952903801,11,[2,2,2,3,3,5,5,41,89,277,18451,27617]),
    (993947638045307401,53,[2,2,2,3,3,5,5,7,13,17,37,73,149,751,1181])]
  let known : List ℕ := [37,41,47,53,59,61,71,73,79,89,97,101,107,109,113,127,149,167,179,227,233,241,277,331,353,397,401,409,467,509,643,701,719,751,937,997,1091,1181,1663,1973,2153,2393,2711,2753,2837,2957,3049,3253,3673,5407,5693,5801,5897,6011,6053,6277,6553,7621,8111,8221,8539,8753,9157,9629,11329,14897,16519,16529,17093,17183,18451,20549,25097,26357,27617,29669,34381,37097,38189,42841,44273,53437,55589]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet13 primeSet14) (union_prime primeSet15 primeSet16))) (union_prime (union_prime primeSet17 (union_prime primeSet18 primeSet19)) (union_prime (union_prime primeSet2 primeSet20) (union_prime primeSet23 primeSet24)))) (union_prime (union_prime (union_prime primeSet25 (union_prime primeSet26 primeSet27)) (union_prime (union_prime primeSet28 primeSet29) (union_prime primeSet3 primeSet30))) (union_prime (union_prime primeSet31 (union_prime primeSet4 primeSet5)) (union_prime (union_prime primeSet6 primeSet7) (union_prime primeSet8 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet101 : ∀ r ∈ ([1037857011827177401,1132123763269352881,1239403956015843841,1244409240874139761,1253456939407694881,1257999245430512521,1265089579164654361] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (1037857011827177401,7,[2,2,2,3,5,5,17,41,3163,18979,41341]),
    (1132123763269352881,14,[2,2,2,2,3,3,5,13,257,373,431,433,6761]),
    (1239403956015843841,7,[2,2,2,2,2,2,2,2,2,3,5,17,31,41,389,401,47881]),
    (1244409240874139761,17,[2,2,2,2,3,5,7,331,401,997,1973,2837]),
    (1253456939407694881,13,[2,2,2,2,2,3,5,23,113,173,601,829,11657]),
    (1257999245430512521,21,[2,2,2,3,5,13,17,149,3319,4817,19913]),
    (1265089579164654361,7,[2,2,2,3,5,13,13,17,17,23,59,61,173,15073])]
  let known : List ℕ := [41,59,61,113,149,173,257,331,373,389,401,431,433,601,829,997,1973,2837,3163,3319,4817,6761,11657,15073,18979,19913,41341,47881]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet12)) (union_prime (union_prime primeSet15 primeSet2) (union_prime primeSet20 primeSet23))) (union_prime (union_prime primeSet25 (union_prime primeSet29 primeSet3)) (union_prime (union_prime primeSet30 primeSet6) (union_prime primeSet8 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet102 : ∀ r ∈ ([152003,326219,438223,479813,539993,564233,581597,671753,728969,915703,1180877,1433527,1723769,1756793,2068349,2225969,2276089,2349209,2361497,2423789,2590249,2905237,2991733,3061673] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (152003,2,[2,76001]),
    (326219,2,[2,163109]),
    (438223,3,[2,3,73037]),
    (479813,2,[2,2,119953]),
    (539993,3,[2,2,2,67499]),
    (564233,3,[2,2,2,70529]),
    (581597,2,[2,2,145399]),
    (671753,3,[2,2,2,83969]),
    (728969,3,[2,2,2,91121]),
    (915703,5,[2,3,152617]),
    (1180877,2,[2,2,295219]),
    (1433527,5,[2,3,238921]),
    (1723769,3,[2,2,2,215471]),
    (1756793,3,[2,2,2,219599]),
    (2068349,2,[2,2,517087]),
    (2225969,3,[2,2,2,2,139123]),
    (2276089,11,[2,2,2,3,94837]),
    (2349209,3,[2,2,2,293651]),
    (2361497,3,[2,2,2,295187]),
    (2423789,2,[2,2,605947]),
    (2590249,11,[2,2,2,3,107927]),
    (2905237,5,[2,2,3,3,80701]),
    (2991733,2,[2,2,3,249311]),
    (3061673,3,[2,2,2,382709])]
  let known : List ℕ := [67499,70529,73037,76001,80701,83969,91121,94837,107927,119953,139123,145399,152617,163109,215471,219599,238921,249311,293651,295187,295219,382709,517087,605947]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet32 (union_prime primeSet33 primeSet34)) (union_prime primeSet35 (union_prime primeSet36 primeSet37))) (union_prime (union_prime primeSet38 (union_prime primeSet40 primeSet41)) (union_prime (union_prime primeSet42 primeSet44) (union_prime primeSet46 primeSet47)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet103 : ∀ r ∈ ([3113633,3236413,3415337,3445529,3632267,4581497,4736653,5336993,5505337,6128113,6272191,6531319,6665669,6975329,7233049,7317511,7444897,7485497,7640933,8435929,8596807,8773577,9143633,9569969] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (3113633,3,[2,2,2,2,2,97301]),
    (3236413,2,[2,2,3,269701]),
    (3415337,3,[2,2,2,426917]),
    (3445529,3,[2,2,2,430691]),
    (3632267,2,[2,11,165103]),
    (4581497,3,[2,2,2,572687]),
    (4736653,2,[2,2,3,394721]),
    (5336993,3,[2,2,2,2,2,166781]),
    (5505337,5,[2,2,2,3,3,76463]),
    (6128113,5,[2,2,2,2,3,127669]),
    (6272191,3,[2,3,3,5,69691]),
    (6531319,3,[2,3,3,362851]),
    (6665669,2,[2,2,1666417]),
    (6975329,3,[2,2,2,2,2,217979]),
    (7233049,7,[2,2,2,3,3,100459]),
    (7317511,3,[2,3,5,243917]),
    (7444897,5,[2,2,2,2,2,3,77551]),
    (7485497,3,[2,2,2,935687]),
    (7640933,2,[2,2,13,146941]),
    (8435929,7,[2,2,2,3,351497]),
    (8596807,47,[2,3,1432801]),
    (8773577,3,[2,2,2,7,156671]),
    (9143633,3,[2,2,2,2,571477]),
    (9569969,3,[2,2,2,2,598123])]
  let known : List ℕ := [69691,76463,77551,97301,100459,127669,146941,156671,165103,166781,217979,243917,269701,351497,362851,394721,426917,430691,571477,572687,598123,935687,1432801,1666417]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet32 (union_prime primeSet33 primeSet35)) (union_prime (union_prime primeSet37 primeSet38) (union_prime primeSet40 primeSet41))) (union_prime (union_prime (union_prime primeSet42 primeSet43) (union_prime primeSet44 primeSet46)) (union_prime (union_prime primeSet47 primeSet49) (union_prime primeSet51 primeSet52)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet104 : ∀ r ∈ ([10201817,10370897,10753313,10773409,10826273,10897673,11382353,12100729,12293053,12544381,13963673,14257337,15404353,18104089,18994169,19006409,20045321,20571977,23393179,23660809,25957241,31454201,32255753,32300249] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (10201817,3,[2,2,2,1275227]),
    (10370897,3,[2,2,2,2,648181]),
    (10753313,3,[2,2,2,2,2,336041]),
    (10773409,7,[2,2,2,2,2,3,112223]),
    (10826273,3,[2,2,2,2,2,338321]),
    (10897673,3,[2,2,2,1362209]),
    (11382353,3,[2,2,2,2,711397]),
    (12100729,23,[2,2,2,3,504197]),
    (12293053,2,[2,2,3,1024421]),
    (12544381,2,[2,2,3,3,5,69691]),
    (13963673,3,[2,2,2,1745459]),
    (14257337,3,[2,2,2,1782167]),
    (15404353,5,[2,2,2,2,2,2,3,80231]),
    (18104089,7,[2,2,2,3,754337]),
    (18994169,3,[2,2,2,17,139663]),
    (19006409,3,[2,2,2,17,139753]),
    (20045321,3,[2,2,2,5,501133]),
    (20571977,3,[2,2,2,2571497]),
    (23393179,2,[2,3,3,3,433207]),
    (23660809,11,[2,2,2,3,985867]),
    (25957241,3,[2,2,2,5,648931]),
    (31454201,6,[2,2,2,5,5,157271]),
    (32255753,3,[2,2,2,23,175303]),
    (32300249,3,[2,2,2,4037531])]
  let known : List ℕ := [69691,80231,112223,139663,139753,157271,175303,336041,338321,433207,501133,504197,648181,648931,711397,754337,985867,1024421,1275227,1362209,1745459,1782167,2571497,4037531]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet32 primeSet33) (union_prime primeSet36 primeSet37)) (union_prime (union_prime primeSet38 primeSet39) (union_prime primeSet43 primeSet45))) (union_prime (union_prime (union_prime primeSet46 primeSet47) (union_prime primeSet48 primeSet49)) (union_prime (union_prime primeSet50 primeSet51) (union_prime primeSet53 (union_prime primeSet55 primeSet56))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet105 : ∀ r ∈ ([32383433,36208177,36452201,36924497,43182241,43751993,45675293,45857129,46622659,48307279,49522073,57140129,57182929,79490729,81570677,92189203,95182673,98025703,138520433,142773929,145445921,190676137,202913033,208211777] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (32383433,3,[2,2,2,4047929]),
    (36208177,5,[2,2,2,2,3,754337]),
    (36452201,3,[2,2,2,5,5,182261]),
    (36924497,3,[2,2,2,2,7,329683]),
    (43182241,17,[2,2,2,2,2,3,5,89963]),
    (43751993,3,[2,2,2,5468999]),
    (45675293,2,[2,2,13,13,67567]),
    (45857129,3,[2,2,2,5732141]),
    (46622659,2,[2,3,41,189523]),
    (48307279,3,[2,3,8051213]),
    (49522073,3,[2,2,2,6190259]),
    (57140129,3,[2,2,2,2,2,17,105037]),
    (57182929,14,[2,2,2,2,3,11,108301]),
    (79490729,3,[2,2,2,107,92863]),
    (81570677,2,[2,2,11,1853879]),
    (92189203,2,[2,3,7,29,75689]),
    (95182673,3,[2,2,2,2,13,457609]),
    (98025703,3,[2,3,16337617]),
    (138520433,3,[2,2,2,2,71,121937]),
    (142773929,3,[2,2,2,11,1622431]),
    (145445921,7,[2,2,2,2,2,5,909037]),
    (190676137,5,[2,2,2,3,7,1134977]),
    (202913033,3,[2,2,2,7,37,97931]),
    (208211777,3,[2,2,2,2,2,2,41,79349])]
  let known : List ℕ := [37,41,71,107,67567,75689,79349,89963,92863,97931,105037,108301,121937,182261,189523,329683,457609,754337,909037,1134977,1622431,1853879,4047929,5468999,5732141,6190259,8051213,16337617]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet32) (union_prime primeSet33 primeSet34)) (union_prime (union_prime primeSet35 primeSet36) (union_prime primeSet39 (union_prime primeSet43 primeSet45)))) (union_prime (union_prime (union_prime primeSet48 primeSet49) (union_prime primeSet50 (union_prime primeSet52 primeSet53))) (union_prime (union_prime primeSet56 primeSet58) (union_prime primeSet59 (union_prime primeSet60 primeSet64))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet106 : ∀ r ∈ ([233017951,240763489,242380729,243463813,275962601,280125697,313795561,320583353,334148929,489062017,490738279,556308953,708870553,732659773,1032084553,1225775533,1556809297,2255964673,2966207353,3972280723,4565289721,4687686217,9517977137,10484739347] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (233017951,3,[2,3,5,5,11,141223]),
    (240763489,13,[2,2,2,2,2,3,7,358279]),
    (242380729,7,[2,2,2,3,3,3,1122133]),
    (243463813,2,[2,2,3,20288651]),
    (275962601,3,[2,2,2,5,5,1379813]),
    (280125697,7,[2,2,2,2,2,2,2,2,3,364747]),
    (313795561,17,[2,2,2,3,5,13,201151]),
    (320583353,3,[2,2,2,19,2109101]),
    (334148929,23,[2,2,2,2,2,2,3,1740359]),
    (489062017,10,[2,2,2,2,2,2,2,3,3,3,141511]),
    (490738279,3,[2,3,81789713]),
    (556308953,3,[2,2,2,17,4090507]),
    (708870553,7,[2,2,2,3,13,31,73291]),
    (732659773,5,[2,2,3,13,4696537]),
    (1032084553,5,[2,2,2,3,17,2529619]),
    (1225775533,2,[2,2,3,179,570659]),
    (1556809297,5,[2,2,2,2,3,7,4633361]),
    (2255964673,10,[2,2,2,2,2,2,2,2,2,3,13,112979]),
    (2966207353,5,[2,2,2,3,123591973]),
    (3972280723,2,[2,3,662046787]),
    (4565289721,7,[2,2,2,3,5,38044081]),
    (4687686217,5,[2,2,2,3,3,3,17,1276603]),
    (9517977137,3,[2,2,2,2,17,71,492853]),
    (10484739347,2,[2,19751,265423])]
  let known : List ℕ := [71,179,19751,73291,112979,141223,141511,201151,265423,358279,364747,492853,570659,1122133,1276603,1379813,1740359,2109101,2529619,4090507,4633361,4696537,20288651,38044081,81789713,123591973,662046787]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet25) (union_prime primeSet32 (union_prime primeSet36 primeSet37))) (union_prime (union_prime primeSet40 primeSet42) (union_prime primeSet43 (union_prime primeSet45 primeSet46)))) (union_prime (union_prime (union_prime primeSet50 primeSet51) (union_prime primeSet52 (union_prime primeSet54 primeSet57))) (union_prime (union_prime primeSet66 primeSet69) (union_prime primeSet74 (union_prime primeSet76 primeSet88))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet107 : ∀ r ∈ ([11189091601,12415312153,20344956913,25207143961,25953985483,50775748537,52810454017,57187530481,75127198513,79522749457,80136095713,163685926681,174384003757,186845980513,667745238817,918674358577,1979347596097,2461712981713,3537144835201,5255340560593,15787752597781,17478535155721,18053260535833,20393491097569] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (11189091601,11,[2,2,2,2,3,3,3,5,5,1036027]),
    (12415312153,7,[2,2,2,3,3,3,57478297]),
    (20344956913,10,[2,2,2,2,3,3,7,23,877543]),
    (25207143961,7,[2,2,2,3,5,223,941971]),
    (25953985483,3,[2,3,1789,2417923]),
    (50775748537,5,[2,2,2,3,37,857,66721]),
    (52810454017,5,[2,2,2,2,2,2,2,2,2,2,3,3,37,154873]),
    (57187530481,46,[2,2,2,2,3,5,173,1377349]),
    (75127198513,5,[2,2,2,2,3,1565149969]),
    (79522749457,5,[2,2,2,2,3,173,9576439]),
    (80136095713,15,[2,2,2,2,2,3,19,43934263]),
    (163685926681,17,[2,2,2,3,5,599,2277211]),
    (174384003757,2,[2,2,3,2887,5033599]),
    (186845980513,7,[2,2,2,2,2,3,1946312297]),
    (667745238817,7,[2,2,2,2,2,3,3,67,34605371]),
    (918674358577,5,[2,2,2,2,3,13,1472234549]),
    (1979347596097,5,[2,2,2,2,2,2,3,13,379,2092369]),
    (2461712981713,5,[2,2,2,2,3,109,461,1020631]),
    (3537144835201,19,[2,2,2,2,2,2,2,3,3,5,5,317,387437]),
    (5255340560593,10,[2,2,2,2,3,383,285864913]),
    (15787752597781,6,[2,2,3,5,47,1409,3973381]),
    (17478535155721,7,[2,2,2,3,5,167,872182393]),
    (18053260535833,5,[2,2,2,3,109,457,15100861]),
    (20393491097569,11,[2,2,2,2,2,3,81077,2620129])]
  let known : List ℕ := [37,47,67,109,167,173,223,317,379,383,457,461,599,857,1409,1789,2887,66721,81077,154873,387437,877543,941971,1020631,1036027,1377349,2092369,2277211,2417923,2620129,3973381,5033599,9576439,15100861,34605371,43934263,57478297,285864913,872182393,1472234549,1565149969,1946312297]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet2)) (union_prime primeSet3 (union_prime primeSet32 primeSet33))) (union_prime (union_prime primeSet38 (union_prime primeSet4 primeSet44)) (union_prime (union_prime primeSet48 primeSet49) (union_prime primeSet5 primeSet50)))) (union_prime (union_prime (union_prime primeSet51 (union_prime primeSet53 primeSet54)) (union_prime (union_prime primeSet55 primeSet56) (union_prime primeSet58 primeSet61))) (union_prime (union_prime primeSet64 (union_prime primeSet68 primeSet70)) (union_prime (union_prime primeSet71 primeSet8) (union_prime primeSet82 primeSet90))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet108 : ∀ r ∈ ([20482545166513,31575505195561,32207447120161,33313928494351,33684378826801,36699563097121,40446026994001,40786982195137,41756356141921,49326528224101,51841459657681,53021116988881,56265351793201,59224208663401,61913992548481,67368757653601,67844579873881,71411395910401,96636479113981,98653056448201,106580598600841,117702121433161,118424957312521,123827985096961] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (20482545166513,10,[2,2,2,2,3,11,13,337,8854759]),
    (31575505195561,7,[2,2,2,3,5,47,1409,3973381]),
    (32207447120161,7,[2,2,2,2,2,3,5,13,59,109,802589]),
    (33313928494351,3,[2,3,5,5,7,6911,4590877]),
    (33684378826801,11,[2,2,2,2,3,5,5,13,71,131,232153]),
    (36699563097121,13,[2,2,2,2,2,3,5,7,11,19,61,856733]),
    (40446026994001,7,[2,2,2,2,3,5,5,5,29,1499,155069]),
    (40786982195137,7,[2,2,2,2,2,2,3,81077,2620129]),
    (41756356141921,17,[2,2,2,2,2,3,3,3,5,7,1511,913853]),
    (49326528224101,6,[2,2,3,5,5,557,743,397297]),
    (51841459657681,13,[2,2,2,2,3,5,7,11,19,29,5091241]),
    (53021116988881,7,[2,2,2,2,3,5,17,107,401,302873]),
    (56265351793201,7,[2,2,2,2,3,3,5,5,11,37,181,212161]),
    (59224208663401,29,[2,2,2,3,5,5,11,17,37,97,147073]),
    (61913992548481,11,[2,2,2,2,2,2,2,3,5,31,661,1573709]),
    (67368757653601,17,[2,2,2,2,2,3,5,5,13,71,131,232153]),
    (67844579873881,7,[2,2,2,3,5,17,569,853,68521]),
    (71411395910401,11,[2,2,2,2,2,2,2,2,3,3,3,5,5,7,13,19,239017]),
    (96636479113981,2,[2,2,3,3,5,13,293,659,213881]),
    (98653056448201,13,[2,2,2,3,5,5,557,743,397297]),
    (106580598600841,19,[2,2,2,3,5,7,7,13,17,191,429413]),
    (117702121433161,7,[2,2,2,3,5,11,89,653,1534289]),
    (118424957312521,7,[2,2,2,3,3,5,17,37,53,109,90529]),
    (123827985096961,7,[2,2,2,2,2,2,2,2,3,5,31,661,1573709])]
  let known : List ℕ := [37,47,53,59,61,71,89,97,107,109,131,181,191,293,337,401,557,569,653,659,661,743,853,1409,1499,1511,6911,68521,81077,90529,147073,155069,212161,213881,232153,239017,302873,397297,429413,802589,856733,913853,1534289,1573709,2620129,3973381,4590877,5091241,8854759]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet15 (union_prime primeSet2 primeSet3))) (union_prime (union_prime primeSet32 (union_prime primeSet33 primeSet34)) (union_prime primeSet38 (union_prime primeSet4 primeSet40)))) (union_prime (union_prime (union_prime primeSet41 primeSet43) (union_prime primeSet44 (union_prime primeSet48 primeSet49))) (union_prime (union_prime primeSet52 (union_prime primeSet55 primeSet56)) (union_prime primeSet57 (union_prime primeSet58 primeSet60))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet109 : ∀ r ∈ ([126597797359321,148736558606641,152204644617121,193272958227961,195541310802241,197306112896401,209255246392921,224457387568441,248373928220641,265642053129601,273092166775501,362497225684921,386545916455921,393631546143841,397210669600681,413952411818221,447957552824641,476384075924401,521531600863561,531886105050721,546184333551001,562320950066881,622047151150921,652765083979321] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (126597797359321,11,[2,2,2,3,5,7,19,997,7956061]),
    (148736558606641,13,[2,2,2,2,3,5,31,67,173,1724741]),
    (152204644617121,7,[2,2,2,2,2,3,3,5,29,2089,1744733]),
    (193272958227961,22,[2,2,2,3,3,5,13,293,659,213881]),
    (195541310802241,11,[2,2,2,2,2,2,3,3,5,13,19,139,1977581]),
    (197306112896401,7,[2,2,2,2,3,5,5,557,743,397297]),
    (209255246392921,41,[2,2,2,3,5,7,13,17,19,29,2045753]),
    (224457387568441,14,[2,2,2,3,5,13,17,59,1151,124633]),
    (248373928220641,7,[2,2,2,2,2,3,5,59,787,11143921]),
    (265642053129601,17,[2,2,2,2,2,2,2,3,5,5,7,7,7,7,11524801]),
    (273092166775501,6,[2,2,3,5,5,5,23,41,479,403061]),
    (362497225684921,13,[2,2,2,3,5,17,173,1297,791933]),
    (386545916455921,7,[2,2,2,2,3,3,5,13,293,659,213881]),
    (393631546143841,13,[2,2,2,2,2,3,5,37,331,883,75833]),
    (397210669600681,14,[2,2,2,3,3,5,13,13,59,1327,83389]),
    (413952411818221,6,[2,2,3,5,11,17,29,1063,1196813]),
    (447957552824641,7,[2,2,2,2,2,2,3,3,5,19,547,14965921]),
    (476384075924401,11,[2,2,2,2,3,3,5,5,7,59,367,873049]),
    (521531600863561,11,[2,2,2,3,5,7,7,29,947,3229649]),
    (531886105050721,23,[2,2,2,2,2,3,5,7,17,571,16307761]),
    (546184333551001,13,[2,2,2,3,5,5,5,23,41,479,403061]),
    (562320950066881,7,[2,2,2,2,2,2,3,5,137,181,193,122393]),
    (622047151150921,13,[2,2,2,3,3,3,5,11,97,2969,181813]),
    (652765083979321,7,[2,2,2,3,3,5,13,167,601,1389697])]
  let known : List ℕ := [37,41,59,67,97,137,139,167,173,181,193,293,331,367,479,547,557,571,601,659,743,787,883,947,997,1063,1151,1297,1327,2089,2969,75833,83389,122393,124633,181813,213881,397297,403061,791933,873049,1196813,1389697,1724741,1744733,1977581,2045753,3229649,7956061,11143921,11524801,14965921,16307761]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet2 (union_prime primeSet3 primeSet33))) (union_prime (union_prime primeSet36 (union_prime primeSet37 primeSet39)) (union_prime primeSet4 (union_prime primeSet40 primeSet44)))) (union_prime (union_prime (union_prime primeSet48 primeSet50) (union_prime primeSet51 (union_prime primeSet52 primeSet53))) (union_prime (union_prime primeSet56 (union_prime primeSet6 primeSet60)) (union_prime primeSet62 (union_prime primeSet64 primeSet8))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet110 : ∀ r ∈ ([682807963943041,713463658058341,738340259307601,744073986231721,827904823636441,897693909133141,931027281654751,952768151848801,959708914083961,1012980702041881,1064673544616401,1113125340975961,1137962179404601,1201186147014001,1426927316116681,1427640064231501,1513153965674161,1795387818266281,1810277568880201,1872678935025121,2102813713977241,2176886656315321,2337663371801161,2434108483333441] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (682807963943041,7,[2,2,2,2,2,2,2,3,5,13,19,1013,1421317]),
    (713463658058341,13,[2,2,3,3,5,7,17,29,43,61,437881]),
    (738340259307601,7,[2,2,2,2,3,5,5,31,1033,19213801]),
    (744073986231721,7,[2,2,2,3,3,3,5,23,61,1553,316201]),
    (827904823636441,26,[2,2,2,3,5,11,17,29,1063,1196813]),
    (897693909133141,17,[2,2,3,3,5,7,7,43,79,29961541]),
    (931027281654751,6,[2,3,5,5,5,7,89,7307,272693]),
    (952768151848801,11,[2,2,2,2,2,3,3,5,5,7,59,367,873049]),
    (959708914083961,7,[2,2,2,3,5,331,1103,21905581]),
    (1012980702041881,7,[2,2,2,3,5,11,13,43,61,89,252869]),
    (1064673544616401,7,[2,2,2,2,3,5,5,43,79,283,922897]),
    (1113125340975961,7,[2,2,2,3,5,13,17,101,229,1814737]),
    (1137962179404601,7,[2,2,2,3,5,5,11,157,1151,954133]),
    (1201186147014001,13,[2,2,2,2,3,3,5,5,5,7,29,389,845069]),
    (1426927316116681,13,[2,2,2,3,3,5,7,17,29,43,61,437881]),
    (1427640064231501,10,[2,2,3,3,3,5,5,5,7,23,41,53,302273]),
    (1513153965674161,11,[2,2,2,2,3,3,5,103,3709,5501189]),
    (1795387818266281,34,[2,2,2,3,3,5,7,7,43,79,29961541]),
    (1810277568880201,13,[2,2,2,3,3,5,5,7,277,431,1203421]),
    (1872678935025121,13,[2,2,2,2,2,3,5,163,3911,6119933]),
    (2102813713977241,7,[2,2,2,3,5,11,61,4027,6485081]),
    (2176886656315321,17,[2,2,2,3,5,31,131,677,6598313]),
    (2337663371801161,21,[2,2,2,3,5,13,53,827,34188181]),
    (2434108483333441,13,[2,2,2,2,2,2,3,3,5,29,4177,6977261])]
  let known : List ℕ := [41,43,53,59,61,79,89,101,103,131,157,163,229,277,283,331,367,389,431,677,827,1013,1033,1063,1103,1151,1553,3709,3911,4027,4177,7307,252869,272693,302273,316201,437881,845069,873049,922897,954133,1196813,1203421,1421317,1814737,5501189,6119933,6485081,6598313,6977261,19213801,21905581,29961541,34188181]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet11 primeSet16))) (union_prime (union_prime primeSet2 (union_prime primeSet3 primeSet41)) (union_prime primeSet42 (union_prime primeSet43 primeSet45)))) (union_prime (union_prime (union_prime primeSet48 (union_prime primeSet49 primeSet5)) (union_prime primeSet50 (union_prime primeSet51 primeSet53))) (union_prime (union_prime primeSet58 (union_prime primeSet59 primeSet60)) (union_prime primeSet65 (union_prime primeSet66 primeSet68))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet111 : ∀ r ∈ ([2562458169483721,2855280128463001,3024456724303561,3051986019891121,3290486292180361,3540100393778521,3624199422112921,3712986807489961,3757987324633921,4057120416902281,4464920976830641,4847769586916521,5184499405707481,5283850199030521,5722108692783601,6580972584360721,7154229253842481,7636958436180361,7859170618275241,8114917417192081,8584929550524241,8754160071371041,9156656377851361,9782917510664521] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (2562458169483721,13,[2,2,2,3,3,5,47,97,4231,369013]),
    (2855280128463001,17,[2,2,2,3,3,3,5,5,5,7,23,41,53,302273]),
    (3024456724303561,19,[2,2,2,3,3,5,7,7,13,17,4409,175961]),
    (3051986019891121,7,[2,2,2,2,3,3,5,13,17,433,491,90217]),
    (3290486292180361,11,[2,2,2,3,3,5,7,13,17,103,57362761]),
    (3540100393778521,14,[2,2,2,3,5,11,13,139,2293,647261]),
    (3624199422112921,26,[2,2,2,3,5,7,17,659,769,500809]),
    (3712986807489961,29,[2,2,2,3,5,7,11,13,17,61,211,141269]),
    (3757987324633921,17,[2,2,2,2,2,2,3,5,7,7,19,89,97,487049]),
    (4057120416902281,31,[2,2,2,3,5,7,13,73,113,601,74941]),
    (4464920976830641,11,[2,2,2,2,3,3,3,3,3,5,4861,47248921]),
    (4847769586916521,14,[2,2,2,3,5,11,11,41,827,9846593]),
    (5184499405707481,13,[2,2,2,3,5,29,29,89,1009,572069]),
    (5283850199030521,17,[2,2,2,3,5,13,13,37,137,51399661]),
    (5722108692783601,11,[2,2,2,2,3,5,5,13,431,5171,164581]),
    (6580972584360721,22,[2,2,2,2,3,3,5,7,13,17,103,57362761]),
    (7154229253842481,7,[2,2,2,2,3,5,1367,1823,11961797]),
    (7636958436180361,11,[2,2,2,3,5,7,17,109,397,12358769]),
    (7859170618275241,21,[2,2,2,3,3,5,11,137,311,509,91513]),
    (8114917417192081,14,[2,2,2,2,3,3,3,5,11,17,19,83,12739637]),
    (8584929550524241,7,[2,2,2,2,3,3,3,5,53,59,89,97,147229]),
    (8754160071371041,7,[2,2,2,2,2,3,3,3,3,5,71,719,13231901]),
    (9156656377851361,13,[2,2,2,2,2,3,5,7,277,727,13532669]),
    (9782917510664521,7,[2,2,2,3,3,3,3,5,73,101,2957,138493])]
  let known : List ℕ := [37,41,47,53,59,61,71,73,83,89,97,101,103,109,113,137,139,211,277,311,397,431,433,491,509,601,659,719,727,769,827,1009,1367,1823,2293,2957,4231,4409,4861,5171,74941,90217,91513,138493,141269,147229,164581,175961,302273,369013,487049,500809,572069,647261,9846593,11961797,12358769,12739637,13231901,13532669,47248921,51399661,57362761]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet12 (union_prime primeSet2 primeSet3))) (union_prime (union_prime primeSet32 (union_prime primeSet34 primeSet37)) (union_prime primeSet38 (union_prime primeSet39 primeSet4)))) (union_prime (union_prime (union_prime primeSet42 (union_prime primeSet43 primeSet45)) (union_prime primeSet46 (union_prime primeSet47 primeSet5))) (union_prime (union_prime primeSet6 (union_prime primeSet61 primeSet62)) (union_prime primeSet63 (union_prime primeSet71 primeSet8))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet112 : ∀ r ∈ ([9796158916449361,10496464624609081,10533217505414761,10892614469218201,11552644640993041,12360089452881721,12478802442808561,12815750282165641,12840076280289481,13019526703515841,13588840123163581,14023013533204681,15962679596001361,16455512622854761,16494642902380921,18159973122754081,18177678292969021,18520450627348321,18997055008508221,19005747554653081,21066435010829521,23075459387433601,23685980859359041,23879229634296961] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (9796158916449361,23,[2,2,2,2,3,5,7,13,13,17,29,69986281]),
    (10496464624609081,14,[2,2,2,3,5,13,17,59,463,14488937]),
    (10533217505414761,23,[2,2,2,3,3,5,13,17,19,29,199,1207429]),
    (10892614469218201,7,[2,2,2,3,3,3,3,3,5,5,709,3037,104089]),
    (11552644640993041,35,[2,2,2,2,3,3,5,13,17,23,67,137,343901]),
    (12360089452881721,7,[2,2,2,3,5,11,19,6269,78613261]),
    (12478802442808561,11,[2,2,2,2,3,5,29,419,1571,2723789]),
    (12815750282165641,14,[2,2,2,3,3,5,19,37,3163,16009841]),
    (12840076280289481,14,[2,2,2,3,5,211,421,6329,190321]),
    (13019526703515841,14,[2,2,2,2,2,2,3,5,17,29,73,397,949213]),
    (13588840123163581,6,[2,2,3,5,11,347,509,116571181]),
    (14023013533204681,21,[2,2,2,3,3,5,17,647,719,4925573]),
    (15962679596001361,14,[2,2,2,2,3,5,41,163,557,17867669]),
    (16455512622854761,34,[2,2,2,3,5,7,13,37,449,90706981]),
    (16494642902380921,13,[2,2,2,3,5,17,23,293,1123,1068409]),
    (18159973122754081,13,[2,2,2,2,2,3,3,3,5,19,8209,26951789]),
    (18177678292969021,6,[2,2,3,5,7,17,23,401,821,336221]),
    (18520450627348321,31,[2,2,2,2,2,3,5,7,17,17,991,19246013]),
    (18997055008508221,6,[2,2,3,5,7,61,593,2767,451901]),
    (19005747554653081,21,[2,2,2,3,5,13,179,3491,19496537]),
    (21066435010829521,14,[2,2,2,2,3,3,5,13,17,19,29,199,1207429]),
    (23075459387433601,13,[2,2,2,2,2,2,2,3,5,5,7,29,229,349,148157]),
    (23685980859359041,14,[2,2,2,2,2,2,3,5,461,2459,21765101]),
    (23879229634296961,17,[2,2,2,2,2,2,2,3,5,7,11,19,389,21853709])]
  let known : List ℕ := [37,41,59,61,67,73,137,163,179,199,211,229,293,347,349,389,397,401,419,421,449,461,463,509,557,593,647,709,719,821,991,1123,1571,2459,2767,3037,3163,3491,6269,6329,8209,104089,148157,190321,336221,343901,451901,949213,1068409,1207429,2723789,4925573,14488937,16009841,17867669,19246013,19496537,21765101,21853709,26951789,69986281,78613261,90706981,116571181]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet14)) (union_prime primeSet17 (union_prime primeSet2 primeSet3))) (union_prime (union_prime primeSet35 (union_prime primeSet38 primeSet39)) (union_prime (union_prime primeSet43 primeSet45) (union_prime primeSet49 primeSet5)))) (union_prime (union_prime (union_prime primeSet50 (union_prime primeSet55 primeSet57)) (union_prime (union_prime primeSet63 primeSet64) (union_prime primeSet65 primeSet66))) (union_prime (union_prime primeSet67 (union_prime primeSet7 primeSet73)) (union_prime (union_prime primeSet74 primeSet76) (union_prime primeSet8 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet113 : ∀ r ∈ ([24836641950375841,25522399569191761,26922276028757761,27177680246327161,27320354289948721,28807932306118201,28837694485913041,30216450359571841,31771943638699321,32433416803940881,33270576998314921,36319946245508161,36355356585938041,37994110017016441,38806049461924681,40507300898035441,40989640203149041,43587901892314561,44076990507992161,44158903703650321,46712577846836761,47313961996071721,47768796540708361,48057785678360461] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (24836641950375841,7,[2,2,2,2,2,3,5,13,311,1493,8572117]),
    (25522399569191761,13,[2,2,2,2,3,3,5,167,1879,112965481]),
    (26922276028757761,31,[2,2,2,2,2,2,2,2,3,5,7,17,2539,23204429]),
    (27177680246327161,7,[2,2,2,3,5,11,347,509,116571181]),
    (27320354289948721,17,[2,2,2,2,3,5,7,7,11,13,139,233,501617]),
    (28807932306118201,7,[2,2,2,3,5,5,61,127,1291,4800661]),
    (28837694485913041,23,[2,2,2,2,3,3,3,5,7,13,37,41,149,649073]),
    (30216450359571841,11,[2,2,2,2,2,2,2,3,3,5,7,7,13,67,229,536749]),
    (31771943638699321,22,[2,2,2,3,3,3,3,5,7,7,17,53,467,475621]),
    (32433416803940881,62,[2,2,2,2,3,5,7,13,17,19,79,101,576221]),
    (33270576998314921,13,[2,2,2,3,5,11,17,73,113,2677,67141]),
    (36319946245508161,17,[2,2,2,2,2,2,3,3,3,5,19,8209,26951789]),
    (36355356585938041,13,[2,2,2,3,5,7,17,23,401,821,336221]),
    (37994110017016441,19,[2,2,2,3,5,7,61,593,2767,451901]),
    (38806049461924681,7,[2,2,2,3,5,13,107,1669,139294741]),
    (40507300898035441,23,[2,2,2,2,3,5,7,19,37,241,142315321]),
    (40989640203149041,11,[2,2,2,2,3,3,5,13,47,8461,11012317]),
    (43587901892314561,26,[2,2,2,2,2,2,3,5,11,11,17,71,179,1736797]),
    (44076990507992161,17,[2,2,2,2,2,3,5,359,389,1723,381629]),
    (44158903703650321,7,[2,2,2,2,3,5,13,13,17,431,733,202717]),
    (46712577846836761,11,[2,2,2,3,5,31,47,101,8741,302629]),
    (47313961996071721,7,[2,2,2,3,5,37,41,79,877,3751421]),
    (47768796540708361,7,[2,2,2,3,5,13,37,59,149,293,321301]),
    (48057785678360461,6,[2,2,3,5,19,19,29,349,219220861])]
  let known : List ℕ := [37,41,47,53,59,61,67,71,73,79,101,107,113,127,139,149,167,179,229,233,241,293,311,347,349,359,389,401,431,467,509,593,733,821,877,1291,1493,1669,1723,1879,2539,2677,2767,8209,8461,8741,67141,202717,302629,321301,336221,381629,451901,475621,501617,536749,576221,649073,1736797,3751421,4800661,8572117,11012317,23204429,26951789,112965481,116571181,139294741,142315321,219220861]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet17)) (union_prime (union_prime primeSet18 primeSet2) (union_prime primeSet3 primeSet32))) (union_prime (union_prime primeSet4 (union_prime primeSet40 primeSet42)) (union_prime (union_prime primeSet43 primeSet44) (union_prime primeSet45 primeSet46)))) (union_prime (union_prime (union_prime primeSet47 (union_prime primeSet5 primeSet52)) (union_prime (union_prime primeSet56 primeSet57) (union_prime primeSet60 primeSet62))) (union_prime (union_prime primeSet66 (union_prime primeSet67 primeSet7)) (union_prime (union_prime primeSet76 primeSet77) (union_prime primeSet8 primeSet80))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet114 : ∀ r ∈ ([49152991377773401,50002315757418961,50499033038060521,51457577864487121,52265432972542681,53038358888067841,55065227475954961,56728103242873441,57798885145375921,67509361937286271,68473004462492281,69850096124591161,70867243266767641,73533781450172161,75261062289366241,75444635098595881,76089785592102001,76491232453806721,77799077961890521,77893132850970361,78617056488524881,82804122356552521,83561974488488761,96115571356720921] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (49152991377773401,11,[2,2,2,3,5,5,13,19,29,227,233,216233]),
    (50002315757418961,7,[2,2,2,2,3,3,5,13,17,19,523,31623509]),
    (50499033038060521,11,[2,2,2,3,5,2971,4457,31780193]),
    (51457577864487121,11,[2,2,2,2,3,3,5,199,577,2239,277993]),
    (52265432972542681,13,[2,2,2,3,3,3,3,3,5,11,10691,45723269]),
    (53038358888067841,11,[2,2,2,2,2,2,2,2,3,5,7,47,137,1289,237733]),
    (55065227475954961,13,[2,2,2,2,3,3,5,11,23,9109,33185909]),
    (56728103242873441,13,[2,2,2,2,2,3,5,7,19,23,31,37,33683261]),
    (57798885145375921,17,[2,2,2,2,3,5,7,13,439,461,13076797]),
    (67509361937286271,3,[2,3,3,3,5,251,2711,367448941]),
    (68473004462492281,17,[2,2,2,3,5,7,229,9619,37006217]),
    (69850096124591161,13,[2,2,2,3,3,3,5,7,17,179,1381,2198617]),
    (70867243266767641,17,[2,2,2,3,3,5,7,7,11,89,109,37647641]),
    (73533781450172161,22,[2,2,2,2,2,2,2,2,3,3,5,13,17,9791,2949953]),
    (75261062289366241,17,[2,2,2,2,2,3,5,7,7,67,1231,38797181]),
    (75444635098595881,14,[2,2,2,3,3,3,5,13,73,379,194222341]),
    (76089785592102001,7,[2,2,2,2,3,5,5,5,79,823,195051001]),
    (76491232453806721,7,[2,2,2,2,2,2,2,3,5,11,29,31,103,39112973]),
    (77799077961890521,17,[2,2,2,3,5,149,331,9931,1323689]),
    (77893132850970361,23,[2,2,2,3,5,7,11,43,4967,39469769]),
    (78617056488524881,13,[2,2,2,2,3,5,19,131,397,3319,99881]),
    (82804122356552521,17,[2,2,2,3,5,7,11,41,41,131,40694993]),
    (83561974488488761,7,[2,2,2,3,5,11,337,577,919,354253]),
    (96115571356720921,17,[2,2,2,3,5,19,19,29,349,219220861])]
  let known : List ℕ := [37,41,43,47,67,73,79,89,103,109,131,137,149,179,199,227,229,233,251,331,337,349,379,397,439,461,523,577,823,919,1231,1289,1381,2239,2711,2971,3319,4457,4967,9109,9619,9791,9931,10691,99881,216233,237733,277993,354253,1323689,2198617,2949953,13076797,31623509,31780193,33185909,33683261,37006217,37647641,38797181,39112973,39469769,40694993,45723269,194222341,195051001,219220861,367448941]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime (union_prime primeSet12 primeSet18) (union_prime primeSet19 primeSet2))) (union_prime (union_prime primeSet20 (union_prime primeSet3 primeSet35)) (union_prime (union_prime primeSet4 primeSet40) (union_prime primeSet41 primeSet42)))) (union_prime (union_prime (union_prime primeSet43 (union_prime primeSet51 primeSet54)) (union_prime (union_prime primeSet55 primeSet6) (union_prime primeSet63 primeSet68))) (union_prime (union_prime (union_prime primeSet69 primeSet7) (union_prime primeSet70 primeSet79)) (union_prime (union_prime primeSet8 primeSet80) (union_prime primeSet84 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet115 : ∀ r ∈ ([96262544058111241,97555756553387761,99022737414397441,101642068040923411,101896783675415041,102473502075855721,103712013900117481,104530865945085361,104687385861082081,107175836982050761,108617576791788121,110073813733782121,114865898111647801,116638959572791921,116956957983997321,117704051374317721,117960755103192721,119986156100478361,122477361974861041,123449180652959881,124739036845897801,129126936748274401,129603560064448081,130923378346174441] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (96262544058111241,7,[2,2,2,3,5,3491,5237,43877681]),
    (97555756553387761,19,[2,2,2,2,3,5,31,37,71,113,44171429]),
    (99022737414397441,11,[2,2,2,2,2,2,2,2,2,3,5,7,7,37,113,62935757]),
    (101642068040923411,2,[2,3,5,7,11,13,7507,450870421]),
    (101896783675415041,14,[2,2,2,2,2,2,2,2,2,3,5,13,41,83,3541,84697]),
    (102473502075855721,13,[2,2,2,3,3,3,5,197,10639,45271073]),
    (103712013900117481,29,[2,2,2,3,5,11,13,97,3557,17516857]),
    (104530865945085361,7,[2,2,2,2,3,3,3,3,3,5,11,10691,45723269]),
    (104687385861082081,19,[2,2,2,2,2,3,5,7,23,31,191,228787441]),
    (107175836982050761,17,[2,2,2,3,5,7,11,29,53,163,46298129]),
    (108617576791788121,13,[2,2,2,3,5,7,17,127,257,233042461]),
    (110073813733782121,7,[2,2,2,3,5,19,19,89,10831,2635949]),
    (114865898111647801,11,[2,2,2,3,5,5,13,41,89,421,9586069]),
    (116638959572791921,7,[2,2,2,2,3,3,3,5,11,17,37,41,67,2841109]),
    (116956957983997321,13,[2,2,2,3,3,5,7,37,467,1453,1848593]),
    (117704051374317721,21,[2,2,2,3,5,13,3671,5507,3732221]),
    (117960755103192721,7,[2,2,2,2,3,5,19,29,3673,242858761]),
    (119986156100478361,19,[2,2,2,3,5,7,11,17,31,113,503,433513]),
    (122477361974861041,17,[2,2,2,2,3,3,3,5,7,7,103,197,227,251233]),
    (123449180652959881,21,[2,2,2,3,5,17,17,743,5573,859669]),
    (124739036845897801,7,[2,2,2,3,5,5,37,149,151,241,1036261]),
    (129126936748274401,7,[2,2,2,2,2,3,5,5,13,17,17,149,1409,68213]),
    (129603560064448081,11,[2,2,2,2,3,5,13,43,13417,72000989]),
    (130923378346174441,14,[2,2,2,3,5,13,29,317,11311,807113])]
  let known : List ℕ := [37,41,43,53,67,71,83,89,97,103,113,127,149,151,163,191,197,227,241,257,317,421,467,503,743,1409,1453,3491,3541,3557,3671,3673,5237,5507,5573,7507,10639,10691,10831,11311,13417,68213,84697,251233,433513,807113,859669,1036261,1848593,2635949,2841109,3732221,9586069,17516857,43877681,44171429,45271073,45723269,46298129,62935757,72000989,228787441,233042461,242858761,450870421]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet12 (union_prime primeSet13 primeSet16))) (union_prime (union_prime primeSet2 (union_prime primeSet20 primeSet22)) (union_prime (union_prime primeSet32 primeSet34) (union_prime primeSet4 primeSet41)))) (union_prime (union_prime (union_prime primeSet45 (union_prime primeSet48 primeSet50)) (union_prime (union_prime primeSet53 primeSet55) (union_prime primeSet56 primeSet61))) (union_prime (union_prime primeSet64 (union_prime primeSet70 primeSet72)) (union_prime (union_prime primeSet73 primeSet80) (union_prime primeSet85 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet116 : ∀ r ∈ ([132271295872317841,135018723874572541,138973885099482721,150706956858160561,154236517796686561,154918283072931601,155813229624823321,161156365229456521,161264610129033361,164702327257373401,165915649728048001,169595863675026361,169708332433081681,174827595081643561,177430227310659601,177604763138747881,186754141512510601,187364718859439761,188010902849828281,190697711723992201,192731638309379161,192917344065926521,194594741266789921,194968976808457321] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (132271295872317841,43,[2,2,2,2,3,3,3,3,5,7,17,23,29,257168521]),
    (135018723874572541,17,[2,2,3,3,3,5,251,2711,367448941]),
    (138973885099482721,11,[2,2,2,2,2,3,5,7,41,43,89,263603761]),
    (150706956858160561,14,[2,2,2,2,3,5,11,13,29,71,101,21115837]),
    (154236517796686561,7,[2,2,2,2,2,3,5,491,11783,55540349]),
    (154918283072931601,13,[2,2,2,2,3,5,5,47,97,251,983,114769]),
    (155813229624823321,17,[2,2,2,3,5,11,179,193,11813,289241]),
    (161156365229456521,13,[2,2,2,3,5,7,11,19,19,23,37,53,1071181]),
    (161264610129033361,7,[2,2,2,2,3,3,5,331,2383,283958281]),
    (164702327257373401,7,[2,2,2,3,3,5,5,11,11,11,17,53,113,675221]),
    (165915649728048001,17,[2,2,2,2,2,2,2,3,5,5,5,11,1091,288024001]),
    (169595863675026361,17,[2,2,2,3,5,11,13,1097,2011,4480013]),
    (169708332433081681,13,[2,2,2,2,3,3,3,3,5,7,149,431,757,76961]),
    (174827595081643561,11,[2,2,2,3,3,5,7,193,6079,59131649]),
    (177430227310659601,13,[2,2,2,2,3,3,3,5,5,113,12203,11914033]),
    (177604763138747881,7,[2,2,2,3,5,13,17,313,359,59599457]),
    (186754141512510601,11,[2,2,2,3,5,5,7,7,3557,14699,121493]),
    (187364718859439761,19,[2,2,2,2,3,5,17,29,47,313,613,175601]),
    (188010902849828281,13,[2,2,2,3,5,41,151,4127,61320617]),
    (190697711723992201,17,[2,2,2,3,5,5,7,13,19,71,109,23752777]),
    (192731638309379161,17,[2,2,2,3,5,4153,6229,62085689]),
    (192917344065926521,7,[2,2,2,3,5,17,29,31,67,733,2141917]),
    (194594741266789921,11,[2,2,2,2,2,3,5,7,17,23,181,223,3669709]),
    (194968976808457321,11,[2,2,2,3,5,7,7,17,3061,6247,102001])]
  let known : List ℕ := [37,41,43,47,53,67,71,89,97,101,109,113,149,151,179,181,193,223,251,313,331,359,431,491,613,733,757,983,1091,1097,2011,2383,2711,3061,3557,4127,4153,6079,6229,6247,11783,11813,12203,14699,76961,102001,114769,121493,175601,289241,675221,1071181,2141917,3669709,4480013,11914033,21115837,23752777,55540349,59131649,59599457,61320617,62085689,257168521,263603761,283958281,288024001,367448941]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime (union_prime primeSet14 primeSet2) (union_prime primeSet20 primeSet21))) (union_prime (union_prime (union_prime primeSet22 primeSet3) (union_prime primeSet33 primeSet35)) (union_prime (union_prime primeSet36 primeSet39) (union_prime primeSet42 primeSet47)))) (union_prime (union_prime (union_prime primeSet50 (union_prime primeSet54 primeSet56)) (union_prime (union_prime primeSet57 primeSet6) (union_prime primeSet62 primeSet66))) (union_prime (union_prime (union_prime primeSet7 primeSet71) (union_prime primeSet72 primeSet8)) (union_prime (union_prime primeSet81 primeSet82) (union_prime primeSet84 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet117 : ∀ r ∈ ([197099851139928001,198045474828794881,198361437552914641,199121290560229441,199311594424222321,203284136081846821,206709999961273801,214044588295214041,214379503875540121,214849045792102441,216194844730387801,218068586923086901,233913915967994641,236572614387934921,237439742301615001,241298104656859801,251565082646961361,253611549129924481,254525086486152721,258743750472006841,259207120128896161,259439038205775121,269798458946533441,270037447749145081] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (197099851139928001,13,[2,2,2,2,2,2,3,3,3,5,5,5,11,17,29,67,2511413]),
    (198045474828794881,11,[2,2,2,2,2,2,2,2,2,2,3,5,7,7,37,113,62935757]),
    (198361437552914641,7,[2,2,2,2,3,5,29,47,89,3137,2171929]),
    (199121290560229441,7,[2,2,2,2,2,2,3,5,13,53,61,79,157,397897]),
    (199311594424222321,11,[2,2,2,2,3,3,5,17,337,349,739,187349]),
    (203284136081846821,6,[2,2,3,5,7,11,13,7507,450870421]),
    (206709999961273801,13,[2,2,2,3,5,5,31,53,409,2113,242633]),
    (214044588295214041,11,[2,2,2,3,3,5,7,7,13,29,1279,25164817]),
    (214379503875540121,7,[2,2,2,3,5,13,13,17,853,6397,113957]),
    (214849045792102441,13,[2,2,2,3,5,17,37,173,251,65551361]),
    (216194844730387801,7,[2,2,2,3,5,5,2137,12821,13151269]),
    (218068586923086901,2,[2,2,3,3,3,5,5,7,11,13,59,673,2032021]),
    (233913915967994641,17,[2,2,2,2,3,3,5,7,37,467,1453,1848593]),
    (236572614387934921,21,[2,2,2,3,3,5,17,31,37,47,79,83,109357]),
    (237439742301615001,13,[2,2,2,3,5,5,5,5,7,941,6563,366161]),
    (241298104656859801,17,[2,2,2,3,5,5,11,23,191,599,13893829]),
    (251565082646961361,7,[2,2,2,2,3,5,23,193,3329,70931669]),
    (253611549129924481,7,[2,2,2,2,2,2,2,3,5,11,139,241,1213,295517]),
    (254525086486152721,19,[2,2,2,2,3,3,5,7,17,53,2671,20984633]),
    (258743750472006841,7,[2,2,2,3,3,5,149,13411,359683021]),
    (259207120128896161,11,[2,2,2,2,2,3,5,13,43,13417,72000989]),
    (259439038205775121,37,[2,2,2,2,3,3,3,5,7,11,17,17,61,71,1246249]),
    (269798458946533441,17,[2,2,2,2,2,2,3,5,7,11,11,29,4517,2533009]),
    (270037447749145081,28,[2,2,2,3,3,3,5,251,2711,367448941])]
  let known : List ℕ := [37,43,47,53,59,61,67,71,79,83,89,113,139,149,157,173,191,193,241,251,337,349,409,467,599,673,739,853,941,1213,1279,1453,2113,2137,2671,2711,3137,3329,4517,6397,6563,7507,12821,13411,13417,109357,113957,187349,242633,295517,366161,397897,1246249,1848593,2032021,2171929,2511413,2533009,13151269,13893829,20984633,25164817,62935757,65551361,70931669,72000989,359683021,367448941,450870421]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 primeSet14)) (union_prime (union_prime primeSet15 primeSet16) (union_prime primeSet2 primeSet21))) (union_prime (union_prime (union_prime primeSet22 primeSet3) (union_prime primeSet36 primeSet39)) (union_prime (union_prime primeSet4 primeSet41) (union_prime primeSet42 primeSet43)))) (union_prime (union_prime (union_prime (union_prime primeSet44 primeSet51) (union_prime primeSet53 primeSet54)) (union_prime (union_prime primeSet6 primeSet63) (union_prime primeSet66 primeSet67))) (union_prime (union_prime (union_prime primeSet7 primeSet72) (union_prime primeSet73 primeSet8)) (union_prime (union_prime primeSet83 primeSet84) (union_prime primeSet85 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet118 : ∀ r ∈ ([274446147720042481,300665545673678641,304833103282470001,305619318071292721,309573228983838601,312230399655239521,314011325017198801,330477320435993281,335982047355186961,341745387553115041,346044319276992601,363547281533978401,367848977493700081,373508283025021201,374729437718879521,387419644820346361,392247409216264321,397652522194957681,406568272163693641,408195411028798681,433193464595222281,434330492008832641,436137173846173801,448383220215472921] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (274446147720042481,11,[2,2,2,2,3,5,7,13,17,17,37,83,137,103349]),
    (300665545673678641,37,[2,2,2,2,3,3,5,7,13,17,59,59,77545541]),
    (304833103282470001,13,[2,2,2,2,3,5,5,5,5,7,499,4657,624649]),
    (305619318071292721,7,[2,2,2,2,3,5,11,17,31,41,53,233,433861]),
    (309573228983838601,14,[2,2,2,3,5,5,11,17,7013,393429301]),
    (312230399655239521,17,[2,2,2,2,2,3,5,7,13,251,937,30393397]),
    (314011325017198801,21,[2,2,2,2,3,3,5,5,17,23,37,73,563,146701]),
    (330477320435993281,19,[2,2,2,2,2,2,3,3,3,3,5,11,17,53,269,4782301]),
    (335982047355186961,34,[2,2,2,2,3,5,7,13,13,409,1193,2425249]),
    (341745387553115041,31,[2,2,2,2,2,3,5,11,599,1307,82673501]),
    (346044319276992601,7,[2,2,2,3,5,5,11,19,23,29,7211,573737]),
    (363547281533978401,7,[2,2,2,2,2,3,5,5,31,41,73,157,10398761]),
    (367848977493700081,13,[2,2,2,2,3,3,5,7,17,523,1627,5045461]),
    (373508283025021201,13,[2,2,2,2,3,5,5,7,7,3557,14699,121493]),
    (374729437718879521,28,[2,2,2,2,2,3,5,17,29,47,313,613,175601]),
    (387419644820346361,13,[2,2,2,3,5,17,23,43,7417,25889693]),
    (392247409216264321,13,[2,2,2,2,2,2,2,3,5,23,31,197,647,2248013]),
    (397652522194957681,13,[2,2,2,2,3,3,3,5,7,79,3733,89179877]),
    (406568272163693641,37,[2,2,2,3,5,7,11,13,7507,450870421]),
    (408195411028798681,13,[2,2,2,3,3,5,7,19,113,167,5861,77081]),
    (433193464595222281,21,[2,2,2,3,3,3,5,29,113,263,465399541]),
    (434330492008832641,7,[2,2,2,2,2,2,2,3,3,5,13,43,53,71,35846917]),
    (436137173846173801,23,[2,2,2,3,3,3,5,5,7,11,13,59,673,2032021]),
    (448383220215472921,13,[2,2,2,3,5,7,7,23,157,223,94697753])]
  let known : List ℕ := [37,41,43,47,53,59,71,73,79,83,113,137,157,167,197,223,233,251,263,269,313,409,499,523,563,599,613,647,673,937,1193,1307,1627,3557,3733,4657,5861,7013,7211,7417,7507,14699,77081,103349,121493,146701,175601,433861,573737,624649,2032021,2248013,2425249,4782301,5045461,10398761,25889693,30393397,35846917,77545541,82673501,89179877,94697753,393429301,450870421,465399541]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 primeSet11)) (union_prime (union_prime primeSet13 primeSet15) (union_prime primeSet16 primeSet2))) (union_prime (union_prime (union_prime primeSet22 primeSet3) (union_prime primeSet33 primeSet35)) (union_prime (union_prime primeSet36 primeSet38) (union_prime primeSet39 (union_prime primeSet4 primeSet45))))) (union_prime (union_prime (union_prime (union_prime primeSet47 primeSet5) (union_prime primeSet53 primeSet54)) (union_prime (union_prime primeSet57 primeSet58) (union_prime primeSet61 primeSet67))) (union_prime (union_prime (union_prime primeSet68 primeSet69) (union_prime primeSet73 primeSet74)) (union_prime (union_prime primeSet75 primeSet84) (union_prime primeSet85 (union_prime primeSet86 primeSet9)))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet119 : ∀ r ∈ ([458018261131962481,472760935313950561,477020290040750041,493093187209175281,502802805889817161,506368882179957721,514332675501062641,515219843353973761,523043924553089161,545643720135027841,548892295440084961,549027966772426441,551066056397344801,552564257861681521,558038028520505041,564937313352280441,586589545410417121,589875953437247401,595937564332535701,598948586124671161,609151599790908721,618000311541705601,626795208853533721,633263940609330841] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (458018261131962481,13,[2,2,2,2,3,5,31,499,1289,95709797]),
    (472760935313950561,13,[2,2,2,2,2,3,5,421,1949,5197,230969]),
    (477020290040750041,7,[2,2,2,3,5,13,601,5209,97675001]),
    (493093187209175281,17,[2,2,2,2,3,5,7,13,101,181,2251,548657]),
    (502802805889817161,19,[2,2,2,3,5,7,13,17,29,71,223,5898817]),
    (506368882179957721,37,[2,2,2,3,5,7,11,17,103,311,877,114749]),
    (514332675501062641,13,[2,2,2,2,3,5,1327,15923,101423141]),
    (515219843353973761,19,[2,2,2,2,2,2,2,2,2,2,3,3,5,17,37,277,421,152429]),
    (523043924553089161,11,[2,2,2,3,5,13,17,41,281,15991,107053]),
    (545643720135027841,7,[2,2,2,2,2,2,2,3,5,17,101,349,5387,88037]),
    (548892295440084961,11,[2,2,2,2,2,3,5,7,13,17,17,37,83,137,103349]),
    (549027966772426441,28,[2,2,2,3,5,13,83,1013,8093,517217]),
    (551066056397344801,7,[2,2,2,2,2,3,3,3,3,5,5,13,17,953,40377877]),
    (552564257861681521,19,[2,2,2,2,3,5,7,13,17,29,43,193,6183829]),
    (558038028520505041,7,[2,2,2,2,3,5,17,239,5417,105644501]),
    (564937313352280441,14,[2,2,2,3,5,11,13,19,37,16301,2872853]),
    (586589545410417121,7,[2,2,2,2,2,3,5,11,11,13,17,1097,41658997]),
    (589875953437247401,13,[2,2,2,3,3,5,5,7,11,107,1831,21723277]),
    (595937564332535701,10,[2,2,3,3,5,5,11,19,37,47,59,30878797]),
    (598948586124671161,13,[2,2,2,3,3,5,7,17,139,229,919,477941]),
    (609151599790908721,31,[2,2,2,2,3,5,7,7,13,13,113,4153,653117]),
    (618000311541705601,7,[2,2,2,2,2,2,2,3,5,5,37,521,5557,600949]),
    (626795208853533721,17,[2,2,2,3,3,5,7,11,13,13,73,239,7668757]),
    (633263940609330841,11,[2,2,2,3,5,41,5591,8387,2744881])]
  let known : List ℕ := [37,41,43,47,59,71,73,83,101,103,107,113,137,139,181,193,223,229,239,277,281,311,349,421,499,521,601,877,919,953,1013,1097,1289,1327,1831,1949,2251,4153,5197,5209,5387,5417,5557,5591,8093,8387,15923,15991,16301,88037,103349,107053,114749,152429,230969,477941,517217,548657,600949,653117,2744881,2872853,5898817,6183829,7668757,21723277,30878797,40377877,41658997,95709797,97675001,101423141,105644501]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime (union_prime primeSet12 primeSet13) (union_prime primeSet17 primeSet2))) (union_prime (union_prime (union_prime primeSet23 primeSet24) (union_prime primeSet3 primeSet34)) (union_prime (union_prime primeSet35 primeSet36) (union_prime primeSet38 primeSet4)))) (union_prime (union_prime (union_prime (union_prime primeSet41 primeSet45) (union_prime primeSet46 primeSet47)) (union_prime (union_prime primeSet5 primeSet55) (union_prime primeSet58 primeSet59))) (union_prime (union_prime (union_prime primeSet6 primeSet60) (union_prime primeSet66 primeSet68)) (union_prime (union_prime primeSet69 primeSet70) (union_prime primeSet75 primeSet76))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet120 : ∀ r ∈ ([637199478074812801,640087026987538681,679798532249038441,694246029162149521,698624837715045961,711391131352744081,715685189084982121,717673605048166681,725167088100303841,740329945055784361,759876125485073521,775578681212405881,785826243134805601,787247628170483521,789561490315911601,803371427116642441,821025283130346841,821392314068991601,827650688252697961,845514515597554921,872274347692347601,909134214911324641,913101953336398321,915687938405995081] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (637199478074812801,13,[2,2,2,2,2,2,2,3,5,5,7,29,29,107,157,671161]),
    (640087026987538681,13,[2,2,2,3,5,11,11,97,139,2803,1166441]),
    (679798532249038441,13,[2,2,2,3,3,5,7,271,1597,8537,73013]),
    (694246029162149521,22,[2,2,2,2,3,3,5,7,17,613,1907,6931429]),
    (698624837715045961,7,[2,2,2,3,3,5,191,673,17191,878197]),
    (711391131352744081,23,[2,2,2,2,3,5,7,61,1439,2467,1955417]),
    (715685189084982121,7,[2,2,2,3,5,37,1153,8647,16167553]),
    (717673605048166681,7,[2,2,2,3,3,3,5,17,41,509,641,2922097]),
    (725167088100303841,7,[2,2,2,2,2,3,3,5,241,17351,120429821]),
    (740329945055784361,14,[2,2,2,3,3,3,5,17,19,107,163,197,617677]),
    (759876125485073521,23,[2,2,2,2,3,5,7,11,19,3511,616391161]),
    (775578681212405881,13,[2,2,2,3,5,17,173,3529,622727341]),
    (785826243134805601,19,[2,2,2,2,2,3,3,5,5,7,13,17,281,2213,113453]),
    (787247628170483521,11,[2,2,2,2,2,2,3,3,3,5,41,89,199,125478893]),
    (789561490315911601,13,[2,2,2,2,3,5,5,7,17,211,461,709,80173]),
    (803371427116642441,13,[2,2,2,3,3,5,7,23,43,1153,2543,109937]),
    (821025283130346841,33,[2,2,2,3,5,7,13,19,73,157,2557,135029]),
    (821392314068991601,7,[2,2,2,2,3,3,3,3,5,5,13,17,179,640855801]),
    (827650688252697961,23,[2,2,2,3,5,7,7,17,61,211,1277,503753]),
    (845514515597554921,22,[2,2,2,3,5,13,17,19,73,601,38246933]),
    (872274347692347601,34,[2,2,2,2,3,3,3,5,5,7,11,13,59,673,2032021]),
    (909134214911324641,11,[2,2,2,2,2,3,3,3,5,7,17,43,61,674215921]),
    (913101953336398321,21,[2,2,2,2,3,5,11,557,919,675685561]),
    (915687938405995081,7,[2,2,2,3,5,17,541,773,6131,175069])]
  let known : List ℕ := [37,41,43,59,61,73,89,97,107,139,157,163,173,179,191,197,199,211,241,271,281,461,509,541,557,601,613,641,673,709,773,919,1153,1277,1439,1597,1907,2213,2467,2543,2557,2803,3511,3529,6131,8537,8647,17191,17351,73013,80173,109937,113453,135029,175069,503753,617677,671161,878197,1166441,1955417,2032021,2922097,6931429,16167553,38246933,120429821,125478893,616391161,622727341,640855801,674215921,675685561]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet14)) (union_prime (union_prime primeSet17 primeSet2) (union_prime primeSet24 primeSet3))) (union_prime (union_prime (union_prime primeSet32 primeSet33) (union_prime primeSet36 primeSet37)) (union_prime (union_prime primeSet39 primeSet4) (union_prime primeSet46 primeSet47)))) (union_prime (union_prime (union_prime primeSet48 (union_prime primeSet5 primeSet50)) (union_prime (union_prime primeSet53 primeSet55) (union_prime primeSet59 primeSet6))) (union_prime (union_prime (union_prime primeSet64 primeSet69) (union_prime primeSet7 primeSet76)) (union_prime (union_prime primeSet77 primeSet8) (union_prime primeSet88 primeSet9))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet121 : ∀ r ∈ ([922677509860762801,930109915128667561,936776618961002041,951241584269456521,956374540378900921,961941435805510201,982561545071383681,1030439686707947521,1050160985630017561,1055024497049695681,1062128827156461121,1066810502465012761,1111256215790240521,1124206233563895721,1140317770431368521,1145255476122770641,1151864007028574881,1172580252569136361,1191875128665071401,1233417562597188961,1251945574483841641,1257241338486192841,1260528076947830641,1330259539263616681] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (922677509860762801,11,[2,2,2,2,3,5,5,17,271,6143,27168769]),
    (930109915128667561,13,[2,2,2,3,5,7,1231,1319,681949381]),
    (936776618961002041,11,[2,2,2,3,5,13,1423,1801,3083,76001]),
    (951241584269456521,7,[2,2,2,3,5,31,599,619,689652661]),
    (956374540378900921,7,[2,2,2,3,3,5,1033,3719,691510861]),
    (961941435805510201,13,[2,2,2,3,3,5,5,17,17,2069,9311,95989]),
    (982561545071383681,14,[2,2,2,2,2,2,2,3,3,5,13,53,97,193,13224797]),
    (1030439686707947521,7,[2,2,2,2,2,2,2,2,2,2,2,3,3,5,17,37,277,421,152429]),
    (1050160985630017561,7,[2,2,2,3,3,3,3,5,13,31,47,307,55740337]),
    (1055024497049695681,23,[2,2,2,2,2,2,3,5,17,19,59,397,145260077]),
    (1062128827156461121,11,[2,2,2,2,2,2,3,3,3,5,7,101,349,1193,417617]),
    (1066810502465012761,34,[2,2,2,3,5,7,7,13,97,197,3329,219389]),
    (1111256215790240521,53,[2,2,2,3,3,3,5,7,7,11,13,17,29,197,1511977]),
    (1124206233563895721,26,[2,2,2,3,5,7,19,461,1019,149947073]),
    (1140317770431368521,7,[2,2,2,3,3,5,17,29,67,127,755088661]),
    (1145255476122770641,14,[2,2,2,2,3,5,53,337,367,1621,449093]),
    (1151864007028574881,14,[2,2,2,2,2,3,5,29,41,43,151,487,638269]),
    (1172580252569136361,13,[2,2,2,3,3,5,17,29,1087,1151,5280661]),
    (1191875128665071401,7,[2,2,2,3,3,5,5,11,19,37,47,59,30878797]),
    (1233417562597188961,7,[2,2,2,2,2,3,5,17,17,29,1321,2477,93701]),
    (1251945574483841641,11,[2,2,2,3,3,5,13,17,41,19889,19297181]),
    (1257241338486192841,13,[2,2,2,3,5,11,181,6637,792856021]),
    (1260528076947830641,7,[2,2,2,2,3,5,17,29,229,293,353,449797]),
    (1330259539263616681,26,[2,2,2,3,5,23,53,127,421,439,387437])]
  let known : List ℕ := [37,41,43,47,53,59,67,97,101,127,151,181,193,197,229,271,277,293,307,337,349,353,367,397,421,439,461,487,599,619,1019,1033,1087,1151,1193,1231,1319,1321,1423,1621,1801,2069,2477,3083,3329,3719,6143,6637,9311,19889,76001,93701,95989,152429,219389,387437,417617,449093,449797,638269,1511977,5280661,13224797,19297181,27168769,30878797,55740337,145260077,149947073,681949381,689652661,691510861,755088661,792856021]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 primeSet14)) (union_prime (union_prime primeSet15 primeSet18) (union_prime primeSet2 primeSet25))) (union_prime (union_prime (union_prime primeSet3 primeSet33) (union_prime primeSet34 primeSet35)) (union_prime (union_prime primeSet38 primeSet4) (union_prime primeSet40 (union_prime primeSet44 primeSet45))))) (union_prime (union_prime (union_prime (union_prime primeSet47 primeSet5) (union_prime primeSet51 primeSet58)) (union_prime (union_prime primeSet6 primeSet63) (union_prime primeSet65 primeSet67))) (union_prime (union_prime (union_prime primeSet68 primeSet7) (union_prime primeSet71 primeSet77)) (union_prime (union_prime primeSet78 primeSet8) (union_prime primeSet89 (union_prime primeSet9 primeSet90)))))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet122 : ∀ r ∈ ([959627,9104357,16546793,29058137,51782609,62634049,267116281,290417497,343872281,457121033,1756202641,2380648033,6851936869,13703873737,263628441697,546065481817,2176486011097,2516337443281,7325234585209,11878435466977,62778241352521,171919199839393,5603542539258721,66836301629497441] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (959627,2,[2,479813]),
    (9104357,2,[2,2,2276089]),
    (16546793,3,[2,2,2,2068349]),
    (29058137,3,[2,2,2,3632267]),
    (51782609,3,[2,2,2,2,3236413]),
    (62634049,31,[2,2,2,2,2,2,3,326219]),
    (267116281,7,[2,2,2,3,5,2225969]),
    (290417497,7,[2,2,2,3,12100729]),
    (343872281,3,[2,2,2,5,8596807]),
    (457121033,3,[2,2,2,57140129]),
    (1756202641,11,[2,2,2,2,3,5,7317511]),
    (2380648033,5,[2,2,2,2,2,3,3,7,1180877]),
    (6851936869,2,[2,2,3,7,81570677]),
    (13703873737,5,[2,2,2,3,7,81570677]),
    (263628441697,5,[2,2,2,2,2,3,313,8773577]),
    (546065481817,10,[2,2,2,3,3,157,48307279]),
    (2176486011097,7,[2,2,2,3,17,17,313795561]),
    (2516337443281,11,[2,2,2,2,3,5,10484739347]),
    (7325234585209,11,[2,2,2,3,3,83,1225775533]),
    (11878435466977,5,[2,2,2,2,2,3,13,9517977137]),
    (62778241352521,11,[2,2,2,3,3,5,174384003757]),
    (171919199839393,5,[2,2,2,2,2,3,3,23,25953985483]),
    (5603542539258721,11,[2,2,2,2,2,3,5,7,7,7,17,643,3113633]),
    (66836301629497441,7,[2,2,2,2,2,3,5,17,239,3187,10753313])]
  let known : List ℕ := [83,157,239,313,643,3187,326219,479813,1180877,2068349,2225969,2276089,3113633,3236413,3632267,7317511,8596807,8773577,10753313,12100729,48307279,57140129,81570677,313795561,1225775533,9517977137,10484739347,25953985483,174384003757]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet102 (union_prime primeSet103 primeSet104))) (union_prime (union_prime primeSet105 primeSet106) (union_prime primeSet107 (union_prime primeSet2 primeSet9)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet123 : ∀ r ∈ ([93067838440491241,323030501980099201,375443159321853481,411136562955343681,413764237432809121,493343591590310761,590735543621255761,709415789108357281,752286694926829921,1106428921783276561,1243156501011755881] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (93067838440491241,7,[2,2,2,3,3,5,31,67,89,577,2423789]),
    (323030501980099201,11,[2,2,2,2,2,2,2,3,3,3,3,5,5,7,73,443,5505337]),
    (375443159321853481,17,[2,2,2,3,5,11,13,41,223,359,6665669]),
    (411136562955343681,17,[2,2,2,2,2,2,3,3,5,7,13,239,941,6975329]),
    (413764237432809121,14,[2,2,2,2,2,3,5,11,13,29,37,457,12293053]),
    (493343591590310761,14,[2,2,2,3,3,5,13,17,103,7879,7640933]),
    (590735543621255761,34,[2,2,2,2,3,5,7,13,73,157,317,7444897]),
    (709415789108357281,14,[2,2,2,2,2,3,5,41,719,17257,2905237]),
    (752286694926829921,17,[2,2,2,2,2,3,5,11,13,41,199,449,2991733]),
    (1106428921783276561,11,[2,2,2,2,3,5,7,17,19,29,1607,43751993]),
    (1243156501011755881,7,[2,2,2,3,3,5,11,19,19,109,1103,7233049])]
  let known : List ℕ := [37,41,67,73,89,103,109,157,199,223,239,317,359,443,449,457,577,719,941,1103,1607,7879,17257,2423789,2905237,2991733,5505337,6665669,6975329,7233049,7444897,7640933,12293053,43751993]
  exact arithmetic_batch rows _ known (sub_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet102 (union_prime primeSet103 primeSet104))) (union_prime (union_prime primeSet105 (union_prime primeSet17 primeSet2)) (union_prime primeSet24 (union_prime primeSet3 primeSet5)))) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem primeSet124 : ∀ r ∈ ([115155241,527416890135049,158254294699451761,350207361128288821,700414722256577641] : List ℕ), r.Prime := by
  let rows : List (ℕ×ℕ×List ℕ) := [
    (115155241,7,[2,2,2,3,5,959627]),
    (527416890135049,7,[2,2,2,3,3,7325234585209]),
    (158254294699451761,11,[2,2,2,2,3,5,17,59,67,593,16546793]),
    (350207361128288821,6,[2,2,3,5,13,47,61,103,167,9104357]),
    (700414722256577641,19,[2,2,2,3,5,13,47,61,103,167,9104357])]
  let known : List ℕ := [47,59,61,67,103,167,593,959627,9104357,16546793,7325234585209]
  exact arithmetic_batch rows _ known (sub_prime (union_prime primeSet0 (union_prime primeSet122 primeSet2)) (by decide +kernel)) (by decide +kernel) (by decide +kernel)

section FiniteCases

variable {q : ℕ} (qp : q.Prime) (P : ℕ→Prop)
  (small : ∀ V, P V → ∀ r, r.Prime → r≠2 → r∣V → r<2100 → r∈[31,223,607])
  (square : ∀ V, P V → ∀ r, r.Prime → r≠2 → r≠q → r≠65537 → ¬r^2∣V)
  (descend : ∀ V, P V → ∀ r, r.Prime → 2100 ≤ r → r≠q → r≠65537 → r∣V → P (r+1))
include qp small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval0 (lo : 2735 ≤ q) (hi : q < 3135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (2741,[3],[17],[5273,3]),
    (2749,[5],[1093],[97]),
    (2753,[3],[5],[28720688711041,19]),
    (2767,[173],[5],[29309380625761,103]),
    (2777,[3],[5],[1007161,13]),
    (2789,[3],[3889261,13],[39041,3]),
    (2791,[349],[97],[41]),
    (2797,[1399],[5],[17]),
    (2801,[3],[17],[5223377,3]),
    (2803,[701],[5],[17]),
    (2819,[3],[3973381,7],[31575505195561,15787752597781,11]),
    (2833,[13],[5],[32207447120161,19]),
    (2837,[3],[5],[17]),
    (2843,[3],[5],[41]),
    (2851,[23],[457],[33033825748201,20719,5]),
    (2857,[1429],[5],[73]),
    (2861,[3],[41],[33499739936521,43]),
    (2879,[3],[41],[96281,3]),
    (2887,[19],[5],[137]),
    (2897,[3],[5],[41]),
    (2903,[3],[5],[617]),
    (2909,[3],[577],[17]),
    (2917,[1459],[5],[36200596007161,167047,7]),
    (2927,[3],[5],[36699563097121,37]),
    (2939,[3],[61],[17]),
    (2953,[7],[5],[1993]),
    (2957,[3],[5],[97]),
    (2963,[3],[5],[1489]),
    (2969,[3],[13],[520529,3]),
    (2971,[743],[17],[73]),
    (2999,[3],[29],[40446026994001,7]),
    (3001,[19],[4503001,7],[17]),
    (3011,[3],[13],[17]),
    (3019,[5],[109],[971561,3]),
    (3023,[3],[5],[41756356141921,19]),
    (3037,[7],[5],[41]),
    (3041,[3],[269],[17]),
    (3049,[5],[4648201,13],[1972777,47]),
    (3061,[1531],[61],[41]),
    (3067,[13],[5],[40961,3]),
    (3079,[5],[853],[17]),
    (3083,[3],[5],[521]),
    (3089,[3],[13],[41]),
    (3109,[5],[4832941,43],[17]),
    (3119,[3],[4864081,2432041,1216021,608011,152003,3],[17]),
    (3121,[7],[101],[23833,17])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,47,61,73,97,101,103,109,137,173,269,349,457,521,577,617,701,743,853,1093,1399,1429,1459,1489,1531,1993,5273,20719,23833,39041,40961,96281,152003,167047,520529,608011,971561,1007161,1216021,1972777,2432041,3889261,3973381,4503001,4648201,4832941,4864081,5223377,15787752597781,28720688711041,29309380625761,31575505195561,32207447120161,33033825748201,33499739936521,36200596007161,36699563097121,40446026994001,41756356141921]
  exact validated_range 2735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet102)) (union_prime primeSet107 (union_prime primeSet108 primeSet13))) (union_prime (union_prime primeSet2 (union_prime primeSet26 primeSet29)) (union_prime primeSet3 (union_prime primeSet35 primeSet38)))) (union_prime (union_prime (union_prime primeSet4 (union_prime primeSet46 primeSet47)) (union_prime primeSet49 (union_prime primeSet50 primeSet53))) (union_prime (union_prime primeSet54 (union_prime primeSet56 primeSet57)) (union_prime primeSet58 (union_prime primeSet6 primeSet91))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval1 (lo : 3135 ≤ q) (hi : q < 3535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (3137,[3],[5],[17]),
    (3163,[7],[5],[241]),
    (3167,[3],[5],[89]),
    (3169,[5],[193],[521]),
    (3181,[37],[337],[17]),
    (3187,[797],[5],[17]),
    (3191,[3],[5091241,13],[51841459657681,1039]),
    (3203,[3],[5],[52625684652841,7]),
    (3209,[3],[17],[53021116988881,7]),
    (3217,[1609],[5],[1193]),
    (3221,[3],[857],[17]),
    (3229,[5],[13],[5035777,11]),
    (3251,[3],[17],[97]),
    (3253,[1627],[5],[41]),
    (3257,[3],[5],[56265351793201,61]),
    (3259,[5],[89],[113]),
    (3271,[409],[13],[3761,3]),
    (3299,[3],[37],[59224208663401,631]),
    (3301,[13],[953],[673]),
    (3307,[827],[5],[17]),
    (3313,[1657],[5],[17]),
    (3319,[5],[17],[60673495204561,1783]),
    (3323,[3],[5],[17]),
    (3329,[3],[5541121,19],[137]),
    (3331,[7],[73],[97]),
    (3343,[11],[5],[62447565285601,7]),
    (3347,[3],[5],[17]),
    (3359,[3],[13],[41]),
    (3361,[41],[37],[63803434067521,19]),
    (3371,[3],[41],[225697,11]),
    (3373,[7],[5],[1433]),
    (3389,[3],[2089],[41]),
    (3391,[53],[5749441,2874721,43],[17]),
    (3407,[3],[5],[67368757653601,33684378826801,11]),
    (3413,[3],[5],[67844579873881,7]),
    (3433,[17],[5],[4081657,7]),
    (3449,[3],[709],[17]),
    (3457,[7],[5],[71411395910401,61]),
    (3461,[3],[373],[281]),
    (3463,[433],[5],[71908457116081,43]),
    (3467,[3],[5],[324073,5227,1307]),
    (3469,[5],[1361],[977]),
    (3491,[3],[6093541,7],[1257953,3]),
    (3499,[5],[6121501,37],[41]),
    (3511,[439],[2377,29],[17]),
    (3517,[1759],[5],[17]),
    (3527,[3],[5],[17]),
    (3529,[5],[6226921,13],[41]),
    (3533,[3],[5],[3795457,1897729,5])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,53,61,73,89,97,113,137,193,241,281,337,373,409,433,439,521,631,673,709,797,827,857,953,977,1039,1193,1307,1361,1433,1609,1627,1657,1759,1783,2089,2377,3761,5227,225697,324073,1257953,1897729,2874721,3795457,4081657,5035777,5091241,5541121,5749441,6093541,6121501,6226921,33684378826801,51841459657681,52625684652841,53021116988881,56265351793201,59224208663401,60673495204561,62447565285601,63803434067521,67368757653601,67844579873881,71411395910401,71908457116081]
  exact validated_range 3135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet108 primeSet12))) (union_prime (union_prime primeSet2 primeSet3) (union_prime primeSet4 (union_prime primeSet40 primeSet43)))) (union_prime (union_prime (union_prime primeSet5 primeSet51) (union_prime primeSet53 (union_prime primeSet55 primeSet56))) (union_prime (union_prime primeSet57 (union_prime primeSet58 primeSet59)) (union_prime primeSet6 (union_prime primeSet7 primeSet91))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval2 (lo : 3535 ≤ q) (hi : q < 3935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (3539,[3],[6262261,43],[97]),
    (3541,[7],[13],[1018673,3]),
    (3547,[887],[5],[113]),
    (3557,[3],[5],[80039702379001,243463813,11]),
    (3559,[5],[337],[4073,3]),
    (3571,[19],[6376021,919],[91097,3]),
    (3581,[3],[53],[41]),
    (3583,[7],[5],[82405696988161,3307,827]),
    (3593,[3],[5],[281]),
    (3607,[11],[5],[241]),
    (3613,[13],[5],[17]),
    (3617,[3],[5],[593]),
    (3623,[3],[5],[17]),
    (3631,[227],[113],[233]),
    (3637,[17],[5],[89]),
    (3643,[911],[5],[88065679279801,7]),
    (3659,[3],[17],[11273,3]),
    (3671,[3],[13],[90804535745041,7]),
    (3673,[11],[5],[91002582641521,87187,71]),
    (3677,[3],[5],[7537,3769,5]),
    (3691,[13],[6811741,7],[17]),
    (3697,[43],[5],[17]),
    (3701,[3],[6848701,7],[73]),
    (3709,[5],[6878341,19],[137]),
    (3719,[3],[17],[97]),
    (3727,[233],[5],[14897,3]),
    (3733,[1867],[5],[73]),
    (3739,[5],[13],[97721891587321,127]),
    (3761,[3],[17],[313]),
    (3767,[3],[5],[353]),
    (3769,[5],[73],[41]),
    (3779,[3],[193],[857]),
    (3793,[7],[5],[17]),
    (3797,[3],[5],[5081,3]),
    (3803,[3],[5],[2273,3]),
    (3821,[3],[17],[106580598600841,19]),
    (3823,[239],[5],[17]),
    (3833,[3],[5],[17]),
    (3847,[13],[5],[73]),
    (3851,[3],[7415101,271],[17]),
    (3853,[41],[5],[521]),
    (3863,[3],[5],[457]),
    (3877,[7],[5],[137]),
    (3881,[3],[281],[41]),
    (3889,[5],[17],[139121,3]),
    (3907,[977],[5],[569]),
    (3911,[3],[881],[113]),
    (3917,[3],[5],[117702121433161,7]),
    (3919,[5],[7679281,13],[17]),
    (3923,[3],[5],[118424957312521,7]),
    (3929,[3],[101],[17]),
    (3931,[983],[13],[4001,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,41,43,53,71,73,89,97,101,113,127,137,193,227,233,239,241,271,281,313,337,353,457,521,569,593,827,857,881,887,911,919,977,983,1867,2273,3307,3769,4001,4073,5081,7537,11273,14897,87187,91097,139121,1018673,6262261,6376021,6811741,6848701,6878341,7415101,7679281,243463813,80039702379001,82405696988161,88065679279801,90804535745041,91002582641521,97721891587321,106580598600841,117702121433161,118424957312521]
  exact validated_range 3535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet106 primeSet108))) (union_prime (union_prime primeSet12 primeSet16) (union_prime primeSet2 (union_prime primeSet20 primeSet23)))) (union_prime (union_prime (union_prime primeSet3 primeSet34) (union_prime primeSet37 (union_prime primeSet49 primeSet5))) (union_prime (union_prime primeSet59 primeSet6) (union_prime primeSet60 (union_prime primeSet9 primeSet92))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval3 (lo : 3935 ≤ q) (hi : q < 4335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (3943,[17],[5],[457]),
    (3947,[3],[5],[206177,3]),
    (3967,[],[5],[123827985096961,61913992548481,5471,3]),
    (3989,[3],[7956061,3978031,248627,3],[126597797359321,61]),
    (4001,[3],[181],[809]),
    (4003,[7],[5],[17]),
    (4007,[3],[5],[50969,3]),
    (4013,[3],[5],[16889,3]),
    (4019,[3],[29],[2117561,3]),
    (4021,[2011],[8084221,4042111,23],[17]),
    (4027,[19],[5],[17]),
    (4049,[3],[8197201,13],[4153,67]),
    (4051,[1013],[13],[134653912590601,67326956295301,11]),
    (4057,[2029],[5],[89]),
    (4073,[3],[5],[41]),
    (4079,[3],[8319121,7],[1129]),
    (4091,[3],[41],[2753,3]),
    (4093,[23],[5],[140325624258601,367]),
    (4099,[5],[8400901,4200451,193],[17]),
    (4111,[257],[53],[2833,13]),
    (4127,[3],[5],[41]),
    (4129,[5],[13],[17]),
    (4133,[3],[5],[17]),
    (4139,[3],[13],[17]),
    (4153,[67],[5],[148736558606641,1933]),
    (4157,[3],[5],[17]),
    (4159,[5],[29],[2609,3]),
    (4177,[2089],[5],[152204644617121,37]),
    (4201,[11],[8824201,43],[17]),
    (4211,[3],[157],[521]),
    (4217,[3],[5],[158119127190961,7]),
    (4219,[5],[1753],[8681,3]),
    (4229,[3],[17],[159926614941241,61]),
    (4231,[23],[8950681,13],[17]),
    (4241,[3],[8993041,19],[17]),
    (4243,[1061],[5],[13913,3]),
    (4253,[3],[5],[4513,37]),
    (4259,[3],[13],[17]),
    (4261,[2131,13],[37],[41]),
    (4271,[3],[17],[2889841,47]),
    (4273,[2137,1069],[5],[166686940621921,7]),
    (4283,[3],[5],[457]),
    (4289,[3],[9197761,7],[193]),
    (4297,[7],[5],[73]),
    (4327,[541],[5],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,47,53,61,67,73,89,157,181,193,257,367,457,521,541,809,1013,1061,1069,1129,1753,1933,2011,2029,2089,2131,2137,2609,2753,2833,4153,4513,5471,8681,13913,16889,50969,206177,248627,2117561,2889841,3978031,4042111,4200451,7956061,8084221,8197201,8319121,8400901,8824201,8950681,8993041,9197761,61913992548481,67326956295301,123827985096961,126597797359321,134653912590601,140325624258601,148736558606641,152204644617121,158119127190961,159926614941241,166686940621921]
  exact validated_range 3935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet108)) (union_prime primeSet109 (union_prime primeSet11 primeSet13))) (union_prime (union_prime primeSet18 (union_prime primeSet2 primeSet22)) (union_prime (union_prime primeSet24 primeSet3) (union_prime primeSet30 primeSet40)))) (union_prime (union_prime (union_prime primeSet41 (union_prime primeSet5 primeSet54)) (union_prime primeSet55 (union_prime primeSet56 primeSet57))) (union_prime (union_prime primeSet6 (union_prime primeSet60 primeSet61)) (union_prime (union_prime primeSet7 primeSet8) (union_prime primeSet91 primeSet92))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval4 (lo : 4335 ≤ q) (hi : q < 4735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (4337,[3],[5],[17]),
    (4339,[5],[17],[3001,19]),
    (4349,[3],[9456901,7],[41]),
    (4357,[2179,5],[5],[180185667967801,7]),
    (4363,[1091],[5],[113]),
    (4373,[3],[5],[41]),
    (4391,[3],[29],[185876186068081,19]),
    (4397,[3],[5],[484361,3]),
    (4409,[3],[37],[433]),
    (4421,[3],[137],[428161,7]),
    (4423,[7],[5],[191354095529521,313]),
    (4441,[2221,11],[13],[769]),
    (4447,[139],[5],[195541310802241,2075257,17]),
    (4451,[3],[13],[113]),
    (4457,[3],[5],[197306112896401,98653056448201,49326528224101,1697]),
    (4463,[3],[5],[17]),
    (4481,[3],[1181],[1217]),
    (4483,[19],[5],[41]),
    (4493,[3],[5],[1601]),
    (4507,[7],[5],[17]),
    (4513,[37],[5],[17]),
    (4517,[3],[5],[65729,3]),
    (4519,[5],[13],[353]),
    (4523,[3],[5],[209255246392921,233017951,181]),
    (4547,[3],[5],[17]),
    (4549,[5],[281],[241]),
    (4561,[2281,7],[10401361,5200681,2600341,41941,67],[2593,1297]),
    (4567,[571],[5],[217517423692561,7]),
    (4583,[3],[5],[220581676562161,67]),
    (4591,[7],[173],[89]),
    (4597,[11],[5],[2441,3]),
    (4603,[1151],[5],[224457387568441,7]),
    (4621,[2311,17],[137],[73]),
    (4637,[3],[5],[735073,157]),
    (4639,[5],[10760161,7],[17]),
    (4643,[3],[5],[17]),
    (4649,[3],[13],[17]),
    (4651,[1163],[10815901,19],[113]),
    (4657,[17],[5],[1049]),
    (4663,[11],[5],[929]),
    (4673,[3],[5],[17]),
    (4679,[3],[17],[468137,3]),
    (4691,[3],[11002741,5501371,137],[589481,3]),
    (4703,[3],[5],[97]),
    (4721,[3],[11143921,5571961,11],[248373928220641,7]),
    (4723,[1181],[5],[73]),
    (4729,[5],[1097],[41]),
    (4733,[3],[5],[250908874430761,19])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,67,73,89,97,113,137,139,157,173,181,241,281,313,353,433,571,769,929,1049,1091,1097,1151,1163,1181,1217,1297,1601,1697,2179,2221,2281,2311,2441,2593,3001,41941,65729,428161,468137,484361,589481,735073,2075257,2600341,5200681,5501371,5571961,9456901,10401361,10760161,10815901,11002741,11143921,233017951,49326528224101,98653056448201,180185667967801,185876186068081,191354095529521,195541310802241,197306112896401,209255246392921,217517423692561,220581676562161,224457387568441,248373928220641,250908874430761]
  exact validated_range 4335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet106)) (union_prime primeSet108 (union_prime primeSet109 primeSet2))) (union_prime (union_prime primeSet29 (union_prime primeSet3 primeSet32)) (union_prime primeSet4 (union_prime primeSet44 primeSet45)))) (union_prime (union_prime (union_prime primeSet47 (union_prime primeSet48 primeSet5)) (union_prime primeSet53 (union_prime primeSet55 primeSet58))) (union_prime (union_prime primeSet6 (union_prime primeSet61 primeSet62)) (union_prime primeSet7 (union_prime primeSet8 primeSet92))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval5 (lo : 4735 ≤ q) (hi : q < 5135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (4751,[3],[89],[17]),
    (4759,[5],[11324041,601],[41]),
    (4783,[13],[5],[41]),
    (4787,[3],[5],[769]),
    (4789,[5],[13],[262996126749721,8863,277]),
    (4793,[3],[5],[263875895588401,43]),
    (4799,[3],[11515201,433],[1697]),
    (4801,[7],[11524801,73],[265642053129601,349]),
    (4813,[29],[5],[17]),
    (4817,[3],[5],[97]),
    (4831,[151],[13],[13337,3]),
    (4861,[11],[89],[8737,17]),
    (4871,[3],[11863321,5931661,11],[17]),
    (4877,[3],[5],[17]),
    (4889,[3],[29],[2113,7]),
    (4903,[613],[5],[113]),
    (4909,[5],[13],[290363573577481,211]),
    (4919,[3],[13],[557033,3]),
    (4931,[3],[229],[1721]),
    (4933,[2467,617],[5],[296083677445561,148041838722781,74020919361391,173]),
    (4937,[3],[5],[297045182406481,732659773,7]),
    (4943,[3],[5],[14873017,7436509,5]),
    (4951,[619],[17],[147089,3]),
    (4957,[37],[5],[301887881639401,19]),
    (4967,[3],[5],[2953,7]),
    (4969,[5],[97],[281]),
    (4973,[3],[5],[17]),
    (4987,[29],[5],[23041,41]),
    (4993,[11],[5],[310753671571201,190676137,79]),
    (4999,[5],[12495001,13],[41]),
    (5003,[3],[5],[313]),
    (5009,[3],[12545041,79],[193]),
    (5011,[7],[17],[97]),
    (5021,[3],[12605221,7],[89]),
    (5023,[157],[5],[17]),
    (5039,[3],[13],[45817,739]),
    (5051,[3],[409],[17]),
    (5059,[5],[709],[73]),
    (5077,[2539,5],[5],[97]),
    (5081,[3],[421],[17]),
    (5087,[3],[5],[41]),
    (5099,[3],[193],[3169,5]),
    (5101,[2551,11],[13],[953]),
    (5107,[1277],[5],[1217]),
    (5113,[2557,1279],[5],[1601]),
    (5119,[5],[97],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,73,79,89,97,113,151,157,173,193,211,229,277,281,313,349,409,421,433,601,613,617,619,709,739,769,953,1217,1277,1279,1601,1697,1721,2113,2467,2539,2551,2557,2953,3169,8737,8863,13337,23041,45817,147089,557033,5931661,7436509,11324041,11515201,11524801,11863321,12495001,12545041,12605221,14873017,190676137,732659773,74020919361391,148041838722781,262996126749721,263875895588401,265642053129601,290363573577481,296083677445561,297045182406481,301887881639401,310753671571201]
  exact validated_range 4735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet105)) (union_prime primeSet106 (union_prime primeSet109 primeSet18))) (union_prime (union_prime primeSet2 (union_prime primeSet22 primeSet26)) (union_prime (union_prime primeSet3 primeSet30) (union_prime primeSet38 primeSet4)))) (union_prime (union_prime (union_prime primeSet46 (union_prime primeSet5 primeSet58)) (union_prime primeSet6 (union_prime primeSet60 primeSet62))) (union_prime (union_prime primeSet63 (union_prime primeSet64 primeSet7)) (union_prime (union_prime primeSet8 primeSet91) (union_prime primeSet92 primeSet93))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval6 (lo : 5135 ≤ q) (hi : q < 5535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (5147,[3],[5],[281]),
    (5153,[3],[5],[17]),
    (5167,[17],[5],[521]),
    (5171,[3],[53],[15401,3]),
    (5179,[5],[13],[353]),
    (5189,[3],[17],[362497225684921,19]),
    (5197,[23],[5],[457]),
    (5209,[5],[157],[15817,11]),
    (5227,[1307],[5],[17]),
    (5231,[3],[13],[9853169,3]),
    (5233,[2617,7],[5],[252641,3]),
    (5237,[3],[5],[1009]),
    (5261,[3],[29],[17]),
    (5273,[3],[5],[386545916455921,193272958227961,96636479113981,23]),
    (5279,[3],[13933921,6966961,3483481,1741741,870871,23],[17]),
    (5281,[19],[13944481,224911,14057,3],[337]),
    (5297,[3],[5],[393631546143841,21379,5]),
    (5303,[3],[5],[41]),
    (5309,[3],[13],[397210669600681,7]),
    (5323,[11],[5],[17]),
    (5333,[3],[5],[41]),
    (5347,[7],[5],[17]),
    (5351,[3],[13],[73]),
    (5381,[3],[257],[17]),
    (5387,[3],[5],[17]),
    (5393,[3],[5],[257]),
    (5399,[3],[14574601,7],[97]),
    (5407,[13],[5],[36697,59]),
    (5413,[2707,677],[5],[193]),
    (5417,[3],[5],[89]),
    (5419,[5],[17],[6634241,3]),
    (5431,[7],[14747881,43],[17]),
    (5437,[2719,5],[5],[101281,89]),
    (5441,[3],[14802241,7],[89]),
    (5443,[1361],[5],[61129,5]),
    (5449,[5],[181],[17]),
    (5471,[3],[14965921,7482961,67],[447957552824641,7]),
    (5477,[3],[5],[337]),
    (5479,[5],[61],[97]),
    (5483,[3],[5],[17]),
    (5501,[3],[61],[58073,3]),
    (5503,[43],[5],[337]),
    (5507,[3],[5],[60689,3]),
    (5519,[3],[37],[113]),
    (5521,[11],[17],[41]),
    (5527,[691],[5],[17]),
    (5531,[3],[15295981,13],[281])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,53,59,61,67,73,89,97,113,157,181,193,257,281,337,353,457,521,677,691,1009,1307,1361,2617,2707,2719,14057,15401,15817,21379,36697,58073,60689,61129,101281,224911,252641,870871,1741741,3483481,6634241,6966961,7482961,9853169,13933921,13944481,14574601,14747881,14802241,14965921,15295981,96636479113981,193272958227961,362497225684921,386545916455921,393631546143841,397210669600681,447957552824641]
  exact validated_range 5135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet108)) (union_prime primeSet109 (union_prime primeSet2 primeSet22))) (union_prime (union_prime primeSet23 (union_prime primeSet26 primeSet29)) (union_prime primeSet3 (union_prime primeSet31 primeSet35)))) (union_prime (union_prime (union_prime primeSet4 (union_prime primeSet40 primeSet41)) (union_prime primeSet48 (union_prime primeSet52 primeSet56))) (union_prime (union_prime primeSet59 (union_prime primeSet60 primeSet61)) (union_prime (union_prime primeSet63 primeSet64) (union_prime primeSet7 primeSet8))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval7 (lo : 5535 ≤ q) (hi : q < 5935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (5557,[7],[5],[17]),
    (5563,[13],[5],[1033]),
    (5569,[5],[13],[401]),
    (5573,[3],[5],[41]),
    (5581,[2791,349],[37],[113]),
    (5591,[3],[15629641,7],[17]),
    (5623,[19],[5],[42209,3]),
    (5639,[3],[1237],[313]),
    (5641,[7],[53],[506284233808081,19]),
    (5647,[353],[5],[508441691977441,157]),
    (5651,[3],[15966901,7],[143401,7]),
    (5653,[11],[5],[17]),
    (5657,[3],[5],[2895449,3]),
    (5659,[5],[313],[17]),
    (5669,[3],[16068781,541],[17]),
    (5683,[7],[5],[521531600863561,19]),
    (5689,[5],[13],[233]),
    (5693,[3],[5],[17]),
    (5701,[2851,23],[29],[528170533481401,7]),
    (5711,[3],[16307761,73],[531886105050721,37]),
    (5717,[3],[5],[534124836879961,19]),
    (5737,[19],[5],[17]),
    (5741,[3],[13],[18289,5]),
    (5743,[359],[5],[41]),
    (5749,[5],[41],[546184333551001,273092166775501,3607,11]),
    (5779,[5],[1193],[557674494389641,7]),
    (5783,[3],[5],[23201,3]),
    (5791,[181],[137],[562320950066881,6531319,5]),
    (5801,[3],[17],[3217,1609]),
    (5807,[3],[5],[113]),
    (5813,[3],[5],[233]),
    (5821,[41],[997],[19841,3]),
    (5827,[47],[5],[9209,3]),
    (5839,[5],[17046961,274951,34369,5],[17]),
    (5843,[3],[5],[26449,5]),
    (5849,[3],[17105401,1777],[41]),
    (5851,[7],[17117101,8558551,1069819,5],[268529,3]),
    (5857,[29],[5],[17]),
    (5861,[3],[17],[590006627222521,313]),
    (5867,[3],[5],[17]),
    (5869,[5],[17],[593234558157961,7]),
    (5879,[3],[17281321,211],[1756793,3]),
    (5881,[17],[13],[137]),
    (5897,[3],[5],[17]),
    (5903,[3],[5],[73]),
    (5923,[1481],[5],[73]),
    (5927,[3],[5],[1801])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,47,53,73,113,137,157,181,211,233,313,349,353,359,401,541,997,1033,1193,1237,1481,1609,1777,1801,2791,2851,3217,3607,9209,18289,19841,23201,26449,34369,42209,143401,268529,274951,1069819,1756793,2895449,6531319,8558551,15629641,15966901,16068781,16307761,17046961,17105401,17117101,17281321,273092166775501,506284233808081,508441691977441,521531600863561,528170533481401,531886105050721,534124836879961,546184333551001,557674494389641,562320950066881,590006627222521,593234558157961]
  exact validated_range 5535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet102)) (union_prime primeSet103 (union_prime primeSet109 primeSet18))) (union_prime (union_prime primeSet2 (union_prime primeSet25 primeSet26)) (union_prime primeSet27 (union_prime primeSet28 primeSet29)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet37 primeSet4)) (union_prime primeSet42 (union_prime primeSet5 primeSet50))) (union_prime (union_prime primeSet55 (union_prime primeSet60 primeSet64)) (union_prime primeSet8 (union_prime primeSet9 primeSet93))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval8 (lo : 5935 ≤ q) (hi : q < 6335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (5939,[3],[97],[622047151150921,7]),
    (5953,[13],[5],[761]),
    (5981,[3],[809],[97]),
    (5987,[3],[5],[137]),
    (6007,[751],[5],[113]),
    (6011,[3],[13],[652765083979321,151]),
    (6029,[3],[18174421,7],[1361]),
    (6037,[3019,5],[5],[17]),
    (6043,[1511],[5],[17]),
    (6047,[3],[5],[97]),
    (6053,[3],[5],[19117433,3]),
    (6067,[37],[5],[17]),
    (6073,[3037,7],[5],[23369,3]),
    (6079,[5],[13],[682807963943041,7]),
    (6089,[3],[13],[89]),
    (6091,[1523],[1789],[18713,3]),
    (6101,[3],[18611101,9305551,581597,3],[17]),
    (6113,[3],[5],[401]),
    (6121,[3061,1531],[197],[673]),
    (6131,[3],[13],[593]),
    (6133,[3067,13],[5],[193]),
    (6143,[3],[5],[714448201,13]),
    (6151,[769],[101],[337]),
    (6163,[23],[5],[17]),
    (6173,[3],[5],[17]),
    (6197,[3],[5],[17]),
    (6199,[5],[19213801,9606901,37],[738340259307601,7]),
    (6203,[3],[5],[17]),
    (6211,[1553],[61],[744073986231721,19]),
    (6217,[3109,5],[5],[17877289,5]),
    (6221,[3],[19350421,7],[5281,19]),
    (6229,[5],[953],[41]),
    (6247,[11],[5],[17]),
    (6257,[3],[5],[23473,11]),
    (6263,[3],[5],[769306941539281,61]),
    (6269,[3],[17],[1297]),
    (6271,[7],[13],[17]),
    (6277,[43],[5],[2609,3]),
    (6287,[3],[5],[41]),
    (6299,[3],[1753],[17]),
    (6301,[23],[19851301,211],[977]),
    (6311,[3],[17],[41]),
    (6317,[3],[5],[41]),
    (6323,[3],[5],[799213353474121,37]),
    (6329,[3],[20028121,2917,1459],[73])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,37,41,43,61,73,89,97,101,113,137,151,193,197,211,337,401,593,673,751,761,769,809,953,977,1297,1361,1459,1511,1523,1531,1553,1753,1789,2609,2917,3019,3037,3061,3067,3109,5281,18713,23369,23473,581597,9305551,9606901,17877289,18174421,18611101,19117433,19213801,19350421,19851301,20028121,714448201,622047151150921,652765083979321,682807963943041,738340259307601,744073986231721,769306941539281,799213353474121]
  exact validated_range 5935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet102 primeSet109)) (union_prime (union_prime primeSet110 primeSet13) (union_prime primeSet2 (union_prime primeSet25 primeSet26)))) (union_prime (union_prime (union_prime primeSet3 primeSet4) (union_prime primeSet5 primeSet61)) (union_prime (union_prime primeSet65 primeSet7) (union_prime primeSet8 (union_prime primeSet89 primeSet93))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval9 (lo : 6335 ≤ q) (hi : q < 6735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (6337,[3169,5],[5],[1129]),
    (6343,[13],[5],[17]),
    (6353,[3],[5],[1489]),
    (6359,[3],[20218441,211],[77513,3]),
    (6361,[3181,37],[20231161,7],[73]),
    (6367,[199],[5],[17]),
    (6373,[3187,797],[5],[17]),
    (6379,[5],[17],[827904823636441,413952411818221,5741,3]),
    (6389,[3],[1481],[1657]),
    (6397,[7],[5],[113]),
    (6421,[13],[29],[257]),
    (6427,[1607],[5],[233]),
    (6449,[3],[1297],[97]),
    (6451,[1613],[73],[17]),
    (6469,[5],[13],[17]),
    (6473,[3],[5],[5657,3]),
    (6481,[7],[17],[41]),
    (6491,[3],[853],[1297]),
    (6521,[3],[13],[929]),
    (6529,[5],[2273,3],[908566414160641,1657]),
    (6547,[1637],[5],[17]),
    (6551,[3],[41],[569]),
    (6553,[29],[5],[17]),
    (6563,[3],[5],[41]),
    (6569,[3],[41],[5336993,3]),
    (6571,[53],[29],[17]),
    (6577,[11],[5],[17]),
    (6581,[3],[21654781,199],[17]),
    (6599,[3],[13],[2017]),
    (6607,[7],[5],[952768151848801,476384075924401,19553,3]),
    (6619,[5],[21905581,157],[959708914083961,7]),
    (6637,[3319,5],[5],[353]),
    (6653,[3],[5],[73]),
    (6659,[3],[2417,3],[983118942141481,313]),
    (6661,[3331,7],[13],[1097]),
    (6673,[47],[5],[17]),
    (6679,[5],[653],[17]),
    (6689,[3],[73],[17]),
    (6691,[7],[37],[1361]),
    (6701,[3],[53],[1297]),
    (6703,[419],[5],[137]),
    (6709,[5],[89],[1012980702041881,7]),
    (6719,[3],[17],[401]),
    (6733,[7],[5],[641])]
  let known : List ℕ := [3,5,7,11,13,17,29,37,41,47,53,73,89,97,113,137,157,199,211,233,257,313,353,401,419,569,641,653,797,853,929,1097,1129,1297,1361,1481,1489,1607,1613,1637,1657,2017,2273,2417,3169,3181,3187,3319,3331,5657,5741,19553,77513,5336993,20218441,20231161,21654781,21905581,413952411818221,476384075924401,827904823636441,908566414160641,952768151848801,959708914083961,983118942141481,1012980702041881]
  exact validated_range 6335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet103 primeSet109)) (union_prime (union_prime primeSet110 primeSet13) (union_prime primeSet2 (union_prime primeSet25 primeSet3)))) (union_prime (union_prime (union_prime primeSet33 primeSet4) (union_prime primeSet5 (union_prime primeSet6 primeSet65))) (union_prime (union_prime primeSet66 primeSet7) (union_prime primeSet8 (union_prime primeSet9 primeSet93))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval10 (lo : 6735 ≤ q) (hi : q < 7135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (6737,[3],[5],[270913,7]),
    (6761,[3],[53],[313]),
    (6763,[19],[5],[896633,3]),
    (6779,[3],[17],[41]),
    (6781,[3391,53],[13],[17]),
    (6791,[3],[13],[17]),
    (6793,[43],[5],[1064673544616401,7]),
    (6803,[3],[5],[41]),
    (6823,[853],[5],[97]),
    (6827,[3],[5],[449]),
    (6829,[5],[23317621,37],[881]),
    (6833,[3],[5],[41]),
    (6841,[11],[23399641,7],[89]),
    (6857,[3],[5],[449]),
    (6863,[3],[5],[1201]),
    (6869,[3],[13],[1113125340975961,37]),
    (6871,[859],[23605321,13],[881]),
    (6883,[1721],[5],[17]),
    (6899,[3],[23798101,11899051,11],[64153,32077,43]),
    (6907,[11],[5],[1137962179404601,211]),
    (6911,[3],[13],[17]),
    (6917,[3],[5],[17]),
    (6947,[3],[5],[32383433,3]),
    (6949,[5],[17],[23521313,3]),
    (6959,[3],[101],[241]),
    (6961,[59],[41],[17]),
    (6967,[13],[5],[41]),
    (6971,[3],[24297421,12148711,1518589,5],[199721,3]),
    (6977,[3],[5],[137]),
    (6983,[3],[5],[26737,29]),
    (6991,[19],[17],[193]),
    (6997,[3499,5],[5],[41]),
    (7001,[3],[29],[1201186147014001,438223,61]),
    (7013,[3],[5],[17]),
    (7019,[3],[53],[17]),
    (7027,[7],[5],[4289,3]),
    (7039,[5],[593],[1227478418622721,7]),
    (7043,[3],[5],[89]),
    (7057,[3529,5],[5],[17]),
    (7069,[5],[24985381,12492691,3123173,3],[56897,3]),
    (7079,[3],[53],[41]),
    (7103,[3],[5],[73]),
    (7109,[3],[2273,3],[1277038707985081,7]),
    (7121,[3],[1093],[17]),
    (7127,[3],[5],[1290021770434321,19]),
    (7129,[5],[13],[3769,5])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,53,59,61,73,89,97,101,137,193,211,241,313,449,593,853,859,881,1093,1201,1721,2273,3391,3499,3529,3769,4289,26737,32077,56897,64153,199721,270913,438223,896633,1518589,3123173,11899051,12148711,12492691,23317621,23399641,23521313,23605321,23798101,24297421,24985381,32383433,1064673544616401,1113125340975961,1137962179404601,1201186147014001,1227478418622721,1277038707985081,1290021770434321]
  exact validated_range 6735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet102 (union_prime primeSet105 primeSet11))) (union_prime (union_prime primeSet110 (union_prime primeSet2 primeSet27)) (union_prime primeSet28 (union_prime primeSet3 primeSet31)))) (union_prime (union_prime (union_prime primeSet4 (union_prime primeSet40 primeSet42)) (union_prime primeSet48 (union_prime primeSet5 primeSet52))) (union_prime (union_prime primeSet56 (union_prime primeSet6 primeSet62)) (union_prime (union_prime primeSet66 primeSet67) (union_prime primeSet9 primeSet93))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval11 (lo : 7135 ≤ q) (hi : q < 7535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (7151,[3],[29],[20216641,83]),
    (7159,[5],[25625641,7],[17]),
    (7177,[37],[5],[67121,3]),
    (7187,[3],[5],[18994169,3]),
    (7193,[3],[5],[17]),
    (7207,[17],[5],[857]),
    (7211,[3],[25999261,43],[97]),
    (7213,[3607,11],[5],[41]),
    (7219,[5],[409],[41]),
    (7229,[3],[17],[28001,3]),
    (7237,[7],[5],[73]),
    (7243,[1811],[5],[41]),
    (7247,[3],[5],[1379123153171041,43]),
    (7253,[3],[5],[1383696091454041,16447,257]),
    (7283,[3],[5],[172993,67]),
    (7297,[41],[5],[353]),
    (7307,[3],[5],[641]),
    (7309,[5],[61],[1426927316116681,713463658058341,193]),
    (7321,[7],[613],[569]),
    (7331,[3],[17],[409]),
    (7333,[19],[5],[267116281,151]),
    (7349,[3],[29],[577]),
    (7351,[919],[157],[73]),
    (7369,[5],[37],[17]),
    (7393,[3697,43],[5],[17]),
    (7411,[17],[1657],[1605761,3]),
    (7417,[3709,5],[5],[1513153965674161,7]),
    (7433,[3],[5],[4049,3]),
    (7451,[3],[27758701,463],[4687686217,157]),
    (7457,[3],[5],[257]),
    (7459,[5],[17],[41]),
    (7477,[3739,5],[5],[1562714086384921,67]),
    (7481,[3],[2677,13],[4129,5]),
    (7487,[3],[5],[51521,3]),
    (7489,[5],[28042561,14021281,11],[17]),
    (7499,[3],[29],[17]),
    (7507,[1877],[5],[313]),
    (7517,[3],[5],[41]),
    (7523,[3],[5],[17]),
    (7529,[3],[521],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,61,67,73,83,97,151,157,193,257,313,353,409,463,521,569,577,613,641,857,919,1657,1811,1877,2677,3607,3697,3709,3739,4049,4129,16447,28001,51521,67121,172993,1605761,14021281,18994169,20216641,25625641,25999261,27758701,28042561,267116281,4687686217,713463658058341,1379123153171041,1383696091454041,1426927316116681,1513153965674161,1562714086384921]
  exact validated_range 7135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet104 primeSet106))) (union_prime (union_prime primeSet11 (union_prime primeSet110 primeSet122)) (union_prime primeSet2 (union_prime primeSet24 primeSet27)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet30 primeSet32)) (union_prime primeSet39 (union_prime primeSet5 primeSet52))) (union_prime (union_prime primeSet63 (union_prime primeSet65 primeSet67)) (union_prime primeSet7 (union_prime primeSet9 primeSet93))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval12 (lo : 7535 ≤ q) (hi : q < 7935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (7537,[3769,5],[5],[4100177,3]),
    (7541,[3],[28433341,7],[41]),
    (7547,[3],[5],[41]),
    (7549,[5],[53],[1201]),
    (7559,[3],[28569241,13],[10294337,3]),
    (7561,[19],[13],[3313,1657]),
    (7573,[7],[5],[17]),
    (7577,[3],[5],[89]),
    (7583,[3],[5],[1653233619284161,19]),
    (7589,[3],[28796461,14398231,71],[113]),
    (7591,[13],[37],[17]),
    (7603,[1901],[5],[5297209,5]),
    (7607,[3],[5],[17]),
    (7621,[37],[181],[62761,7]),
    (7639,[5],[13],[653929,5]),
    (7643,[3],[5],[73]),
    (7649,[3],[13],[488441,3]),
    (7669,[5],[113],[17]),
    (7673,[3],[5],[6402953,3]),
    (7681,[23],[29498881,7],[41]),
    (7687,[31],[5],[73]),
    (7691,[3],[13],[89]),
    (7699,[5],[41],[17]),
    (7703,[3],[5],[17]),
    (7717,[17],[5],[401]),
    (7723,[1931],[5],[16433,3]),
    (7727,[3],[5],[17]),
    (7741,[7],[29961541,13],[1795387818266281,897693909133141,11]),
    (7753,[3877,7],[5],[113]),
    (7757,[3],[5],[1810277568880201,37]),
    (7759,[5],[30101041,15050521,7525261,3762631,47],[7673,3]),
    (7789,[5],[29],[73]),
    (7793,[3],[5],[41]),
    (7817,[3],[5],[41]),
    (7823,[3],[5],[1872678935025121,7]),
    (7829,[3],[30646621,15323311,127],[17]),
    (7841,[3],[17],[113]),
    (7853,[3],[5],[32057,3]),
    (7867,[7],[5],[1915166802258361,157]),
    (7873,[127],[5],[17]),
    (7877,[3],[5],[1924923108571321,37]),
    (7879,[5],[97],[17]),
    (7883,[3],[5],[269473,67]),
    (7901,[3],[17],[857]),
    (7907,[3],[5],[17]),
    (7919,[3],[61],[2137,1069]),
    (7927,[991],[5],[41]),
    (7933,[],[5],[89])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,31,37,41,47,53,61,67,71,73,89,97,113,127,157,181,401,857,991,1069,1201,1657,1901,1931,2137,3313,3769,3877,7673,16433,32057,62761,269473,488441,653929,3762631,4100177,5297209,6402953,7525261,10294337,14398231,15050521,15323311,28433341,28569241,28796461,29498881,29961541,30101041,30646621,897693909133141,1653233619284161,1795387818266281,1810277568880201,1872678935025121,1915166802258361,1924923108571321]
  exact validated_range 7535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet110 (union_prime primeSet16 primeSet24))) (union_prime (union_prime primeSet28 (union_prime primeSet3 primeSet31)) (union_prime (union_prime primeSet4 primeSet42) (union_prime primeSet45 primeSet47)))) (union_prime (union_prime (union_prime primeSet5 (union_prime primeSet56 primeSet57)) (union_prime (union_prime primeSet58 primeSet59) (union_prime primeSet6 primeSet60))) (union_prime (union_prime primeSet61 (union_prime primeSet63 primeSet64)) (union_prime (union_prime primeSet67 primeSet68) (union_prime primeSet9 primeSet93))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval13 (lo : 7935 ≤ q) (hi : q < 8335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (7937,[3],[5],[17]),
    (7949,[3],[37],[919817,3]),
    (7951,[7],[13],[41]),
    (7963,[11],[5],[257]),
    (7993,[7],[5],[2473,1237]),
    (8009,[3],[32072041,397],[17]),
    (8011,[2003],[17],[2897,3]),
    (8017,[19],[5],[2065463566649761,33313928494351,11]),
    (8039,[3],[13],[17]),
    (8053,[4027,19],[5],[2102813713977241,7]),
    (8059,[5],[1013],[2109087644122681,613]),
    (8069,[3],[32554381,7],[6737,3]),
    (8081,[3],[13],[73]),
    (8087,[3],[5],[89]),
    (8089,[5],[32715961,127],[281]),
    (8093,[3],[5],[73]),
    (8101,[4051,1013],[521],[17]),
    (8111,[3],[32894161,7],[17]),
    (8117,[3],[5],[17]),
    (8123,[3],[5],[2176886656315321,7]),
    (8147,[3],[5],[11617,37]),
    (8161,[7],[29],[1321]),
    (8167,[1021],[5],[233]),
    (8171,[3],[37],[1055809,5]),
    (8179,[5],[641],[17]),
    (8191,[],[41],[2250700503367681,19]),
    (8209,[5],[41],[17]),
    (8219,[3],[29],[17]),
    (8221,[4111,257],[13],[91433,3]),
    (8231,[3],[33874681,19],[113]),
    (8233,[23],[5],[6128113,557]),
    (8237,[3],[5],[17]),
    (8243,[3],[5],[17]),
    (8263,[1033],[5],[313]),
    (8269,[5],[34188181,7],[2337663371801161,3972280723,17]),
    (8273,[3],[5],[2342189887957921,4513,37]),
    (8287,[7],[5],[17]),
    (8291,[3],[41],[233]),
    (8293,[11],[5],[113]),
    (8297,[3],[5],[1321]),
    (8311,[1039],[29],[17]),
    (8317,[4159,5],[5],[1409]),
    (8329,[5],[34686121,43],[89])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,73,89,113,127,233,257,281,313,397,521,557,613,641,1013,1021,1033,1039,1237,1321,1409,2003,2473,2897,4027,4051,4111,4159,4513,6737,11617,91433,919817,1055809,6128113,32072041,32554381,32715961,32894161,33874681,34188181,34686121,3972280723,33313928494351,2065463566649761,2102813713977241,2109087644122681,2176886656315321,2250700503367681,2337663371801161,2342189887957921]
  exact validated_range 7935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet103 primeSet106))) (union_prime (union_prime primeSet108 (union_prime primeSet11 primeSet110)) (union_prime primeSet15 (union_prime primeSet2 primeSet20)))) (union_prime (union_prime (union_prime primeSet3 primeSet34) (union_prime primeSet4 (union_prime primeSet49 primeSet50))) (union_prime (union_prime primeSet6 (union_prime primeSet68 primeSet7)) (union_prime primeSet8 (union_prime primeSet93 primeSet94))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval14 (lo : 8335 ≤ q) (hi : q < 8735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (8353,[4177,2089],[5],[2434108483333441,4513,37]),
    (8363,[3],[5],[2969,3]),
    (8369,[3],[29],[2452812076452961,7]),
    (8377,[59],[5],[2462204190454321,19]),
    (8387,[3],[5],[112097,3]),
    (8389,[5],[3793,7],[17]),
    (8419,[5],[13],[41]),
    (8423,[3],[5],[17]),
    (8429,[3],[13],[4057,2029]),
    (8431,[17],[35540881,13],[113]),
    (8443,[2111,3],[5],[41]),
    (8447,[3],[5],[17]),
    (8461,[4231,23],[97],[2562458169483721,157]),
    (8467,[29],[5],[89]),
    (8501,[3],[1637],[41]),
    (8513,[3],[5],[457]),
    (8521,[4261,2131,13],[17],[623041,7]),
    (8527,[13],[5],[46126361,3]),
    (8537,[3],[5],[1489]),
    (8539,[5],[601],[2658263686329721,1870951,17]),
    (8543,[3],[5],[17]),
    (8563,[2141,3],[5],[73]),
    (8573,[3],[5],[6165017,3]),
    (8581,[7],[17],[89]),
    (8597,[3],[5],[2731226460455641,37]),
    (8599,[5],[89],[16673,3]),
    (8609,[3],[53],[233]),
    (8623,[7],[5],[449]),
    (8627,[3],[5],[17]),
    (8629,[5],[937],[2772119068924441,219829,5]),
    (8641,[29],[73],[137]),
    (8647,[23],[5],[2795321985115441,19]),
    (8663,[3],[5],[4817,3]),
    (8669,[3],[53],[8513,3]),
    (8677,[4339,5],[5],[73]),
    (8681,[3],[3701,3],[3761,3]),
    (8689,[5],[13],[17]),
    (8693,[3],[5],[2855280128463001,1427640064231501,11]),
    (8699,[3],[661],[1563137,3]),
    (8707,[7],[5],[182209,5]),
    (8713,[4357,2179,5],[5],[17]),
    (8719,[5],[38010481,19005241,757],[17]),
    (8731,[37],[13],[2905533969095161,1487359,5])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,53,59,73,89,97,113,137,157,233,449,457,601,661,757,937,1489,1637,2029,2089,2111,2131,2141,2179,2969,3701,3761,3793,4057,4177,4231,4261,4339,4357,4513,4817,8513,16673,112097,182209,219829,623041,1487359,1563137,1870951,6165017,19005241,35540881,38010481,46126361,1427640064231501,2434108483333441,2452812076452961,2462204190454321,2562458169483721,2658263686329721,2731226460455641,2772119068924441,2795321985115441,2855280128463001,2905533969095161]
  exact validated_range 8335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet11 (union_prime primeSet110 primeSet111))) (union_prime (union_prime primeSet12 (union_prime primeSet17 primeSet2)) (union_prime (union_prime primeSet24 primeSet3) (union_prime primeSet36 primeSet39)))) (union_prime (union_prime (union_prime primeSet4 (union_prime primeSet40 primeSet47)) (union_prime (union_prime primeSet5 primeSet51) (union_prime primeSet52 primeSet53))) (union_prime (union_prime primeSet59 (union_prime primeSet6 primeSet65)) (union_prime (union_prime primeSet69 primeSet70) (union_prime primeSet8 primeSet94))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval15 (lo : 8735 ≤ q) (hi : q < 9135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (8737,[17],[5],[29058137,3]),
    (8741,[3],[13],[4565289721,7]),
    (8747,[3],[5],[17]),
    (8753,[3],[5],[17]),
    (8761,[13],[38377561,19188781,9594391,17],[29009,3]),
    (8779,[5],[38535421,19267711,109],[11953,43]),
    (8783,[3],[5],[2975373806052961,6907,11]),
    (8803,[71],[5],[182713,7]),
    (8807,[3],[5],[577]),
    (8819,[3],[13],[3024456724303561,37]),
    (8821,[11],[53],[17]),
    (8831,[3],[38993281,19],[17]),
    (8837,[3],[5],[1721]),
    (8839,[5],[433],[3051986019891121,37]),
    (8849,[3],[37],[17]),
    (8861,[3],[13],[4057,2029]),
    (8863,[277],[5],[89]),
    (8867,[3],[5],[401]),
    (8887,[11],[5],[193]),
    (8893,[4447,139],[5],[17]),
    (8923,[23],[5],[17]),
    (8929,[5],[17],[179897,3]),
    (8933,[3],[5],[17]),
    (8941,[17],[39970741,7],[41]),
    (8951,[3],[337],[17]),
    (8963,[3],[5],[10932881,3]),
    (8969,[3],[40221481,7],[73]),
    (8971,[2243,3],[109],[97]),
    (8999,[3],[97],[257]),
    (9001,[7],[13],[17]),
    (9007,[563],[5],[5273,3]),
    (9011,[3],[41],[4528721,3]),
    (9013,[4507,7],[5],[1721]),
    (9029,[3],[41],[17]),
    (9041,[3],[40869841,13],[89]),
    (9043,[7],[5],[52697,3]),
    (9049,[5],[40942201,7],[30313,23]),
    (9059,[3],[37],[17]),
    (9067,[2267,3],[5],[3379282250809561,22369,5]),
    (9091,[2273,3],[17],[961633,283]),
    (9103,[569],[5],[17]),
    (9109,[5],[41486941,7],[113]),
    (9127,[7],[5],[17]),
    (9133,[4567,571],[5],[728969,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,37,41,43,53,71,73,89,97,109,113,139,193,257,277,283,337,401,433,563,569,571,577,1721,2029,2243,2267,2273,4057,4447,4507,4567,5273,6907,11953,22369,29009,30313,52697,179897,182713,728969,961633,4528721,9594391,10932881,19188781,19267711,29058137,38377561,38535421,38993281,39970741,40221481,40869841,40942201,41486941,4565289721,2975373806052961,3024456724303561,3051986019891121,3379282250809561]
  exact validated_range 8735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet102 (union_prime primeSet106 primeSet11))) (union_prime (union_prime primeSet111 (union_prime primeSet122 primeSet13)) (union_prime (union_prime primeSet15 primeSet2) (union_prime primeSet21 primeSet26)))) (union_prime (union_prime (union_prime primeSet28 (union_prime primeSet31 primeSet39)) (union_prime primeSet49 (union_prime primeSet5 primeSet57))) (union_prime (union_prime primeSet6 (union_prime primeSet61 primeSet62)) (union_prime (union_prime primeSet65 primeSet69) (union_prime primeSet70 primeSet94))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval16 (lo : 9135 ≤ q) (hi : q < 9535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (9137,[3],[5],[17]),
    (9151,[11],[41870401,7],[97]),
    (9157,[19],[5],[41]),
    (9161,[3],[61],[17]),
    (9173,[3],[5],[3540100393778521,7]),
    (9181,[4591,7],[29],[41]),
    (9187,[2297,3],[5],[41]),
    (9199,[5],[13],[17]),
    (9203,[3],[5],[28297,14149,5]),
    (9209,[3],[13],[3596001764936881,7]),
    (9221,[3],[293],[193]),
    (9227,[3],[5],[3624199422112921,661]),
    (9239,[3],[29],[17]),
    (9241,[4621,2311,17],[42698041,97],[433]),
    (9257,[3],[5],[17]),
    (9277,[4639,5],[5],[3213377,3]),
    (9281,[3],[37],[73]),
    (9283,[11],[5],[3712986807489961,37]),
    (9293,[3],[5],[41]),
    (9311,[3],[89],[3757987324633921,37]),
    (9319,[5],[43421881,7],[9985057,41]),
    (9323,[3],[5],[2417,3]),
    (9337,[7],[5],[449]),
    (9341,[3],[109],[17]),
    (9343,[73],[5],[3881,3]),
    (9349,[5],[797],[1217]),
    (9371,[3],[17],[2897,3]),
    (9377,[3],[5],[2609,3]),
    (9391,[587],[13],[241]),
    (9397,[37],[5],[89]),
    (9403,[2351,3],[5],[17]),
    (9413,[3],[5],[1361]),
    (9419,[3],[44358781,13],[1993]),
    (9421,[7],[41],[521]),
    (9431,[3],[17],[13633,17]),
    (9433,[53],[5],[17]),
    (9437,[3],[5],[17]),
    (9439,[5],[17],[73]),
    (9461,[3],[641],[17]),
    (9463,[7],[5],[137]),
    (9467,[3],[5],[17]),
    (9473,[3],[5],[97]),
    (9479,[3],[5009,3],[2441,3]),
    (9491,[3],[601],[4057120416902281,4736653,13]),
    (9497,[3],[5],[1217]),
    (9511,[29],[13],[17]),
    (9521,[3],[13],[337]),
    (9533,[3],[5],[15641,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,53,61,73,89,97,109,137,193,241,293,337,433,449,521,587,601,641,661,797,1217,1361,1993,2297,2311,2351,2417,2441,2609,2897,3881,4591,4621,4639,5009,13633,14149,15641,28297,3213377,4736653,9985057,41870401,42698041,43421881,44358781,3540100393778521,3596001764936881,3624199422112921,3712986807489961,3757987324633921,4057120416902281]
  exact validated_range 9135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 primeSet103)) (union_prime (union_prime primeSet11 primeSet111) (union_prime primeSet12 (union_prime primeSet2 primeSet22)))) (union_prime (union_prime (union_prime primeSet23 primeSet27) (union_prime primeSet4 (union_prime primeSet56 primeSet6))) (union_prime (union_prime primeSet61 primeSet7) (union_prime primeSet70 (union_prime primeSet8 primeSet94))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval17 (lo : 9535 ≤ q) (hi : q < 9935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (9539,[3],[45496261,7],[17]),
    (9547,[7],[5],[337]),
    (9551,[3],[1613],[449]),
    (9587,[3],[5],[113]),
    (9601,[4801,7],[17],[353]),
    (9613,[11],[5],[17]),
    (9619,[5],[46262581,43],[1256009,3]),
    (9623,[3],[5],[113]),
    (9629,[3],[46358821,19],[9929089,5]),
    (9631,[7],[46378081,23189041,11594521,19],[17]),
    (9643,[2411,3],[5],[281]),
    (9649,[5],[61],[41]),
    (9661,[4831,151],[2801,3],[1127969,3]),
    (9677,[3],[5],[4384630176930121,7]),
    (9679,[5],[701],[41]),
    (9689,[3],[46938361,23469181,11],[89]),
    (9697,[13],[5],[23369,3]),
    (9719,[3],[13],[73]),
    (9721,[4861,11],[47248921,7],[4464920976830641,397]),
    (9733,[157],[5],[17]),
    (9739,[5],[6553,29],[17]),
    (9743,[3],[5],[17]),
    (9749,[3],[41],[17]),
    (9767,[3],[5],[17]),
    (9769,[5],[641],[673]),
    (9781,[67],[13],[1697]),
    (9787,[2447,3],[5],[113]),
    (9791,[3],[47931841,7],[1409]),
    (9803,[3],[5],[13441,11]),
    (9811,[11],[37],[17]),
    (9817,[4909,5],[5],[17]),
    (9829,[5],[1801],[2119913,3]),
    (9833,[3],[5],[73]),
    (9839,[3],[17],[4685693170329121,7]),
    (9851,[3],[48521101,7],[17]),
    (9857,[3],[5],[368633,3]),
    (9859,[5],[13],[11382353,3]),
    (9871,[617],[61],[641]),
    (9883,[7],[5],[233]),
    (9887,[3],[5],[4777801923583681,7]),
    (9901,[4951,619],[13],[1607513,3]),
    (9907,[2477,3],[5],[2788529,3]),
    (9923,[3],[5],[4847769586916521,7]),
    (9929,[3],[113],[9383281,379]),
    (9931,[13],[41],[89])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,61,67,73,89,113,151,157,233,281,337,353,379,397,449,617,619,641,673,701,1409,1613,1697,1801,2411,2447,2477,2801,4801,4831,4861,4909,4951,6553,13441,23369,368633,1127969,1256009,1607513,2119913,2788529,9383281,9929089,11382353,11594521,23189041,23469181,45496261,46262581,46358821,46378081,46938361,47248921,47931841,48521101,4384630176930121,4464920976830641,4685693170329121,4777801923583681,4847769586916521]
  exact validated_range 9535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet104)) (union_prime primeSet111 (union_prime primeSet12 primeSet15))) (union_prime (union_prime primeSet2 (union_prime primeSet22 primeSet26)) (union_prime primeSet4 (union_prime primeSet43 primeSet5)))) (union_prime (union_prime (union_prime primeSet50 (union_prime primeSet51 primeSet52)) (union_prime primeSet54 (union_prime primeSet55 primeSet61))) (union_prime (union_prime primeSet62 (union_prime primeSet66 primeSet7)) (union_prime (union_prime primeSet70 primeSet71) (union_prime primeSet8 primeSet94))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval18 (lo : 9935 ≤ q) (hi : q < 10335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (9941,[3],[17],[97]),
    (9949,[5],[17],[41]),
    (9967,[7],[5],[4934325981852961,61]),
    (9973,[4987,29],[5],[850897,59]),
    (10007,[3],[5],[41]),
    (10009,[5],[17],[1609]),
    (10037,[3],[5],[769]),
    (10039,[5],[257],[17]),
    (10061,[3],[109],[8369,3]),
    (10067,[3],[5],[742993,7]),
    (10069,[5],[50692381,13],[89]),
    (10079,[3],[5153,3],[17]),
    (10091,[3],[89],[5184499405707481,7]),
    (10093,[7],[5],[3089,3]),
    (10099,[5],[50994901,7],[1033]),
    (10103,[3],[5],[2689,5]),
    (10111,[79],[17],[2349209,3]),
    (10133,[3],[5],[72313,11]),
    (10139,[3],[51399661,1213],[5283850199030521,7]),
    (10141,[11],[1361],[17]),
    (10151,[3],[51521401,2887,19],[17]),
    (10159,[5],[41],[409]),
    (10163,[3],[5],[5334057667895881,19]),
    (10169,[3],[37],[73]),
    (10177,[7],[5],[5363510095413121,10776549211,11]),
    (10181,[3],[37],[17]),
    (10193,[3],[5],[3049,5]),
    (10211,[3],[101],[22369,5]),
    (10223,[3],[5],[41]),
    (10243,[13],[5],[17]),
    (10247,[3],[5],[41]),
    (10253,[3],[5],[17]),
    (10259,[3],[41],[17]),
    (10267,[17],[5],[1049]),
    (10271,[3],[52746721,7],[73]),
    (10273,[11],[5],[222361,7]),
    (10289,[3],[17],[5603542539258721,61]),
    (10301,[3],[13],[113]),
    (10303,[7],[5],[73]),
    (10313,[3],[5],[433]),
    (10321,[13],[53261521,19],[17]),
    (10331,[3],[541],[2281,7]),
    (10333,[5167,17],[5],[241])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,59,61,73,79,89,97,101,109,113,241,257,409,433,541,769,1033,1049,1213,1361,1609,2281,2689,2887,3049,3089,4987,5153,5167,8369,22369,72313,222361,742993,850897,2349209,50692381,50994901,51399661,51521401,52746721,53261521,10776549211,4934325981852961,5184499405707481,5283850199030521,5334057667895881,5363510095413121,5603542539258721]
  exact validated_range 9935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet102 (union_prime primeSet111 primeSet12))) (union_prime (union_prime primeSet122 primeSet17) (union_prime primeSet2 (union_prime primeSet26 primeSet3)))) (union_prime (union_prime (union_prime primeSet32 primeSet4) (union_prime primeSet40 (union_prime primeSet48 primeSet5))) (union_prime (union_prime primeSet6 (union_prime primeSet7 primeSet71)) (union_prime primeSet8 (union_prime primeSet90 primeSet94))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval19 (lo : 10335 ≤ q) (hi : q < 10735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (10337,[3],[5],[281]),
    (10343,[3],[5],[5722108692783601,7]),
    (10357,[5179,5],[5],[5753152807483801,7]),
    (10369,[5],[13],[2617,7]),
    (10391,[3],[17],[41517307681,23]),
    (10399,[5],[29],[22937,3]),
    (10427,[3],[5],[5910272411592121,7]),
    (10429,[5],[1229],[17]),
    (10433,[3],[5],[96401,3]),
    (10453,[5227,1307],[5],[17]),
    (10457,[3],[5],[17]),
    (10459,[5],[17],[36497,3]),
    (10463,[3],[5],[17]),
    (10477,[13],[5],[929]),
    (10487,[3],[5],[17]),
    (10499,[3],[13],[41]),
    (10501,[59],[1873],[11369,3]),
    (10513,[7],[5],[57187530481,93937,13]),
    (10529,[3],[55429921,37],[2089]),
    (10531,[2633,3],[829],[17]),
    (10559,[3],[1009],[17]),
    (10567,[1321],[5],[2617,7]),
    (10589,[3],[56063461,7],[17]),
    (10597,[7],[5],[52289,3]),
    (10601,[3],[56190601,13],[257]),
    (10607,[3],[5],[73]),
    (10613,[3],[5],[6343408229110681,67]),
    (10627,[2657,3],[5],[17]),
    (10631,[3],[29],[6386552357910961,3769,5]),
    (10639,[5],[13],[953]),
    (10651,[2663,3],[41],[17]),
    (10657,[73],[5],[17]),
    (10663,[43],[5],[41]),
    (10667,[3],[5],[17]),
    (10687,[167],[5],[41]),
    (10691,[3],[13],[17]),
    (10709,[3],[449],[73]),
    (10711,[13],[57362761,28681381,3637,17],[6580972584360721,3290486292180361,11]),
    (10723,[7],[5],[6610513984143721,29389,5]),
    (10729,[5],[53],[17]),
    (10733,[3],[5],[593])]
  let known : List ℕ := [3,5,7,11,13,17,23,29,37,41,43,53,59,67,73,167,257,281,449,593,829,929,953,1009,1229,1307,1321,1873,2089,2617,2633,2657,2663,3637,3769,5179,5227,11369,22937,29389,36497,52289,93937,96401,28681381,55429921,56063461,56190601,57362761,41517307681,57187530481,3290486292180361,5722108692783601,5753152807483801,5910272411592121,6343408229110681,6386552357910961,6580972584360721,6610513984143721]
  exact validated_range 10335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet107 (union_prime primeSet111 primeSet12))) (union_prime (union_prime primeSet2 (union_prime primeSet20 primeSet26)) (union_prime primeSet28 (union_prime primeSet29 primeSet3)))) (union_prime (union_prime (union_prime primeSet30 (union_prime primeSet34 primeSet35)) (union_prime primeSet4 (union_prime primeSet5 primeSet6))) (union_prime (union_prime primeSet67 (union_prime primeSet7 primeSet71)) (union_prime primeSet9 (union_prime primeSet91 primeSet94))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval20 (lo : 10735 ≤ q) (hi : q < 11135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (10739,[3],[57663061,19],[41]),
    (10753,[19],[5],[17]),
    (10771,[2693,3],[29],[8273,3]),
    (10781,[3],[241],[89]),
    (10789,[5],[53],[761]),
    (10799,[3],[17],[193]),
    (10831,[677],[73],[17]),
    (10837,[5419,5],[5],[17]),
    (10847,[3],[5],[91129,5]),
    (10853,[3],[5],[241]),
    (10859,[3],[17],[21720233,3]),
    (10861,[5431,7],[157],[17]),
    (10867,[11],[5],[73]),
    (10883,[3],[5],[7013979965208361,7591,13]),
    (10889,[3],[13],[17]),
    (10891,[7],[59306941,19],[1097]),
    (10903,[29],[5],[41]),
    (10909,[5],[37],[41]),
    (10937,[3],[5],[7154229253842481,7]),
    (10939,[5],[97],[17]),
    (10949,[3],[59940301,79],[36473,3]),
    (10957,[5479,5],[5],[17]),
    (10973,[3],[5],[17]),
    (10979,[3],[29],[113]),
    (10987,[41],[5],[257]),
    (10993,[23],[5],[281833,7]),
    (11003,[3],[5],[7649,3]),
    (11027,[3],[5],[13963673,3]),
    (11047,[1381],[5],[257]),
    (11057,[3],[5],[69737,3]),
    (11059,[5],[113],[17]),
    (11069,[3],[37],[17]),
    (11071,[173],[13],[586801,181]),
    (11083,[17],[5],[2441,3]),
    (11087,[3],[5],[137]),
    (11093,[3],[5],[17]),
    (11113,[5557,7],[5],[89]),
    (11117,[3],[5],[7636958436180361,19]),
    (11119,[5],[29],[7642455616764961,7]),
    (11131,[11],[17],[7675501048251961,12613,7])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,53,73,79,89,97,113,137,157,173,181,193,241,257,677,761,1097,1381,2441,2693,5419,5431,5479,5557,7591,7649,8273,12613,36473,69737,91129,281833,586801,13963673,21720233,57663061,59306941,59940301,7013979965208361,7154229253842481,7636958436180361,7642455616764961,7675501048251961]
  exact validated_range 10735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet104 (union_prime primeSet111 primeSet13))) (union_prime (union_prime primeSet16 primeSet17) (union_prime primeSet2 (union_prime primeSet21 primeSet29)))) (union_prime (union_prime (union_prime primeSet3 primeSet32) (union_prime primeSet34 (union_prime primeSet4 primeSet42))) (union_prime (union_prime primeSet47 (union_prime primeSet66 primeSet7)) (union_prime primeSet72 (union_prime primeSet94 primeSet95))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval21 (lo : 11135 ≤ q) (hi : q < 11535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (11149,[5],[13],[41]),
    (11159,[3],[13],[73]),
    (11161,[5581,2791,349],[41],[17]),
    (11171,[3],[62395621,79],[17]),
    (11173,[37],[5],[1913]),
    (11177,[3],[5],[17]),
    (11197,[11],[5],[7859170618275241,7]),
    (11213,[3],[5],[4721,3]),
    (11239,[5],[63157561,13],[17]),
    (11243,[3],[5],[7481,3]),
    (11251,[29],[5897,3],[89]),
    (11257,[13],[5],[105769,5]),
    (11261,[3],[63405061,7],[41]),
    (11273,[3],[5],[17]),
    (11279,[3],[13],[17]),
    (11287,[17],[5],[8114917417192081,7]),
    (11299,[5],[63833701,31916851,11],[97]),
    (11311,[7],[1097],[937]),
    (11317,[5659,5],[5],[449]),
    (11321,[3],[6221,3],[1129]),
    (11329,[5],[64173121,13],[281]),
    (11351,[3],[29],[8300542910365201,7]),
    (11353,[7],[5],[761]),
    (11369,[3],[17],[113]),
    (11383,[1423],[5],[26393,3]),
    (11393,[3],[5],[313]),
    (11399,[3],[1877],[17]),
    (11411,[3],[17],[198953,3]),
    (11423,[3],[5],[56524249,5]),
    (11437,[7],[5],[3169,5]),
    (11443,[2861,3],[5],[17]),
    (11447,[3],[5],[8584929550524241,103]),
    (11467,[47],[5],[17]),
    (11471,[3],[13],[73]),
    (11483,[3],[5],[17]),
    (11489,[3],[41],[9697,13]),
    (11491,[13],[4457,3],[2129,3]),
    (11497,[5749,5],[5],[977]),
    (11503,[719],[5],[8754160071371041,37]),
    (11519,[3],[66343681,33171841,11],[2031937,263]),
    (11527,[11],[5],[3617,3])]
  let known : List ℕ := [3,5,7,11,13,17,29,37,41,47,73,79,89,97,103,113,263,281,313,349,449,719,761,937,977,1097,1129,1423,1877,1913,2129,2791,2861,3169,3617,4457,4721,5581,5659,5749,5897,6221,7481,9697,26393,105769,198953,2031937,31916851,33171841,56524249,62395621,63157561,63405061,63833701,64173121,66343681,7859170618275241,8114917417192081,8300542910365201,8584929550524241,8754160071371041]
  exact validated_range 11135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet111 (union_prime primeSet12 primeSet13))) (union_prime (union_prime primeSet14 (union_prime primeSet16 primeSet19)) (union_prime primeSet2 (union_prime primeSet27 primeSet3)))) (union_prime (union_prime (union_prime primeSet35 (union_prime primeSet4 primeSet40)) (union_prime primeSet5 (union_prime primeSet53 primeSet6))) (union_prime (union_prime primeSet68 (union_prime primeSet71 primeSet72)) (union_prime primeSet8 (union_prime primeSet9 primeSet95))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval22 (lo : 11535 ≤ q) (hi : q < 11935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (11549,[3],[13],[137]),
    (11551,[19],[66712801,13],[17]),
    (11579,[3],[61],[17]),
    (11587,[2897,3],[5],[1697]),
    (11593,[11],[5],[97]),
    (11597,[3],[5],[73]),
    (11617,[37],[5],[41]),
    (11621,[3],[67523821,349],[113]),
    (11633,[3],[5],[9156656377851361,43]),
    (11657,[3],[5],[113]),
    (11677,[5839,5],[5],[17]),
    (11681,[3],[6701,3],[17]),
    (11689,[5],[1373],[59441,3]),
    (11699,[3],[29],[41]),
    (11701,[5851,7],[61],[95352833,3]),
    (11717,[3],[5],[9424009690635961,397]),
    (11719,[5],[68667481,13],[353]),
    (11731,[7],[13],[73]),
    (11743,[367],[5],[73]),
    (11777,[3],[5],[521]),
    (11779,[5],[69372421,7],[17]),
    (11783,[3],[5],[17]),
    (11789,[3],[53],[17]),
    (11801,[3],[229],[97]),
    (11807,[3],[5],[17]),
    (11813,[3],[5],[17]),
    (11821,[23],[69868021,7],[113]),
    (11827,[2957,3],[5],[9782917510664521,7]),
    (11831,[3],[69986281,1128811,41],[9796158916449361,103]),
    (11833,[61],[5],[51217,25609,5]),
    (11839,[5],[3821,3],[241]),
    (11863,[1483],[5],[41]),
    (11867,[3],[5],[97]),
    (11887,[743],[5],[41]),
    (11897,[3],[5],[1489]),
    (11903,[3],[5],[10036810828112641,7]),
    (11909,[3],[97],[17]),
    (11923,[11],[5],[193]),
    (11927,[3],[5],[409]),
    (11933,[3],[5],[4001,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,53,61,73,97,103,113,137,193,229,241,349,353,367,397,409,521,743,1373,1483,1489,1697,2897,2957,3821,4001,5839,5851,6701,25609,51217,59441,1128811,66712801,67523821,68667481,69372421,69868021,69986281,95352833,9156656377851361,9424009690635961,9782917510664521,9796158916449361,10036810828112641]
  exact validated_range 11535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 primeSet111)) (union_prime (union_prime primeSet112 primeSet13) (union_prime primeSet15 (union_prime primeSet2 primeSet27)))) (union_prime (union_prime (union_prime primeSet30 primeSet31) (union_prime primeSet4 (union_prime primeSet5 primeSet50))) (union_prime (union_prime primeSet72 primeSet73) (union_prime primeSet75 (union_prime primeSet8 primeSet95))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval23 (lo : 11935 ≤ q) (hi : q < 12335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (11939,[3],[13],[36208177,18104089,5]),
    (11941,[7],[2633,3],[1553]),
    (11953,[43],[5],[17]),
    (11959,[5],[71508841,35754421,11],[17]),
    (11969,[3],[71628481,35814241,17907121,227],[41]),
    (11971,[41],[277],[1433]),
    (11981,[3],[13],[97]),
    (11987,[3],[5],[17]),
    (12007,[19],[5],[59417,3]),
    (12011,[3],[72132061,36066031,163],[17]),
    (12037,[13],[5],[10496464624609081,7]),
    (12041,[3],[1033],[761]),
    (12043,[3011,3],[5],[27040121,3]),
    (12049,[5],[17],[98897,3]),
    (12071,[3],[72854521,13],[49522073,3]),
    (12073,[6037,3019,5],[5],[113]),
    (12097,[23],[5],[137]),
    (12101,[3],[4649,3],[10721487611254201,19]),
    (12107,[3],[5],[9041,3]),
    (12109,[5],[73313941,13],[41]),
    (12113,[3],[5],[17]),
    (12119,[3],[73435081,7],[17]),
    (12143,[3],[5],[257]),
    (12149,[3],[709],[10892614469218201,7]),
    (12157,[6079,5],[5],[17]),
    (12161,[3],[73944961,7],[6832649,3]),
    (12163,[3041,3],[5],[17]),
    (12197,[3],[5],[17]),
    (12203,[3],[5],[137]),
    (12211,[43],[61],[18693601,587]),
    (12227,[3],[5],[2516337443281,13]),
    (12239,[3],[74896561,13],[353]),
    (12241,[6121,3061,1531],[13],[569]),
    (12251,[3],[13],[11263053934587001,37]),
    (12253,[11],[5],[95182673,3]),
    (12263,[3],[5],[555097,277549,5]),
    (12269,[3],[521],[97]),
    (12277,[7],[5],[264401945161,1511]),
    (12281,[3],[75411481,73],[26641,7]),
    (12289,[5],[181],[17]),
    (12301,[6151,769],[75657301,7],[409]),
    (12323,[3],[5],[17]),
    (12329,[3],[13],[11552644640993041,19])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,37,41,43,61,73,97,113,137,163,181,227,257,277,353,409,521,569,587,709,761,769,1033,1433,1511,1531,1553,2633,3011,3019,3041,3061,4649,6037,6079,6121,6151,9041,26641,59417,98897,277549,555097,6832649,17907121,18104089,18693601,27040121,35754421,35814241,36066031,36208177,49522073,71508841,71628481,72132061,72854521,73313941,73435081,73944961,74896561,75411481,75657301,95182673,264401945161,2516337443281,10496464624609081,10721487611254201,10892614469218201,11263053934587001,11552644640993041]
  exact validated_range 11935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet104)) (union_prime primeSet105 (union_prime primeSet11 primeSet112))) (union_prime (union_prime primeSet122 (union_prime primeSet14 primeSet18)) (union_prime (union_prime primeSet2 primeSet27) (union_prime primeSet3 primeSet31)))) (union_prime (union_prime (union_prime primeSet35 (union_prime primeSet4 primeSet42)) (union_prime (union_prime primeSet46 primeSet5) (union_prime primeSet59 primeSet65))) (union_prime (union_prime primeSet67 (union_prime primeSet69 primeSet7)) (union_prime (union_prime primeSet73 primeSet8) (union_prime primeSet91 primeSet95))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval24 (lo : 12335 ≤ q) (hi : q < 12735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (12343,[1543],[5],[193]),
    (12347,[3],[5],[73]),
    (12373,[23],[5],[8929,5]),
    (12377,[3],[5],[10476929,3]),
    (12379,[5],[53],[41]),
    (12391,[1549],[41],[17]),
    (12401,[3],[37],[17]),
    (12409,[5],[76991641,7],[41]),
    (12413,[3],[5],[21433,7]),
    (12421,[6211,1553],[77140621,13],[19761697,11]),
    (12433,[6217,3109,5],[5],[11947409209750561,2990677,191]),
    (12437,[3],[5],[41]),
    (12451,[11],[401],[20297,3]),
    (12457,[6229,5],[5],[137]),
    (12473,[3],[5],[73]),
    (12479,[3],[77862721,7],[617]),
    (12487,[7],[5],[17]),
    (12491,[3],[17],[41]),
    (12497,[3],[5],[17]),
    (12503,[3],[5],[17]),
    (12511,[17],[13],[881]),
    (12517,[11],[5],[1609]),
    (12527,[3],[5],[17]),
    (12539,[3],[78613261,7],[12360089452881721,37]),
    (12541,[6271,7],[1733],[5881,17]),
    (12547,[3137,3],[5],[521]),
    (12553,[6277,43],[5],[881]),
    (12569,[3],[29],[12478802442808561,7]),
    (12577,[19],[5],[97]),
    (12583,[11],[5],[12534493537154161,7]),
    (12589,[5],[13],[17]),
    (12601,[6301,23],[17],[41]),
    (12611,[3],[37],[43457,3]),
    (12613,[7],[5],[409]),
    (12619,[5],[41],[73]),
    (12637,[71],[5],[12751049928712681,19]),
    (12641,[3],[13],[29619497,3]),
    (12647,[3],[5],[12415312153,7]),
    (12653,[3],[5],[12815750282165641,7]),
    (12659,[3],[421],[12840076280289481,7]),
    (12671,[3],[113],[2318153,3]),
    (12689,[3],[157],[1504417,67]),
    (12697,[7],[5],[17]),
    (12703,[397],[5],[13019526703515841,67]),
    (12713,[3],[5],[41]),
    (12721,[6361,3181,37],[881],[337])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,53,67,71,73,97,113,137,157,191,193,337,397,401,409,421,521,617,881,1543,1549,1553,1609,1733,3109,3137,3181,5881,6211,6217,6229,6271,6277,6301,6361,8929,20297,21433,43457,1504417,2318153,2990677,10476929,19761697,29619497,76991641,77140621,77862721,78613261,12415312153,11947409209750561,12360089452881721,12478802442808561,12534493537154161,12751049928712681,12815750282165641,12840076280289481,13019526703515841]
  exact validated_range 12335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet107)) (union_prime primeSet112 (union_prime primeSet13 primeSet14))) (union_prime (union_prime primeSet18 (union_prime primeSet2 primeSet26)) (union_prime primeSet3 (union_prime primeSet30 primeSet4)))) (union_prime (union_prime (union_prime primeSet5 (union_prime primeSet51 primeSet54)) (union_prime primeSet55 (union_prime primeSet61 primeSet65))) (union_prime (union_prime primeSet67 (union_prime primeSet73 primeSet74)) (union_prime primeSet8 (union_prime primeSet9 primeSet95))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval25 (lo : 12735 ≤ q) (hi : q < 13135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (12739,[5],[521],[89]),
    (12743,[3],[5],[241]),
    (12757,[6379,5],[5],[97]),
    (12763,[3191,3],[5],[4350889,5]),
    (12781,[7],[81676981,37],[193]),
    (12791,[3],[197],[14053393,83]),
    (12799,[5],[61],[17]),
    (12809,[3],[82035241,349],[17]),
    (12821,[3],[61],[4801,7]),
    (12823,[7],[5],[13518502117695121,19]),
    (12829,[5],[109],[515969,3]),
    (12841,[6421,13],[137],[5081,3]),
    (12853,[6427,1607],[5],[89]),
    (12889,[5],[677],[555593,3]),
    (12893,[3],[5],[89]),
    (12899,[3],[17],[73]),
    (12907,[7],[5],[1553]),
    (12911,[3],[653],[17]),
    (12917,[3],[5],[89]),
    (12919,[5],[37],[137]),
    (12923,[3],[5],[74017,7]),
    (12941,[3],[17],[14023013533204681,19]),
    (12953,[3],[5],[41]),
    (12959,[3],[233],[41]),
    (12967,[1621],[5],[6113,3]),
    (12973,[13],[5],[17]),
    (12979,[5],[13],[17]),
    (12983,[3],[5],[41]),
    (13001,[3],[17],[41770457,3]),
    (13003,[3251,3],[5],[17]),
    (13007,[3],[5],[17]),
    (13009,[5],[17],[53777,3]),
    (13033,[7],[5],[769]),
    (13037,[3],[5],[17]),
    (13043,[3],[5],[257]),
    (13049,[3],[89],[1049]),
    (13063,[23],[5],[42737,3]),
    (13093,[6547,1637],[5],[41]),
    (13099,[5],[13],[17]),
    (13103,[3],[5],[257]),
    (13109,[3],[13],[17]),
    (13121,[3],[53],[14819643154765441,7]),
    (13127,[3],[5],[10193,3])]
  let known : List ℕ := [3,5,7,13,17,19,23,37,41,53,61,73,83,89,97,109,137,193,197,233,241,257,349,521,653,677,769,1049,1553,1607,1621,1637,3191,3251,4801,5081,6113,6379,6421,6427,6547,10193,42737,53777,74017,515969,555593,4350889,14053393,41770457,81676981,82035241,13518502117695121,14023013533204681,14819643154765441]
  exact validated_range 12735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet112 (union_prime primeSet12 primeSet14))) (union_prime (union_prime primeSet15 primeSet19) (union_prime primeSet2 (union_prime primeSet29 primeSet3)))) (union_prime (union_prime (union_prime primeSet31 primeSet32) (union_prime primeSet46 (union_prime primeSet5 primeSet57))) (union_prime (union_prime primeSet63 primeSet70) (union_prime primeSet74 (union_prime primeSet9 primeSet95))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval26 (lo : 13135 ≤ q) (hi : q < 13535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (13147,[19],[5],[41]),
    (13151,[3],[13],[313]),
    (13159,[5],[373],[97]),
    (13163,[3],[5],[569]),
    (13171,[37],[17],[257]),
    (13177,[11],[5],[17]),
    (13183,[103],[5],[17]),
    (13187,[3],[5],[84089,3]),
    (13217,[3],[5],[17]),
    (13219,[5],[3593,3],[621473,3]),
    (13229,[3],[13],[41]),
    (13241,[3],[29],[17]),
    (13249,[5],[87768001,7],[89]),
    (13259,[3],[73],[31242049,5]),
    (13267,[107],[5],[281]),
    (13291,[3323,3],[13],[5521,11]),
    (13297,[61],[5],[2417,3]),
    (13309,[5],[61],[17]),
    (13313,[3],[5],[17]),
    (13327,[7],[5],[2441,3]),
    (13331,[3],[109],[401]),
    (13337,[3],[5],[17]),
    (13339,[5],[88964461,44482231,5560279,5],[41]),
    (13367,[3],[5],[15962679596001361,7]),
    (13381,[6691,7],[29],[17]),
    (13397,[3],[5],[1723769,3]),
    (13399,[5],[3677,3],[281]),
    (13411,[7],[13],[17]),
    (13417,[6709,5],[5],[233]),
    (13421,[3],[13],[17]),
    (13441,[11],[1777],[44753,3]),
    (13451,[3],[17],[41]),
    (13457,[3],[5],[577]),
    (13463,[3],[5],[553073,3]),
    (13469,[3],[90706981,45353491,11338373,3],[16455512622854761,19]),
    (13477,[23],[5],[16494642902380921,56231701,43]),
    (13487,[3],[5],[8081,3]),
    (13499,[3],[13],[708870553,7]),
    (13513,[29],[5],[17]),
    (13523,[3],[5],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,61,73,89,97,103,107,109,233,257,281,313,373,401,569,577,1777,2417,2441,3323,3593,3677,5521,6691,6709,8081,44753,84089,553073,621473,1723769,5560279,11338373,31242049,44482231,45353491,56231701,87768001,88964461,90706981,708870553,15962679596001361,16455512622854761,16494642902380921]
  exact validated_range 13135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet102 primeSet106))) (union_prime (union_prime primeSet112 (union_prime primeSet13 primeSet15)) (union_prime primeSet17 (union_prime primeSet2 primeSet30)))) (union_prime (union_prime (union_prime primeSet33 (union_prime primeSet46 primeSet47)) (union_prime primeSet5 (union_prime primeSet58 primeSet62))) (union_prime (union_prime primeSet68 (union_prime primeSet7 primeSet70)) (union_prime primeSet71 (union_prime primeSet74 primeSet9))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval27 (lo : 13535 ≤ q) (hi : q < 13935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (13537,[7],[5],[16790348869318081,15541,19]),
    (13553,[3],[5],[137]),
    (13567,[53],[5],[7369,5]),
    (13577,[3],[5],[281]),
    (13591,[1699],[53],[17]),
    (13597,[13],[5],[17090013057185641,7]),
    (13613,[3],[5],[97]),
    (13619,[3],[13],[17]),
    (13627,[3407,3],[5],[97]),
    (13633,[17],[5],[17271726138399361,7]),
    (13649,[3],[93147601,727],[17]),
    (13669,[5],[337],[89]),
    (13679,[3],[1093],[401]),
    (13681,[6841,11],[13],[2017]),
    (13687,[29],[5],[17]),
    (13691,[3],[6481,7],[41]),
    (13693,[41],[5],[17]),
    (13697,[3],[5],[41]),
    (13709,[3],[881],[281]),
    (13711,[857],[20341,7],[17]),
    (13721,[3],[37],[17]),
    (13723,[47],[5],[3898001,3]),
    (13729,[5],[29],[241]),
    (13751,[3],[73],[17]),
    (13757,[3],[5],[14449,5]),
    (13759,[5],[13],[233]),
    (13763,[3],[5],[2012033,3]),
    (13781,[3],[521],[3257,3]),
    (13789,[5],[95068261,2203,19],[17]),
    (13799,[3],[95206201,7],[4513,37]),
    (13807,[863],[5],[73]),
    (13829,[3],[89],[17]),
    (13831,[7],[4969,5],[41]),
    (13841,[3],[95786641,7],[37489,5]),
    (13859,[3],[17],[9569969,3]),
    (13873,[7],[5],[18520450627348321,174901,7]),
    (13877,[3],[5],[881]),
    (13879,[5],[13],[1009]),
    (13883,[3],[5],[233]),
    (13901,[3],[149],[178289,3]),
    (13903,[11],[5],[20897,3]),
    (13907,[3],[5],[1143113,3]),
    (13913,[3],[5],[41]),
    (13921,[6961,59],[96897121,7],[17]),
    (13931,[3],[13],[17]),
    (13933,[6967,13],[5],[73])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,47,53,59,73,89,97,137,149,233,241,281,337,401,521,727,857,863,881,1009,1093,1699,2017,2203,3257,3407,4513,4969,6481,6841,6961,6967,7369,14449,15541,20341,20897,37489,174901,178289,1143113,2012033,3898001,9569969,93147601,95068261,95206201,95786641,96897121,16790348869318081,17090013057185641,17271726138399361,18520450627348321]
  exact validated_range 13535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet103)) (union_prime primeSet11 (union_prime primeSet112 primeSet12))) (union_prime (union_prime primeSet14 (union_prime primeSet15 primeSet16)) (union_prime primeSet2 (union_prime primeSet22 primeSet23)))) (union_prime (union_prime (union_prime primeSet26 (union_prime primeSet29 primeSet3)) (union_prime primeSet39 (union_prime primeSet5 primeSet50))) (union_prime (union_prime primeSet53 (union_prime primeSet56 primeSet6)) (union_prime (union_prime primeSet74 primeSet75) (union_prime primeSet9 primeSet95))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval28 (lo : 13935 ≤ q) (hi : q < 14335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (13963,[3491,3],[5],[19005747554653081,19]),
    (13967,[3],[5],[41]),
    (13997,[3],[5],[457]),
    (13999,[5],[97986001,19],[17]),
    (14009,[3],[13],[617]),
    (14011,[113],[137],[449]),
    (14029,[5],[17],[19367647191245641,96652249,5]),
    (14033,[3],[5],[17]),
    (14051,[3],[98715301,7],[17]),
    (14057,[3],[5],[17]),
    (14071,[1759],[13],[257]),
    (14081,[3],[3733,1867],[113]),
    (14083,[7],[5],[1052537,3]),
    (14087,[3],[5],[19689925038728881,7]),
    (14107,[3527,3],[5],[41]),
    (14143,[13],[5],[113]),
    (14149,[5],[13],[569]),
    (14153,[3],[5],[17]),
    (14159,[3],[100238641,7],[17]),
    (14173,[19],[5],[593]),
    (14177,[3],[5],[20197953209277121,67]),
    (14197,[229],[5],[17]),
    (14207,[3],[5],[137]),
    (14221,[13],[8017,19],[17]),
    (14243,[3],[5],[20576708324788201,10288354162394101,191]),
    (14249,[3],[101517001,1637371,11],[241]),
    (14251,[7],[29],[326893681,127]),
    (14281,[37],[73],[20797181450567761,2269,5]),
    (14293,[7],[5],[1025537,3]),
    (14303,[3],[5],[20925630814002241,103]),
    (14321,[3],[13],[835001,3]),
    (14323,[3581,3],[5],[17]),
    (14327,[3],[5],[21066435010829521,10533217505414761,23])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,67,73,103,113,127,137,191,229,241,257,449,457,569,593,617,1759,1867,2269,3491,3527,3581,3733,8017,835001,1025537,1052537,1637371,96652249,97986001,98715301,100238641,101517001,326893681,10288354162394101,10533217505414761,19005747554653081,19367647191245641,19689925038728881,20197953209277121,20576708324788201,20797181450567761,20925630814002241,21066435010829521]
  exact validated_range 13935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet112 primeSet17) (union_prime primeSet2 primeSet48))) (union_prime (union_prime (union_prime primeSet5 primeSet50) (union_prime primeSet52 primeSet6)) (union_prime (union_prime primeSet75 primeSet83) (union_prime primeSet9 primeSet95)))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval29 (lo : 14335 ≤ q) (hi : q < 14735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (14341,[71],[41],[89]),
    (14347,[17],[5],[41]),
    (14369,[3],[17],[113]),
    (14387,[3],[5],[16273,79]),
    (14389,[5],[2633,3],[97]),
    (14401,[19],[29],[17]),
    (14407,[1801],[5],[17]),
    (14411,[3],[103838461,7],[195049,5]),
    (14419,[5],[103953781,157],[1201]),
    (14423,[3],[5],[69481,7]),
    (14431,[11],[97],[17]),
    (14437,[7219,5],[5],[433]),
    (14447,[3],[5],[11189091601,13]),
    (14449,[5],[113],[10503001,769]),
    (14461,[7],[13],[21865696151655721,19]),
    (14479,[5],[113],[89017,47]),
    (14489,[3],[104965561,13],[3137,3]),
    (14503,[7],[5],[17]),
    (14519,[3],[105400681,1231],[89]),
    (14533,[13],[5],[17]),
    (14537,[3],[5],[17]),
    (14543,[3],[5],[17]),
    (14549,[3],[229],[73]),
    (14551,[17],[105865801,7],[13929961,113]),
    (14557,[29],[5],[2017]),
    (14561,[3],[797],[17]),
    (14563,[11],[5],[137]),
    (14591,[3],[13],[49755169,5]),
    (14593,[7297,41],[5],[41]),
    (14621,[3],[37],[113]),
    (14627,[3],[5],[3512233,11]),
    (14629,[5],[61],[17]),
    (14633,[3],[5],[89]),
    (14639,[3],[109],[17]),
    (14653,[17],[5],[257]),
    (14657,[3],[5],[23075459387433601,631]),
    (14669,[3],[13],[17]),
    (14683,[3671,3],[5],[73]),
    (14699,[3],[10069,5],[23341091652240601,727]),
    (14713,[7],[5],[17]),
    (14717,[3],[5],[337]),
    (14723,[3],[5],[8089,5]),
    (14731,[29],[2557,1279],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,47,61,71,73,79,89,97,109,113,137,157,229,257,337,433,631,727,769,797,1201,1231,1279,1801,2017,2557,2633,3137,3671,7219,7297,8089,10069,16273,69481,89017,195049,3512233,10503001,13929961,49755169,103838461,103953781,104965561,105400681,105865801,11189091601,21865696151655721,23075459387433601,23341091652240601]
  exact validated_range 14335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet107 (union_prime primeSet112 primeSet16))) (union_prime (union_prime primeSet17 (union_prime primeSet19 primeSet2)) (union_prime primeSet24 (union_prime primeSet32 primeSet34)))) (union_prime (union_prime (union_prime primeSet39 (union_prime primeSet4 primeSet5)) (union_prime primeSet56 (union_prime primeSet6 primeSet61))) (union_prime (union_prime primeSet63 (union_prime primeSet7 primeSet71)) (union_prime (union_prime primeSet75 primeSet76) (union_prime primeSet8 primeSet95))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval30 (lo : 14735 ≤ q) (hi : q < 15135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (14737,[7369,5],[5],[17]),
    (14741,[3],[277],[17]),
    (14747,[3],[5],[17]),
    (14753,[3],[5],[23685980859359041,7]),
    (14759,[3],[137],[113]),
    (14767,[13],[5],[3427513,293]),
    (14771,[3],[1109],[17]),
    (14779,[5],[109209421,7],[87641,3]),
    (14783,[3],[5],[23879229634296961,1423]),
    (14797,[7],[5],[73]),
    (14813,[3],[5],[116258633,3]),
    (14821,[7411,17],[4993,11],[113]),
    (14827,[11],[5],[24164797191362521,151]),
    (14831,[3],[29],[457]),
    (14843,[3],[5],[17]),
    (14851,[47],[13],[89]),
    (14867,[3],[5],[17]),
    (14869,[5],[110543581,1782961,891481,445741,11],[41]),
    (14879,[3],[17],[24505579635349441,7]),
    (14887,[1861],[5],[2358617,3]),
    (14891,[3],[110870941,7],[97]),
    (14897,[3],[5],[41]),
    (14923,[7],[5],[137]),
    (14929,[5],[13],[24836641950375841,283]),
    (14939,[3],[17],[337]),
    (14947,[37],[5],[617]),
    (14951,[3],[8573,3],[17]),
    (14957,[3],[5],[62634049,5]),
    (14969,[3],[53],[17]),
    (14983,[1873],[5],[25197944927651761,7]),
    (15013,[7507,1877],[5],[17]),
    (15017,[3],[5],[1657]),
    (15031,[1879],[112965481,7],[25522399569191761,19]),
    (15053,[3],[5],[17]),
    (15061,[17],[113416861,13],[41]),
    (15073,[7537,3769,5],[5],[113]),
    (15077,[3],[5],[17]),
    (15083,[3],[5],[23761,109]),
    (15091,[7],[113869141,56934571,14233643,3],[41]),
    (15101,[3],[13],[73]),
    (15107,[3],[5],[12577,19]),
    (15121,[7561,19],[29],[17]),
    (15131,[3],[173],[78737,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,47,53,73,89,97,109,113,137,151,173,277,283,293,337,457,617,1109,1423,1657,1861,1873,1877,1879,3769,4993,7369,7411,7507,7537,7561,8573,12577,23761,78737,87641,445741,891481,1782961,2358617,3427513,14233643,56934571,62634049,109209421,110543581,110870941,112965481,113416861,113869141,116258633,23685980859359041,23879229634296961,24164797191362521,24505579635349441,24836641950375841,25197944927651761,25522399569191761]
  exact validated_range 14735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet112 (union_prime primeSet113 primeSet12))) (union_prime (union_prime primeSet122 (union_prime primeSet16 primeSet17)) (union_prime (union_prime primeSet2 primeSet21) (union_prime primeSet26 primeSet3)))) (union_prime (union_prime (union_prime primeSet33 (union_prime primeSet34 primeSet4)) (union_prime primeSet45 (union_prime primeSet48 primeSet5))) (union_prime (union_prime primeSet53 (union_prime primeSet54 primeSet56)) (union_prime (union_prime primeSet63 primeSet71) (union_prime primeSet76 primeSet96))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval31 (lo : 15135 ≤ q) (hi : q < 15535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (15137,[3],[5],[15497,3]),
    (15139,[5],[37],[17]),
    (15149,[3],[397],[17]),
    (15161,[3],[41],[12713,3]),
    (15173,[3],[5],[17]),
    (15187,[3797,3],[5],[26598550862505481,7]),
    (15193,[71],[5],[401]),
    (15199,[5],[449],[409]),
    (15217,[7],[5],[17]),
    (15227,[3],[5],[257]),
    (15233,[3],[5],[26922276028757761,1951]),
    (15241,[7621,37],[13],[17]),
    (15259,[5],[761],[163685926681,137]),
    (15263,[3],[5],[281]),
    (15269,[3],[116571181,7],[27177680246327161,13588840123163581,8527,13]),
    (15271,[23],[29],[89]),
    (15277,[7639,5],[5],[32300249,3]),
    (15287,[3],[5],[569]),
    (15289,[5],[233],[27320354289948721,41047,7]),
    (15299,[3],[2693,3],[113]),
    (15307,[43],[5],[41]),
    (15313,[13],[5],[3833,3]),
    (15319,[5],[13],[17]),
    (15329,[3],[29],[52937,3]),
    (15331,[3833,3],[117519781,2287,11],[41]),
    (15349,[5],[37],[17]),
    (15359,[3],[193],[17]),
    (15361,[7681,23],[13],[41]),
    (15373,[7687,31],[5],[97]),
    (15377,[3],[5],[17]),
    (15383,[3],[5],[17]),
    (15391,[13],[149],[337]),
    (15401,[3],[97],[252881,3]),
    (15413,[3],[5],[41]),
    (15427,[7],[5],[17]),
    (15439,[5],[13],[569]),
    (15443,[3],[5],[41]),
    (15451,[3863,3],[2293,37],[17]),
    (15461,[3],[119521261,7],[17]),
    (15467,[3],[5],[989873,3]),
    (15473,[3],[5],[97]),
    (15493,[61],[5],[28807932306118201,2053]),
    (15497,[3],[5],[28837694485913041,110080303,17]),
    (15511,[7],[109],[409]),
    (15527,[3],[5],[73])]
  let known : List ℕ := [3,5,7,11,13,17,23,29,31,37,41,43,61,71,73,89,97,109,113,137,149,193,233,257,281,337,397,401,409,449,569,761,1951,2053,2287,2293,2693,3797,3833,3863,7621,7639,7681,7687,8527,12713,15497,41047,52937,252881,989873,32300249,110080303,116571181,117519781,119521261,163685926681,13588840123163581,26598550862505481,26922276028757761,27177680246327161,27320354289948721,28807932306118201,28837694485913041]
  exact validated_range 15135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet104 primeSet107))) (union_prime (union_prime primeSet112 primeSet113) (union_prime primeSet16 (union_prime primeSet17 primeSet2)))) (union_prime (union_prime (union_prime primeSet21 primeSet23) (union_prime primeSet29 (union_prime primeSet31 primeSet41))) (union_prime (union_prime primeSet49 primeSet6) (union_prime primeSet7 (union_prime primeSet76 primeSet96))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval32 (lo : 15535 ≤ q) (hi : q < 15935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (15541,[19],[89],[401]),
    (15551,[3],[17],[251609,3]),
    (15559,[5],[17],[73]),
    (15569,[3],[13],[3457,7]),
    (15581,[3],[137],[17]),
    (15583,[487],[5],[41]),
    (15601,[29],[149],[29619638362111201,19]),
    (15607,[1951],[5],[41]),
    (15619,[5],[17],[593]),
    (15629,[3],[3137,3],[2521817,3]),
    (15641,[3],[2833,13],[29924580328228081,7]),
    (15643,[3911,3],[5],[18610913,3]),
    (15647,[3],[5],[281]),
    (15649,[5],[73],[17]),
    (15661,[41],[17],[30077931268410121,379]),
    (15667,[3917,3],[5],[97]),
    (15671,[3],[41],[25207143961,7]),
    (15679,[5],[229],[30216450359571841,523]),
    (15683,[3],[5],[17]),
    (15727,[983],[5],[17]),
    (15731,[3],[37],[577]),
    (15733,[7867,7],[5],[17]),
    (15737,[3],[5],[401]),
    (15739,[5],[123858061,61929031,11],[4129,5]),
    (15749,[3],[61],[2129,3]),
    (15761,[3],[13],[17]),
    (15767,[3],[5],[17]),
    (15773,[3],[5],[30947617292962921,103]),
    (15787,[3947,3],[5],[31057639186069081,19]),
    (15791,[3],[997],[17]),
    (15797,[3],[5],[68288629897,10181,3]),
    (15803,[3],[5],[28657,7]),
    (15809,[3],[2969,3],[546065481817,73]),
    (15817,[11],[5],[193]),
    (15823,[23],[5],[41]),
    (15859,[5],[4793,3],[17]),
    (15877,[17],[5],[31771943638699321,37]),
    (15881,[3],[13],[41]),
    (15887,[3],[5],[17]),
    (15889,[5],[6581,3],[113]),
    (15901,[7951,7],[126420901,63210451,1129],[16097,3]),
    (15907,[41],[5],[18457,11]),
    (15913,[73],[5],[4057,2029]),
    (15919,[5],[3697,43],[89]),
    (15923,[3],[5],[754073,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,61,73,89,97,103,113,137,149,193,229,281,379,401,487,523,577,593,983,997,1129,1951,2029,2129,2833,2969,3137,3457,3697,3911,3917,3947,4057,4129,4793,6581,7867,7951,10181,16097,18457,28657,251609,754073,2521817,18610913,61929031,63210451,123858061,126420901,25207143961,68288629897,546065481817,29619638362111201,29924580328228081,30077931268410121,30216450359571841,30947617292962921,31057639186069081,31771943638699321]
  exact validated_range 15535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet107 (union_prime primeSet11 primeSet113))) (union_prime (union_prime primeSet12 (union_prime primeSet122 primeSet15)) (union_prime (union_prime primeSet17 primeSet19) (union_prime primeSet2 primeSet23)))) (union_prime (union_prime (union_prime primeSet25 (union_prime primeSet27 primeSet3)) (union_prime (union_prime primeSet41 primeSet48) (union_prime primeSet54 primeSet6))) (union_prime (union_prime primeSet65 (union_prime primeSet72 primeSet77)) (union_prime (union_prime primeSet8 primeSet9) (union_prime primeSet91 primeSet96))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval33 (lo : 15935 ≤ q) (hi : q < 16335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (15937,[13],[5],[17]),
    (15959,[3],[13],[32433416803940881,577]),
    (15971,[3],[61],[17]),
    (15973,[7],[5],[7321,7]),
    (15991,[1999],[29],[32694334184675281,7]),
    (16001,[3],[17],[353]),
    (16007,[3],[5],[32825381642977201,673]),
    (16033,[8017,19],[5],[17]),
    (16057,[7],[5],[17]),
    (16061,[3],[17],[33270576998314921,7]),
    (16063,[251],[5],[17]),
    (16067,[3],[5],[17]),
    (16069,[5],[17],[41]),
    (16073,[3],[5],[17]),
    (16087,[2011],[5],[1321]),
    (16091,[3],[129460141,7],[17]),
    (16097,[3],[5],[17]),
    (16103,[3],[5],[6089,3]),
    (16111,[19],[9157,19],[73]),
    (16127,[3],[5],[41]),
    (16139,[3],[130233661,13],[241]),
    (16141,[7],[13],[17]),
    (16183,[7],[5],[2593,1297]),
    (16187,[3],[5],[257]),
    (16189,[5],[7457,3],[769]),
    (16193,[3],[5],[17]),
    (16217,[3],[5],[1153]),
    (16223,[3],[5],[1321]),
    (16229,[3],[13],[1961929,5]),
    (16231,[2029],[17],[290417497,7]),
    (16249,[5],[37],[97]),
    (16253,[3],[5],[34890255177440041,11805889,5]),
    (16267,[7],[5],[17]),
    (16273,[79],[5],[3121,7]),
    (16301,[3],[53],[17]),
    (16319,[3],[7177,37],[42649,5]),
    (16333,[8167,1021],[5],[2473,1237])]
  let known : List ℕ := [3,5,7,13,17,19,29,37,41,53,61,73,79,97,241,251,257,353,577,673,769,1021,1153,1237,1297,1321,1999,2011,2029,2473,2593,3121,6089,7177,7321,7457,8017,8167,9157,42649,1961929,11805889,129460141,130233661,290417497,32433416803940881,32694334184675281,32825381642977201,33270576998314921,34890255177440041]
  exact validated_range 15935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet113 primeSet122)) (union_prime (union_prime primeSet14 primeSet16) (union_prime primeSet17 (union_prime primeSet18 primeSet2)))) (union_prime (union_prime (union_prime primeSet29 primeSet3) (union_prime primeSet4 (union_prime primeSet53 primeSet6))) (union_prime (union_prime primeSet62 primeSet7) (union_prime primeSet77 (union_prime primeSet8 primeSet96))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval34 (lo : 16335 ≤ q) (hi : q < 16735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (16339,[5],[29],[17]),
    (16349,[3],[13],[12497,3]),
    (16361,[3],[133841161,7],[23537,3]),
    (16363,[4091,3],[5],[17]),
    (16369,[5],[2617,7],[17]),
    (16381,[],[229],[929399857,19]),
    (16411,[11],[13],[1553]),
    (16417,[8209,5],[5],[36319946245508161,18159973122754081,56921,3]),
    (16421,[3],[401],[36355356585938041,18177678292969021,86269,5]),
    (16427,[3],[5],[41]),
    (16433,[3],[5],[24697,53]),
    (16447,[257],[5],[17]),
    (16451,[3],[4253,3],[133417,19]),
    (16453,[19],[5],[89]),
    (16477,[7],[5],[89]),
    (16481,[3],[61],[17]),
    (16487,[3],[5],[36943373958263281,1063]),
    (16493,[3],[5],[32255753,3]),
    (16519,[5],[136438681,68219341,37],[281]),
    (16529,[3],[3209,3],[37321262191940641,6040663,7]),
    (16547,[3],[5],[577]),
    (16553,[3],[5],[14689561,41]),
    (16561,[7],[457],[41]),
    (16567,[19],[5],[17]),
    (16573,[8287,7],[5],[17]),
    (16603,[7],[5],[37994110017016441,18997055008508221,2339,3]),
    (16607,[3],[5],[17]),
    (16619,[3],[13],[41]),
    (16631,[3],[661],[89]),
    (16633,[8317,4159,5],[5],[38269461784221361,61]),
    (16649,[3],[5653,11],[41]),
    (16651,[23],[2293,37],[17]),
    (16657,[8329,5],[5],[57041,3]),
    (16661,[3],[13],[353]),
    (16673,[3],[5],[41]),
    (16691,[3],[139294741,67],[38806049461924681,7]),
    (16693,[17],[5],[2393,3]),
    (16699,[5],[4673,3],[38880501960636601,7]),
    (16703,[3],[5],[17]),
    (16729,[5],[139929721,2256931,564233,3],[22361593,19])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,53,61,67,89,229,257,281,353,401,457,577,661,1063,1553,2293,2339,2393,2617,3209,4091,4159,4253,4673,5653,8209,8287,8317,8329,12497,23537,24697,56921,57041,86269,133417,564233,2256931,6040663,14689561,22361593,32255753,68219341,133841161,136438681,139294741,139929721,929399857,18159973122754081,18177678292969021,18997055008508221,36319946245508161,36355356585938041,36943373958263281,37321262191940641,37994110017016441,38269461784221361,38806049461924681,38880501960636601]
  exact validated_range 16335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet102 primeSet104) (union_prime primeSet11 primeSet112))) (union_prime (union_prime (union_prime primeSet113 primeSet12) (union_prime primeSet13 primeSet17)) (union_prime (union_prime primeSet2 primeSet21) (union_prime primeSet26 primeSet27)))) (union_prime (union_prime (union_prime (union_prime primeSet3 primeSet31) (union_prime primeSet34 primeSet37)) (union_prime (union_prime primeSet5 primeSet54) (union_prime primeSet58 primeSet6))) (union_prime (union_prime (union_prime primeSet64 primeSet66) (union_prime primeSet7 primeSet73)) (union_prime (union_prime primeSet77 primeSet9) (union_prime primeSet90 primeSet96))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval35 (lo : 16735 ≤ q) (hi : q < 17135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (16741,[11],[17],[29569,5]),
    (16747,[53],[5],[17]),
    (16759,[5],[97],[1033]),
    (16763,[3],[5],[11393,3]),
    (16787,[3],[5],[17]),
    (16811,[3],[421],[17]),
    (16823,[3],[5],[25073,3]),
    (16829,[3],[37],[1524377,3]),
    (16831,[263],[53],[97]),
    (16843,[4211,3],[5],[31454201,3]),
    (16871,[3],[142315321,71157661,967],[40507300898035441,38833,19417,7]),
    (16879,[5],[13],[17]),
    (16883,[3],[5],[17]),
    (16889,[3],[373],[17]),
    (16901,[3],[41],[40796190524863801,7]),
    (16903,[2113,7],[5],[17881,8941,17]),
    (16921,[8461,4231,23],[13],[40989640203149041,61]),
    (16927,[23],[5],[2271337,29]),
    (16931,[3],[13],[113765329,5]),
    (16937,[3],[5],[1463136793,7]),
    (16943,[3],[5],[4409,3]),
    (16963,[4241,3],[5],[85838201,3]),
    (16979,[3],[17],[2902609,5]),
    (16981,[7],[144177181,157],[17]),
    (16987,[137],[5],[73]),
    (16993,[29],[5],[193]),
    (17011,[4253,3],[29],[89]),
    (17021,[3],[17],[233]),
    (17027,[3],[5],[193]),
    (17029,[5],[269],[41]),
    (17033,[3],[5],[809]),
    (17041,[8521,4261,2131,13],[145197841,37],[1753]),
    (17047,[2131,13],[5],[42224240735421841,21112120367710921,11]),
    (17053,[8527,13],[5],[17]),
    (17077,[8539,5],[5],[17]),
    (17093,[3],[5],[17]),
    (17099,[3],[11777,3],[141407689,5]),
    (17107,[7],[5],[113]),
    (17117,[3],[5],[17]),
    (17123,[3],[5],[30977,3])]
  let known : List ℕ := [3,5,7,11,13,17,23,29,37,41,53,61,73,89,97,113,137,157,193,233,263,269,373,421,809,967,1033,1753,2113,2131,4211,4231,4241,4253,4261,4409,8461,8521,8527,8539,8941,11393,11777,17881,19417,25073,29569,30977,38833,1524377,2271337,2902609,31454201,71157661,85838201,113765329,141407689,142315321,144177181,145197841,1463136793,21112120367710921,40507300898035441,40796190524863801,40989640203149041,42224240735421841]
  exact validated_range 16735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet104)) (union_prime primeSet11 (union_prime primeSet113 primeSet17))) (union_prime (union_prime primeSet18 (union_prime primeSet2 primeSet20)) (union_prime (union_prime primeSet24 primeSet25) (union_prime primeSet27 primeSet28)))) (union_prime (union_prime (union_prime primeSet29 (union_prime primeSet3 primeSet5)) (union_prime (union_prime primeSet52 primeSet54) (union_prime primeSet55 primeSet6))) (union_prime (union_prime primeSet73 (union_prime primeSet74 primeSet76)) (union_prime (union_prime primeSet77 primeSet90) (union_prime primeSet95 primeSet96))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval36 (lo : 17135 ≤ q) (hi : q < 17535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (17137,[11],[5],[617]),
    (17159,[3],[147215641,7],[457]),
    (17167,[29],[5],[112153,7]),
    (17183,[3],[5],[43587901892314561,1069]),
    (17189,[3],[109],[17]),
    (17191,[7],[13],[1022209,5]),
    (17203,[11],[5],[1601]),
    (17207,[3],[5],[43831934572280401,571]),
    (17209,[5],[29],[409]),
    (17231,[3],[389],[44076990507992161,7]),
    (17239,[5],[733],[44158903703650321,61]),
    (17257,[8629,5],[5],[17]),
    (17291,[3],[149489341,74744671,179],[17]),
    (17293,[8647,23],[5],[4129,5]),
    (17299,[5],[137],[41]),
    (17317,[7],[5],[6689,3]),
    (17321,[3],[13],[17]),
    (17327,[3],[5],[193]),
    (17333,[3],[5],[113]),
    (17341,[13],[97],[401]),
    (17351,[3],[1741],[6610249,5]),
    (17359,[5],[29],[17]),
    (17377,[8689,5],[5],[144569,3]),
    (17383,[41],[5],[17]),
    (17387,[3],[5],[41]),
    (17389,[5],[13],[17]),
    (17393,[3],[5],[17]),
    (17401,[7],[73],[881]),
    (17417,[3],[5],[17]),
    (17419,[5],[151710781,19],[449]),
    (17431,[2179,5],[4093,23],[583273,59]),
    (17443,[7],[5],[881]),
    (17449,[5],[152233801,7],[25766017,283]),
    (17467,[11],[5],[17]),
    (17471,[3],[11941,7],[113]),
    (17477,[3],[5],[295601,3]),
    (17483,[3],[5],[46712577846836761,7]),
    (17489,[3],[17],[115155241,3323,3]),
    (17491,[4373,3],[10321,13],[17]),
    (17497,[13],[5],[113]),
    (17509,[5],[153282541,7],[14593,7297,41]),
    (17519,[3],[13],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,41,59,61,73,97,109,113,137,179,193,283,389,401,409,449,457,571,617,733,881,1069,1601,1741,2179,3323,4093,4129,4373,6689,7297,8629,8647,8689,10321,11941,14593,112153,144569,295601,583273,1022209,6610249,25766017,74744671,115155241,147215641,149489341,151710781,152233801,153282541,43587901892314561,43831934572280401,44076990507992161,44158903703650321,46712577846836761]
  exact validated_range 17135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet11 primeSet113) (union_prime primeSet124 primeSet15))) (union_prime (union_prime primeSet16 (union_prime primeSet17 primeSet18)) (union_prime (union_prime primeSet19 primeSet2) (union_prime primeSet21 primeSet22)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet36 primeSet37)) (union_prime (union_prime primeSet42 primeSet47) (union_prime primeSet49 primeSet5))) (union_prime (union_prime (union_prime primeSet59 primeSet6) (union_prime primeSet67 primeSet73)) (union_prime (union_prime primeSet77 primeSet78) (union_prime primeSet9 primeSet96))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval37 (lo : 17535 ≤ q) (hi : q < 17935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (17539,[5],[41],[47313961996071721,7]),
    (17551,[1097],[4729,5],[41]),
    (17569,[5],[37],[17]),
    (17573,[3],[5],[457]),
    (17579,[3],[61],[1361]),
    (17581,[59],[13],[47768796540708361,7]),
    (17597,[3],[5],[17]),
    (17599,[5],[17],[401]),
    (17609,[3],[155038441,13],[337]),
    (17623,[2203,19],[5],[241]),
    (17627,[3],[5],[17]),
    (17657,[3],[5],[41]),
    (17659,[5],[13],[89]),
    (17669,[3],[156096781,1579],[257]),
    (17681,[3],[2689,5],[48864932246326561,24432466123163281,191]),
    (17683,[4421,3],[5],[137]),
    (17707,[19],[5],[49152991377773401,7]),
    (17713,[17],[5],[193]),
    (17729,[3],[37],[17]),
    (17737,[7],[5],[257]),
    (17747,[3],[5],[193]),
    (17749,[5],[257],[73]),
    (17761,[83],[17],[73]),
    (17783,[3],[5],[50002315757418961,7]),
    (17789,[3],[13],[937]),
    (17791,[139],[37],[17]),
    (17807,[3],[5],[17]),
    (17827,[4457,3],[5],[50499033038060521,12716887,41]),
    (17837,[3],[5],[89]),
    (17839,[5],[73],[881]),
    (17851,[4463,3],[159329101,79664551,11],[137]),
    (17863,[7],[5],[73]),
    (17881,[8941,17],[29],[97]),
    (17891,[3],[53],[202913033,3]),
    (17903,[3],[5],[17]),
    (17909,[3],[13],[17]),
    (17911,[2239,5],[577],[51457577864487121,43]),
    (17921,[3],[160581121,13],[1601]),
    (17923,[4481,3],[5],[113]),
    (17929,[5],[1913],[233])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,53,59,61,73,83,89,97,113,137,139,191,193,233,241,257,337,401,457,577,881,937,1097,1361,1579,1601,1913,2203,2239,2689,4421,4457,4463,4481,4729,8941,12716887,79664551,155038441,156096781,159329101,160581121,202913033,24432466123163281,47313961996071721,47768796540708361,48864932246326561,49152991377773401,50002315757418961,50499033038060521,51457577864487121]
  exact validated_range 17535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet105 primeSet11)) (union_prime (union_prime primeSet113 primeSet114) (union_prime primeSet12 (union_prime primeSet18 primeSet2)))) (union_prime (union_prime (union_prime primeSet3 primeSet4) (union_prime primeSet5 primeSet6)) (union_prime (union_prime primeSet63 primeSet7) (union_prime primeSet74 (union_prime primeSet78 primeSet96))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval38 (lo : 17935 ≤ q) (hi : q < 18335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (17939,[3],[17],[337121,3]),
    (17957,[3],[5],[137]),
    (17959,[5],[161262841,13],[1033]),
    (17971,[4493,3],[13],[17]),
    (17977,[89],[5],[17]),
    (17981,[3],[161658181,7],[208211777,3]),
    (17987,[3],[5],[74929,5]),
    (17989,[5],[161802061,19],[81457,13]),
    (18013,[9007,563],[5],[41]),
    (18041,[3],[17],[73]),
    (18043,[13],[5],[41]),
    (18047,[3],[5],[53038358888067841,46933,757]),
    (18049,[5],[13],[3793,7]),
    (18059,[3],[17761,83],[96052681,11]),
    (18061,[11],[109],[3041,3]),
    (18077,[3],[5],[233]),
    (18089,[3],[101],[97]),
    (18097,[9049,5],[5],[17]),
    (18119,[3],[181],[41]),
    (18121,[13],[137],[121169,3]),
    (18127,[11],[5],[4817,3]),
    (18131,[3],[41],[17]),
    (18133,[9067,2267,3],[5],[193]),
    (18143,[3],[5],[401]),
    (18149,[3],[53],[41]),
    (18169,[5],[13],[54487151464989361,7]),
    (18181,[9091,2273,3],[3517,1759],[17]),
    (18191,[3],[12637,71],[54751535040787681,37]),
    (18199,[5],[397],[17]),
    (18211,[29],[17],[113]),
    (18217,[9109,5],[5],[55065227475954961,7]),
    (18223,[17],[5],[55137809048898721,19]),
    (18229,[5],[29],[2089]),
    (18233,[3],[5],[17]),
    (18251,[3],[166549501,7],[257]),
    (18253,[9127,7],[5],[55501793790548041,7]),
    (18257,[3],[5],[89]),
    (18269,[3],[3581,3],[97]),
    (18287,[3],[5],[449]),
    (18289,[5],[61],[41]),
    (18301,[9151,11],[167463301,19],[17]),
    (18307,[23],[5],[17]),
    (18311,[3],[29],[17]),
    (18313,[9157,19],[5],[41]),
    (18329,[3],[167976121,83988061,277],[1609])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,53,61,71,73,83,89,97,101,109,113,137,181,193,233,257,277,397,401,449,563,757,1033,1609,1759,2089,2267,2273,3041,3517,3581,3793,4493,4817,9007,9049,9067,9091,9109,9127,9151,9157,12637,17761,46933,74929,81457,121169,337121,83988061,96052681,161262841,161658181,161802061,166549501,167463301,167976121,208211777,53038358888067841,54487151464989361,54751535040787681,55065227475954961,55137809048898721,55501793790548041]
  exact validated_range 17935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet105 (union_prime primeSet11 primeSet114))) (union_prime (union_prime primeSet12 (union_prime primeSet18 primeSet2)) (union_prime (union_prime primeSet21 primeSet24) (union_prime primeSet3 primeSet30)))) (union_prime (union_prime (union_prime primeSet32 (union_prime primeSet33 primeSet36)) (union_prime primeSet43 (union_prime primeSet5 primeSet6))) (union_prime (union_prime primeSet74 (union_prime primeSet75 primeSet78)) (union_prime (union_prime primeSet8 primeSet9) (union_prime primeSet96 primeSet97))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval39 (lo : 18335 ≤ q) (hi : q < 18735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (18341,[3],[157],[17]),
    (18353,[3],[5],[56728103242873441,12889,5]),
    (18367,[7],[5],[56901394289631361,46622659,5]),
    (18371,[3],[149],[41]),
    (18379,[5],[168893821,73],[17]),
    (18397,[9199,5],[5],[97]),
    (18401,[3],[169298401,7],[113]),
    (18413,[3],[5],[17]),
    (18427,[17],[5],[1481]),
    (18433,[13],[5],[57723691462594561,931027281654751,643]),
    (18439,[5],[13],[57798885145375921,37]),
    (18443,[3],[5],[17]),
    (18451,[7],[13381,6691,7],[57949492876619401,19]),
    (18457,[11],[5],[281]),
    (18461,[3],[29],[130052449,5]),
    (18481,[9241,4621,2311,17],[13],[17]),
    (18493,[7],[5],[58478938798060201,23393179,5]),
    (18503,[3],[5],[857]),
    (18517,[47],[5],[20571977,3]),
    (18521,[3],[521],[17]),
    (18523,[11],[5],[1153]),
    (18539,[3],[171847261,211],[17]),
    (18541,[73],[41],[6977,3]),
    (18553,[9277,4639,5],[5],[2833,13]),
    (18583,[23],[5],[17]),
    (18587,[3],[5],[41]),
    (18593,[3],[5],[73]),
    (18617,[3],[5],[17]),
    (18637,[9319,5],[5],[73]),
    (18661,[7],[73],[82913,3]),
    (18671,[3],[229],[97]),
    (18679,[5],[17],[996857,3]),
    (18691,[4673,3],[37],[17]),
    (18701,[3],[197],[569]),
    (18713,[3],[5],[521]),
    (18719,[3],[175200481,19],[17]),
    (18731,[3],[175425181,19231,601],[1713769,5])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,47,73,97,113,149,157,197,211,229,281,521,569,601,643,857,1153,1481,2311,2833,4621,4639,4673,6691,6977,9199,9241,9277,9319,12889,13381,19231,82913,996857,1713769,20571977,23393179,46622659,130052449,168893821,169298401,171847261,175200481,175425181,931027281654751,56728103242873441,56901394289631361,57723691462594561,57798885145375921,57949492876619401,58478938798060201]
  exact validated_range 18335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet104)) (union_prime primeSet105 (union_prime primeSet11 primeSet110))) (union_prime (union_prime primeSet114 (union_prime primeSet12 primeSet15)) (union_prime primeSet18 (union_prime primeSet2 primeSet21)))) (union_prime (union_prime (union_prime primeSet22 (union_prime primeSet25 primeSet3)) (union_prime primeSet33 (union_prime primeSet4 primeSet49))) (union_prime (union_prime primeSet52 (union_prime primeSet6 primeSet77)) (union_prime primeSet78 (union_prime primeSet8 primeSet97))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval40 (lo : 18735 ≤ q) (hi : q < 19135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (18743,[3],[5],[17]),
    (18749,[3],[175762501,19],[17]),
    (18757,[83],[5],[257]),
    (18773,[3],[5],[26641,7]),
    (18787,[7],[5],[17]),
    (18793,[9397,37],[5],[17]),
    (18797,[3],[5],[105449,3]),
    (18803,[3],[5],[34066873,107]),
    (18839,[3],[37],[1706168997217,7]),
    (18859,[5],[177830941,103],[3537144835201,11]),
    (18869,[3],[41],[10993,23]),
    (18899,[3],[61],[63785990583592201,1051]),
    (18911,[3],[178812961,1009],[2969,3]),
    (18913,[7],[5],[17]),
    (18917,[3],[5],[73]),
    (18919,[5],[373],[17]),
    (18947,[3],[5],[17]),
    (18959,[3],[13],[1697]),
    (18973,[53],[5],[433]),
    (18979,[5],[2381,3],[97]),
    (19001,[3],[13],[3457,7]),
    (19009,[5],[180671041,90335521,29],[89]),
    (19013,[3],[5],[104561,3]),
    (19031,[3],[181089481,7],[17]),
    (19037,[3],[5],[2729,3]),
    (19051,[11],[181470301,13],[41]),
    (19069,[5],[2593,1297],[241]),
    (19073,[3],[5],[1249]),
    (19079,[3],[13],[41]),
    (19081,[7],[1697],[251988769,5]),
    (19087,[1193],[5],[761]),
    (19121,[3],[17],[66836301629497441,7])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,53,61,73,83,89,97,103,107,241,257,373,433,761,1009,1051,1193,1249,1297,1697,2381,2593,2729,2969,3457,9397,10993,26641,104561,105449,34066873,90335521,175762501,177830941,178812961,180671041,181089481,181470301,251988769,1706168997217,3537144835201,63785990583592201,66836301629497441]
  exact validated_range 18735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet107 (union_prime primeSet122 primeSet19))) (union_prime (union_prime primeSet2 (union_prime primeSet20 primeSet27)) (union_prime primeSet3 (union_prime primeSet35 primeSet4)))) (union_prime (union_prime (union_prime primeSet5 primeSet68) (union_prime primeSet7 (union_prime primeSet74 primeSet78))) (union_prime (union_prime primeSet79 (union_prime primeSet8 primeSet81)) (union_prime primeSet9 (union_prime primeSet91 primeSet97))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval41 (lo : 19135 ≤ q) (hi : q < 19535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (19139,[3],[1181],[137]),
    (19141,[17],[13],[113]),
    (19157,[3],[5],[17]),
    (19163,[3],[5],[881]),
    (19181,[3],[29],[67679164029799561,33839582014899781,11]),
    (19183,[11],[5],[1286657,3]),
    (19207,[7],[5],[68046869435252401,19]),
    (19211,[3],[184531261,92265631,1213],[257]),
    (19213,[13],[5],[204857,3]),
    (19219,[5],[13],[17]),
    (19231,[601],[17],[68387617789556161,12641371,409]),
    (19237,[9619,5],[5],[68473004462492281,33211,19]),
    (19249,[5],[2777,3],[367369,5]),
    (19259,[3],[257],[17]),
    (19267,[4817,3],[5],[41]),
    (19273,[23],[5],[41]),
    (19289,[3],[2677,13],[409]),
    (19301,[3],[101],[89]),
    (19309,[5],[186418741,93209371,1999],[193]),
    (19319,[3],[3617,3],[4177,2089]),
    (19333,[7],[5],[69850096124591161,8389,5]),
    (19373,[3],[5],[2089]),
    (19379,[3],[187772821,93886411,659],[41]),
    (19381,[11],[193],[2833,13]),
    (19387,[37],[5],[44017,13]),
    (19391,[3],[13],[431369,3]),
    (19403,[3],[5],[70867243266767641,67]),
    (19417,[7],[5],[153529,5]),
    (19421,[3],[53],[6793,43]),
    (19423,[],[5],[17]),
    (19427,[3],[5],[25654169,3]),
    (19429,[5],[188743021,13],[17]),
    (19433,[3],[5],[17]),
    (19441,[9721,4861,11],[653],[904489,5]),
    (19447,[11],[5],[97]),
    (19457,[3],[5],[17]),
    (19463,[3],[5],[17]),
    (19469,[3],[13],[73]),
    (19471,[1217],[29],[71865926919932641,7]),
    (19477,[9739,5],[5],[71954549982376921,7]),
    (19483,[4871,3],[5],[521]),
    (19489,[5],[197],[41]),
    (19501,[7],[190144501,95072251,11],[17]),
    (19507,[4877,3],[5],[17]),
    (19531,[19],[13],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,53,67,73,89,97,101,113,137,193,197,257,409,521,601,653,659,881,1181,1213,1217,1999,2089,2677,2777,2833,3617,4177,4817,4861,4871,4877,6793,8389,9619,9721,9739,33211,44017,153529,204857,367369,431369,904489,1286657,12641371,25654169,92265631,93209371,93886411,95072251,184531261,186418741,187772821,188743021,190144501,33839582014899781,67679164029799561,68046869435252401,68387617789556161,68473004462492281,69850096124591161,70867243266767641,71865926919932641,71954549982376921]
  exact validated_range 19135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime (union_prime primeSet114 primeSet12) (union_prime primeSet15 primeSet17))) (union_prime (union_prime (union_prime primeSet19 primeSet2) (union_prime primeSet28 primeSet3)) (union_prime (union_prime primeSet30 primeSet38) (union_prime primeSet4 primeSet40)))) (union_prime (union_prime (union_prime primeSet43 (union_prime primeSet44 primeSet49)) (union_prime (union_prime primeSet51 primeSet6) (union_prime primeSet63 primeSet67))) (union_prime (union_prime (union_prime primeSet7 primeSet74) (union_prime primeSet75 primeSet79)) (union_prime (union_prime primeSet8 primeSet9) (union_prime primeSet96 primeSet97))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval42 (lo : 19535 ≤ q) (hi : q < 19935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (19541,[3],[190925341,3079441,1539721,19],[17]),
    (19543,[7],[5],[41]),
    (19553,[3],[5],[641]),
    (19559,[3],[191277241,13],[17]),
    (19571,[3],[17],[41]),
    (19577,[3],[5],[10177,7]),
    (19583,[3],[5],[73533781450172161,7]),
    (19597,[41],[5],[2081]),
    (19603,[13],[5],[17]),
    (19609,[5],[13],[17]),
    (19661,[3],[13],[17]),
    (19681,[13],[193670881,43],[89]),
    (19687,[23],[5],[137]),
    (19697,[3],[5],[75261062289366241,37]),
    (19699,[5],[17],[7753,3877,7]),
    (19709,[3],[194222341,4021,2011],[75444635098595881,7]),
    (19717,[9859,5],[5],[2461712981713,7]),
    (19727,[3],[5],[75720623720605921,61]),
    (19739,[3],[13],[17]),
    (19751,[3],[195051001,97525501,48762751,12289,5],[76089785592102001,7]),
    (19753,[7],[5],[51769,5]),
    (19759,[5],[195209041,7],[41]),
    (19763,[3],[5],[17]),
    (19777,[11],[5],[76491232453806721,19]),
    (19793,[3],[5],[73]),
    (19801,[9901,4951,619],[17],[182713,7]),
    (19813,[9907,2477,3],[5],[17]),
    (19819,[5],[29],[113]),
    (19841,[3],[1493],[17]),
    (19843,[11],[5],[673]),
    (19853,[3],[5],[257]),
    (19861,[9931,13],[149],[77799077961890521,2251,563]),
    (19867,[4967,3],[5],[77893132850970361,991]),
    (19889,[3],[197786161,7],[11969,3]),
    (19891,[4973,3],[181],[281]),
    (19913,[3],[5],[78617056488524881,465781,232891,11]),
    (19919,[3],[198383281,397],[73]),
    (19927,[47],[5],[5737,19])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,47,61,73,89,113,137,149,181,257,281,397,563,619,641,673,991,1493,2011,2081,2251,2477,3877,4021,4951,4967,4973,5737,7753,9859,9901,9907,9931,10177,11969,12289,51769,182713,232891,465781,1539721,3079441,48762751,97525501,190925341,191277241,193670881,194222341,195051001,195209041,197786161,198383281,2461712981713,73533781450172161,75261062289366241,75444635098595881,75720623720605921,76089785592102001,76491232453806721,77799077961890521,77893132850970361,78617056488524881]
  exact validated_range 19535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet107 (union_prime primeSet114 primeSet12))) (union_prime (union_prime primeSet13 (union_prime primeSet16 primeSet19)) (union_prime primeSet2 (union_prime primeSet21 primeSet3)))) (union_prime (union_prime (union_prime primeSet30 (union_prime primeSet39 primeSet4)) (union_prime primeSet41 (union_prime primeSet45 primeSet52))) (union_prime (union_prime primeSet56 (union_prime primeSet6 primeSet7)) (union_prime (union_prime primeSet71 primeSet75) (union_prime primeSet79 primeSet97))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval43 (lo : 19935 ≤ q) (hi : q < 20335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (19937,[3],[5],[78996752805996481,7927,991]),
    (19949,[3],[37],[17]),
    (19961,[3],[4373,3],[137]),
    (19963,[7],[5],[1697]),
    (19973,[3],[5],[17]),
    (19979,[3],[17],[977]),
    (19991,[3],[89],[569]),
    (19993,[13],[5],[210601,7]),
    (19997,[3],[5],[433]),
    (20011,[5003,3],[37],[17]),
    (20021,[3],[200420221,1297],[46709473,7]),
    (20023,[2503,313],[5],[629113,73]),
    (20029,[5],[73],[97]),
    (20047,[7],[5],[2593,1297]),
    (20051,[3],[13],[17]),
    (20063,[3],[5],[41]),
    (20071,[13],[149],[6833,3]),
    (20089,[5],[101],[81433533430131121,61]),
    (20101,[19],[97],[31321,15661,41]),
    (20107,[11],[5],[409]),
    (20113,[89],[5],[17]),
    (20117,[3],[5],[41]),
    (20123,[3],[5],[1657]),
    (20129,[3],[13],[97]),
    (20143,[1259],[5],[17]),
    (20147,[3],[5],[17]),
    (20149,[5],[17],[137]),
    (20161,[17],[173],[9001,7]),
    (20173,[7],[5],[82804122356552521,237157,19]),
    (20177,[3],[5],[17]),
    (20183,[3],[5],[113]),
    (20201,[3],[29],[13049,3]),
    (20219,[3],[577],[83561974488488761,7]),
    (20231,[3],[204646681,19],[73]),
    (20233,[67],[5],[161233,19]),
    (20249,[3],[13],[17]),
    (20261,[3],[1229],[886969,5]),
    (20269,[5],[53],[809]),
    (20287,[317],[5],[1609]),
    (20297,[3],[5],[449]),
    (20323,[5081,3],[5],[17]),
    (20327,[3],[5],[449]),
    (20333,[3],[5],[41])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,53,61,67,73,89,97,101,113,137,149,173,313,317,409,433,449,569,577,809,977,991,1229,1259,1297,1609,1657,1697,2503,2593,4373,5003,5081,6833,7927,9001,13049,15661,31321,161233,210601,237157,629113,886969,46709473,200420221,204646681,78996752805996481,81433533430131121,82804122356552521,83561974488488761]
  exact validated_range 19935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet114 (union_prime primeSet12 primeSet15))) (union_prime (union_prime primeSet17 (union_prime primeSet18 primeSet2)) (union_prime primeSet21 (union_prime primeSet23 primeSet28)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet38 primeSet4)) (union_prime primeSet40 (union_prime primeSet41 primeSet47))) (union_prime (union_prime primeSet48 (union_prime primeSet5 primeSet7)) (union_prime (union_prime primeSet70 primeSet79) (union_prime primeSet80 primeSet97))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval44 (lo : 20335 ≤ q) (hi : q < 20735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (20341,[7],[29],[17]),
    (20347,[5087,3],[5],[17]),
    (20353,[10177,7],[5],[401]),
    (20357,[3],[5],[17]),
    (20359,[5],[207244441,127],[3617,3]),
    (20369,[3],[149],[89]),
    (20389,[5],[13],[73]),
    (20393,[3],[5],[89]),
    (20399,[3],[29],[86577594720439201,84140743,67]),
    (20407,[2551,11],[5],[233]),
    (20411,[3],[373],[4292161,7]),
    (20431,[1277],[13],[6089,3]),
    (20441,[3],[13],[1756202641,19]),
    (20443,[19],[5],[17]),
    (20477,[3],[5],[17]),
    (20479,[5],[829],[2639353,71]),
    (20483,[3],[5],[17]),
    (20507,[3],[5],[89]),
    (20509,[5],[13],[137]),
    (20521,[331],[13877,3],[17]),
    (20533,[10267,17],[5],[313]),
    (20543,[3],[5],[617]),
    (20549,[3],[17],[401]),
    (20551,[7],[113],[17]),
    (20563,[53],[5],[79490729,3]),
    (20593,[7],[5],[9143633,3]),
    (20599,[5],[212159401,7],[5801,3]),
    (20611,[5153,3],[1217],[89]),
    (20627,[3],[5],[108457,7]),
    (20639,[3],[13],[2689,5]),
    (20641,[10321,13],[6661,3331,7],[52810454017,7]),
    (20663,[3],[5],[17]),
    (20681,[3],[213851881,3499,5],[17]),
    (20693,[3],[5],[26619713,3]),
    (20707,[167],[5],[110569,5]),
    (20717,[3],[5],[285697,7]),
    (20719,[5],[17],[41]),
    (20731,[71],[2477,3],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,41,53,67,71,73,89,113,127,137,149,167,233,313,331,373,401,617,829,1217,1277,2477,2551,2689,3331,3499,3617,5087,5153,5801,6089,6661,10177,10267,10321,13877,108457,110569,285697,2639353,4292161,9143633,26619713,79490729,84140743,207244441,212159401,213851881,1756202641,52810454017,86577594720439201]
  exact validated_range 20335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet103)) (union_prime primeSet105 (union_prime primeSet107 primeSet12))) (union_prime (union_prime primeSet122 (union_prime primeSet13 primeSet14)) (union_prime primeSet15 (union_prime primeSet19 primeSet2)))) (union_prime (union_prime (union_prime primeSet22 (union_prime primeSet3 primeSet36)) (union_prime primeSet4 (union_prime primeSet42 primeSet55))) (union_prime (union_prime primeSet57 (union_prime primeSet67 primeSet7)) (union_prime (union_prime primeSet74 primeSet80) (union_prime primeSet9 primeSet97))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval45 (lo : 20735 ≤ q) (hi : q < 21135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (20743,[2593,1297],[5],[41]),
    (20747,[3],[5],[92638439795942041,199]),
    (20749,[5],[2549,3],[17]),
    (20753,[3],[5],[257]),
    (20759,[3],[73],[17]),
    (20771,[3],[89],[93067838440491241,1741]),
    (20773,[13],[5],[41]),
    (20789,[3],[12973,13],[17]),
    (20807,[3],[5],[401]),
    (20809,[5],[11969,3],[337]),
    (20849,[3],[27397,7],[94473699379000801,7]),
    (20857,[10429,5],[5],[17]),
    (20873,[3],[5],[233]),
    (20879,[3],[1321],[4073,3]),
    (20887,[7],[5],[113]),
    (20897,[3],[5],[353]),
    (20899,[5],[13],[26681,3]),
    (20903,[3],[5],[89]),
    (20921,[3],[29],[19545481,11]),
    (20929,[5],[219011521,1009],[17]),
    (20939,[3],[219220861,7],[96115571356720921,48057785678360461,193]),
    (20947,[5237,3],[5],[96262544058111241,7]),
    (20959,[5],[17497,13],[17]),
    (20963,[3],[5],[17]),
    (20981,[3],[220101181,7],[449]),
    (20983,[43],[5],[9433,53]),
    (21001,[10501,59],[41],[2966207353,11]),
    (21011,[3],[53],[449]),
    (21013,[7],[5],[97481509679288281,1741]),
    (21017,[3],[5],[97555756553387761,7]),
    (21019,[5],[7069,5],[41]),
    (21023,[3],[5],[59707289,3]),
    (21031,[11],[241],[17]),
    (21059,[3],[17],[98337911994976681,7]),
    (21061,[10531,2633,3],[137],[17]),
    (21067,[23],[5],[233]),
    (21089,[3],[1993],[17]),
    (21101,[3],[17],[41]),
    (21107,[3],[5],[73]),
    (21121,[59],[37],[1289])]
  let known : List ℕ := [3,5,7,11,13,17,23,29,37,41,43,53,59,73,89,113,137,193,199,233,241,257,337,353,401,449,1009,1289,1297,1321,1741,1993,2549,2593,2633,4073,5237,7069,9433,10429,10501,10531,11969,12973,17497,26681,27397,19545481,59707289,219011521,219220861,220101181,2966207353,48057785678360461,92638439795942041,93067838440491241,94473699379000801,96115571356720921,96262544058111241,97481509679288281,97555756553387761,98337911994976681]
  exact validated_range 20735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet106 (union_prime primeSet113 primeSet114))) (union_prime (union_prime primeSet115 (union_prime primeSet12 primeSet123)) (union_prime primeSet15 (union_prime primeSet19 primeSet20)))) (union_prime (union_prime (union_prime primeSet21 (union_prime primeSet24 primeSet27)) (union_prime primeSet3 (union_prime primeSet4 primeSet5))) (union_prime (union_prime primeSet6 (union_prime primeSet65 primeSet7)) (union_prime primeSet72 (union_prime primeSet80 primeSet97))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval46 (lo : 21135 ≤ q) (hi : q < 21535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (21139,[5],[569],[17]),
    (21143,[3],[5],[1777]),
    (21149,[3],[193],[113]),
    (21157,[71],[5],[17]),
    (21163,[11],[5],[17]),
    (21169,[5],[13],[100408707336843361,151]),
    (21179,[3],[109],[97]),
    (21187,[5297,3],[5],[193]),
    (21191,[3],[7577,3],[17]),
    (21193,[10597,7],[5],[97]),
    (21211,[5303,3],[13],[41]),
    (21221,[3],[13],[73]),
    (21227,[3],[5],[101513659472104921,7]),
    (21247,[83],[5],[101896783675415041,373]),
    (21269,[3],[29],[17]),
    (21277,[10639,5],[5],[102473502075855721,7]),
    (21283,[17],[5],[89]),
    (21313,[10657,73],[5],[113]),
    (21317,[3],[5],[41]),
    (21319,[5],[5521,11],[103285016374528561,7]),
    (21323,[3],[5],[41]),
    (21341,[3],[13],[103712013900117481,92189203,857]),
    (21347,[3],[5],[41]),
    (21377,[3],[5],[17]),
    (21379,[5],[337],[73]),
    (21383,[3],[5],[104530865945085361,52265432972542681,6269,3]),
    (21391,[7],[228787441,13],[104687385861082081,43]),
    (21397,[13],[5],[89]),
    (21401,[3],[617],[17]),
    (21407,[3],[5],[593]),
    (21419,[3],[13],[241]),
    (21433,[7],[5],[3597017,3]),
    (21467,[3],[5],[539993,3]),
    (21481,[23],[13],[41]),
    (21487,[17],[5],[41]),
    (21491,[3],[37],[10735849,5]),
    (21493,[11],[5],[48744401,3]),
    (21499,[5],[231103501,7],[137]),
    (21503,[3],[5],[17]),
    (21517,[7],[5],[107175836982050761,106219,5]),
    (21521,[3],[231576721,13],[248569,5]),
    (21523,[5381,3],[5],[1061897,3]),
    (21529,[5],[231748921,739],[6961,59])]
  let known : List ℕ := [3,5,7,11,13,17,23,29,37,41,43,59,71,73,83,89,97,109,113,137,151,193,241,337,373,569,593,617,739,857,1777,5297,5303,5381,5521,6269,6961,7577,10597,10639,10657,106219,248569,539993,1061897,3597017,10735849,48744401,92189203,228787441,231103501,231576721,231748921,52265432972542681,100408707336843361,101513659472104921,101896783675415041,102473502075855721,103285016374528561,103712013900117481,104530865945085361,104687385861082081,107175836982050761]
  exact validated_range 21135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet102 (union_prime primeSet105 primeSet114))) (union_prime (union_prime primeSet115 (union_prime primeSet13 primeSet14)) (union_prime primeSet15 (union_prime primeSet16 primeSet2)))) (union_prime (union_prime (union_prime primeSet20 primeSet3) (union_prime primeSet35 (union_prime primeSet41 primeSet5))) (union_prime (union_prime primeSet50 (union_prime primeSet56 primeSet61)) (union_prime primeSet71 (union_prime primeSet80 primeSet98))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval47 (lo : 21535 ≤ q) (hi : q < 21935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (21557,[3],[5],[73]),
    (21559,[5],[13],[10177,7]),
    (21563,[3],[5],[41]),
    (21569,[3],[17],[41]),
    (21577,[10789,5],[5],[281]),
    (21587,[3],[5],[487489,5]),
    (21589,[5],[233042461,116521231,7282577,3],[108617576791788121,1306519,5]),
    (21599,[3],[1097],[17]),
    (21601,[7],[13],[113]),
    (21611,[3],[13],[409]),
    (21613,[101],[5],[857]),
    (21617,[3],[5],[142537,11]),
    (21647,[3],[5],[3449,3]),
    (21649,[5],[149],[17]),
    (21661,[10831,677],[89],[110073813733782121,7]),
    (21673,[10837,5419,5],[5],[17]),
    (21683,[3],[5],[17]),
    (21701,[3],[181],[17]),
    (21713,[3],[5],[111134611024594081,55567305512297041,53]),
    (21727,[7],[5],[41]),
    (21737,[3],[5],[271849,5]),
    (21739,[5],[17],[111667875710671321,7]),
    (21751,[2719,5],[236553001,7],[17]),
    (21757,[11],[5],[41]),
    (21767,[3],[5],[383633,3]),
    (21773,[3],[5],[137]),
    (21787,[13],[5],[112657403618905081,7]),
    (21799,[5],[37],[601]),
    (21803,[3],[5],[17]),
    (21817,[10909,5],[5],[73]),
    (21821,[3],[41],[11297057,3]),
    (21839,[3],[89],[41]),
    (21841,[67],[17],[257]),
    (21851,[3],[157],[58772561,3]),
    (21859,[5],[53],[26849,3]),
    (21863,[3],[5],[240763489,5]),
    (21871,[1367],[13],[17]),
    (21881,[3],[197],[17]),
    (21893,[3],[5],[114865898111647801,7]),
    (21911,[3],[240045961,13],[17]),
    (21929,[3],[240440521,7],[4904233,293])]
  let known : List ℕ := [3,5,7,11,13,17,37,41,53,67,73,89,101,113,137,149,157,181,197,257,281,293,409,601,677,857,1097,1367,2719,3449,5419,10177,10789,10831,10837,10909,26849,142537,271849,383633,487489,1306519,4904233,7282577,11297057,58772561,116521231,233042461,236553001,240045961,240440521,240763489,55567305512297041,108617576791788121,110073813733782121,111134611024594081,111667875710671321,112657403618905081,114865898111647801]
  exact validated_range 21535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet106)) (union_prime primeSet115 (union_prime primeSet13 primeSet19))) (union_prime (union_prime primeSet2 (union_prime primeSet20 primeSet27)) (union_prime (union_prime primeSet3 primeSet37) (union_prime primeSet4 primeSet42)))) (union_prime (union_prime (union_prime primeSet44 (union_prime primeSet45 primeSet51)) (union_prime primeSet57 (union_prime primeSet60 primeSet62))) (union_prime (union_prime primeSet72 (union_prime primeSet76 primeSet8)) (union_prime (union_prime primeSet80 primeSet9) (union_prime primeSet97 primeSet98))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval48 (lo : 21935 ≤ q) (hi : q < 22335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (21937,[7],[5],[21728297,3]),
    (21943,[13],[5],[3930841,17]),
    (21961,[79],[773],[137]),
    (21977,[3],[5],[116638959572791921,7]),
    (21991,[2749,5],[13],[113]),
    (21997,[17],[5],[2297,3]),
    (22003,[5501,3],[5],[41]),
    (22013,[3],[5],[17]),
    (22027,[5507,3],[5],[117704051374317721,127]),
    (22031,[3],[8693,3],[41]),
    (22037,[3],[5],[372049,5]),
    (22039,[5],[242858761,121429381,60714691,383],[117960755103192721,7]),
    (22051,[37],[109],[17]),
    (22063,[7],[5],[480209,3]),
    (22067,[3],[5],[137]),
    (22073,[3],[5],[617]),
    (22079,[3],[13],[113]),
    (22091,[3],[229],[17]),
    (22093,[11047,1381],[5],[449]),
    (22109,[3],[101],[17]),
    (22111,[691],[373],[1240361,3]),
    (22123,[5531,3],[5],[233]),
    (22129,[5],[101],[73]),
    (22133,[3],[5],[119986156100478361,19]),
    (22147,[7],[5],[233]),
    (22153,[11],[5],[17]),
    (22157,[3],[5],[337]),
    (22159,[5],[4201,11],[17]),
    (22171,[23],[245776621,7],[1609]),
    (22189,[5],[17],[2098609,5]),
    (22193,[3],[5],[17]),
    (22229,[3],[409],[2680753,139]),
    (22247,[3],[5],[122477361974861041,19]),
    (22259,[3],[247731541,123865771,499],[281]),
    (22271,[3],[1861],[233]),
    (22273,[7],[5],[673]),
    (22277,[3],[5],[41]),
    (22279,[5],[233],[17]),
    (22283,[3],[5],[25266737,3]),
    (22291,[5573,3],[17],[123449180652959881,7]),
    (22303,[17],[5],[33721,13]),
    (22307,[3],[5],[41])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,37,41,73,79,101,109,113,127,137,139,229,233,281,337,373,383,409,449,499,617,673,691,773,1381,1609,1861,2297,2749,4201,5501,5507,5531,5573,8693,11047,33721,372049,480209,1240361,2098609,2680753,3930841,21728297,25266737,60714691,121429381,123865771,242858761,245776621,247731541,116638959572791921,117704051374317721,117960755103192721,119986156100478361,122477361974861041,123449180652959881]
  exact validated_range 21935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet11)) (union_prime primeSet115 (union_prime primeSet13 primeSet18))) (union_prime (union_prime primeSet2 (union_prime primeSet20 primeSet28)) (union_prime (union_prime primeSet4 primeSet44) (union_prime primeSet45 primeSet5)))) (union_prime (union_prime (union_prime primeSet51 (union_prime primeSet53 primeSet55)) (union_prime primeSet56 (union_prime primeSet6 primeSet66))) (union_prime (union_prime primeSet67 (union_prime primeSet72 primeSet76)) (union_prime (union_prime primeSet77 primeSet8) (union_prime primeSet80 primeSet81))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval49 (lo : 22335 ≤ q) (hi : q < 22735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (22343,[3],[5],[97]),
    (22349,[3],[241],[124739036845897801,23660809,5]),
    (22367,[3],[5],[8081,3]),
    (22369,[5],[250186081,37],[9473,3]),
    (22381,[19],[13],[17]),
    (22391,[3],[13],[17]),
    (22397,[3],[5],[17]),
    (22409,[3],[269],[280125697,1663]),
    (22433,[3],[5],[73]),
    (22441,[7],[9949,5],[41]),
    (22447,[23],[5],[6181057,13]),
    (22453,[103],[5],[33601,53]),
    (22469,[3],[13],[113]),
    (22481,[3],[1193],[12552233,3]),
    (22483,[7],[5],[17]),
    (22501,[11251,29],[253147501,73],[401]),
    (22511,[3],[13],[20521,331]),
    (22531,[43],[797],[113]),
    (22541,[3],[41],[313]),
    (22543,[1409],[5],[129126936748274401,7]),
    (22549,[5],[229],[1129]),
    (22567,[7],[5],[17]),
    (22571,[3],[4337,3],[137114137,7]),
    (22573,[11287,17],[5],[2129,3]),
    (22613,[3],[5],[233]),
    (22619,[3],[255809581,7],[17]),
    (22621,[11311,7],[317],[130923378346174441,7]),
    (22637,[3],[5],[1359641,3]),
    (22639,[5],[109],[226201,17]),
    (22643,[3],[5],[89]),
    (22651,[7],[13],[97]),
    (22669,[5],[197],[17]),
    (22679,[3],[257168521,13],[132271295872317841,151]),
    (22691,[3],[17],[641]),
    (22697,[3],[5],[17]),
    (22699,[5],[17],[12409,5]),
    (22709,[3],[1613],[21433,7]),
    (22717,[37],[5],[41]),
    (22721,[3],[258121921,67],[17]),
    (22727,[3],[5],[17])]
  let known : List ℕ := [3,5,7,13,17,19,23,29,37,41,43,53,67,73,89,97,103,109,113,151,197,229,233,241,269,313,317,331,401,641,797,1129,1193,1409,1613,1663,2129,4337,8081,9473,9949,11251,11287,11311,12409,20521,21433,33601,226201,1359641,6181057,12552233,23660809,137114137,250186081,253147501,255809581,257168521,258121921,280125697,124739036845897801,129126936748274401,130923378346174441,132271295872317841]
  exact validated_range 22335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet104)) (union_prime primeSet106 (union_prime primeSet11 primeSet115))) (union_prime (union_prime primeSet116 (union_prime primeSet17 primeSet19)) (union_prime primeSet2 (union_prime primeSet20 primeSet21)))) (union_prime (union_prime (union_prime primeSet26 (union_prime primeSet28 primeSet3)) (union_prime primeSet4 (union_prime primeSet41 primeSet5))) (union_prime (union_prime primeSet51 (union_prime primeSet59 primeSet6)) (union_prime primeSet63 (union_prime primeSet77 primeSet81))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval50 (lo : 22735 ≤ q) (hi : q < 23135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (22739,[3],[6637,3319,5],[133676618486509321,7]),
    (22741,[83],[457],[41]),
    (22751,[3],[1453],[671753,3]),
    (22769,[3],[259213681,7],[41]),
    (22777,[7],[5],[449]),
    (22783,[89],[5],[137]),
    (22787,[3],[5],[134808915106711081,193]),
    (22807,[2851,23],[5],[449]),
    (22811,[3],[29],[2003201,3]),
    (22817,[3],[5],[193]),
    (22853,[3],[5],[4409,3]),
    (22859,[3],[13],[73]),
    (22861,[7],[17],[89]),
    (22871,[3],[261541321,7],[73]),
    (22877,[3],[5],[257]),
    (22901,[3],[13],[17]),
    (22907,[3],[5],[17]),
    (22921,[73],[12409,5],[113]),
    (22937,[3],[5],[257]),
    (22943,[3],[5],[12697,7]),
    (22961,[3],[263603761,37],[138973885099482721,2662399,5]),
    (22963,[5741,3],[5],[41]),
    (22973,[3],[5],[73]),
    (22993,[11497,5749,5],[5],[17]),
    (23003,[3],[5],[17]),
    (23011,[11],[97],[617]),
    (23017,[17],[5],[73]),
    (23021,[3],[3449,3],[449]),
    (23027,[3],[5],[17]),
    (23029,[5],[661],[1193]),
    (23039,[3],[17],[41]),
    (23041,[41],[13],[1481]),
    (23053,[11527,11],[5],[97]),
    (23057,[3],[5],[137]),
    (23059,[5],[2689,5],[2552833,67]),
    (23063,[3],[5],[89]),
    (23071,[7],[266135521,181],[17]),
    (23081,[3],[1033],[18484889,3]),
    (23087,[3],[5],[3445529,3]),
    (23099,[3],[17],[79522749457,23]),
    (23117,[3],[5],[193]),
    (23131,[5783,3],[37],[73])]
  let known : List ℕ := [3,5,7,11,13,17,23,29,37,41,67,73,83,89,97,113,137,181,193,257,449,457,617,661,1033,1193,1453,1481,2689,2851,3319,3449,4409,5741,5749,5783,6637,11497,11527,12409,12697,671753,2003201,2552833,2662399,3445529,18484889,259213681,261541321,263603761,266135521,79522749457,133676618486509321,134808915106711081,138973885099482721]
  exact validated_range 22735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet102 (union_prime primeSet103 primeSet107))) (union_prime (union_prime primeSet11 (union_prime primeSet116 primeSet13)) (union_prime primeSet15 (union_prime primeSet2 primeSet20)))) (union_prime (union_prime (union_prime primeSet21 (union_prime primeSet3 primeSet4)) (union_prime primeSet53 (union_prime primeSet54 primeSet55))) (union_prime (union_prime primeSet65 (union_prime primeSet7 primeSet8)) (union_prime primeSet81 (union_prime primeSet9 primeSet98))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval51 (lo : 23135 ≤ q) (hi : q < 23535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (23143,[11],[5],[137]),
    (23159,[3],[29],[927961,7]),
    (23167,[181],[5],[313]),
    (23173,[11587,2897,3],[5],[17]),
    (23189,[3],[5701,2851,23],[6473,3]),
    (23197,[7],[5],[17]),
    (23201,[3],[17],[331889,3]),
    (23203,[5801,3],[5],[17]),
    (23209,[5],[17],[41]),
    (23227,[5807,3],[5],[31601,3]),
    (23251,[5813,3],[229],[1361]),
    (23269,[5],[17],[146582080920071161,37]),
    (23279,[3],[37],[186845980513,211]),
    (23291,[3],[13],[41]),
    (23293,[19],[5],[141497,3]),
    (23297,[3],[5],[73]),
    (23311,[47],[17],[11617,37]),
    (23321,[3],[101],[6977,3]),
    (23327,[3],[5],[97]),
    (23333,[3],[5],[17]),
    (23339,[3],[272354461,1657],[17]),
    (23357,[3],[5],[1697]),
    (23369,[3],[13],[241]),
    (23371,[5843,3],[17],[8969,3]),
    (23399,[3],[97],[641]),
    (23417,[3],[5],[17]),
    (23431,[29],[13],[150706956858160561,199]),
    (23447,[3],[5],[151119023317476241,7]),
    (23459,[3],[2729,3],[89]),
    (23473,[11],[5],[2273,3]),
    (23497,[379],[5],[3361,41]),
    (23509,[5],[13],[17]),
    (23531,[3],[29],[41])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,47,73,89,97,101,137,181,199,211,229,241,313,379,641,1361,1657,1697,2273,2729,2851,2897,3361,5701,5801,5807,5813,5843,6473,6977,8969,11587,11617,31601,141497,331889,927961,272354461,186845980513,146582080920071161,150706956858160561,151119023317476241]
  exact validated_range 23135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet107 (union_prime primeSet116 primeSet13))) (union_prime (union_prime primeSet14 primeSet15) (union_prime primeSet18 (union_prime primeSet2 primeSet20)))) (union_prime (union_prime (union_prime primeSet28 primeSet37) (union_prime primeSet4 (union_prime primeSet43 primeSet49))) (union_prime (union_prime primeSet5 (union_prime primeSet6 primeSet8)) (union_prime primeSet81 (union_prime primeSet9 primeSet98))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval52 (lo : 23535 ≤ q) (hi : q < 23935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (23537,[3],[5],[17]),
    (23539,[5],[277042261,7],[1049]),
    (23549,[3],[17],[37409,3]),
    (23557,[11779,5],[5],[73]),
    (23561,[3],[13],[41]),
    (23563,[43],[5],[42929,3]),
    (23567,[3],[5],[154236517796686561,157]),
    (23581,[13],[9413,3],[17]),
    (23593,[47],[5],[154918283072931601,7]),
    (23599,[5],[1489],[113]),
    (23603,[3],[5],[155181101375194441,163]),
    (23609,[3],[17],[57182929,5]),
    (23623,[2953,7],[5],[9473,3]),
    (23627,[3],[5],[155813229624823321,43]),
    (23629,[5],[13],[4049,3]),
    (23633,[3],[5],[19006409,3]),
    (23663,[3],[5],[313]),
    (23669,[3],[677],[233]),
    (23671,[11],[1117],[41]),
    (23677,[11839,5],[5],[1201]),
    (23687,[3],[5],[36452201,3]),
    (23689,[5],[41],[17]),
    (23719,[5],[17],[158254294699451761,7]),
    (23741,[3],[2381,3],[17]),
    (23743,[7],[5],[18169,5]),
    (23747,[3],[5],[17]),
    (23753,[3],[5],[41]),
    (23761,[109],[50581,7],[3889,5]),
    (23767,[2971,743],[5],[353]),
    (23773,[11887,743],[5],[4793,3]),
    (23789,[3],[41],[2857,1429]),
    (23801,[3],[61],[160454101043367601,80227050521683801,11]),
    (23813,[3],[5],[160777937161671481,691]),
    (23819,[3],[1433],[17]),
    (23827,[7],[5],[161156365229456521,61]),
    (23831,[3],[283958281,2917,1459],[161264610129033361,7]),
    (23833,[17],[5],[5273,3]),
    (23857,[79],[5],[134081,3]),
    (23869,[5],[617],[115932721,2719,5]),
    (23873,[3],[5],[391801,227]),
    (23879,[3],[29],[137]),
    (23887,[1493],[5],[17]),
    (23893,[13],[5],[17]),
    (23899,[5],[13],[86137,13]),
    (23909,[3],[285820141,142910071,149],[97]),
    (23911,[7],[181],[17]),
    (23917,[11959,5],[5],[17]),
    (23929,[5],[286298521,6367,199],[89])]
  let known : List ℕ := [3,5,7,11,13,17,29,41,43,47,61,73,79,89,97,109,113,137,149,157,163,181,199,227,233,313,353,617,677,691,743,1049,1117,1201,1429,1433,1459,1489,1493,2381,2719,2857,2917,2953,2971,3889,4049,4793,5273,6367,9413,9473,11779,11839,11887,11959,18169,37409,42929,50581,86137,134081,391801,19006409,36452201,57182929,115932721,142910071,277042261,283958281,285820141,286298521,80227050521683801,154236517796686561,154918283072931601,155181101375194441,155813229624823321,158254294699451761,160454101043367601,160777937161671481,161156365229456521,161264610129033361]
  exact validated_range 23535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet104 primeSet105) (union_prime primeSet116 primeSet12))) (union_prime (union_prime (union_prime primeSet124 primeSet13) (union_prime primeSet14 primeSet19)) (union_prime (union_prime primeSet2 primeSet20) (union_prime primeSet21 primeSet25)))) (union_prime (union_prime (union_prime primeSet29 (union_prime primeSet3 primeSet30)) (union_prime (union_prime primeSet34 primeSet37) (union_prime primeSet4 primeSet44))) (union_prime (union_prime (union_prime primeSet7 primeSet76) (union_prime primeSet77 primeSet8)) (union_prime (union_prime primeSet81 primeSet82) (union_prime primeSet97 primeSet98))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval53 (lo : 23935 ≤ q) (hi : q < 24335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (23957,[3],[5],[164702327257373401,7]),
    (23971,[13],[29],[41]),
    (23977,[19],[5],[165253009528123921,82626504764061961,11]),
    (23981,[3],[97],[601]),
    (23993,[3],[5],[89]),
    (24001,[11],[288024001,7],[165915649728048001,35379781,1931]),
    (24007,[3001,19],[5],[73]),
    (24019,[5],[13],[17]),
    (24023,[3],[5],[17]),
    (24029,[3],[13],[17]),
    (24043,[6011,3],[5],[45857129,3]),
    (24049,[5],[157],[167246906578034401,7]),
    (24061,[53],[2621,3],[393577,47]),
    (24071,[3],[13],[137]),
    (24077,[3],[5],[281]),
    (24083,[3],[5],[260580769,5]),
    (24091,[19],[290188141,127],[17]),
    (24097,[12049,5],[5],[17]),
    (24103,[23],[5],[97]),
    (24107,[3],[5],[89]),
    (24109,[5],[10993,23],[1256737,7]),
    (24113,[3],[5],[113]),
    (24121,[7],[290911321,13],[17]),
    (24133,[11],[5],[169595863675026361,7]),
    (24137,[3],[5],[169708332433081681,37]),
    (24151,[3019,5],[291635401,145817701,72908851,17],[5521,11]),
    (24169,[5],[29],[433]),
    (24179,[3],[449],[337]),
    (24181,[107],[41],[170949184172209561,7]),
    (24197,[3],[5],[409]),
    (24203,[3],[5],[97]),
    (24223,[757],[5],[17]),
    (24229,[5],[17],[2161,23]),
    (24239,[3],[1637],[137]),
    (24247,[7],[5],[704441,3]),
    (24251,[3],[53],[17]),
    (24281,[3],[41],[521]),
    (24317,[3],[5],[174827595081643561,1840723,460181,3]),
    (24329,[3],[295950121,13],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,47,53,73,89,97,107,113,127,137,157,281,337,409,433,449,521,601,757,1637,1931,2161,2621,3001,3019,5521,6011,10993,12049,393577,460181,704441,1256737,1840723,35379781,45857129,72908851,145817701,260580769,288024001,290188141,290911321,291635401,295950121,82626504764061961,164702327257373401,165253009528123921,165915649728048001,167246906578034401,169595863675026361,169708332433081681,170949184172209561,174827595081643561]
  exact validated_range 23935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet105)) (union_prime primeSet116 (union_prime primeSet13 primeSet14))) (union_prime (union_prime primeSet2 (union_prime primeSet20 primeSet21)) (union_prime primeSet44 (union_prime primeSet45 primeSet48)))) (union_prime (union_prime (union_prime primeSet5 (union_prime primeSet51 primeSet53)) (union_prime primeSet6 (union_prime primeSet69 primeSet7))) (union_prime (union_prime primeSet73 (union_prime primeSet77 primeSet8)) (union_prime (union_prime primeSet81 primeSet82) (union_prime primeSet97 primeSet98))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval54 (lo : 24335 ≤ q) (hi : q < 24735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (24337,[43],[5],[175403466773102881,19]),
    (24359,[3],[296680441,379],[17]),
    (24371,[3],[296972821,148486411,37121603,3],[241]),
    (24373,[7],[5],[1097081,3]),
    (24379,[5],[10861,5431,7],[176617427081440441,19]),
    (24391,[3049,5],[17],[457]),
    (24407,[3],[5],[177430227310659601,37]),
    (24413,[3],[5],[177604763138747881,7]),
    (24419,[3],[13],[257]),
    (24421,[12211,43],[298192621,7],[17]),
    (24439,[5],[313],[41]),
    (24443,[3],[5],[394536801313,19]),
    (24469,[5],[299365981,1867],[87313,149]),
    (24473,[3],[5],[353]),
    (24481,[12241,6121,3061,1531],[401],[4273,2137,1069]),
    (24499,[5],[300100501,13],[17]),
    (24509,[3],[41],[409]),
    (24517,[13],[5],[80136095713,257]),
    (24527,[3],[5],[89]),
    (24533,[3],[5],[17]),
    (24547,[17],[5],[176329,5]),
    (24551,[3],[29],[432857,3]),
    (24571,[6143,3],[301867021,19],[409]),
    (24593,[3],[5],[182900984637645601,91450492318822801,11]),
    (24611,[3],[37],[73]),
    (24623,[3],[5],[73]),
    (24631,[3079,5],[303343081,7],[17]),
    (24659,[3],[173],[17]),
    (24671,[3],[17],[97]),
    (24677,[3],[5],[398273,3]),
    (24683,[3],[5],[3121,7]),
    (24691,[6173,3],[29],[1193]),
    (24697,[53],[5],[1777]),
    (24709,[5],[305267341,97],[17]),
    (24733,[83],[5],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,53,73,83,89,97,149,173,241,257,313,353,379,401,409,457,1069,1193,1531,1777,1867,2137,3049,3061,3079,3121,4273,5431,6121,6143,6173,10861,12211,12241,87313,176329,398273,432857,1097081,37121603,148486411,296680441,296972821,298192621,299365981,300100501,301867021,303343081,305267341,80136095713,394536801313,91450492318822801,175403466773102881,176617427081440441,177430227310659601,177604763138747881,182900984637645601]
  exact validated_range 24335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet107)) (union_prime primeSet11 (union_prime primeSet116 primeSet13))) (union_prime (union_prime primeSet14 (union_prime primeSet20 primeSet21)) (union_prime primeSet3 (union_prime primeSet34 primeSet39)))) (union_prime (union_prime (union_prime primeSet4 (union_prime primeSet44 primeSet45)) (union_prime primeSet5 (union_prime primeSet50 primeSet6))) (union_prime (union_prime primeSet69 (union_prime primeSet77 primeSet8)) (union_prime (union_prime primeSet82 primeSet91) (union_prime primeSet97 primeSet98))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval55 (lo : 24735 ≤ q) (hi : q < 25135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (24749,[3],[29],[48049,5]),
    (24763,[41],[5],[188010902849828281,7]),
    (24767,[3],[5],[17]),
    (24781,[12391,1549],[53],[769]),
    (24793,[7],[5],[241]),
    (24799,[5],[13],[97]),
    (24809,[3],[13],[1698913,7]),
    (24821,[3],[37],[2380648033,71]),
    (24841,[12421,6211,1553],[17],[6329,3]),
    (24847,[1553],[5],[593]),
    (24851,[3],[13],[190697711723992201,37]),
    (24859,[5],[6421,13],[1297]),
    (24877,[7],[5],[4086457,59]),
    (24889,[5],[3121,7],[15377,3]),
    (24907,[13],[5],[17]),
    (24917,[3],[5],[192731638309379161,7]),
    (24919,[5],[41],[233]),
    (24923,[3],[5],[192917344065926521,7]),
    (24943,[1559],[5],[233]),
    (24953,[3],[5],[1049]),
    (24967,[3121,7],[5],[20161,17]),
    (24971,[3],[137],[17]),
    (24977,[3],[5],[194594741266789921,373]),
    (24979,[5],[311975221,13],[97]),
    (24989,[3],[3061,1531],[194968976808457321,1993]),
    (25013,[3],[5],[41]),
    (25031,[3],[313275481,13],[1753]),
    (25033,[12517,11],[5],[17]),
    (25037,[3],[5],[41]),
    (25057,[11],[5],[197099851139928001,7]),
    (25073,[3],[5],[17]),
    (25087,[7],[5],[198045474828794881,99022737414397441,71]),
    (25097,[3],[5],[198361437552914641,19]),
    (25111,[43],[13],[17]),
    (25117,[19],[5],[17]),
    (25121,[3],[13],[199121290560229441,139]),
    (25127,[3],[5],[199311594424222321,7])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,53,59,71,97,137,139,233,241,373,593,769,1049,1297,1531,1549,1553,1559,1753,1993,3061,3121,6211,6329,6421,12391,12421,12517,15377,20161,48049,1698913,4086457,311975221,313275481,2380648033,99022737414397441,188010902849828281,190697711723992201,192731638309379161,192917344065926521,194594741266789921,194968976808457321,197099851139928001,198045474828794881,198361437552914641,199121290560229441,199311594424222321]
  exact validated_range 24735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet115 (union_prime primeSet116 primeSet117))) (union_prime (union_prime primeSet122 primeSet14) (union_prime primeSet2 (union_prime primeSet21 primeSet23)))) (union_prime (union_prime (union_prime primeSet26 primeSet3) (union_prime primeSet30 (union_prime primeSet4 primeSet5))) (union_prime (union_prime primeSet52 primeSet57) (union_prime primeSet6 (union_prime primeSet8 primeSet82))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval56 (lo : 25135 ≤ q) (hi : q < 25535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (25147,[6287,3],[5],[41]),
    (25153,[12577,19],[5],[200137821227840641,547]),
    (25163,[3],[5],[73]),
    (25169,[3],[316739281,79],[17]),
    (25171,[7],[137],[41]),
    (25183,[787],[5],[601]),
    (25189,[5],[13],[1603601,3]),
    (25219,[5],[317998981,7],[17]),
    (25229,[3],[4637,3],[41]),
    (25237,[12619,5],[5],[17]),
    (25243,[6311,3],[5],[17]),
    (25247,[3],[5],[17]),
    (25253,[3],[5],[17]),
    (25261,[17],[319059061,7],[233]),
    (25301,[3],[1289],[601]),
    (25303,[3163,7],[5],[3257,3]),
    (25307,[3],[5],[8017,19]),
    (25309,[5],[17],[73]),
    (25321,[11],[109],[17]),
    (25339,[5],[37],[17]),
    (25343,[3],[5],[407153,3]),
    (25349,[3],[321285901,7],[17]),
    (25357,[409],[5],[206709999961273801,7]),
    (25367,[3],[5],[97]),
    (25373,[3],[5],[17]),
    (25391,[3],[2957,3],[23561,3]),
    (25409,[3],[322808641,13],[233]),
    (25411,[6353,3],[17],[17578993,8789497,37]),
    (25423,[7],[5],[17]),
    (25439,[3],[769],[257]),
    (25447,[3181,37],[5],[17]),
    (25453,[11],[5],[209858185914216841,104929092957108421,149]),
    (25457,[3],[5],[17]),
    (25463,[3],[5],[4289,3]),
    (25469,[3],[11057,3],[113]),
    (25471,[199],[397],[449]),
    (25523,[3],[5],[137])]
  let known : List ℕ := [3,5,7,11,13,17,19,37,41,73,79,97,109,113,137,149,199,233,257,397,409,449,547,601,769,787,1289,2957,3163,3181,3257,4289,4637,6287,6311,6353,8017,11057,12577,12619,23561,407153,1603601,8789497,17578993,316739281,317998981,319059061,321285901,322808641,104929092957108421,200137821227840641,206709999961273801,209858185914216841]
  exact validated_range 25135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 (union_prime primeSet117 primeSet14))) (union_prime (union_prime primeSet17 primeSet2) (union_prime primeSet20 (union_prime primeSet21 primeSet26)))) (union_prime (union_prime (union_prime primeSet4 primeSet44) (union_prime primeSet52 (union_prime primeSet60 primeSet64))) (union_prime (union_prime primeSet8 primeSet82) (union_prime primeSet83 (union_prime primeSet9 primeSet98))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval57 (lo : 25535 ≤ q) (hi : q < 25935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (25537,[113],[5],[3885934580161,1942967290081,7]),
    (25541,[3],[229],[313]),
    (25561,[12781,7],[29],[97]),
    (25577,[3],[5],[17]),
    (25579,[5],[13],[214044588295214041,61]),
    (25583,[3],[5],[17]),
    (25589,[3],[13],[214379503875540121,7]),
    (25601,[3],[327705601,7],[73]),
    (25603,[37],[5],[214849045792102441,7]),
    (25609,[5],[61],[137]),
    (25621,[23],[328217821,2671,167],[17]),
    (25633,[7],[5],[73]),
    (25639,[5],[3541,7],[41]),
    (25643,[3],[5],[216194844730387801,487]),
    (25657,[12829,5],[5],[8209,5]),
    (25667,[3],[5],[20344956913,19]),
    (25673,[3],[5],[2017]),
    (25679,[3],[329705521,73],[17]),
    (25693,[29],[5],[41]),
    (25703,[3],[5],[36924497,3]),
    (25717,[7],[5],[1097]),
    (25733,[3],[5],[89]),
    (25741,[61],[331299541,7],[42369793,97]),
    (25747,[41],[5],[17]),
    (25759,[5],[17],[73]),
    (25763,[3],[5],[17]),
    (25771,[17],[13],[220543919255601241,7]),
    (25793,[3],[5],[221297973463382401,37]),
    (25799,[3],[281],[457]),
    (25801,[7],[337],[6473,3]),
    (25819,[5],[17],[193]),
    (25841,[3],[53],[977]),
    (25847,[3],[5],[89]),
    (25849,[5],[13],[17]),
    (25867,[29],[5],[690553,193]),
    (25873,[17],[5],[224056299226156321,29970983503,7]),
    (25889,[3],[335120161,13],[17]),
    (25903,[1619],[5],[137]),
    (25913,[3],[5],[2890369,5]),
    (25919,[3],[335897281,7],[2081]),
    (25931,[3],[37],[77201,3]),
    (25933,[12967,1621],[5],[17])]
  let known : List ℕ := [3,5,7,13,17,19,23,29,37,41,53,61,73,89,97,113,137,167,193,229,281,313,337,457,487,977,1097,1619,1621,2017,2081,2671,3541,6473,8209,12781,12829,12967,77201,690553,2890369,36924497,42369793,327705601,328217821,329705521,331299541,335120161,335897281,20344956913,29970983503,1942967290081,3885934580161,214044588295214041,214379503875540121,214849045792102441,216194844730387801,220543919255601241,221297973463382401,224056299226156321]
  exact validated_range 25535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet105 (union_prime primeSet107 primeSet117))) (union_prime (union_prime primeSet14 (union_prime primeSet17 primeSet21)) (union_prime primeSet3 (union_prime primeSet33 primeSet47)))) (union_prime (union_prime (union_prime primeSet5 primeSet55) (union_prime primeSet6 (union_prime primeSet7 primeSet70))) (union_prime (union_prime primeSet83 (union_prime primeSet9 primeSet90)) (union_prime primeSet91 (union_prime primeSet98 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval58 (lo : 25935 ≤ q) (hi : q < 26335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (25939,[5],[293],[41]),
    (25943,[3],[5],[1056481,7]),
    (25951,[811],[336727201,7],[17]),
    (25969,[5],[13],[5737,19]),
    (25981,[11],[337506181,13],[249595873,11]),
    (25997,[3],[5],[41]),
    (25999,[5],[229],[233]),
    (26003,[3],[5],[1481]),
    (26017,[13009,5],[5],[2689,5]),
    (26021,[3],[13],[41]),
    (26029,[5],[338754421,31],[17]),
    (26041,[29],[339066841,169533421,84766711,10595839,5],[172433,3]),
    (26053,[7],[5],[17]),
    (26083,[6521,3],[5],[73]),
    (26099,[3],[13],[1609]),
    (26107,[61],[5],[3021001,17]),
    (26111,[3],[89],[96329,3]),
    (26113,[11],[5],[95801,3]),
    (26119,[5],[61],[8081,3]),
    (26141,[3],[29],[4399001,3]),
    (26153,[3],[5],[233913915967994641,116956957983997321,23]),
    (26161,[103],[13],[17]),
    (26171,[3],[342460621,7],[17]),
    (26177,[3],[5],[137]),
    (26183,[3],[5],[673]),
    (26189,[3],[673],[17]),
    (26203,[6551,3],[5],[89]),
    (26209,[5],[343455841,151],[38177,3]),
    (26227,[79],[5],[236572614387934921,14737,7369,5]),
    (26237,[3],[5],[41]),
    (26249,[3],[41],[1097]),
    (26251,[6563,3],[941],[237439742301615001,103]),
    (26261,[3],[17],[241]),
    (26263,[7],[5],[17]),
    (26267,[3],[5],[17]),
    (26293,[13147,19],[5],[593]),
    (26297,[3],[5],[17]),
    (26309,[3],[97],[5441,3]),
    (26317,[13159,5],[5],[233]),
    (26321,[3],[5689,5],[239982484417095841,24738937,7])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,31,41,61,73,79,89,97,103,137,151,229,233,241,293,593,673,811,941,1097,1481,1609,2689,5441,5689,5737,6521,6551,6563,7369,8081,13009,13147,13159,14737,38177,95801,96329,172433,1056481,3021001,4399001,10595839,24738937,84766711,169533421,249595873,336727201,337506181,338754421,339066841,342460621,343455841,116956957983997321,233913915967994641,236572614387934921,237439742301615001,239982484417095841]
  exact validated_range 25935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet115)) (union_prime (union_prime primeSet117 primeSet13) (union_prime primeSet14 primeSet15))) (union_prime (union_prime (union_prime primeSet16 primeSet17) (union_prime primeSet2 primeSet21)) (union_prime (union_prime primeSet22 primeSet23) (union_prime primeSet29 primeSet3)))) (union_prime (union_prime (union_prime (union_prime primeSet34 primeSet35) (union_prime primeSet39 primeSet4)) (union_prime (union_prime primeSet5 primeSet50) (union_prime primeSet55 primeSet57))) (union_prime (union_prime (union_prime primeSet61 primeSet67) (union_prime primeSet7 primeSet74)) (union_prime (union_prime primeSet78 primeSet81) (union_prime primeSet83 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval59 (lo : 26335 ≤ q) (hi : q < 26735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (26339,[3],[9397,37],[2729,3]),
    (26347,[7],[5],[113]),
    (26357,[3],[5],[241298104656859801,37]),
    (26371,[19],[17],[337]),
    (26387,[3],[5],[1217]),
    (26393,[3],[5],[17]),
    (26399,[3],[73],[17]),
    (26407,[3301,13],[5],[41]),
    (26417,[3],[5],[97]),
    (26423,[3],[5],[5704121,3]),
    (26431,[7],[17],[41]),
    (26437,[13219,5],[5],[17]),
    (26449,[5],[37],[10239913,41]),
    (26459,[3],[97],[41]),
    (26479,[5],[2609,3],[37092329,3]),
    (26489,[3],[13],[41]),
    (26497,[13249,5],[5],[44953,7]),
    (26501,[3],[351151501,13],[17]),
    (26513,[3],[5],[41]),
    (26539,[5],[1597],[17]),
    (26557,[7],[5],[2453713,1226857,619]),
    (26561,[3],[157],[433]),
    (26573,[3],[5],[17]),
    (26591,[3],[353540641,7],[193]),
    (26597,[3],[5],[17]),
    (26627,[3],[5],[1033]),
    (26633,[3],[5],[251565082646961361,61]),
    (26641,[7],[41],[17]),
    (26647,[3331,7],[5],[17]),
    (26669,[3],[17],[5849,3]),
    (26681,[3],[13],[17]),
    (26683,[7],[5],[929]),
    (26687,[3],[5],[253611549129924481,7]),
    (26693,[3],[5],[3209,3]),
    (26699,[3],[356418301,19],[17]),
    (26701,[13],[32077,43],[343872281,3]),
    (26711,[3],[17],[254525086486152721,20101,19]),
    (26713,[19],[5],[457]),
    (26717,[3],[5],[254753855930025961,199]),
    (26723,[3],[5],[1609]),
    (26729,[3],[61],[41]),
    (26731,[41],[357273181,7],[1441681,11])]
  let known : List ℕ := [3,5,7,11,13,17,19,37,41,43,61,73,97,113,157,193,199,337,433,457,619,929,1033,1217,1597,1609,2609,2729,3209,3301,3331,5849,9397,13219,13249,20101,32077,44953,1226857,1441681,2453713,5704121,10239913,37092329,343872281,351151501,353540641,356418301,357273181,241298104656859801,251565082646961361,253611549129924481,254525086486152721,254753855930025961]
  exact validated_range 26335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet117)) (union_prime primeSet122 (union_prime primeSet13 primeSet19))) (union_prime (union_prime primeSet2 (union_prime primeSet22 primeSet25)) (union_prime primeSet28 (union_prime primeSet3 primeSet30)))) (union_prime (union_prime (union_prime primeSet4 (union_prime primeSet5 primeSet51)) (union_prime primeSet54 (union_prime primeSet58 primeSet61))) (union_prime (union_prime primeSet69 (union_prime primeSet7 primeSet8)) (union_prime primeSet83 (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval60 (lo : 26735 ≤ q) (hi : q < 27135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (26737,[29],[5],[89]),
    (26759,[3],[13],[41]),
    (26777,[3],[5],[17]),
    (26783,[3],[5],[17]),
    (26801,[3],[13],[17]),
    (26813,[3],[5],[73]),
    (26821,[13411,7],[359683021,179841511,4153,67],[258743750472006841,7]),
    (26833,[13417,6709,5],[5],[259207120128896161,129603560064448081,197]),
    (26839,[5],[17],[259439038205775121,4639,5]),
    (26849,[3],[360434401,163],[337]),
    (26861,[3],[4013,3],[276049,5]),
    (26863,[23],[5],[4581497,3]),
    (26879,[3],[13],[17]),
    (26881,[13441,11],[17],[34369,5]),
    (26891,[3],[73],[455201,3]),
    (26893,[7],[5],[41]),
    (26903,[3],[5],[17]),
    (26921,[3],[362370121,181185061,90592531,19],[257]),
    (26927,[3],[5],[73]),
    (26947,[6737,3],[5],[17]),
    (26951,[3],[61],[41]),
    (26953,[13477,23],[5],[17]),
    (26959,[5],[1873],[73]),
    (26981,[3],[8273,3],[17]),
    (26987,[3],[5],[17]),
    (26993,[3],[5],[100171297,67]),
    (27011,[3],[29],[17]),
    (27017,[3],[5],[17478535155721,29]),
    (27031,[109],[18121,13],[68161,173]),
    (27043,[6761,3],[5],[313]),
    (27059,[3],[317],[44449,5]),
    (27061,[7],[13],[73]),
    (27067,[67],[5],[268367855694277561,43]),
    (27073,[13537,7],[5],[17]),
    (27077,[3],[5],[593]),
    (27091,[13],[366961141,183480571,11],[14076649,5]),
    (27103,[7],[5],[269798458946533441,103]),
    (27107,[3],[5],[17]),
    (27109,[5],[367448941,7],[270037447749145081,135018723874572541,67509361937286271,527416890135049,5]),
    (27127,[3391,53],[5],[97])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,41,43,53,61,67,73,89,97,103,109,163,173,197,257,313,317,337,593,1873,3391,4013,4153,4639,6709,6737,6761,8273,13411,13417,13441,13477,13537,18121,34369,44449,68161,276049,455201,4581497,14076649,90592531,100171297,179841511,181185061,183480571,359683021,360434401,362370121,366961141,367448941,17478535155721,527416890135049,67509361937286271,129603560064448081,135018723874572541,258743750472006841,259207120128896161,259439038205775121,268367855694277561,269798458946533441,270037447749145081]
  exact validated_range 26735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet103 primeSet107) (union_prime primeSet11 primeSet114))) (union_prime (union_prime (union_prime primeSet115 primeSet116) (union_prime primeSet117 primeSet124)) (union_prime (union_prime primeSet15 primeSet17) (union_prime primeSet2 primeSet22)))) (union_prime (union_prime (union_prime primeSet24 (union_prime primeSet28 primeSet30)) (union_prime (union_prime primeSet32 primeSet42) (union_prime primeSet45 primeSet5))) (union_prime (union_prime (union_prime primeSet63 primeSet74) (union_prime primeSet75 primeSet79)) (union_prime (union_prime primeSet83 primeSet84) (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval61 (lo : 27135 ≤ q) (hi : q < 27535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (27143,[3],[5],[71153,3]),
    (27179,[3],[17],[21617,3]),
    (27191,[3],[13],[17]),
    (27197,[3],[5],[41]),
    (27211,[6803,3],[50077,7],[6529,5]),
    (27239,[3],[370981561,7],[73]),
    (27241,[53],[173],[241]),
    (27253,[13627,3407,3],[5],[17]),
    (27259,[5],[371526541,4603,1151],[17]),
    (27271,[7],[371853721,185926861,11],[89]),
    (27277,[23],[5],[17]),
    (27281,[3],[17],[1928561,3]),
    (27283,[19],[5],[17]),
    (27299,[3],[5669,3],[9697,13]),
    (27329,[3],[73],[63649,5]),
    (27337,[13669,5],[5],[409]),
    (27361,[13681,6841,11],[101],[17]),
    (27367,[11],[5],[13721,3]),
    (27397,[7],[5],[73]),
    (27407,[3],[5],[521]),
    (27409,[5],[13],[282190746106632481,7]),
    (27427,[6857,3],[5],[433]),
    (27431,[3],[53],[223241,3]),
    (27437,[3],[5],[2393,3]),
    (27449,[3],[376723801,7],[89]),
    (27457,[13729,5],[5],[17]),
    (27479,[3],[41],[593]),
    (27481,[7],[9437,3],[17]),
    (27487,[859],[5],[17]),
    (27509,[3],[29],[62778241352521,1637]),
    (27527,[3],[5],[137]),
    (27529,[5],[13],[673])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,41,53,73,89,101,137,173,241,409,433,521,593,673,859,1151,1637,2393,3407,4603,5669,6529,6803,6841,6857,9437,9697,13627,13669,13681,13721,13729,21617,50077,63649,71153,223241,1928561,185926861,370981561,371526541,371853721,376723801,62778241352521,282190746106632481]
  exact validated_range 27135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet11 (union_prime primeSet122 primeSet13))) (union_prime (union_prime primeSet14 (union_prime primeSet15 primeSet19)) (union_prime primeSet2 (union_prime primeSet22 primeSet26)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet30 primeSet31)) (union_prime primeSet32 (union_prime primeSet40 primeSet5))) (union_prime (union_prime primeSet53 (union_prime primeSet7 primeSet79)) (union_prime primeSet84 (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval62 (lo : 27535 ≤ q) (hi : q < 27935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (27539,[3],[13],[313]),
    (27541,[47],[379253341,13],[929897,3]),
    (27551,[3],[379528801,7039,5],[224177,3]),
    (27581,[3],[13],[97]),
    (27583,[431],[5],[17]),
    (27611,[3],[4817,3],[33289,5]),
    (27617,[3],[5],[17]),
    (27631,[11],[857],[41]),
    (27647,[3],[5],[667745238817,7]),
    (27653,[3],[5],[19489,5]),
    (27673,[101],[5],[4177,2089]),
    (27689,[3],[17],[41]),
    (27691,[7],[383395741,191697871,11981117,3],[17]),
    (27697,[11],[5],[294239469167334241,211]),
    (27701,[3],[383672701,7],[17]),
    (27733,[7],[5],[22769,3]),
    (27737,[3],[5],[159737,3]),
    (27739,[5],[2633,3],[233]),
    (27743,[3],[5],[41]),
    (27749,[3],[53],[193]),
    (27751,[3469,5],[385059001,4021,2011],[35401,571]),
    (27763,[11],[5],[17]),
    (27767,[3],[5],[401]),
    (27773,[3],[5],[1913]),
    (27779,[3],[241],[47297,3]),
    (27791,[3],[17],[73]),
    (27793,[13],[5],[17]),
    (27799,[5],[13],[2417,3]),
    (27803,[3],[5],[17]),
    (27809,[3],[386670241,7],[601]),
    (27817,[7],[5],[353]),
    (27823,[37],[5],[73]),
    (27827,[3],[5],[17]),
    (27847,[59],[5],[300665545673678641,8599,5]),
    (27851,[3],[13],[5863577,3]),
    (27883,[6971,3],[5],[41]),
    (27893,[3],[5],[113]),
    (27901,[7],[17],[8435929,5]),
    (27917,[3],[5],[3667273,13]),
    (27919,[5],[13],[673])]
  let known : List ℕ := [3,5,7,11,13,17,37,41,47,53,59,73,97,101,113,193,211,233,241,313,353,401,431,571,601,673,857,1913,2011,2089,2417,2633,3469,4021,4177,4817,6971,7039,8599,19489,22769,33289,35401,47297,159737,224177,929897,3667273,5863577,8435929,11981117,191697871,379253341,379528801,383395741,383672701,385059001,386670241,667745238817,294239469167334241,300665545673678641]
  exact validated_range 27535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet103 primeSet107) (union_prime primeSet11 primeSet118))) (union_prime (union_prime primeSet12 (union_prime primeSet15 primeSet17)) (union_prime (union_prime primeSet2 primeSet25) (union_prime primeSet26 primeSet28)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet30 primeSet38)) (union_prime (union_prime primeSet40 primeSet49) (union_prime primeSet5 primeSet56))) (union_prime (union_prime (union_prime primeSet58 primeSet6) (union_prime primeSet62 primeSet7)) (union_prime (union_prime primeSet79 primeSet84) (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval63 (lo : 27935 ≤ q) (hi : q < 28335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (27941,[3],[37],[304745839816834681,7]),
    (27943,[7],[5],[304833103282470001,313]),
    (27947,[3],[5],[617]),
    (27953,[3],[5],[7321,7]),
    (27961,[11],[17],[305619318071292721,7]),
    (27967,[19],[5],[17]),
    (27983,[3],[5],[89]),
    (27997,[13999,5],[5],[17]),
    (28001,[3],[89],[17]),
    (28019,[3],[392532181,7],[2273,3]),
    (28027,[7],[5],[50775748537,211]),
    (28031,[3],[29],[17]),
    (28051,[7013,3],[393429301,7],[309573228983838601,5119,5]),
    (28057,[14029,5],[5],[233]),
    (28069,[5],[89],[17]),
    (28081,[19],[977],[13313,3]),
    (28087,[3511,439],[5],[89]),
    (28097,[3],[5],[97]),
    (28099,[5],[317],[17]),
    (28109,[3],[8597,3],[17]),
    (28111,[7],[13],[312230399655239521,242380729,5]),
    (28123,[79],[5],[41]),
    (28151,[3],[37],[314011325017198801,7]),
    (28163,[3],[5],[97]),
    (28181,[3],[1097],[41]),
    (28183,[13],[5],[8761,13]),
    (28201,[59],[12437,3],[17]),
    (28211,[3],[397930261,19],[17]),
    (28219,[5],[53],[761]),
    (28229,[3],[29],[17]),
    (28277,[3],[5],[97]),
    (28279,[5],[53],[17]),
    (28283,[3],[5],[319942473785595961,7]),
    (28289,[3],[229],[1033]),
    (28297,[14149,5],[5],[17]),
    (28307,[3],[5],[17]),
    (28309,[5],[13],[7489,5]),
    (28319,[3],[13],[113])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,53,59,79,89,97,113,211,229,233,313,317,439,617,761,977,1033,1097,2273,3511,5119,7013,7321,7489,8597,8761,12437,13313,13999,14029,14149,242380729,392532181,393429301,397930261,50775748537,304745839816834681,304833103282470001,305619318071292721,309573228983838601,312230399655239521,314011325017198801,319942473785595961]
  exact validated_range 27935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet106 primeSet107)) (union_prime (union_prime primeSet118 primeSet12) (union_prime primeSet15 (union_prime primeSet16 primeSet17)))) (union_prime (union_prime (union_prime primeSet18 primeSet2) (union_prime primeSet21 primeSet22)) (union_prime (union_prime primeSet3 primeSet6) (union_prime primeSet84 (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval64 (lo : 28335 ≤ q) (hi : q < 28735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (28349,[3],[5309,3],[137]),
    (28351,[443],[73],[323030501980099201,2239,5]),
    (28387,[47],[5],[73]),
    (28393,[14197,229],[5],[337]),
    (28403,[3],[5],[89]),
    (28409,[3],[1013],[17]),
    (28411,[7103,3],[17],[881]),
    (28429,[5],[9281,3],[326600118768528841,37]),
    (28433,[3],[5],[17]),
    (28439,[3],[13],[17]),
    (28447,[7],[5],[3415337,3]),
    (28463,[3],[5],[257]),
    (28477,[29],[5],[17]),
    (28493,[3],[5],[769]),
    (28499,[3],[406096501,7],[433]),
    (28513,[53],[5],[330477320435993281,283]),
    (28517,[3],[5],[17]),
    (28537,[19],[5],[137]),
    (28541,[3],[593],[17]),
    (28547,[3],[5],[25957241,3]),
    (28549,[5],[407522701,139],[8297,3]),
    (28559,[3],[61],[5246993,3]),
    (28571,[3],[1301],[113]),
    (28573,[7],[5],[193]),
    (28579,[5],[13],[17]),
    (28591,[1787],[109],[41]),
    (28597,[79],[5],[406432969,5]),
    (28603,[7151,3],[5],[17]),
    (28607,[3],[5],[113]),
    (28619,[3],[409523581,13],[17]),
    (28621,[11],[13],[41]),
    (28627,[17],[5],[3089,3]),
    (28631,[3],[13],[335982047355186961,19]),
    (28643,[3],[5],[17]),
    (28649,[3],[17],[241]),
    (28657,[7],[5],[433]),
    (28661,[3],[410726461,205363231,2251,563],[409]),
    (28663,[3583,7],[5],[353]),
    (28669,[5],[29],[413689,5]),
    (28687,[11],[5],[17]),
    (28697,[3],[5],[41]),
    (28703,[3],[5],[41]),
    (28711,[37],[96457,17],[17]),
    (28723,[43],[5],[6361,3181,37]),
    (28729,[5],[412677721,206338861,37],[137])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,47,53,61,73,79,89,109,113,137,139,193,229,241,257,283,337,353,409,433,443,563,593,769,881,1013,1301,1787,2239,2251,3089,3181,3583,5309,6361,7103,7151,8297,9281,14197,96457,413689,3415337,5246993,25957241,205363231,206338861,406096501,406432969,407522701,409523581,410726461,412677721,323030501980099201,326600118768528841,330477320435993281,335982047355186961]
  exact validated_range 28335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet103)) (union_prime primeSet104 (union_prime primeSet118 primeSet123))) (union_prime (union_prime primeSet13 (union_prime primeSet14 primeSet15)) (union_prime (union_prime primeSet16 primeSet17) (union_prime primeSet18 primeSet2)))) (union_prime (union_prime (union_prime primeSet22 (union_prime primeSet3 primeSet35)) (union_prime (union_prime primeSet4 primeSet44) (union_prime primeSet5 primeSet58))) (union_prime (union_prime primeSet6 (union_prime primeSet8 primeSet80)) (union_prime (union_prime primeSet84 primeSet85) (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval65 (lo : 28735 ≤ q) (hi : q < 29135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (28751,[3],[13],[281]),
    (28753,[11],[5],[341745387553115041,7]),
    (28759,[5],[157],[89]),
    (28771,[7193,3],[313],[113]),
    (28789,[5],[73],[17]),
    (28793,[3],[5],[343651048499924401,1123]),
    (28807,[13],[5],[17]),
    (28813,[14407,1801],[5],[17]),
    (28817,[3],[5],[17]),
    (28837,[14419,5],[5],[41]),
    (28843,[7211,3],[5],[346044319276992601,7]),
    (28859,[3],[416420941,7],[97]),
    (28867,[7],[5],[41]),
    (28871,[3],[416767321,208383661,104191831,13023979,5],[337]),
    (28879,[5],[17],[22153,11]),
    (28901,[3],[29],[348836149693687801,19]),
    (28909,[5],[13001,3],[17]),
    (28921,[14461,7],[17],[313]),
    (28927,[113],[5],[11878435466977,281]),
    (28933,[17],[5],[19753,7]),
    (28949,[3],[419022301,209511151,13094447,3],[17]),
    (28961,[3],[53],[457]),
    (28979,[3],[181],[13141179670777,75217,11]),
    (29009,[3],[420761041,13],[41849,3]),
    (29017,[11],[5],[17]),
    (29021,[3],[13],[17]),
    (29023,[907],[5],[113]),
    (29027,[3],[5],[17]),
    (29033,[3],[5],[937]),
    (29059,[5],[422212741,7],[113]),
    (29063,[3],[5],[449]),
    (29077,[7],[5],[334148929,5]),
    (29101,[14551,17],[41],[641]),
    (29123,[3],[5],[17]),
    (29129,[3],[6673,47],[17]),
    (29131,[7283,3],[424307581,19],[241])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,41,47,53,73,89,97,113,157,181,241,281,313,337,449,457,641,907,937,1123,1801,6673,7193,7211,7283,13001,14407,14419,14461,14551,19753,22153,41849,75217,13023979,13094447,104191831,208383661,209511151,334148929,416420941,416767321,419022301,420761041,422212741,424307581,11878435466977,13141179670777,341745387553115041,343651048499924401,346044319276992601,348836149693687801]
  exact validated_range 28735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet106 (union_prime primeSet118 primeSet122))) (union_prime (union_prime primeSet15 (union_prime primeSet16 primeSet2)) (union_prime primeSet21 (union_prime primeSet22 primeSet25)))) (union_prime (union_prime (union_prime primeSet26 primeSet29) (union_prime primeSet3 (union_prime primeSet33 primeSet5))) (union_prime (union_prime primeSet63 (union_prime primeSet75 primeSet80)) (union_prime primeSet85 (union_prime primeSet91 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval66 (lo : 29135 ≤ q) (hi : q < 29535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (29137,[17],[5],[41]),
    (29147,[3],[5],[17]),
    (29153,[3],[5],[17]),
    (29167,[1823],[5],[1201]),
    (29173,[29],[5],[6273732097,1459]),
    (29179,[5],[101],[446443601,3]),
    (29191,[41],[29],[17]),
    (29201,[3],[41],[363547281533978401,7]),
    (29207,[3],[5],[953]),
    (29209,[5],[2293,37],[10897673,3]),
    (29221,[19],[509],[17]),
    (29231,[3],[1873],[17]),
    (29243,[3],[5],[253553,3]),
    (29251,[71],[427810501,7],[73]),
    (29269,[5],[61],[89]),
    (29287,[7],[5],[367848977493700081,26227,79]),
    (29297,[3],[5],[313]),
    (29303,[3],[5],[2532209,3]),
    (29311,[229],[429567361,7],[113]),
    (29327,[3],[5],[17]),
    (29333,[3],[5],[17]),
    (29339,[3],[53],[83270753,3]),
    (29347,[11],[5],[1527577,13]),
    (29363,[3],[5],[809]),
    (29383,[3673,11],[5],[41]),
    (29387,[3],[5],[953]),
    (29389,[5],[17],[373000350436424521,7]),
    (29399,[3],[3557,3],[373508283025021201,186754141512510601,2503,313]),
    (29401,[61],[13],[17]),
    (29411,[3],[13],[41]),
    (29423,[3],[5],[374729437718879521,187364718859439761,3319,5]),
    (29429,[3],[41],[17]),
    (29437,[41],[5],[375443159321853481,506173,337]),
    (29443,[17],[5],[18521,3]),
    (29453,[3],[5],[17]),
    (29473,[14737,7369,5],[5],[377283125075718721,7]),
    (29483,[3],[5],[10826273,3]),
    (29501,[3],[1373],[150769,5]),
    (29527,[3691,13],[5],[17]),
    (29531,[3],[13],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,53,61,71,73,79,89,101,113,229,313,337,509,809,953,1201,1373,1459,1823,1873,2293,2503,3319,3557,3673,3691,7369,14737,18521,26227,150769,253553,506173,1527577,2532209,10826273,10897673,83270753,427810501,429567361,446443601,6273732097,186754141512510601,187364718859439761,363547281533978401,367848977493700081,373000350436424521,373508283025021201,374729437718879521,375443159321853481,377283125075718721]
  exact validated_range 29135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet104 (union_prime primeSet116 primeSet118))) (union_prime (union_prime primeSet123 (union_prime primeSet16 primeSet2)) (union_prime (union_prime primeSet23 primeSet25) (union_prime primeSet27 primeSet3)))) (union_prime (union_prime (union_prime primeSet38 (union_prime primeSet4 primeSet41)) (union_prime (union_prime primeSet46 primeSet5) (union_prime primeSet52 primeSet54))) (union_prime (union_prime primeSet6 (union_prime primeSet7 primeSet74)) (union_prime (union_prime primeSet85 primeSet9) (union_prime primeSet90 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval67 (lo : 29535 ≤ q) (hi : q < 29935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (29537,[3],[5],[17]),
    (29567,[3],[5],[263973937,1723]),
    (29569,[5],[37],[66672217,29]),
    (29573,[3],[5],[86760929,3]),
    (29581,[7],[437517781,13],[146449,5]),
    (29587,[13],[5],[73]),
    (29599,[5],[2749,5],[17]),
    (29611,[11],[41],[1753]),
    (29629,[5],[137],[17]),
    (29633,[3],[5],[17]),
    (29641,[14821,7411,17],[193],[31337,3]),
    (29663,[3],[5],[17]),
    (29669,[3],[17],[387419644820346361,7]),
    (29671,[3709,5],[13],[155029513,577]),
    (29683,[41],[5],[51782609,3]),
    (29717,[3],[5],[4937,3]),
    (29723,[3],[5],[3291335353,17]),
    (29741,[3],[442263541,7],[17]),
    (29753,[3],[5],[309121,11]),
    (29759,[3],[442799041,7],[17]),
    (29761,[23],[197],[392247409216264321,7]),
    (29789,[3],[443692261,13],[3929,3]),
    (29803,[7451,3],[5],[17]),
    (29819,[3],[444586381,2971,743],[2938097,3]),
    (29833,[7],[5],[17]),
    (29837,[3],[5],[17]),
    (29851,[17],[661],[41]),
    (29863,[3733,1867],[5],[397652522194957681,37]),
    (29867,[3],[5],[17]),
    (29873,[3],[5],[4817,3]),
    (29879,[3],[13],[73]),
    (29881,[67],[446437081,7],[45697,73]),
    (29917,[7],[5],[937]),
    (29921,[3],[13],[233]),
    (29927,[3],[5],[41])]
  let known : List ℕ := [3,5,7,11,13,17,23,29,37,41,67,73,137,193,197,233,577,661,743,937,1723,1753,1867,2749,2971,3709,3733,3929,4817,4937,7411,7451,14821,31337,45697,146449,309121,2938097,51782609,66672217,86760929,155029513,263973937,437517781,442263541,442799041,443692261,444586381,446437081,3291335353,387419644820346361,392247409216264321,397652522194957681]
  exact validated_range 29535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet118 primeSet12))) (union_prime (union_prime primeSet122 (union_prime primeSet16 primeSet2)) (union_prime primeSet23 (union_prime primeSet28 primeSet3)))) (union_prime (union_prime (union_prime primeSet30 (union_prime primeSet37 primeSet43)) (union_prime primeSet5 (union_prime primeSet55 primeSet72))) (union_prime (union_prime primeSet74 (union_prime primeSet78 primeSet8)) (union_prime primeSet81 (union_prime primeSet85 primeSet90))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval68 (lo : 29935 ≤ q) (hi : q < 30335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (29947,[7487,3],[5],[9377,3]),
    (29959,[5],[89],[673]),
    (29983,[937],[5],[240473,3]),
    (29989,[5],[449670061,3643,911],[113]),
    (30011,[3],[1193],[1601]),
    (30013,[43],[5],[17]),
    (30029,[3],[450870421,41647,19],[406568272163693641,203284136081846821,101642068040923411,953]),
    (30047,[3],[5],[17]),
    (30059,[3],[5861,3],[408195411028798681,3032593,37]),
    (30071,[3],[569],[17]),
    (30089,[3],[3037,7],[10773409,5]),
    (30091,[7523,3],[452734141,7],[41]),
    (30097,[101],[5],[41]),
    (30103,[53],[5],[97]),
    (30109,[5],[373],[17]),
    (30113,[3],[5],[411136562955343681,19]),
    (30119,[3],[29],[89]),
    (30133,[13],[5],[17]),
    (30137,[3],[5],[3361,41]),
    (30139,[5],[13],[17]),
    (30161,[3],[37],[413764237432809121,157]),
    (30169,[5],[1877],[719820433,19]),
    (30181,[15091,7],[13],[137]),
    (30187,[7547,3],[5],[1193]),
    (30197,[3],[5],[6545489,3]),
    (30203,[3],[5],[41]),
    (30211,[7],[8929,5],[17]),
    (30223,[1889],[5],[89]),
    (30241,[15121,7561,19],[6521,3],[17]),
    (30253,[7],[5],[289297,79]),
    (30259,[5],[13],[281]),
    (30269,[3],[13],[17]),
    (30271,[11],[457],[3137,3]),
    (30293,[3],[5],[1873]),
    (30307,[7577,3],[5],[421834212808017001,7]),
    (30313,[23],[5],[17]),
    (30319,[5],[459620881,7],[17]),
    (30323,[3],[5],[2777,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,53,79,89,97,101,113,137,157,281,373,457,569,673,911,937,953,1193,1601,1873,1877,1889,2777,3037,3137,3361,3643,5861,6521,7487,7523,7547,7561,7577,8929,9377,15091,15121,41647,240473,289297,3032593,6545489,10773409,449670061,450870421,452734141,459620881,719820433,101642068040923411,203284136081846821,406568272163693641,408195411028798681,411136562955343681,413764237432809121,421834212808017001]
  exact validated_range 29935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet104 primeSet115) (union_prime primeSet117 primeSet118))) (union_prime (union_prime primeSet123 (union_prime primeSet13 primeSet14)) (union_prime (union_prime primeSet16 primeSet18) (union_prime primeSet19 primeSet2)))) (union_prime (union_prime (union_prime primeSet23 (union_prime primeSet29 primeSet3)) (union_prime (union_prime primeSet4 primeSet41) (union_prime primeSet42 primeSet5))) (union_prime (union_prime (union_prime primeSet55 primeSet59) (union_prime primeSet8 primeSet85)) (union_prime (union_prime primeSet86 primeSet89) (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval69 (lo : 30335 ≤ q) (hi : q < 30735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (30341,[3],[17],[423730344569895481,7]),
    (30347,[3],[5],[17]),
    (30367,[13],[5],[41]),
    (30389,[3],[13],[433]),
    (30391,[29],[101],[788897,3]),
    (30403,[11],[5],[20482545166513,41]),
    (30427,[7607,3],[5],[428554976190912121,37]),
    (30431,[3],[41],[73]),
    (30449,[3],[463570801,231785401,1289],[17]),
    (30467,[3],[5],[24049,5]),
    (30469,[5],[464179981,7],[2953,7]),
    (30491,[3],[29],[97]),
    (30493,[79],[5],[4969,5]),
    (30497,[3],[5],[432512320615103041,19]),
    (30509,[3],[465399541,37],[433193464595222281,7]),
    (30517,[15259,5],[5],[17]),
    (30529,[5],[13],[434330492008832641,37]),
    (30539,[3],[977],[89]),
    (30553,[15277,7639,5],[5],[142773929,3]),
    (30557,[3],[5],[17]),
    (30559,[5],[466926241,233463121,116731561,197],[41]),
    (30577,[15289,5],[5],[73]),
    (30593,[3],[5],[437984025799929601,7]),
    (30631,[7],[469129081,234564541,117282271,107],[7482689,3]),
    (30637,[15319,5],[5],[241]),
    (30643,[47],[5],[17]),
    (30649,[5],[13],[17]),
    (30661,[15331,3833,3],[9341,3],[21089881,11]),
    (30671,[3],[89],[41]),
    (30677,[3],[5],[17]),
    (30689,[3],[17],[281]),
    (30697,[15349,5],[5],[443970118837572241,37]),
    (30703,[19],[5],[8537,3]),
    (30707,[3],[5],[444548920819091401,61]),
    (30713,[3],[5],[2833,13]),
    (30727,[23],[5],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,47,61,73,79,89,97,101,107,197,241,281,433,977,1289,2833,2953,3833,4969,7607,7639,8537,9341,15259,15277,15289,15319,15331,15349,24049,788897,7482689,21089881,116731561,117282271,142773929,231785401,233463121,234564541,463570801,464179981,465399541,466926241,469129081,20482545166513,423730344569895481,428554976190912121,432512320615103041,433193464595222281,434330492008832641,437984025799929601,443970118837572241,444548920819091401]
  exact validated_range 30335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet105 primeSet108))) (union_prime (union_prime primeSet118 (union_prime primeSet12 primeSet16)) (union_prime primeSet17 (union_prime primeSet18 primeSet23)))) (union_prime (union_prime (union_prime primeSet27 primeSet3) (union_prime primeSet4 (union_prime primeSet48 primeSet60))) (union_prime (union_prime primeSet66 (union_prime primeSet76 primeSet8)) (union_prime primeSet80 (union_prime primeSet86 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval70 (lo : 30735 ≤ q) (hi : q < 31135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (30757,[7],[5],[89]),
    (30763,[7691,3],[5],[2089]),
    (30773,[3],[5],[448383220215472921,397]),
    (30781,[15391,13],[29],[353]),
    (30803,[3],[5],[2017]),
    (30809,[3],[14713,7],[372241,13]),
    (30817,[19],[5],[7288601,3]),
    (30829,[5],[2417,3],[17]),
    (30839,[3],[29],[452242269835527121,7]),
    (30841,[7],[13],[424390129,5]),
    (30851,[3],[17],[320583353,3]),
    (30853,[15427,7],[5],[17]),
    (30859,[5],[17],[41]),
    (30869,[3],[53],[73]),
    (30871,[17],[2069],[89]),
    (30881,[3],[476818081,13],[17]),
    (30893,[3],[5],[97]),
    (30911,[3],[1373],[41]),
    (30931,[11],[29],[17]),
    (30937,[499],[5],[458018261131962481,7]),
    (30941,[3],[409],[41]),
    (30949,[5],[1181],[17]),
    (30971,[3],[13],[16073,3]),
    (30977,[3],[5],[233]),
    (30983,[3],[5],[17]),
    (31013,[3],[5],[14257337,3]),
    (31019,[3],[481089181,7],[1433]),
    (31033,[59],[5],[17]),
    (31039,[5],[13],[2590249,5]),
    (31051,[7],[4349,3],[17]),
    (31063,[11],[5],[465525624137790481,7]),
    (31069,[5],[41],[3209,3]),
    (31079,[3],[482952121,79],[2273,3]),
    (31081,[15541,19],[53],[41]),
    (31091,[3],[13],[17]),
    (31121,[3],[61],[13703873737,6851936869,5]),
    (31123,[251],[5],[10433,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,41,53,59,61,73,79,89,97,233,251,353,397,409,499,1181,1373,1433,2017,2069,2089,2273,2417,3209,4349,7691,10433,14713,15391,15427,15541,16073,372241,2590249,7288601,14257337,320583353,424390129,476818081,481089181,482952121,6851936869,13703873737,448383220215472921,452242269835527121,458018261131962481,465525624137790481]
  exact validated_range 30735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet102 (union_prime primeSet104 primeSet106))) (union_prime (union_prime primeSet11 (union_prime primeSet118 primeSet119)) (union_prime primeSet122 (union_prime primeSet16 primeSet19)))) (union_prime (union_prime (union_prime primeSet22 primeSet23) (union_prime primeSet4 (union_prime primeSet44 primeSet6))) (union_prime (union_prime primeSet60 (union_prime primeSet7 primeSet85)) (union_prime primeSet86 (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval71 (lo : 31135 ≤ q) (hi : q < 31535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (31139,[3],[733],[761]),
    (31147,[13],[5],[79481,3]),
    (31151,[3],[41],[7485497,3]),
    (31153,[37],[5],[17]),
    (31159,[5],[97],[17]),
    (31177,[7],[5],[30161,3]),
    (31181,[3],[486127381,13],[73]),
    (31183,[1949],[5],[472760935313950561,5290651,61]),
    (31189,[5],[486376861,1753],[1361]),
    (31193,[3],[5],[17]),
    (31219,[5],[101],[569]),
    (31223,[3],[5],[193]),
    (31231,[61],[13],[17]),
    (31237,[15619,5],[5],[17]),
    (31247,[3],[5],[1049]),
    (31249,[5],[3533,3],[412457,3]),
    (31253,[3],[5],[477020290040750041,19]),
    (31259,[3],[17],[5849,3]),
    (31267,[7817,3],[5],[97]),
    (31271,[3],[37],[17]),
    (31277,[3],[5],[137]),
    (31307,[3],[5],[73]),
    (31319,[3],[3617,3],[113]),
    (31321,[15661,41],[490502521,7911331,11],[41]),
    (31327,[11],[5],[41]),
    (31333,[15667,3917,3],[5],[17]),
    (31337,[3],[5],[482169432786644881,769]),
    (31357,[15679,5],[5],[17]),
    (31379,[3],[492320821,7],[41]),
    (31387,[7],[5],[2801,3]),
    (31391,[3],[269],[17]),
    (31393,[11],[5],[120524801,3]),
    (31397,[3],[5],[17]),
    (31469,[3],[1453],[17]),
    (31477,[15739,5],[5],[115777,13]),
    (31481,[3],[13],[2377,29]),
    (31489,[5],[293],[769]),
    (31511,[3],[29],[17737,7]),
    (31513,[7],[5],[493093187209175281,61]),
    (31517,[3],[5],[493343591590310761,7]),
    (31531,[7883,3],[17],[155777,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,61,73,97,101,113,137,193,269,293,569,733,761,769,1049,1361,1453,1753,1949,2377,2801,3533,3617,3917,5849,7817,7883,15619,15661,15667,15679,15739,17737,30161,79481,115777,155777,412457,5290651,7485497,7911331,120524801,486127381,486376861,490502521,492320821,472760935313950561,477020290040750041,482169432786644881,493093187209175281,493343591590310761]
  exact validated_range 31135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime (union_prime primeSet103 primeSet119) (union_prime primeSet123 primeSet13))) (union_prime (union_prime primeSet16 (union_prime primeSet17 primeSet2)) (union_prime (union_prime primeSet23 primeSet24) (union_prime primeSet28 primeSet3)))) (union_prime (union_prime (union_prime primeSet33 (union_prime primeSet36 primeSet38)) (union_prime (union_prime primeSet4 primeSet44) (union_prime primeSet5 primeSet58))) (union_prime (union_prime (union_prime primeSet6 primeSet60) (union_prime primeSet7 primeSet76)) (union_prime (union_prime primeSet8 primeSet86) (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval72 (lo : 31535 ≤ q) (hi : q < 31935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (31541,[3],[497417341,1867],[241]),
    (31543,[3943,17],[5],[17]),
    (31547,[3],[5],[257]),
    (31567,[1973],[5],[17]),
    (31573,[15787,3947,3],[5],[41]),
    (31583,[3],[5],[89]),
    (31601,[3],[373],[17]),
    (31607,[3],[5],[89]),
    (31627,[7907,3],[5],[939769,5]),
    (31643,[3],[5],[193]),
    (31649,[3],[9029,3],[41]),
    (31657,[11],[5],[137]),
    (31663,[1979],[5],[17]),
    (31667,[3],[5],[502802805889817161,9967,7]),
    (31687,[17],[5],[1193]),
    (31699,[5],[13],[2361497,3]),
    (31721,[3],[2657,3],[89]),
    (31723,[7],[5],[506368882179957721,852932671,709]),
    (31727,[3],[5],[641]),
    (31729,[5],[503364721,7],[142057,7]),
    (31741,[59],[13],[17]),
    (31751,[3],[13],[45281,3]),
    (31769,[3],[17],[97]),
    (31771,[13],[11093,3],[17]),
    (31793,[3],[5],[18053260535833,167]),
    (31799,[3],[293],[17]),
    (31817,[3],[5],[3257,3]),
    (31847,[3],[5],[514332675501062641,7]),
    (31849,[5],[507179401,757],[17]),
    (31859,[3],[29],[515108319223483081,751]),
    (31873,[15937,13],[5],[17]),
    (31883,[3],[5],[17]),
    (31891,[7],[97],[73]),
    (31907,[3],[5],[17])]
  let known : List ℕ := [3,5,7,11,13,17,29,41,59,73,89,97,137,167,193,241,257,293,373,641,709,751,757,1193,1867,1973,1979,2657,3257,3943,3947,7907,9029,9967,11093,15787,15937,45281,142057,939769,2361497,497417341,503364721,507179401,852932671,18053260535833,502802805889817161,506368882179957721,514332675501062641,515108319223483081]
  exact validated_range 31535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet100 primeSet102))) (union_prime (union_prime primeSet107 (union_prime primeSet119 primeSet17)) (union_prime primeSet18 (union_prime primeSet19 primeSet2)))) (union_prime (union_prime (union_prime primeSet20 (union_prime primeSet23 primeSet30)) (union_prime primeSet37 (union_prime primeSet4 primeSet49))) (union_prime (union_prime primeSet5 (union_prime primeSet6 primeSet7)) (union_prime primeSet86 (union_prime primeSet9 primeSet90))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval73 (lo : 31935 ≤ q) (hi : q < 32335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (31957,[19],[5],[673]),
    (31963,[61],[5],[89]),
    (31973,[3],[5],[505409,3]),
    (31981,[15991,1999],[17],[523043924553089161,37]),
    (31991,[3],[149],[223313,3]),
    (32003,[3],[5],[17]),
    (32009,[3],[512288041,7],[17]),
    (32027,[3],[5],[2953,7]),
    (32029,[5],[512928421,256464211,43],[193]),
    (32051,[3],[4297,7],[313]),
    (32057,[3],[5],[73]),
    (32059,[5],[5449,5],[41]),
    (32063,[3],[5],[528428976778884481,7]),
    (32069,[3],[2801,3],[73]),
    (32077,[43],[5],[17]),
    (32083,[13],[5],[241]),
    (32089,[5],[13],[41]),
    (32099,[3],[457],[137]),
    (32117,[3],[5],[41]),
    (32119,[5],[193],[181201,7]),
    (32141,[3],[13],[41]),
    (32143,[7],[5],[429361,19]),
    (32159,[3],[37],[24220897,13]),
    (32173,[16087,2011],[5],[17]),
    (32183,[3],[5],[17]),
    (32189,[3],[518065861,1747],[17]),
    (32191,[503],[929],[25121,3]),
    (32203,[83],[5],[73]),
    (32213,[3],[5],[17]),
    (32233,[71],[5],[885529,5]),
    (32237,[3],[5],[97]),
    (32251,[11],[520063501,7],[17]),
    (32257,[127],[5],[17]),
    (32261,[3],[13],[474633713,3]),
    (32297,[3],[5],[457121033,3]),
    (32299,[5],[41],[1097]),
    (32303,[3],[5],[27793,13]),
    (32309,[3],[21649,5],[17]),
    (32321,[3],[17],[545643720135027841,19]),
    (32323,[8081,3],[5],[33072617,3]),
    (32327,[3],[5],[433])]
  let known : List ℕ := [3,5,7,11,13,17,19,37,41,43,61,71,73,83,89,97,127,137,149,193,241,313,433,457,503,673,929,1097,1747,1999,2011,2801,2953,4297,5449,8081,15991,16087,21649,25121,27793,181201,223313,429361,505409,885529,24220897,33072617,256464211,457121033,474633713,512288041,512928421,518065861,520063501,523043924553089161,528428976778884481,545643720135027841]
  exact validated_range 31935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet100)) (union_prime primeSet11 (union_prime primeSet119 primeSet122))) (union_prime (union_prime primeSet13 (union_prime primeSet17 primeSet2)) (union_prime primeSet23 (union_prime primeSet26 primeSet27)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet39 primeSet40)) (union_prime primeSet44 (union_prime primeSet46 primeSet48))) (union_prime (union_prime primeSet5 (union_prime primeSet6 primeSet66)) (union_prime (union_prime primeSet68 primeSet8) (union_prime primeSet81 primeSet86))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval74 (lo : 32335 ≤ q) (hi : q < 32735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (32341,[103],[61],[263628441697,17]),
    (32353,[7],[5],[17]),
    (32359,[5],[857],[17]),
    (32363,[3],[5],[41]),
    (32369,[3],[37],[548892295440084961,274446147720042481,11551,19]),
    (32371,[8093,3],[1013],[549027966772426441,7]),
    (32377,[16189,5],[5],[17]),
    (32381,[3],[17],[193]),
    (32401,[17],[13],[551066056397344801,67]),
    (32411,[3],[101],[17]),
    (32413,[19],[5],[113]),
    (32423,[3],[5],[552564257861681521,937]),
    (32429,[3],[525820021,7],[386262225241,53]),
    (32441,[3],[61],[2833,13]),
    (32443,[8111,3],[5],[553928908236483001,915703,29]),
    (32467,[8117,3],[5],[193]),
    (32479,[5],[13],[17]),
    (32491,[8123,3],[17],[69593,3]),
    (32497,[16249,5],[5],[89]),
    (32503,[17],[5],[558038028520505041,4597,11]),
    (32507,[3],[5],[73]),
    (32531,[3],[13],[559963422105626761,43]),
    (32533,[16267,7],[5],[929]),
    (32537,[3],[5],[89]),
    (32561,[3],[181],[122033,3]),
    (32563,[7],[5],[17]),
    (32569,[5],[137],[2377,29]),
    (32573,[3],[5],[1193]),
    (32579,[3],[29],[401]),
    (32587,[8147,3],[5],[17]),
    (32603,[3],[5],[564937313352280441,7]),
    (32609,[3],[13],[41]),
    (32611,[263],[531738661,7],[89]),
    (32621,[3],[2341,1171],[17]),
    (32633,[3],[5],[41]),
    (32647,[7],[5],[137]),
    (32653,[29],[5],[73]),
    (32687,[3],[5],[3142729,5]),
    (32693,[3],[5],[17]),
    (32707,[13],[5],[1473529,5]),
    (32713,[11],[5],[353]),
    (32717,[3],[5],[17]),
    (32719,[5],[9629,3],[573020410293713761,367])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,53,61,67,73,89,101,103,113,137,181,193,263,353,367,401,857,929,937,1013,1171,1193,2341,2377,2833,4597,8093,8111,8117,8123,8147,9629,11551,16189,16249,16267,69593,122033,915703,1473529,3142729,525820021,531738661,263628441697,386262225241,274446147720042481,548892295440084961,549027966772426441,551066056397344801,552564257861681521,553928908236483001,558038028520505041,559963422105626761,564937313352280441,573020410293713761]
  exact validated_range 32335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet100 (union_prime primeSet102 primeSet11))) (union_prime (union_prime primeSet118 (union_prime primeSet119 primeSet122)) (union_prime primeSet17 (union_prime primeSet19 primeSet20)))) (union_prime (union_prime (union_prime primeSet23 (union_prime primeSet24 primeSet3)) (union_prime primeSet32 (union_prime primeSet36 primeSet4))) (union_prime (union_prime primeSet51 (union_prime primeSet56 primeSet7)) (union_prime primeSet8 (union_prime primeSet86 primeSet91))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval75 (lo : 32735 ≤ q) (hi : q < 33135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (32749,[5],[536248501,313],[510889,5]),
    (32771,[3],[536969221,19],[4057,2029]),
    (32779,[5],[461],[977]),
    (32783,[3],[5],[138041,3]),
    (32789,[3],[17],[89]),
    (32797,[23],[5],[41]),
    (32801,[3],[537952801,268976401,317],[17]),
    (32803,[59],[5],[41]),
    (32831,[3],[17],[1097]),
    (32833,[16417,8209,5],[5],[97]),
    (32839,[5],[929],[113]),
    (32843,[3],[5],[7841,3]),
    (32869,[5],[13],[17]),
    (32887,[4111,257],[5],[17]),
    (32909,[3],[1129],[41]),
    (32911,[11],[13],[586589545410417121,7]),
    (32917,[109],[5],[857]),
    (32933,[3],[5],[73]),
    (32939,[3],[542488861,13327,7],[2953,7]),
    (32941,[7],[542554741,271277371,67],[337]),
    (32957,[3],[5],[589875953437247401,9679,5]),
    (32969,[3],[73],[590735543621255761,937]),
    (32971,[8243,3],[293],[17]),
    (32983,[7],[5],[2426833,43]),
    (32987,[3],[5],[241]),
    (32993,[3],[5],[77201,3]),
    (32999,[3],[13],[17]),
    (33013,[17],[5],[97]),
    (33023,[3],[5],[17]),
    (33029,[3],[545457421,272728711,863],[17]),
    (33037,[16519,5],[5],[595624313867035081,7]),
    (33049,[5],[53],[41]),
    (33053,[3],[5],[313]),
    (33071,[3],[546845521,273422761,136711381,17],[89]),
    (33073,[23],[5],[17]),
    (33083,[3],[5],[598948586124671161,883]),
    (33091,[8273,3],[881],[17]),
    (33107,[3],[5],[17]),
    (33113,[3],[5],[137]),
    (33119,[3],[13],[252641,3])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,41,43,53,59,67,73,89,97,109,113,137,241,257,293,313,317,337,461,857,863,881,883,929,937,977,1097,1129,2029,2953,4057,4111,7841,8209,8243,8273,9679,13327,16417,16519,77201,138041,252641,510889,2426833,136711381,268976401,271277371,272728711,273422761,536248501,536969221,537952801,542488861,542554741,545457421,546845521,586589545410417121,589875953437247401,590735543621255761,595624313867035081,598948586124671161]
  exact validated_range 32735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet100 primeSet11))) (union_prime (union_prime primeSet119 (union_prime primeSet123 primeSet16)) (union_prime primeSet17 (union_prime primeSet19 primeSet22)))) (union_prime (union_prime (union_prime primeSet24 (union_prime primeSet3 primeSet33)) (union_prime primeSet37 (union_prime primeSet41 primeSet46))) (union_prime (union_prime primeSet54 (union_prime primeSet6 primeSet77)) (union_prime primeSet8 (union_prime primeSet81 primeSet87))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval76 (lo : 33135 ≤ q) (hi : q < 33535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (33149,[3],[549428101,274714051,53],[257]),
    (33151,[7],[5197,23],[2857,1429]),
    (33161,[3],[2389,5],[4729,5]),
    (33179,[3],[550423021,275211511,34401439,5],[617]),
    (33181,[47],[13],[95403193,89]),
    (33191,[3],[137],[457]),
    (33199,[5],[677],[17]),
    (33203,[3],[5],[17]),
    (33211,[19],[281],[4742809,5]),
    (33223,[4153,67],[5],[609151599790908721,79]),
    (33247,[1039],[5],[281]),
    (33287,[3],[5],[1033]),
    (33289,[5],[554078761,241],[41]),
    (33301,[16651,23],[13],[17]),
    (33311,[3],[13],[17]),
    (33317,[3],[5],[113]),
    (33329,[3],[5449,5],[17]),
    (33331,[13],[37],[233]),
    (33343,[521],[5],[618000311541705601,19]),
    (33347,[3],[5],[41]),
    (33349,[5],[556077901,19],[761]),
    (33353,[3],[5],[113]),
    (33359,[3],[5281,19],[3761,3]),
    (33377,[3],[5],[41]),
    (33391,[2087],[29],[530209,5]),
    (33403,[7],[5],[17]),
    (33409,[5],[17],[593]),
    (33413,[3],[5],[17]),
    (33427,[61],[5],[89]),
    (33457,[16729,5],[5],[617]),
    (33461,[3],[73],[626795208853533721,19]),
    (33469,[5],[17],[137]),
    (33479,[3],[37],[269761,19]),
    (33487,[7],[5],[131489,3]),
    (33493,[16747,53],[5],[601]),
    (33503,[3],[5],[42257,3]),
    (33521,[3],[561828721,7],[1097]),
    (33529,[5],[41],[73]),
    (33533,[3],[5],[17])]
  let known : List ℕ := [3,5,7,13,17,19,23,29,37,41,47,53,61,67,73,79,89,113,137,233,241,257,281,457,521,593,601,617,677,761,1033,1039,1097,1429,2087,2389,2857,3761,4153,4729,5197,5281,5449,16651,16729,16747,42257,131489,269761,530209,4742809,34401439,95403193,274714051,275211511,549428101,550423021,554078761,556077901,561828721,609151599790908721,618000311541705601,626795208853533721]
  exact validated_range 33135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet11 primeSet119))) (union_prime (union_prime primeSet12 (union_prime primeSet13 primeSet2)) (union_prime primeSet24 (union_prime primeSet29 primeSet3)))) (union_prime (union_prime (union_prime primeSet37 (union_prime primeSet4 primeSet42)) (union_prime primeSet46 (union_prime primeSet57 primeSet6))) (union_prime (union_prime primeSet68 (union_prime primeSet7 primeSet75)) (union_prime primeSet8 (union_prime primeSet81 primeSet87))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval77 (lo : 33535 ≤ q) (hi : q < 33935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (33547,[8387,3],[5],[633263940609330841,7]),
    (33563,[3],[5],[2137,1069]),
    (33569,[3],[149],[409]),
    (33577,[103],[5],[17]),
    (33581,[3],[1601],[6569,3]),
    (33587,[3],[5],[145445921,3]),
    (33589,[5],[14753,3],[337]),
    (33599,[3],[29],[637199478074812801,127]),
    (33601,[53],[2621,3],[17]),
    (33613,[7],[5],[47681,3]),
    (33617,[3],[5],[17]),
    (33619,[5],[565118581,7],[761]),
    (33623,[3],[5],[41]),
    (33629,[3],[41],[556308953,3]),
    (33637,[11],[5],[640087026987538681,37]),
    (33641,[3],[233],[17]),
    (33647,[3],[5],[41]),
    (33679,[5],[567137521,7],[17]),
    (33703,[11],[5],[17]),
    (33713,[3],[5],[17]),
    (33721,[13],[568552921,7],[29008289,3]),
    (33739,[5],[29],[809]),
    (33749,[3],[17],[648654806151495001,40639,5]),
    (33751,[4219,5],[569565001,193],[5255340560593,107]),
    (33757,[16879,5],[5],[41]),
    (33767,[3],[5],[449]),
    (33769,[5],[13],[113]),
    (33773,[3],[5],[233]),
    (33791,[3],[53],[1049]),
    (33797,[3],[5],[233]),
    (33809,[3],[17],[73]),
    (33811,[79],[571591861,43],[17]),
    (33827,[3],[5],[1129561,7]),
    (33829,[5],[313],[137]),
    (33851,[3],[17],[2017]),
    (33857,[3],[5],[89]),
    (33863,[3],[5],[41]),
    (33871,[29],[573622321,7],[1777]),
    (33889,[5],[29],[17]),
    (33893,[3],[5],[41]),
    (33911,[3],[17],[1361]),
    (33923,[3],[5],[17]),
    (33931,[17],[21101,3],[1601])]
  let known : List ℕ := [3,5,7,11,13,17,29,37,41,43,53,73,79,89,103,107,113,127,137,149,193,233,313,337,409,449,761,809,1049,1069,1361,1601,1777,2017,2137,2621,4219,6569,8387,14753,16879,21101,40639,47681,1129561,29008289,145445921,556308953,565118581,567137521,568552921,569565001,571591861,573622321,5255340560593,633263940609330841,637199478074812801,640087026987538681,648654806151495001]
  exact validated_range 33535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet100)) (union_prime primeSet105 (union_prime primeSet106 primeSet107))) (union_prime (union_prime primeSet11 (union_prime primeSet119 primeSet120)) (union_prime primeSet15 (union_prime primeSet17 primeSet2)))) (union_prime (union_prime (union_prime primeSet23 (union_prime primeSet24 primeSet26)) (union_prime primeSet29 (union_prime primeSet3 primeSet30))) (union_prime (union_prime primeSet4 (union_prime primeSet5 primeSet50)) (union_prime (union_prime primeSet6 primeSet67) (union_prime primeSet7 primeSet87))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval78 (lo : 33935 ≤ q) (hi : q < 34335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (33937,[71],[5],[231017,3]),
    (33941,[3],[22129,5],[17]),
    (33961,[16981,7],[13],[89]),
    (33967,[11],[5],[73]),
    (33997,[89],[5],[97]),
    (34019,[3],[577],[17]),
    (34031,[3],[541],[113]),
    (34033,[7],[5],[41]),
    (34039,[5],[13],[1873]),
    (34057,[17029,5],[5],[41]),
    (34061,[3],[1637],[281]),
    (34123,[19],[5],[137]),
    (34127,[3],[5],[17]),
    (34129,[5],[617],[1913]),
    (34141,[43],[113],[30137,3]),
    (34147,[8537,3],[5],[679798532249038441,37]),
    (34157,[3],[5],[680595202188510601,7]),
    (34159,[5],[13],[6961,59]),
    (34171,[8543,3],[61],[353]),
    (34183,[4273,2137,1069],[5],[401]),
    (34211,[3],[13],[2070569,3]),
    (34213,[17107,7],[5],[17]),
    (34217,[3],[5],[809]),
    (34231,[11],[37],[768073,47]),
    (34253,[3],[5],[17]),
    (34259,[3],[17],[73]),
    (34261,[37],[29],[1684169,3]),
    (34267,[13],[5],[10289,3]),
    (34273,[17137,11],[5],[41]),
    (34283,[3],[5],[113]),
    (34297,[11],[5],[17]),
    (34301,[3],[588279301,13],[50238113,3]),
    (34303,[67],[5],[41]),
    (34313,[3],[5],[7393,3697,43]),
    (34319,[3],[17],[10201817,3]),
    (34327,[7],[5],[694246029162149521,94837,47419,5])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,47,59,61,67,71,73,89,97,113,137,281,353,401,541,577,617,809,1069,1637,1873,1913,2137,3697,4273,6961,7393,8537,8543,10289,16981,17029,17107,17137,22129,30137,47419,94837,231017,768073,1684169,2070569,10201817,50238113,588279301,679798532249038441,680595202188510601,694246029162149521]
  exact validated_range 33935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet100 (union_prime primeSet104 primeSet11))) (union_prime (union_prime primeSet120 (union_prime primeSet15 primeSet16)) (union_prime (union_prime primeSet17 primeSet19) (union_prime primeSet2 primeSet24)))) (union_prime (union_prime (union_prime primeSet26 (union_prime primeSet28 primeSet3)) (union_prime primeSet30 (union_prime primeSet34 primeSet41))) (union_prime (union_prime primeSet48 (union_prime primeSet5 primeSet52)) (union_prime (union_prime primeSet53 primeSet6) (union_prime primeSet71 primeSet87))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval79 (lo : 34335 ≤ q) (hi : q < 34735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (34337,[3],[5],[7156777,179]),
    (34351,[19],[13],[6962377,29]),
    (34361,[3],[17],[41]),
    (34367,[3],[5],[697487607821247361,7]),
    (34369,[5],[590614081,295307041,3943,17],[25577,3]),
    (34381,[17191,7],[673],[698624837715045961,7]),
    (34403,[3],[5],[700414722256577641,350207361128288821,4519,5]),
    (34421,[3],[17],[113]),
    (34429,[5],[13],[521]),
    (34439,[3],[317],[9764921,3]),
    (34457,[3],[5],[17]),
    (34469,[3],[29],[9473,3]),
    (34471,[139],[13],[241]),
    (34483,[37],[5],[113]),
    (34487,[3],[5],[1033]),
    (34499,[3],[409],[97]),
    (34501,[13],[677],[17]),
    (34511,[3],[4657,17],[252761,3]),
    (34513,[17257,8629,5],[5],[709415789108357281,7]),
    (34519,[5],[18257,3],[17]),
    (34537,[7],[5],[711391131352744081,1063]),
    (34543,[17],[5],[13457,3]),
    (34549,[5],[13],[41]),
    (34583,[3],[5],[4289,3]),
    (34589,[3],[37],[715685189084982121,2176486011097,7]),
    (34591,[23],[17],[489062017,17]),
    (34603,[41],[5],[17]),
    (34607,[3],[5],[41]),
    (34613,[3],[5],[717673605048166681,463]),
    (34631,[3],[599653081,7],[17]),
    (34649,[3],[8089,5],[673]),
    (34651,[8663,3],[97],[137]),
    (34667,[3],[5],[4649,3]),
    (34673,[3],[5],[89]),
    (34679,[3],[13],[97]),
    (34687,[271],[5],[499472009,3]),
    (34693,[11],[5],[97]),
    (34703,[3],[5],[725167088100303841,7]),
    (34721,[3],[73],[5897,3]),
    (34729,[5],[293],[17])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,73,89,97,113,137,139,179,241,271,293,317,409,463,521,673,677,1033,1063,3943,4289,4519,4649,4657,5897,8089,8629,8663,9473,13457,17191,17257,18257,25577,252761,6962377,7156777,9764921,295307041,489062017,499472009,590614081,599653081,2176486011097,350207361128288821,697487607821247361,698624837715045961,700414722256577641,709415789108357281,711391131352744081,715685189084982121,717673605048166681,725167088100303841]
  exact validated_range 34335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet100 (union_prime primeSet106 primeSet11))) (union_prime (union_prime primeSet120 (union_prime primeSet122 primeSet123)) (union_prime (union_prime primeSet124 primeSet13) (union_prime primeSet17 primeSet18)))) (union_prime (union_prime (union_prime primeSet19 (union_prime primeSet2 primeSet22)) (union_prime (union_prime primeSet24 primeSet25) (union_prime primeSet27 primeSet3))) (union_prime (union_prime primeSet41 (union_prime primeSet59 primeSet60)) (union_prime (union_prime primeSet61 primeSet82) (union_prime primeSet86 primeSet87))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval80 (lo : 34735 ≤ q) (hi : q < 35135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (34739,[3],[603399061,7],[17]),
    (34747,[7],[5],[89]),
    (34757,[3],[5],[17]),
    (34759,[5],[29],[97]),
    (34763,[3],[5],[17]),
    (34781,[3],[61],[2393,3]),
    (34807,[19],[5],[17]),
    (34819,[5],[13],[1167697,7]),
    (34841,[3],[29],[17]),
    (34843,[281],[5],[73]),
    (34847,[3],[5],[41]),
    (34849,[5],[607226401,97],[311662609,5]),
    (34871,[3],[13],[761]),
    (34877,[3],[5],[41]),
    (34883,[3],[5],[740329945055784361,10939,5]),
    (34897,[17449,5],[5],[69761,3]),
    (34913,[3],[5],[742880020008434881,7]),
    (34919,[3],[20549,3],[743390824495653361,7]),
    (34939,[5],[13],[457]),
    (34949,[3],[13],[857]),
    (34961,[3],[611135761,937],[17]),
    (34963,[8741,3],[5],[337]),
    (34981,[17491,4373,3],[611835181,7],[304009,5]),
    (35023,[11],[5],[752286694926829921,29251,71]),
    (35027,[3],[5],[16937,3]),
    (35051,[3],[614286301,7],[313]),
    (35053,[17],[5],[3793,7]),
    (35059,[5],[149],[9567881,3]),
    (35069,[3],[13],[17]),
    (35081,[3],[313],[97]),
    (35083,[7],[5],[193]),
    (35089,[5],[449],[918674358577,83]),
    (35099,[3],[3301,13],[41]),
    (35107,[67],[5],[17]),
    (35111,[3],[616391161,2179,5],[759876125485073521,43]),
    (35117,[3],[5],[193]),
    (35129,[3],[617023321,37],[187633,23])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,61,67,71,73,83,89,97,149,193,281,313,337,449,457,761,857,937,2179,2393,3301,3793,4373,8741,10939,16937,17449,17491,20549,29251,69761,187633,304009,1167697,9567881,311662609,603399061,607226401,611135761,611835181,614286301,616391161,617023321,918674358577,740329945055784361,742880020008434881,743390824495653361,752286694926829921,759876125485073521]
  exact validated_range 34735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet100 (union_prime primeSet107 primeSet11))) (union_prime (union_prime primeSet120 (union_prime primeSet123 primeSet18)) (union_prime (union_prime primeSet2 primeSet20) (union_prime primeSet24 primeSet26)))) (union_prime (union_prime (union_prime primeSet28 (union_prime primeSet3 primeSet32)) (union_prime primeSet39 (union_prime primeSet43 primeSet50))) (union_prime (union_prime primeSet6 (union_prime primeSet61 primeSet7)) (union_prime (union_prime primeSet82 primeSet87) (union_prime primeSet88 primeSet9))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval81 (lo : 35135 ≤ q) (hi : q < 35535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (35141,[3],[33961,16981,7],[17]),
    (35149,[5],[6961,59],[413753449,5]),
    (35153,[3],[5],[1409]),
    (35159,[3],[73],[337]),
    (35171,[3],[618499621,13],[17]),
    (35201,[3],[87793,7],[769]),
    (35221,[11],[577],[433]),
    (35227,[8807,3],[5],[12641,3]),
    (35251,[7],[13],[16889,3]),
    (35257,[17],[5],[41]),
    (35267,[3],[5],[17]),
    (35279,[3],[17],[195809,3]),
    (35281,[13],[29],[73]),
    (35291,[3],[622727341,3541,7],[775578681212405881,7]),
    (35311,[2207,3],[623433361,311716681,2297,3],[17]),
    (35317,[17659,5],[5],[17]),
    (35323,[8831,3],[5],[100801,13]),
    (35327,[3],[5],[6518137,11]),
    (35339,[3],[13],[41]),
    (35353,[11],[5],[1033]),
    (35363,[3],[5],[275962601,3]),
    (35381,[3],[13],[783520598654727961,7]),
    (35393,[3],[5],[23561,3]),
    (35401,[571],[829],[1517921,3]),
    (35407,[2213,3],[5],[785826243134805601,139]),
    (35419,[5],[627252781,13],[17]),
    (35423,[3],[5],[787247628170483521,7]),
    (35437,[13],[5],[17]),
    (35447,[3],[5],[17]),
    (35449,[5],[17],[789561490315911601,373]),
    (35461,[7],[101],[269561,3]),
    (35491,[19],[61],[793310037688994281,396655018844497141,23]),
    (35507,[3],[5],[1009]),
    (35509,[5],[17],[41]),
    (35521,[17761,83],[13],[17]),
    (35527,[4441,2221,11],[5],[166849,5]),
    (35531,[3],[16529,3],[796892476916372761,1123]),
    (35533,[109],[5],[41])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,41,59,61,73,83,101,109,139,337,373,433,571,577,769,829,1009,1033,1123,1409,2207,2213,2221,2297,3541,4441,6961,8807,8831,12641,16529,16889,16981,17659,17761,23561,33961,87793,100801,166849,195809,269561,1517921,6518137,275962601,311716681,413753449,618499621,622727341,623433361,627252781,396655018844497141,775578681212405881,783520598654727961,785826243134805601,787247628170483521,789561490315911601,793310037688994281,796892476916372761]
  exact validated_range 35135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet100)) (union_prime (union_prime primeSet106 primeSet11) (union_prime primeSet120 primeSet15))) (union_prime (union_prime primeSet18 (union_prime primeSet2 primeSet21)) (union_prime (union_prime primeSet24 primeSet26) (union_prime primeSet28 primeSet3)))) (union_prime (union_prime (union_prime primeSet34 (union_prime primeSet35 primeSet38)) (union_prime (union_prime primeSet39 primeSet4) (union_prime primeSet42 primeSet52))) (union_prime (union_prime primeSet59 (union_prime primeSet6 primeSet82)) (union_prime (union_prime primeSet85 primeSet88) (union_prime primeSet9 primeSet99))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval82 (lo : 35535 ≤ q) (hi : q < 35935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (35537,[3],[5],[353]),
    (35543,[3],[5],[2729,3]),
    (35569,[5],[632576881,7],[119849,3]),
    (35573,[3],[5],[17]),
    (35591,[3],[293],[41]),
    (35593,[13],[5],[449]),
    (35597,[3],[5],[953]),
    (35603,[3],[5],[803371427116642441,211]),
    (35617,[11],[5],[17]),
    (35671,[7],[197],[36017,3]),
    (35677,[17839,5],[5],[89]),
    (35729,[3],[13],[97]),
    (35731,[8933,3],[173],[7129,5]),
    (35747,[3],[5],[137]),
    (35753,[3],[5],[17]),
    (35759,[3],[639353041,1433527,29],[17]),
    (35771,[3],[13],[569]),
    (35797,[7],[5],[821025283130346841,1567999,5]),
    (35801,[3],[640855801,320427901,29],[821392314068991601,7]),
    (35803,[8951,3],[5],[113]),
    (35809,[5],[641142241,13],[2686273,37]),
    (35831,[3],[229],[41]),
    (35837,[3],[5],[41]),
    (35839,[5],[3697,43],[113]),
    (35851,[8963,3],[53],[17]),
    (35863,[4483,19],[5],[4289,3]),
    (35869,[5],[1277],[827650688252697961,260713,61]),
    (35879,[3],[61],[17]),
    (35897,[3],[5],[601]),
    (35899,[5],[644369101,13],[679782576601,67]),
    (35911,[67],[13],[22129,5]),
    (35923,[7],[5],[17]),
    (35933,[3],[5],[457])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,53,61,67,89,97,113,137,173,197,211,229,293,353,449,457,569,601,953,1277,2729,3697,4289,4483,7129,8933,8951,8963,17839,22129,36017,119849,260713,1433527,1567999,2686273,320427901,632576881,639353041,640855801,641142241,644369101,679782576601,803371427116642441,821025283130346841,821392314068991601,827650688252697961]
  exact validated_range 35535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet10 (union_prime primeSet102 primeSet11))) (union_prime (union_prime primeSet120 (union_prime primeSet16 primeSet18)) (union_prime primeSet2 (union_prime primeSet24 primeSet26)))) (union_prime (union_prime (union_prime primeSet29 primeSet3) (union_prime primeSet36 (union_prime primeSet4 primeSet41))) (union_prime (union_prime primeSet52 (union_prime primeSet55 primeSet8)) (union_prime primeSet83 (union_prime primeSet88 primeSet91))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval83 (lo : 35935 ≤ q) (hi : q < 36335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (35951,[3],[17],[835245038620154401,37]),
    (35963,[3],[5],[17]),
    (35969,[3],[26041,29],[64284529,5]),
    (35977,[17989,5],[5],[2633,3]),
    (35983,[13],[5],[25913,3]),
    (35993,[3],[5],[89]),
    (35999,[3],[18917,3],[73]),
    (36007,[7],[5],[840461374536697201,19]),
    (36011,[3],[89],[73]),
    (36013,[11],[5],[6416177,3]),
    (36017,[3],[5],[9137,3]),
    (36037,[37],[5],[97]),
    (36061,[13],[17],[845514515597554921,7]),
    (36067,[71],[5],[846077378897011561,7]),
    (36073,[17],[5],[1556809297,11]),
    (36083,[3],[5],[17]),
    (36097,[18049,5],[5],[89]),
    (36107,[3],[5],[41]),
    (36109,[5],[13],[110681,3]),
    (36131,[3],[137],[97]),
    (36137,[3],[5],[17977,89]),
    (36151,[4519,5],[29],[17]),
    (36161,[3],[13],[17]),
    (36187,[83],[5],[7793,3]),
    (36191,[3],[654894241,19],[17]),
    (36209,[3],[29],[137]),
    (36217,[7],[5],[41]),
    (36229,[5],[37],[17]),
    (36241,[18121,13],[656705041,7],[41]),
    (36251,[3],[149],[233]),
    (36263,[3],[5],[17]),
    (36269,[3],[101],[17]),
    (36277,[11],[5],[449]),
    (36293,[3],[5],[17]),
    (36299,[3],[17],[41]),
    (36307,[29],[5],[3041,3]),
    (36313,[67],[5],[313]),
    (36319,[5],[14897,3],[869972517192298561,7])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,67,71,73,83,89,97,101,137,149,233,313,449,2633,3041,4519,7793,9137,14897,17977,17989,18049,18121,18917,25913,26041,110681,6416177,64284529,654894241,656705041,1556809297,835245038620154401,840461374536697201,845514515597554921,846077378897011561,869972517192298561]
  exact validated_range 35935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet100 primeSet106)) (union_prime (union_prime primeSet11 primeSet120) (union_prime primeSet16 (union_prime primeSet18 primeSet23)))) (union_prime (union_prime (union_prime primeSet24 primeSet25) (union_prime primeSet27 primeSet36)) (union_prime (union_prime primeSet59 primeSet7) (union_prime primeSet72 (union_prime primeSet8 primeSet88))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval84 (lo : 36335 ≤ q) (hi : q < 36735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (36341,[3],[317],[14057,3]),
    (36343,[7],[5],[872274347692347601,436137173846173801,218068586923086901,9619,5]),
    (36353,[3],[5],[41]),
    (36373,[13],[5],[1201]),
    (36383,[3],[5],[241]),
    (36389,[3],[662079661,19],[17]),
    (36433,[18217,9109,5],[5],[17]),
    (36451,[13],[37],[433]),
    (36457,[18229,5],[5],[17]),
    (36467,[3],[5],[17]),
    (36469,[5],[17],[145721,3]),
    (36473,[3],[5],[17]),
    (36479,[3],[137],[10370897,3]),
    (36493,[71],[5],[41]),
    (36497,[3],[5],[17]),
    (36523,[23],[5],[123377,3]),
    (36527,[3],[5],[89]),
    (36529,[5],[17],[937]),
    (36541,[11],[2897,3],[17]),
    (36551,[3],[13],[73]),
    (36559,[5],[668280241,7],[17]),
    (36563,[3],[5],[73]),
    (36571,[41],[17],[1009]),
    (36583,[17],[5],[73]),
    (36587,[3],[5],[895936450500113881,2467,617]),
    (36599,[3],[37],[17]),
    (36607,[11],[5],[12713,3]),
    (36629,[3],[13],[900057496263508441,12544381,6272191,23]),
    (36637,[7],[5],[17]),
    (36643,[9161,3],[5],[17]),
    (36653,[3],[5],[902418753149861641,19]),
    (36671,[3],[672381121,7],[17]),
    (36677,[3],[5],[17]),
    (36683,[3],[5],[132527753,3]),
    (36691,[9173,3],[13],[5981441,3]),
    (36697,[59],[5],[73]),
    (36709,[5],[673775341,43],[41]),
    (36713,[3],[5],[97]),
    (36721,[7],[674215921,163],[909134214911324641,157])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,37,41,43,59,71,73,89,97,137,157,163,241,317,433,617,937,1009,1201,2467,2897,9109,9161,9173,9619,12713,14057,18217,18229,123377,145721,5981441,6272191,10370897,12544381,132527753,662079661,668280241,672381121,673775341,674215921,218068586923086901,436137173846173801,872274347692347601,895936450500113881,900057496263508441,902418753149861641,909134214911324641]
  exact validated_range 36335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet100 (union_prime primeSet103 primeSet104))) (union_prime (union_prime primeSet117 (union_prime primeSet118 primeSet120)) (union_prime primeSet18 (union_prime primeSet19 primeSet2)))) (union_prime (union_prime (union_prime primeSet21 (union_prime primeSet22 primeSet25)) (union_prime primeSet3 (union_prime primeSet36 primeSet37))) (union_prime (union_prime primeSet4 (union_prime primeSet58 primeSet7)) (union_prime primeSet77 (union_prime primeSet8 primeSet88))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval85 (lo : 36735 ≤ q) (hi : q < 37135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (36739,[5],[937],[17]),
    (36749,[3],[675244501,61],[1217]),
    (36761,[3],[675685561,19],[913101953336398321,7]),
    (36767,[3],[5],[457]),
    (36779,[3],[676347421,151],[17]),
    (36781,[53],[277],[1032084553,41]),
    (36787,[17],[5],[915687938405995081,55339,5]),
    (36791,[3],[89],[41]),
    (36793,[18397,9199,5],[5],[641]),
    (36809,[3],[17],[89]),
    (36821,[3],[13],[41]),
    (36833,[3],[5],[2273,3]),
    (36847,[7],[5],[17]),
    (36857,[3],[5],[922677509860762801,79]),
    (36871,[11],[29],[17]),
    (36877,[18439,5],[5],[30817873,173]),
    (36887,[3],[5],[73]),
    (36899,[3],[13],[17]),
    (36901,[18451,7],[89],[927091386952903801,7]),
    (36913,[18457,11],[5],[2060161,13]),
    (36919,[5],[681506281,3229,5],[78233,3]),
    (36923,[3],[5],[89]),
    (36929,[3],[29],[313]),
    (36931,[7],[681949381,97],[930109915128667561,8419,5]),
    (36943,[2309,3],[5],[17]),
    (36947,[3],[5],[89]),
    (36973,[7],[5],[17]),
    (36979,[5],[17],[41]),
    (36997,[13],[5],[936776618961002041,221737,11]),
    (37003,[11],[5],[281]),
    (37013,[3],[5],[193]),
    (37019,[3],[13],[1153]),
    (37021,[107],[29],[73]),
    (37039,[5],[17],[857]),
    (37049,[3],[113],[10433,3]),
    (37057,[7],[5],[7481,3]),
    (37061,[3],[686758861,61],[41]),
    (37087,[19],[5],[97]),
    (37097,[3],[5],[14281913,3]),
    (37117,[67],[5],[137]),
    (37123,[9281,3],[5],[7873,127])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,41,53,61,67,73,79,89,97,107,113,127,137,151,173,193,277,281,313,457,641,857,937,1153,1217,2273,2309,3229,7481,7873,8419,9199,9281,10433,18397,18439,18451,18457,55339,78233,221737,2060161,14281913,30817873,675244501,675685561,676347421,681506281,681949381,686758861,1032084553,913101953336398321,915687938405995081,922677509860762801,927091386952903801,930109915128667561,936776618961002041]
  exact validated_range 36735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet100)) (union_prime primeSet106 (union_prime primeSet120 primeSet121))) (union_prime (union_prime primeSet16 (union_prime primeSet17 primeSet18)) (union_prime primeSet19 (union_prime primeSet2 primeSet25)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet31 primeSet33)) (union_prime primeSet4 (union_prime primeSet40 primeSet53))) (union_prime (union_prime primeSet6 (union_prime primeSet63 primeSet68)) (union_prime primeSet88 (union_prime primeSet89 primeSet9))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval86 (lo : 37135 ≤ q) (hi : q < 37535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (37139,[3],[689652661,43],[951241584269456521,7]),
    (37159,[5],[13],[113]),
    (37171,[9293,3],[690841621,1201],[17]),
    (37181,[3],[157],[17]),
    (37189,[5],[691510861,7],[956374540378900921,37]),
    (37199,[3],[61],[2113,7]),
    (37201,[11],[13],[41]),
    (37217,[3],[5],[174481,7]),
    (37223,[3],[5],[137]),
    (37243,[9311,3],[5],[961941435805510201,7]),
    (37253,[3],[5],[8161,7]),
    (37273,[18637,9319,5],[5],[17]),
    (37277,[3],[5],[569]),
    (37307,[3],[5],[17]),
    (37309,[5],[269],[387137,3]),
    (37313,[3],[5],[17]),
    (37321,[18661,7],[61],[601]),
    (37337,[3],[5],[41]),
    (37339,[5],[37],[4536761,3]),
    (37357,[18679,5],[5],[17]),
    (37361,[3],[193],[1222097,3]),
    (37363,[9341,3],[5],[241]),
    (37369,[5],[29],[3593,3]),
    (37379,[3],[17],[3099095568097,163]),
    (37397,[3],[5],[1297]),
    (37409,[3],[13],[17]),
    (37423,[2339,3],[5],[3529,5]),
    (37441,[97],[53],[982561545071383681,98025703,7]),
    (37447,[151],[5],[41]),
    (37463,[3],[5],[929977,7]),
    (37483,[9371,3],[5],[17]),
    (37489,[5],[17],[97]),
    (37493,[3],[5],[17]),
    (37501,[17],[53],[41]),
    (37507,[9377,3],[5],[1193]),
    (37511,[3],[703537561,7],[17]),
    (37517,[3],[5],[17]),
    (37529,[3],[109],[41])]
  let known : List ℕ := [3,5,7,11,13,17,29,37,41,43,53,61,97,109,113,137,151,157,163,193,241,269,569,601,1193,1201,1297,2113,2339,3529,3593,8161,9293,9311,9319,9341,9371,9377,18637,18661,18679,174481,387137,929977,1222097,4536761,98025703,689652661,690841621,691510861,703537561,3099095568097,951241584269456521,956374540378900921,961941435805510201,982561545071383681]
  exact validated_range 37135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet105 (union_prime primeSet121 primeSet17))) (union_prime (union_prime primeSet18 primeSet19) (union_prime primeSet2 (union_prime primeSet25 primeSet39)))) (union_prime (union_prime (union_prime primeSet4 primeSet44) (union_prime primeSet49 (union_prime primeSet51 primeSet57))) (union_prime (union_prime primeSet6 primeSet7) (union_prime primeSet89 (union_prime primeSet9 primeSet91))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval87 (lo : 37535 ≤ q) (hi : q < 37935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (37537,[137],[5],[18913,7]),
    (37547,[3],[5],[937]),
    (37549,[5],[13],[993947638045307401,1658977,167]),
    (37561,[7],[37],[17]),
    (37567,[587],[5],[80121409,5]),
    (37571,[3],[661],[29145241,7]),
    (37573,[18787,7],[5],[73]),
    (37579,[5],[706090621,67],[17]),
    (37589,[3],[706466461,13],[17]),
    (37591,[37],[13],[315382009,5]),
    (37607,[3],[5],[1297]),
    (37619,[3],[769],[17]),
    (37633,[],[5],[337]),
    (37643,[3],[5],[75127198513,89]),
    (37649,[3],[449],[233]),
    (37657,[19],[5],[17]),
    (37663,[11],[5],[17]),
    (37691,[3],[710305741,1747],[17]),
    (37693,[47],[5],[41]),
    (37699,[5],[5689,5],[89]),
    (37717,[18859,5],[5],[41]),
    (37747,[9437,3],[5],[41]),
    (37781,[3],[713701981,7],[204641,3]),
    (37783,[4723,1181],[5],[17]),
    (37799,[3],[13],[17]),
    (37811,[3],[41],[113]),
    (37813,[7],[5],[89]),
    (37831,[4729,5],[61],[569]),
    (37847,[3],[5],[49908161,3]),
    (37853,[3],[5],[137]),
    (37861,[11],[13],[17]),
    (37871,[3],[3361,41],[193]),
    (37879,[5],[717409321,7],[3061673,3]),
    (37889,[3],[17],[1030439686707947521,515219843353973761,57793,11]),
    (37897,[7],[5],[73]),
    (37907,[3],[5],[5281,19])]
  let known : List ℕ := [3,5,7,11,13,17,19,37,41,47,61,67,73,89,113,137,167,193,233,337,449,569,587,661,769,937,1181,1297,1747,3361,4723,4729,5281,5689,9437,18787,18859,18913,57793,204641,1658977,3061673,29145241,49908161,80121409,315382009,706090621,706466461,710305741,713701981,717409321,75127198513,515219843353973761,993947638045307401,1030439686707947521]
  exact validated_range 37535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet100)) (union_prime primeSet102 (union_prime primeSet107 primeSet119))) (union_prime (union_prime primeSet12 (union_prime primeSet121 primeSet13)) (union_prime primeSet19 (union_prime primeSet2 primeSet25)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet31 primeSet4)) (union_prime primeSet40 (union_prime primeSet5 primeSet52))) (union_prime (union_prime primeSet67 (union_prime primeSet71 primeSet74)) (union_prime primeSet82 (union_prime primeSet89 primeSet9))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval88 (lo : 37935 ≤ q) (hi : q < 38335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (37951,[593],[149],[89]),
    (37957,[18979,5],[5],[1037857011827177401,7]),
    (37963,[9491,3],[5],[17]),
    (37967,[3],[5],[233]),
    (37987,[9497,3],[5],[17]),
    (37991,[3],[13],[89]),
    (37993,[11],[5],[17]),
    (37997,[3],[5],[17]),
    (38011,[13],[269],[73]),
    (38039,[3],[41],[20045321,3]),
    (38047,[29],[5],[569]),
    (38053,[53],[5],[2969,3]),
    (38069,[3],[13],[1050160985630017561,7]),
    (38083,[9521,3],[5],[915769,5]),
    (38113,[17],[5],[1055024497049695681,317323,7]),
    (38119,[5],[2141,3],[118673,3]),
    (38149,[5],[1433],[1979347596097,79]),
    (38153,[3],[5],[593]),
    (38167,[13],[5],[17]),
    (38177,[3],[5],[1062128827156461121,11953,43]),
    (38183,[3],[5],[433]),
    (38189,[3],[13],[73]),
    (38197,[71],[5],[17]),
    (38201,[3],[729658201,7],[17]),
    (38219,[3],[3329,3],[1066810502465012761,99793,41]),
    (38231,[3],[730804681,365402341,182701171,45675293,3],[17]),
    (38237,[3],[5],[171919199839393,7]),
    (38239,[5],[29],[41]),
    (38261,[3],[731952061,3469,5],[1609]),
    (38273,[3],[5],[57263289337,28631644669,5]),
    (38281,[19141,17],[732717481,7],[340073,3]),
    (38287,[2393,3],[5],[449]),
    (38299,[5],[1061],[17]),
    (38303,[3],[5],[17]),
    (38317,[7],[5],[1489]),
    (38321,[3],[29],[41]),
    (38327,[3],[5],[17]),
    (38329,[5],[13],[4908329,3]),
    (38333,[3],[5],[17])]
  let known : List ℕ := [3,5,7,11,13,17,29,41,43,53,71,73,79,89,149,233,269,433,449,569,593,1061,1433,1489,1609,2141,2393,2969,3329,3469,9491,9497,9521,11953,18979,19141,99793,118673,317323,340073,915769,4908329,20045321,45675293,182701171,365402341,729658201,730804681,731952061,732717481,28631644669,57263289337,1979347596097,171919199839393,1037857011827177401,1050160985630017561,1055024497049695681,1062128827156461121,1066810502465012761]
  exact validated_range 37935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet101)) (union_prime (union_prime primeSet104 primeSet105) (union_prime primeSet107 primeSet121))) (union_prime (union_prime primeSet122 (union_prime primeSet19 primeSet2)) (union_prime (union_prime primeSet21 primeSet25) (union_prime primeSet3 primeSet35)))) (union_prime (union_prime (union_prime primeSet36 (union_prime primeSet4 primeSet43)) (union_prime (union_prime primeSet49 primeSet5) (union_prime primeSet57 primeSet6))) (union_prime (union_prime (union_prime primeSet7 primeSet79) (union_prime primeSet8 primeSet84)) (union_prime (union_prime primeSet89 primeSet9) (union_prime primeSet90 primeSet91))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval89 (lo : 38335 ≤ q) (hi : q < 38735) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (38351,[3],[2273,3],[113]),
    (38371,[53],[13],[17]),
    (38377,[619],[5],[17]),
    (38393,[3],[5],[617]),
    (38431,[1201],[738470881,193],[41]),
    (38447,[3],[5],[12504601,11]),
    (38449,[5],[13],[73]),
    (38453,[3],[5],[3685273,37]),
    (38459,[3],[13],[97]),
    (38461,[19231,601],[1109],[41]),
    (38501,[3],[13],[91033,23]),
    (38543,[3],[5],[41]),
    (38557,[13],[5],[193]),
    (38561,[3],[53],[160073,3]),
    (38567,[3],[5],[41]),
    (38569,[5],[17],[1106428921783276561,102833737,7]),
    (38593,[23],[5],[137]),
    (38603,[3],[5],[11489,3]),
    (38609,[3],[20113,89],[17]),
    (38611,[7],[17],[1111256215790240521,103]),
    (38629,[5],[746099821,13],[2255964673,107]),
    (38639,[3],[8629,5],[17]),
    (38651,[3],[746949901,67],[254489,3]),
    (38653,[7],[5],[97]),
    (38669,[3],[29],[8929,5]),
    (38671,[2417,3],[17],[2081]),
    (38677,[83],[5],[17]),
    (38693,[3],[5],[1361]),
    (38699,[3],[3709,5],[1489]),
    (38707,[9677,3],[5],[17]),
    (38711,[3],[749270761,374635381,11],[17]),
    (38713,[13],[5],[2531761,37]),
    (38723,[3],[5],[1124206233563895721,43]),
    (38729,[3],[749967721,7],[1489])]
  let known : List ℕ := [3,5,7,11,13,17,23,29,37,41,43,53,67,73,83,89,97,103,107,113,137,193,601,617,619,1109,1201,1361,1489,2081,2273,2417,3709,8629,8929,9677,11489,19231,20113,91033,160073,254489,2531761,3685273,12504601,102833737,374635381,738470881,746099821,746949901,749270761,749967721,2255964673,1106428921783276561,1111256215790240521,1124206233563895721]
  exact validated_range 38335 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet10 primeSet106)) (union_prime primeSet121 (union_prime primeSet123 primeSet17))) (union_prime (union_prime primeSet18 (union_prime primeSet19 primeSet2)) (union_prime primeSet20 (union_prime primeSet25 primeSet26)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet34 primeSet38)) (union_prime primeSet4 (union_prime primeSet41 primeSet54))) (union_prime (union_prime primeSet56 (union_prime primeSet6 primeSet62)) (union_prime (union_prime primeSet7 primeSet75) (union_prime primeSet84 primeSet89))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval90 (lo : 38735 ≤ q) (hi : q < 39135) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (38737,[7],[5],[953]),
    (38747,[3],[5],[6473,3]),
    (38749,[5],[89],[761]),
    (38767,[2423,3],[5],[89]),
    (38783,[3],[5],[41]),
    (38791,[13],[257],[1132123763269352881,7]),
    (38803,[89],[5],[17]),
    (38821,[7],[753535021,19],[3313,1657]),
    (38833,[19417,7],[5],[97]),
    (38839,[5],[13],[77369,3]),
    (38851,[11],[754700101,13],[708446353,7]),
    (38861,[3],[755088661,377544331,11],[1140317770431368521,7]),
    (38867,[3],[5],[137]),
    (38873,[3],[5],[761]),
    (38891,[3],[13],[433]),
    (38903,[3],[5],[1145255476122770641,7]),
    (38917,[11],[5],[953]),
    (38921,[3],[25457,3],[17]),
    (38923,[37],[5],[41]),
    (38933,[3],[5],[391797473,3]),
    (38953,[19477,9739,5],[5],[41]),
    (38959,[5],[29],[1151864007028574881,7]),
    (38971,[9743,3],[1481],[449]),
    (38977,[19489,5],[5],[41]),
    (38993,[3],[5],[17341657,113]),
    (39019,[5],[17],[89]),
    (39023,[3],[5],[17]),
    (39041,[3],[37],[17]),
    (39043,[43],[5],[15817,11]),
    (39047,[3],[5],[17]),
    (39079,[5],[17],[593]),
    (39089,[3],[20789,3],[92353,61]),
    (39097,[113],[5],[172553,3]),
    (39103,[13],[5],[481577,3]),
    (39107,[3],[5],[1249]),
    (39113,[3],[5],[353]),
    (39119,[3],[765148081,229],[17]),
    (39133,[17],[5],[1172580252569136361,7])]
  let known : List ℕ := [3,5,7,11,13,17,19,29,37,41,43,61,89,97,113,137,229,257,353,433,449,593,761,953,1249,1481,1657,2423,3313,6473,9739,9743,15817,19417,19477,19489,20789,25457,77369,92353,172553,481577,17341657,377544331,391797473,708446353,753535021,754700101,755088661,765148081,1132123763269352881,1140317770431368521,1145255476122770641,1151864007028574881,1172580252569136361]
  exact validated_range 38735 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet101)) (union_prime primeSet121 (union_prime primeSet14 primeSet19))) (union_prime (union_prime primeSet2 (union_prime primeSet23 primeSet25)) (union_prime primeSet26 (union_prime primeSet27 primeSet3)))) (union_prime (union_prime (union_prime primeSet33 (union_prime primeSet34 primeSet39)) (union_prime primeSet4 (union_prime primeSet45 primeSet5))) (union_prime (union_prime primeSet64 (union_prime primeSet7 primeSet84)) (union_prime primeSet89 (union_prime primeSet9 primeSet90))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval91 (lo : 39135 ≤ q) (hi : q < 39535) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (39139,[5],[1609],[540697,409]),
    (39157,[7],[5],[2729,3]),
    (39161,[3],[13],[1481]),
    (39163,[9791,3],[5],[28729,5]),
    (39181,[11],[17],[138520433,3]),
    (39191,[3],[29],[73]),
    (39199,[5],[768280801,37],[41]),
    (39209,[3],[829],[26729,3]),
    (39217,[19609,5],[5],[17]),
    (39227,[3],[5],[17]),
    (39229,[5],[13],[113]),
    (39233,[3],[5],[409]),
    (39239,[3],[13],[35753,3]),
    (39241,[7],[769928041,13],[233]),
    (39251,[3],[37],[17]),
    (39293,[3],[5],[1191875128665071401,595937564332535701,53]),
    (39301,[43],[73],[89]),
    (39313,[11],[5],[17]),
    (39317,[3],[5],[257]),
    (39323,[3],[5],[17]),
    (39341,[3],[29],[2441,3]),
    (39343,[2459,3],[5],[401]),
    (39359,[3],[13],[145969,5]),
    (39367,[7],[5],[15601,29]),
    (39371,[3],[3373,7],[24692561,3]),
    (39373,[19687,23],[5],[72161,3]),
    (39383,[3],[5],[7649,3]),
    (39397,[19699,5],[5],[17]),
    (39409,[5],[53],[953]),
    (39419,[3],[17],[113]),
    (39439,[5],[181],[41]),
    (39443,[3],[5],[313]),
    (39451,[7],[41],[238009921,19]),
    (39461,[3],[17],[35569,5]),
    (39499,[5],[13],[17]),
    (39503,[3],[5],[73]),
    (39509,[3],[20297,3],[457]),
    (39511,[11],[317],[999217,11]),
    (39521,[3],[17],[41])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,53,73,89,113,181,233,257,313,317,401,409,457,829,953,1481,1609,2441,2459,2729,3373,7649,9791,15601,19609,19687,19699,20297,26729,28729,35569,35753,72161,145969,540697,999217,24692561,138520433,238009921,768280801,769928041,595937564332535701,1191875128665071401]
  exact validated_range 39135 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet105)) (union_prime primeSet119 (union_prime primeSet121 primeSet16))) (union_prime (union_prime primeSet19 (union_prime primeSet23 primeSet25)) (union_prime (union_prime primeSet26 primeSet27) (union_prime primeSet28 primeSet29)))) (union_prime (union_prime (union_prime primeSet3 (union_prime primeSet32 primeSet37)) (union_prime primeSet4 (union_prime primeSet46 primeSet49))) (union_prime (union_prime primeSet5 (union_prime primeSet66 primeSet7)) (union_prime (union_prime primeSet8 primeSet80) (union_prime primeSet9 primeSet90))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval92 (lo : 39535 ≤ q) (hi : q < 39935) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (39541,[17],[13],[101833,59]),
    (39551,[3],[13],[17]),
    (39563,[3],[5],[313]),
    (39569,[3],[1949],[13297,61]),
    (39581,[3],[2293,37],[4073,3]),
    (39607,[4951,619],[5],[409]),
    (39619,[5],[13],[17]),
    (39623,[3],[5],[97]),
    (39631,[2477,3],[17],[1233417562597188961,7]),
    (39659,[3],[786418141,43],[17]),
    (39667,[47],[5],[199729,5]),
    (39671,[3],[13],[12713,3]),
    (39679,[5],[41],[1239403956015843841,7]),
    (39703,[7],[5],[17]),
    (39709,[5],[109],[1243156501011755881,43]),
    (39719,[3],[401],[1244409240874139761,622204620437069881,23]),
    (39727,[13],[5],[17]),
    (39733,[19867,4967,3],[5],[40786982195137,20393491097569,5]),
    (39749,[3],[13],[193]),
    (39761,[3],[41],[17]),
    (39769,[5],[37],[188473,11]),
    (39779,[3],[41],[1251945574483841641,37]),
    (39791,[3],[113],[1253456939407694881,7]),
    (39799,[5],[6977,3],[17]),
    (39821,[3],[792856021,7],[1257241338486192841,490738279,5]),
    (39827,[3],[5],[1257999245430512521,7]),
    (39829,[5],[29],[17]),
    (39839,[3],[181],[17]),
    (39841,[11],[22381,19],[364079017,821]),
    (39847,[17],[5],[1260528076947830641,7]),
    (39857,[3],[5],[17]),
    (39863,[3],[5],[17]),
    (39869,[3],[17],[449]),
    (39877,[127],[5],[137]),
    (39883,[13],[5],[1265089579164654361,7]),
    (39887,[3],[5],[82036393,11]),
    (39901,[71],[796044901,398022451,23],[17]),
    (39929,[3],[17],[457])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,43,47,59,61,71,97,109,113,127,137,181,193,313,401,409,449,457,619,821,1949,2293,2477,4073,4951,4967,6977,12713,13297,19867,22381,101833,188473,199729,82036393,364079017,398022451,490738279,786418141,792856021,796044901,20393491097569,40786982195137,622204620437069881,1233417562597188961,1239403956015843841,1243156501011755881,1244409240874139761,1251945574483841641,1253456939407694881,1257241338486192841,1257999245430512521,1260528076947830641,1265089579164654361]
  exact validated_range 39535 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 (union_prime primeSet1 primeSet10)) (union_prime primeSet100 (union_prime primeSet101 primeSet106))) (union_prime (union_prime primeSet107 (union_prime primeSet108 primeSet12)) (union_prime primeSet121 (union_prime primeSet123 primeSet15)))) (union_prime (union_prime (union_prime primeSet2 (union_prime primeSet21 primeSet22)) (union_prime primeSet25 (union_prime primeSet26 primeSet35))) (union_prime (union_prime primeSet39 (union_prime primeSet40 primeSet6)) (union_prime (union_prime primeSet7 primeSet74) (union_prime primeSet84 primeSet90))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval93 (lo : 39935 ≤ q) (hi : q < 40335) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (39937,[19],[5],[41]),
    (39953,[3],[5],[73]),
    (39971,[3],[17],[28552897,11]),
    (39979,[5],[29],[233]),
    (39983,[3],[5],[12904481,3]),
    (39989,[3],[799560061,7],[41]),
    (40009,[5],[13],[17]),
    (40013,[3],[5],[41]),
    (40031,[3],[17],[13177,11]),
    (40037,[3],[5],[17]),
    (40039,[5],[17],[43182241,1109]),
    (40063,[313],[5],[15404353,7]),
    (40087,[5011,7],[5],[73]),
    (40093,[20047,7],[5],[492641,3]),
    (40099,[5],[17],[73]),
    (40111,[23],[2017],[17]),
    (40123,[7],[5],[281]),
    (40127,[3],[5],[89]),
    (40129,[5],[10657,73],[17]),
    (40151,[3],[37],[89]),
    (40153,[17],[5],[41]),
    (40163,[3],[5],[17]),
    (40169,[3],[806774281,6577,11],[17]),
    (40177,[20089,5],[5],[41]),
    (40189,[5],[41],[313]),
    (40193,[3],[5],[6577,11]),
    (40213,[20107,11],[5],[17]),
    (40231,[47],[809266681,7],[17]),
    (40237,[11],[5],[17]),
    (40241,[3],[137],[17]),
    (40253,[3],[5],[130829033,3]),
    (40277,[3],[5],[241]),
    (40283,[3],[5],[80960249,3]),
    (40289,[3],[101],[41])]
  let known : List ℕ := [3,5,7,11,13,17,19,23,29,37,41,47,73,89,101,137,233,241,281,313,1109,2017,5011,6577,10657,13177,20047,20089,20107,492641,12904481,15404353,28552897,43182241,80960249,130829033,799560061,806774281,809266681]
  exact validated_range 39935 400 rows known
    (sub_prime (union_prime (union_prime (union_prime (union_prime primeSet0 primeSet1) (union_prime primeSet104 primeSet105)) (union_prime (union_prime primeSet12 primeSet15) (union_prime primeSet20 (union_prime primeSet22 primeSet25)))) (union_prime (union_prime (union_prime primeSet26 primeSet3) (union_prime primeSet45 primeSet6)) (union_prime (union_prime primeSet63 primeSet67) (union_prime primeSet74 (union_prime primeSet77 primeSet90))))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
private theorem interval94 (lo : 40335 ≤ q) (hi : q < 40422) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let rows : List (ℕ×List ℕ×List ℕ×List ℕ) := [
    (40343,[3],[5],[17]),
    (40351,[13],[29],[3001,19]),
    (40357,[17],[5],[4513,37]),
    (40361,[3],[37],[1289]),
    (40387,[23],[5],[1330259539263616681,7])]
  let known : List ℕ := [3,5,7,13,17,19,23,29,37,1289,3001,4513,1330259539263616681]
  exact validated_range 40335 87 rows known
    (sub_prime (union_prime (union_prime primeSet0 primeSet11) (union_prime primeSet121 (union_prime primeSet4 primeSet8))) (by decide +kernel))
    (by decide +kernel) (by decide +kernel) q lo hi qp P small square descend

theorem all_small_kernels (lo : 2735 ≤ q) (hi : q < 40422) :
    (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1) := by
  let result := (P (q+1) → q∈[3967,7933,8191,16381,19423,37633]) ∧ ¬ P (q^2+1) ∧ ¬ P (q^4+1)
  have joinParts (mid : ℕ) {a b : ℕ} (L : a ≤ q → q < mid → result)
      (R : mid ≤ q → q < b → result) : a ≤ q → q < b → result := by
    intro lower upper
    exact (lt_or_ge q mid).elim (L lower) (fun h => R h upper)
  exact (joinParts 21535
      ((joinParts 11935
      ((joinParts 7135
      ((joinParts 4735
      ((joinParts 3535
      ((joinParts 3135
      (interval0 qp P small square descend)
      (interval1 qp P small square descend)))
      ((joinParts 3935
      (interval2 qp P small square descend)
      ((joinParts 4335
      (interval3 qp P small square descend)
      (interval4 qp P small square descend)))))))
      ((joinParts 5935
      ((joinParts 5135
      (interval5 qp P small square descend)
      ((joinParts 5535
      (interval6 qp P small square descend)
      (interval7 qp P small square descend)))))
      ((joinParts 6335
      (interval8 qp P small square descend)
      ((joinParts 6735
      (interval9 qp P small square descend)
      (interval10 qp P small square descend)))))))))
      ((joinParts 9535
      ((joinParts 8335
      ((joinParts 7535
      (interval11 qp P small square descend)
      ((joinParts 7935
      (interval12 qp P small square descend)
      (interval13 qp P small square descend)))))
      ((joinParts 8735
      (interval14 qp P small square descend)
      ((joinParts 9135
      (interval15 qp P small square descend)
      (interval16 qp P small square descend)))))))
      ((joinParts 10735
      ((joinParts 9935
      (interval17 qp P small square descend)
      ((joinParts 10335
      (interval18 qp P small square descend)
      (interval19 qp P small square descend)))))
      ((joinParts 11135
      (interval20 qp P small square descend)
      ((joinParts 11535
      (interval21 qp P small square descend)
      (interval22 qp P small square descend)))))))))))
      ((joinParts 16735
      ((joinParts 14335
      ((joinParts 13135
      ((joinParts 12335
      (interval23 qp P small square descend)
      ((joinParts 12735
      (interval24 qp P small square descend)
      (interval25 qp P small square descend)))))
      ((joinParts 13535
      (interval26 qp P small square descend)
      ((joinParts 13935
      (interval27 qp P small square descend)
      (interval28 qp P small square descend)))))))
      ((joinParts 15535
      ((joinParts 14735
      (interval29 qp P small square descend)
      ((joinParts 15135
      (interval30 qp P small square descend)
      (interval31 qp P small square descend)))))
      ((joinParts 15935
      (interval32 qp P small square descend)
      ((joinParts 16335
      (interval33 qp P small square descend)
      (interval34 qp P small square descend)))))))))
      ((joinParts 19135
      ((joinParts 17935
      ((joinParts 17135
      (interval35 qp P small square descend)
      ((joinParts 17535
      (interval36 qp P small square descend)
      (interval37 qp P small square descend)))))
      ((joinParts 18335
      (interval38 qp P small square descend)
      ((joinParts 18735
      (interval39 qp P small square descend)
      (interval40 qp P small square descend)))))))
      ((joinParts 20335
      ((joinParts 19535
      (interval41 qp P small square descend)
      ((joinParts 19935
      (interval42 qp P small square descend)
      (interval43 qp P small square descend)))))
      ((joinParts 20735
      (interval44 qp P small square descend)
      ((joinParts 21135
      (interval45 qp P small square descend)
      (interval46 qp P small square descend)))))))))))))
      ((joinParts 31135
      ((joinParts 26335
      ((joinParts 23935
      ((joinParts 22735
      ((joinParts 21935
      (interval47 qp P small square descend)
      ((joinParts 22335
      (interval48 qp P small square descend)
      (interval49 qp P small square descend)))))
      ((joinParts 23135
      (interval50 qp P small square descend)
      ((joinParts 23535
      (interval51 qp P small square descend)
      (interval52 qp P small square descend)))))))
      ((joinParts 25135
      ((joinParts 24335
      (interval53 qp P small square descend)
      ((joinParts 24735
      (interval54 qp P small square descend)
      (interval55 qp P small square descend)))))
      ((joinParts 25535
      (interval56 qp P small square descend)
      ((joinParts 25935
      (interval57 qp P small square descend)
      (interval58 qp P small square descend)))))))))
      ((joinParts 28735
      ((joinParts 27535
      ((joinParts 26735
      (interval59 qp P small square descend)
      ((joinParts 27135
      (interval60 qp P small square descend)
      (interval61 qp P small square descend)))))
      ((joinParts 27935
      (interval62 qp P small square descend)
      ((joinParts 28335
      (interval63 qp P small square descend)
      (interval64 qp P small square descend)))))))
      ((joinParts 29935
      ((joinParts 29135
      (interval65 qp P small square descend)
      ((joinParts 29535
      (interval66 qp P small square descend)
      (interval67 qp P small square descend)))))
      ((joinParts 30335
      (interval68 qp P small square descend)
      ((joinParts 30735
      (interval69 qp P small square descend)
      (interval70 qp P small square descend)))))))))))
      ((joinParts 35935
      ((joinParts 33535
      ((joinParts 32335
      ((joinParts 31535
      (interval71 qp P small square descend)
      ((joinParts 31935
      (interval72 qp P small square descend)
      (interval73 qp P small square descend)))))
      ((joinParts 32735
      (interval74 qp P small square descend)
      ((joinParts 33135
      (interval75 qp P small square descend)
      (interval76 qp P small square descend)))))))
      ((joinParts 34735
      ((joinParts 33935
      (interval77 qp P small square descend)
      ((joinParts 34335
      (interval78 qp P small square descend)
      (interval79 qp P small square descend)))))
      ((joinParts 35135
      (interval80 qp P small square descend)
      ((joinParts 35535
      (interval81 qp P small square descend)
      (interval82 qp P small square descend)))))))))
      ((joinParts 38335
      ((joinParts 37135
      ((joinParts 36335
      (interval83 qp P small square descend)
      ((joinParts 36735
      (interval84 qp P small square descend)
      (interval85 qp P small square descend)))))
      ((joinParts 37535
      (interval86 qp P small square descend)
      ((joinParts 37935
      (interval87 qp P small square descend)
      (interval88 qp P small square descend)))))))
      ((joinParts 39535
      ((joinParts 38735
      (interval89 qp P small square descend)
      ((joinParts 39135
      (interval90 qp P small square descend)
      (interval91 qp P small square descend)))))
      ((joinParts 39935
      (interval92 qp P small square descend)
      ((joinParts 40335
      (interval93 qp P small square descend)
      (interval94 qp P small square descend)))))))))))))) lo hi

end FiniteCases

theorem odd_factor {q k e : ℕ} (phase : e%(2*k)=k) : q^k+1 ∣ q^e+1 := by
  have rem := Nat.div_add_mod e (2*k)
  rw [phase] at rem
  have eq : k*(2*(e/(2*k))+1)=e := by
    calc k*(2*(e/(2*k))+1) = (2*k)*(e/(2*k))+k := by ring
         _=e := rem
  have dv := (show Odd (2*(e/(2*k))+1) from ⟨_,rfl⟩).nat_add_dvd_pow_add_pow (q^k) 1
  simpa only [one_pow,←pow_mul,eq] using dv

theorem second_prime_exponent {q n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ r, r.Prime → r≠2 → r^2∣n → r=65537 ∨ r=q)
    (qp : q.Prime) (qd : q∣n) (qlo : 2735≤q) (qhi : q<40422)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h607 : 607∣n)
    (gap : ∀ r : ℕ, r.Prime → r∣n → r<2100 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607) :
    (Odd (n.factorization q) ∧ q∈[3967,7933,8191,16381,19423,37633] ∧
      ∀ k, k∈([3,5,7]:List ℕ) ∨ q=8191 ∧ k=37 → ¬k∣n.factorization q) ∨
      8∣n.factorization q := by
  obtain ⟨P,start,small,square,descend⟩ := component_state hn rep qlo h5 h19 h223 h607 gap
  obtain ⟨one,two,four⟩ := all_small_kernels qp P small square descend qlo qhi
  have use (V : ℕ) (dv : V ∣ q^n.factorization q+1) : P V :=
    start q V qp qd (by omega) dv
  rcases Nat.even_or_odd (n.factorization q) with even|odd
  · right
    have no2 : n.factorization q%4≠2 := fun eq => two (use _ (odd_factor (k:=2) eq))
    have no4 : n.factorization q%8≠4 := fun eq => four (use _ (odd_factor (k:=4) eq))
    obtain ⟨j,hj⟩ := even
    omega
  · left
    have qm := one (use _ (by simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow q 1))
    refine ⟨odd,qm,?_⟩
    rintro k km ⟨t,ht⟩
    have ratio : Odd t := (Nat.odd_mul.mp (ht ▸ odd)).2
    exact six_odd_prime_factors qm km P small square descend (use _ (by
      simpa only [one_pow,←pow_mul,←ht] using ratio.nat_add_dvd_pow_add_pow (q^k) 1))

private theorem residue223 {x : ℕ} (hit : 223∣x+1) : x%223=222 := by
  have zero := Nat.mod_eq_zero_of_dvd hit
  omega

private theorem no_even_supplier (p e : ℕ) (even : Even e) : ¬ 223∣p^e+1 := by
  intro hit
  obtain ⟨t,ht⟩ := even
  have res := residue223 hit
  have split : p^e=(p^t)^2 := by rw [ht,pow_add,pow_two]
  rw [split,Nat.pow_mod] at res
  have checks : ∀ z < 223, z^2%223≠222 := by decide +kernel
  exact checks _ (Nat.mod_lt _ (by decide)) res

private theorem no_odd_supplier {q f : ℕ}
    (qm : q∈([3967,7933,8191,16381,19423,37633] : List ℕ))
    (excluded : ∀ k, k∈([3,5,7]:List ℕ) ∨ q=8191 ∧ k=37 → ¬k∣f) : ¬223∣q^f+1 := by
  intro hit
  have periods : ∀ z ∈ ([3967,7933,8191,16381,19423,37633] : List ℕ), z^222%223=1 := by decide +kernel
  have residues : ∀ z ∈ ([3967,7933,8191,16381,19423,37633] : List ℕ), ∀ t < 222, z^t%223=222 →
      3∣t ∨ z=8191 ∧ 37∣t := by decide +kernel
  have cyc := periods q qm
  have blocks : (q^222)^(f/222)%223=1 := by rw [Nat.pow_mod,cyc,one_pow]; decide
  have periodic : q^f%223=q^(f%222)%223 := calc
    _ = q^(f%222+222*(f/222))%223 := by rw [Nat.mod_add_div]
    _ = (q^(f%222)*(q^222)^(f/222))%223 := by rw [pow_add,pow_mul]
    _ = _ := by rw [Nat.mul_mod,blocks,Nat.mul_one,Nat.mod_mod]
  have res := residue223 hit
  rw [periodic] at res
  rcases residues q qm _ (Nat.mod_lt _ (by decide)) res with three|⟨base,div⟩
  · exact excluded 3 (Or.inl (by decide)) (by omega)
  · exact excluded 37 (Or.inr ⟨base,rfl⟩) (by omega)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Every odd source of 223 has exponent one and supplies it linearly. -/
theorem linear_223_sources {q n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ r, r.Prime → r≠2 → r^2∣n → r=65537 ∨ r=q)
    (qp : q.Prime) (qd : q∣n) (qlo : 2735≤q) (qhi : q<40422)
    (h5 : 5∣n) (h19 : 19∣n) (h223 : 223∣n) (h607 : 607∣n)
    (gap : ∀ r : ℕ, r.Prime → r∣n → r<2100 →
      r=2 ∨ r=3 ∨ r=5 ∨ r=7 ∨ r=19 ∨ r=31 ∨ r=223 ∨ r=607)
    (fermat : 128∣n.factorization 65537) (pp : p.Prime) (pd : p∣n) (odd : p≠2)
    (hit : 223∣p^n.factorization p+1) : n.factorization p=1 ∧ 223∣p+1 := by
  have neqF : p≠65537 := by
    intro eq
    have v : 223∣65537^n.factorization 65537+1 := by simpa only [eq] using hit
    obtain ⟨j,hj⟩ := fermat
    have even : Even (n.factorization 65537) := by
      rw [hj]
      exact (by decide : Even 128).mul_right _
    exact no_even_supplier 65537 _ even v
  have neqq : p≠q := by
    intro eq
    have v : 223∣q^n.factorization q+1 := by simpa only [eq] using hit
    rcases second_prime_exponent hn rep qp qd qlo qhi h5 h19 h223 h607 gap with
      ⟨_,qm,no⟩|⟨j,hj⟩
    · exact no_odd_supplier qm no v
    · have even : Even (n.factorization q) := by
        rw [hj]
        exact (by decide : Even 8).mul_right _
      exact no_even_supplier q _ even v
  have pos := pp.factorization_pos_of_dvd hn.2.ne' pd
  have simple : n.factorization p=1 := by
    by_contra ne
    have square := (pp.pow_dvd_iff_le_factorization hn.2.ne').mpr (show 2≤n.factorization p by omega)
    exact (rep p pp odd square).elim neqF neqq
  exact ⟨simple,by simpa only [simple,pow_one] using hit⟩

end OMA.PairComponentCheck

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1

/-- The second repeated prime has odd exponent and lies in an explicit list of six bases. -/
def H1 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    (∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D) → Odd (n.factorization q.val) ∧ q.val ∈ ([3967,7933,8191,16381,19423,37633] : List ℕ) ∧ (∀ k, k∈([3,5,7]:List ℕ) ∨ q.val=8191 ∧ k=37 → ¬k∣n.factorization q.val) → padicValNat 2 n ≤ A

/-- The second repeated exponent is divisible by eight. -/
def H2 : Prop :=
  ∀ q : Fin 40422, ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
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
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → padicValNat 2 n % 32 = 16 → 65537 ^ 2 ∣ n →
    2735 ≤ q.val → S = {65537, q.val} → 128 ∣ n.factorization 65537 →
    ¬ 17 ∣ padicValNat 2 n → ¬ 31 ∣ padicValNat 2 n → ¬ 47 ∣ padicValNat 2 n → ¬ 67 ∣ padicValNat 2 n →
    (∀ D : ℕ, D ∣ 2 ^ padicValNat 2 n + 1 → D % 3 = 2 → 65537 ∣ D) → 8 ∣ n.factorization q.val → padicValNat 2 n ≤ A

theorem necessary (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1) : H1 ∧ H2 := by
  constructor
  · intro q
    obtain ⟨A,bound⟩ := h q
    exact ⟨A,fun n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single _ => bound n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single⟩
  · intro q
    obtain ⟨A,bound⟩ := h q
    exact ⟨A,fun n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single _ => bound n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2.H1 := by
  intro odd huge q
  obtain ⟨A,boundA⟩ := odd q
  obtain ⟨B,boundB⟩ := huge q
  refine ⟨max A B,?_⟩
  intro n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single
  have mem : q.val ∈ S := hSeq ▸ (by simp)
  obtain ⟨qp,_,q2⟩ := (hS q.val).mp mem
  have qd : q.val∣n := (show q.val∣q.val^2 by exact dvd_pow_self _ (by decide : 2≠0)).trans q2
  have rep (r : ℕ) (rp : r.Prime) (rn : r≠2) (sq : r^2∣n) : r=65537 ∨ r=q.val := by
    have h := (hS r).mpr ⟨rp,rn,sq⟩
    simpa only [hSeq,Finset.mem_insert,Finset.mem_singleton] using h
  rcases OMA.PairComponentCheck.second_prime_exponent hn rep qp qd hq q.isLt
    h5 h19 h223 h607 hgap with few|eight
  · exact (boundA n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single few).trans (le_max_left _ _)
  · exact (boundB n hn hsq S hS hlow hY h4 h3 h5 h7 h19 hAll h16 h64 h31 hgap h223 h607 h48 hthick hcard h32 h65 hq hSeq h128 no17 no31 no47 no67 single eight).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1
