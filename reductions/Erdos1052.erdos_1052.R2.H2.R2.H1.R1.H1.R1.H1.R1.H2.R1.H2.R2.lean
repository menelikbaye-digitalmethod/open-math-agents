import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1

/-!
At odd depth s, each nontrivial squarefree divisor d of M = 2^s-1
contributes its own prime 3 modulo 8 in the factor Phi_(2d)(2) of F+1.
This gives H1 without any perfect-number assumptions: by Mobius inversion
the factor is 3 modulo 8, its primes are 1 or 3 modulo 8, and their
orders for -2 are exactly d. Indeed a prime dividing M has odd order
for 2, so cannot divide 2^M+1. This eliminates exceptional primes
dividing the cyclotomic index and makes different layers disjoint.

The proof below converts these primes into an exponential bound on the
number of squarefree divisors. Primes outside S divide the single seed
shift and the core. Primes inside S charge separate successor factors.
The balance bounds their combined product even when a core prime occurs
among both kinds of charges. H2 is the open, restricted case.

The single-prime arguments paid_outside_support, prime_two_mod_three,
next_core_prime and prime_level are from KevinBigham's parent reduction
#62988. The product argument extends the prime-index budget in
Pixelstorm44's pending reduction #74008 to include out-of-support primes.
-/

-- Reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R1.H1.R1.H2.R1.H2
-- Credit: @travelingkitty

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2

open OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1



private lemma paid_outside_support {a c u q x : ℕ} {S : Finset ℕ}
    (primes : ∀ s ∈ S, s.Prime) (hx : x ∈ S)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^a*c))*(∏ s ∈ S, s))
    (prime : q.Prime) (q2 : q ≠ 2) (outside : q ∉ S) (div : q ∣ 1+x) : q ∣ c := by
  have rhs := (div.trans (Finset.dvd_prod_of_mem (fun s : ℕ => 1+s) hx)).mul_left u
  rw [bal] at rhs
  have notTwo : ¬q ∣ 2 := fun h => q2 ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp h)
  have notS : ¬q ∣ ∏ s ∈ S, s := by
    intro h
    obtain ⟨s,hs,hd⟩ := (prime.prime.dvd_finsetProd_iff id).mp h
    exact outside (((Nat.prime_dvd_prime_iff_eq prime (primes s hs)).mp hd).symm ▸ hs)
  exact (prime.dvd_mul.mp ((prime.dvd_mul.mp ((prime.dvd_mul.mp rhs).resolve_right notS)).resolve_left notTwo)).resolve_left
    (fun h => notTwo (prime.dvd_of_dvd_pow h))

private lemma prime_two_mod_three {n : ℕ} (hn : n % 3 = 2) :
    ∃ q, q.Prime ∧ q ∣ n ∧ q % 3 = 2 := by
  induction n using Nat.recOnMul with
  | zero => omega
  | one => omega
  | prime p hp => exact ⟨p,hp,dvd_refl p,hn⟩
  | mul x y ihx ihy =>
    by_cases hx : x % 3 = 2
    · obtain ⟨q,hq,hd,hm⟩ := ihx hx
      exact ⟨q,hq,dvd_mul_of_dvd_left hd _,hm⟩
    · have hy : y % 3 = 2 := by
        rw [Nat.mul_mod] at hn
        rcases (show x%3=0 ∨ x%3=1 by omega) with h | h
        · simp [h] at hn
        · simpa [h] using hn
      obtain ⟨q,hq,hd,hm⟩ := ihy hy
      exact ⟨q,hq,dvd_mul_of_dvd_right hd _,hm⟩

private lemma next_core_prime {a k c u p : ℕ} {S : Finset ℕ}
    (ha : 5 ≤ a) (primes : ∀ s ∈ S, s.Prime)
    (onlySeed : ∀ s ∈ S.erase (2^a+1), ¬3 ∣ 1+s)
    (bal : u * (∏ s ∈ S, (1+s)) = (2*(2^k*c))*(∏ s ∈ S, s))
    (hp : p.Prime) (p3 : p≠3) (mod8 : p%8=3) (div : p ∣ 1+(2^a+1)) (inside : p ∈ S) :
    ∃ q, q.Prime ∧ q∣c ∧ q≠2 ∧ q%3=2 ∧ q∣1+p := by
  have p2 : p≠2 := by omega
  have pMod : p%3 ≠ 0 := by
    intro zero
    exact p3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp
      (Nat.dvd_of_mod_eq_zero zero)).symm
  have pSmall : p < 2^a+1 := by
    have six : 2 ∣ 2^a := dvd_pow_self 2 (by omega)
    have pdbl := (Nat.coprime_two_left.mpr (hp.odd_of_ne_two p2)).mul_dvd_of_dvd_of_dvd
      (show 2 ∣ 1+(2^a+1) by omega) div
    have hle := Nat.le_of_dvd (by positivity) pdbl
    have big := Nat.pow_le_pow_right (by decide : 0<2) ha
    omega
  have no3 := onlySeed p (Finset.mem_erase.mpr ⟨pSmall.ne,inside⟩)
  have mod3 : p%3=1 := by omega
  let m := (1+p)/4
  have form : 1+p=4*m := by dsimp [m]; omega
  have m2 : m%3=2 := by omega
  obtain ⟨q,hq,hqd,qres⟩ := prime_two_mod_three m2
  have q2 : q≠2 := by rintro rfl; omega
  have qle := Nat.le_of_dvd (show 0 < m by omega) hqd
  have qs : q < 2^a+1 := by omega
  have qout : q ∉ S := fun hin => (onlySeed q (Finset.mem_erase.mpr ⟨qs.ne,hin⟩)) (by omega)
  have dq : q ∣ 1+p := hqd.trans ⟨4,by omega⟩
  exact ⟨q,hq,paid_outside_support primes inside bal hq q2 qout dq,q2,qres,dq⟩

private theorem prime_level {a c : ℕ} {S : Finset ℕ}
    (ha : 0<a) (hc : Odd c) (hS : ∀ p ∈ S, p.Prime)
    (bal : (∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p)) *
      (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S,p))
    (prime : (2^(2^padicValNat 2 a)+1).Prime) (big : c < 2^(2^padicValNat 2 a)+1)
    (depth : 2 < padicValNat 2 a) :
    2^(2^padicValNat 2 a)+1 ∈ S ∧ 5≤2^padicValNat 2 a ∧
      0 < ∏ p ∈ (2^a*c).primeFactors, (1+p^(2^a*c).factorization p) := by
  refine ⟨OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1.seed_prime_mem ha hc hS bal prime (fun d => big.not_ge (Nat.le_of_dvd hc.pos d))
    (OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1.base_seed_dvd ha),?_,Finset.prod_pos (fun _ _ => by positivity)⟩
  have := Nat.pow_le_pow_right (by decide : 0<2) (show 3 ≤ padicValNat 2 a by omega)
  omega


private theorem mixed_budget {c a u E : ℕ} {S P : Finset ℕ}
    (hc : Odd c) (nc : ¬3 ∣ c) (hu : 0 < u) (large : 5 ≤ E)
    (seed : 2^E+1 ∈ S) (outside : ∀ p ∈ S, p.Prime ∧ ¬p ∣ 2^a*c)
    (balance : u * (∏ p ∈ S, (1+p)) = (2*(2^a*c))*(∏ p ∈ S, p))
    (marked : ∀ p ∈ P, p.Prime ∧ p ≠ 3 ∧ p%8=3 ∧ p ∣ 1+(2^E+1)) :
    5^P.card ≤ c := by
  classical
  let F := 2^E+1
  have shiftPos : 0 < 1 + F := by positivity
  let I := P.filter (fun p => p ∈ S)
  let O := P \ I
  have primes := fun p h => (outside p h).1
  have onlySeed := (core_free large hc.pos hu primes seed nc balance).2.2.2
  have inner : I ⊆ S := fun p h => (Finset.mem_filter.mp h).2
  have iP : I ⊆ P := Finset.filter_subset _ _
  have fresh : F ∉ I := by
    intro h
    have hdiv : F ∣ 1+F := (marked F (iP h)).2.2.2
    have hnot := (primes F seed).not_dvd_one
    exact hnot ((Nat.dvd_add_left (dvd_refl F)).mp hdiv)
  have innerPrice (p : ℕ) (h : p ∈ I) : 5 ≤ (1+p).gcd c := by
    obtain ⟨hp,ne,res,hd⟩ := marked p (iP h)
    obtain ⟨q,hq,hqc,qne,qr,hqp⟩ :=
      next_core_prime large primes onlySeed balance hp ne res hd (inner h)
    have hqle := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left c (by omega : 0 < 1+p))
      (Nat.dvd_gcd hqp hqc)
    have := hq.two_le
    omega
  have outerSubset : O ⊆ ((1+F).gcd c).primeFactors := by
    intro p h
    obtain ⟨hp,hi⟩ := Finset.mem_sdiff.mp h
    obtain ⟨prime,_,res,hd⟩ := marked p hp
    have notS : p ∉ S := fun hs => hi (Finset.mem_filter.mpr ⟨hp,hs⟩)
    have paid := paid_outside_support primes seed balance prime (by omega) notS hd
    exact Nat.mem_primeFactors.mpr ⟨prime,Nat.dvd_gcd hd paid,
      (Nat.gcd_pos_of_pos_left c shiftPos).ne'⟩
  have outerPrice : 5^O.card ≤ (1+F).gcd c := by
    have hdiv := (Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) outerSubset).trans
      (Nat.prod_primeFactors_dvd ((1+F).gcd c))
    calc
      5^O.card = ∏ _ ∈ O, 5 := by simp
      _ ≤ ∏ p ∈ O, p := by
        apply Finset.prod_le_prod'
        intro p hp
        obtain ⟨_,ne,res,_⟩ := marked p (Finset.mem_sdiff.mp hp).1
        omega
      _ ≤ (1+F).gcd c := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left c shiftPos) hdiv
  let J := insert F I
  let g := ∏ p ∈ J, (1+p).gcd c
  have together : J ⊆ S := Finset.insert_subset seed inner
  have shift : g ∣ ∏ p ∈ S,(1+p) :=
    (Finset.prod_dvd_prod_of_dvd _ _ (fun p _ => Nat.gcd_dvd_left (1+p) c)).trans
      (Finset.prod_dvd_prod_of_subset _ _ _ together)
  have cop : c.Coprime (2*2^a*∏ p ∈ S,p) := by
    have two := Nat.coprime_two_right.mpr hc
    apply (two.mul_right (two.pow_right a)).mul_right
    apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    exact ((outside p hp).1.coprime_iff_not_dvd.mpr
      (fun h => (outside p hp).2 (dvd_mul_of_dvd_right h _))).symm
  have copG : g.Coprime (2*2^a*∏ p ∈ S,p) := by
    apply Nat.coprime_prod_left_iff.mpr
    exact fun p _ => cop.coprime_dvd_left (Nat.gcd_dvd_right (1+p) c)
  have allPaid : g ∣ c := by
    apply copG.dvd_of_dvd_mul_left
    have h := shift.mul_left u
    rw [balance] at h
    simpa only [mul_assoc,mul_comm,mul_left_comm] using h
  have card : O.card + I.card = P.card := by
    dsimp [O]
    rw [Finset.card_sdiff_of_subset iP]
    exact Nat.sub_add_cancel (Finset.card_le_card iP)
  calc
    5^P.card = 5^O.card * 5^I.card := by rw [← card, pow_add]
    _ ≤ (1+F).gcd c * (∏ p ∈ I,(1+p).gcd c) := by
      apply Nat.mul_le_mul outerPrice
      calc
        5^I.card = ∏ _ ∈ I, 5 := by simp
        _ ≤ ∏ p ∈ I, (1+p).gcd c := Finset.prod_le_prod' innerPrice
    _ = g := by simp [g, J, Finset.prod_insert, fresh]
    _ ≤ c := Nat.le_of_dvd hc.pos allPaid

/-- Disjoint squarefree-index layers in the odd part of the Fermat shift. -/
def H1 : Prop :=
  ∀ s : ℕ, 2 < s → Odd s →
    ∃ P : Finset ℕ, 2 ^ ((2 : ℕ) ^ s - 1).primeFactors.card - 1 ≤ P.card ∧
      ∀ p ∈ P, p.Prime ∧ p ≠ 3 ∧ p % 8 = 3 ∧ p ∣ 1 + (2 ^ (2 ^ s) + 1)

/-- The fixed-core question restricted by its squarefree-divisor budget. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ¬3 ∣ c → (∃ q ∈ c.primeFactors, q % 6 = 5) →
    ∃ K T : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      let F := 2 ^ (2 ^ padicValNat 2 a) + 1
      5 ≤ a → 4 ≤ S.card → K < S.card → T < padicValNat 2 a →
      S ⊆ Finset.Icc 3 u → (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * (∏ q ∈ S, q) →
      F.Prime → c < F →
      (∀ q k : ℕ, q.Prime → q ≠ 2 → 2 ≤ k → q ^ k ∣ F + 1 → q ^ k ∣ c) →
      Odd (padicValNat 2 a) →
      (∀ ℓ : ℕ, ℓ.Prime → ℓ % 6 = 5 → ℓ ∣ 2 ^ padicValNat 2 a - 1 →
        ∃ q ∈ c.primeFactors, q % 3 = 2 ∧ orderOf (-2 : ZMod q) = ℓ) →
      (∀ r : ℕ, r.Prime → c = r^2 → (2 ^ padicValNat 2 a - 1).Prime) →
      5 ^ (2 ^ ((2 : ℕ) ^ padicValNat 2 a - 1).primeFactors.card - 1) ≤ c →
      a = 2 ^ padicValNat 2 a

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro layers restricted c oddC powerful nc residue
  obtain ⟨K,T,finish⟩ := restricted c oddC powerful nc residue
  refine ⟨K,max T 2,?_⟩
  intro a S b u F ha size enough depth sub outs bal prime big powers odd filt square
  have high : 2 < padicValNat 2 a := by omega
  obtain ⟨fm,large,uz⟩ := prime_level (by omega) oddC (fun p h => (outs p h).1)
    bal prime big high
  obtain ⟨P,hcard,hP⟩ := layers _ high odd
  have cap := mixed_budget oddC nc uz large fm outs bal hP
  exact finish a S ha size enough (by omega) sub outs bal prime big powers odd filt square
    ((Nat.pow_le_pow_right (by decide : 0<5) hcard).trans cap)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R1_H1_R1_H2_R1_H2_R2
