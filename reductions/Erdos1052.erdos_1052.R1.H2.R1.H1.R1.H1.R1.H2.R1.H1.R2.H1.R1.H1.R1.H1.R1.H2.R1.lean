import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.Factorial.Basic

-- Credit: @MacChan1203

/-!
Let r be a prime divisor of the normalized binary source with r = 19 modulo 24.
Its odd successor part U = (r+1)/4 has no repeated prime factor. Separate its
prime divisors according to whether their own successors contribute a factor
of three to the unitary divisor sum. The two remaining estimates concern
the sizes of these primes. Both estimates are open.

The contraction alternatives are eliminated in the bridge: the last removed
prime p would satisfy p+1 = 4*S, while S = 1 modulo 3. This forces p=3 and
S=1, contradicting the existence of the root r. Thus the prime-index order
information applies to every root. The parent reduction is due to @VestigeClub.
The unitary product identity is imported from @adammcarter's earlier reduction.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (prod_eq_two_mul)


/-- A composite normalized source all of whose prime factors are one modulo
three cannot be preceded by a prime-valued normalized source. -/
lemma pure_source_uncontracted {n a m b S r : ℕ}
    (source : 3*S = 2^b+1) (pure : ∀ q : ℕ, q.Prime → q ∣ S → q%3=1)
    (rp : r.Prime) (rs : r ∣ S)
    (chain : (m=n ∧ b=a) ∨ (∃ p : ℕ, p.Prime ∧ 3*p=2^a+1 ∧ m=n/(4*p) ∧ b+2=a) ∨
      (∃ p t : ℕ, p.Prime ∧ 3*p=2^a+1 ∧ t.Prime ∧ 3*t=2^(a-2)+1 ∧ m=n/(4*p)/(4*t) ∧ b+4=a)) :
    m=n ∧ b=a := by
  have product_one (L : List ℕ) (ok : ∀ q ∈ L, q % 3 = 1) : L.prod % 3 = 1 := by
    induction L with
    | nil => decide
    | cons q L ih =>
      rw [List.prod_cons, Nat.mul_mod, ok q (by simp), ih (fun x h => ok x (by simp [h]))]
  have res := product_one S.primeFactorsList (fun q hq =>
    pure q (Nat.prime_of_mem_primeFactorsList hq) (Nat.dvd_of_mem_primeFactorsList hq))
  have nonzero : S ≠ 0 := by
    intro h
    simp [h] at source
  rw [Nat.prod_primeFactorsList nonzero] at res
  have impossible (p : ℕ) (pp : p.Prime) (prior : 3*p=2^(b+2)+1) : False := by
    rw [pow_add] at prior
    have four : (2 : ℕ)^2 = 4 := by decide
    rw [four] at prior
    have hd : 3 ∣ p := by omega
    have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp hd
    have one : S = 1 := by omega
    exact rp.not_dvd_one (one ▸ rs)
  rcases chain with h|⟨p,pp,ps,_,he⟩|⟨p,t,_,_,tp,ts,_,he⟩
  · exact h
  · exact False.elim (impossible p pp (he.symm ▸ ps))
  · have e : a-2 = b+2 := by omega
    exact False.elim (impossible t tp (e ▸ ts))

lemma ordinary_prime_exponent {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (un : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 3)
    (pp : p.Prime) (p2 : p ≠ 2) (p3 : p ≠ 3) (pd : p ∣ n) :
    n.factorization p = 1 := by
  have h := pp.factorization_pos_of_dvd hn.2.ne' pd
  by_contra ne
  exact p3 ((un p).1 ⟨pp,p2,(pp.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩)

lemma ordinary_prime_unique_source {n r t w : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (un : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ n ↔ q = 3)
    (wr : w.Prime) (w2 : w≠2) (w3 : w≠3)
    (hr : r ∈ n.primeFactors) (ht : t ∈ n.primeFactors)
    (wrd : w ∣ 1+r^n.factorization r) (wtd : w ∣ 1+t^n.factorization t) : r=t := by
  by_contra ne
  have sub : ({r,t} : Finset ℕ) ⊆ n.primeFactors  := by
    intro x hx
    rcases Finset.mem_insert.mp hx with h | h
    · simpa only [h] using hr
    · simpa only [Finset.mem_singleton.mp h] using ht
  have part := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair ne,prod_eq_two_mul hn] at part
  have d : w^2 ∣ 2*n := by simpa [pow_two] using (mul_dvd_mul wrd wtd).trans part
  have wc := (Nat.coprime_primes wr Nat.prime_two).2 w2
  exact w3 ((un w).1 ⟨wr,w2,(wc.pow_left 2).dvd_of_dvd_mul_left d⟩)


lemma child_prime_separation {n b S r q : ℕ} (pf : Erdos1052.IsUnitaryPerfect n)
    (profile : ∀ x : ℕ, x.Prime ∧ x≠2 ∧ x^2∣n ↔ x=3)
    (bin : b=padicValNat 2 n) (bp : 0<b) (seed : 3*S=2^b+1)
    (pr : r.Prime) (res : r%24=19) (rd : r∣n)
    (qp : q.Prime) (qd : q∣(r+1)/4) :
    ¬q∣S ∧ q∣n ∧ q+1∣2*n := by
  have nz := pf.2.ne'
  have twoF : n.factorization 2 = b := (Nat.factorization_def n Nat.prime_two).trans bin.symm
  have twoM : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,
    Nat.dvd_of_factorization_pos (show n.factorization 2≠0 by omega),nz⟩
  have rM := Nat.mem_primeFactors.mpr ⟨pr,rd,nz⟩
  have rF := ordinary_prime_exponent pf profile pr (by omega) (by omega) rd
  have q2 : q≠2 := by rintro rfl; omega
  have q3 : q≠3 := by rintro rfl; omega
  have qr : q ∣ 1+r^n.factorization r := by
    have h : (r+1)/4 ∣ r+1 := ⟨4, by omega⟩
    simpa only [rF,pow_one,add_comm 1] using qd.trans h
  have away : ¬q∣S := by
    intro qs
    have ds : q∣1+2^n.factorization 2 := by
      rw [twoF,add_comm 1,←seed]
      exact qs.mul_left 3
    have h := ordinary_prime_unique_source pf profile qp q2 q3 twoM rM ds qr
    omega
  have part := Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) rM
  rw [prod_eq_two_mul pf] at part
  have qn := ((Nat.coprime_primes qp Nat.prime_two).2 q2).dvd_of_dvd_mul_left (qr.trans part)
  have qM := Nat.mem_primeFactors.mpr ⟨qp,qn,nz⟩
  have qF := ordinary_prime_exponent pf profile qp q2 q3 qn
  have qp1 := Finset.dvd_prod_of_mem (fun x => 1+x^n.factorization x) qM
  rw [prod_eq_two_mul pf,qF,pow_one,add_comm 1] at qp1
  exact ⟨away,qn,qp1⟩

lemma child_core_squarefree {m r : ℕ} (perf : Erdos1052.IsUnitaryPerfect m)
    (profile : ∀ q : ℕ, q.Prime ∧ q ≠ 2 ∧ q^2 ∣ m ↔ q=3)
    (pr : r.Prime) (res : r%24=19) (div : r∣m) :
    Squarefree ((r+1)/4) ∧ (r+1)/4 ∣ m := by
  have nz := perf.2.ne'
  have pos := pr.factorization_pos_of_dvd nz div
  have one : m.factorization r = 1 := by
    by_contra h
    have sq := (pr.pow_dvd_iff_le_factorization nz).mpr (show 2 ≤ m.factorization r by omega)
    have eq := (profile r).mp ⟨pr, by omega, sq⟩
    omega
  have successor : r+1 ∣ 2*m := by
    rw [←prod_eq_two_mul perf]
    have d := Finset.dvd_prod_of_mem (fun p => 1+p^m.factorization p)
      (Nat.mem_primeFactors.mpr ⟨pr,div,nz⟩)
    simpa only [one,pow_one,add_comm 1] using d
  have core : (r+1)/4 ∣ r+1 := ⟨4, by omega⟩
  have cop : ((r+1)/4).Coprime 2 := by
    apply Nat.Coprime.symm
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  have cm := cop.dvd_of_dvd_mul_left (core.trans successor)
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_, cm⟩
  intro q pq sq
  have d : q ∣ (r+1)/4 := (dvd_mul_right q q).trans sq
  have q2 : q≠2 := by rintro rfl; omega
  have q3 : q≠3 := by rintro rfl; omega
  exact q3 ((profile q).mp ⟨pq, q2, by simpa only [pow_two] using sq.trans cm⟩)

lemma squarefree_dvd_factorial_bound {u C : ℕ} (sf : Squarefree u)
    (small : ∀ q : ℕ, q.Prime → q∣u → q≤C) : u ∣ C.factorial := by
  apply (Nat.factorization_le_iff_dvd sf.ne_zero (Nat.factorial_pos C).ne').mp
  intro q
  by_cases qp : q.Prime
  · by_cases d : q ∣ u
    · have e := Nat.factorization_eq_one_of_squarefree sf qp d
      rw [e]
      exact (qp.dvd_iff_one_le_factorization (Nat.factorial_pos C).ne').mp
        (Nat.dvd_factorial qp.pos (small q qp d))
    · rw [Nat.factorization_eq_zero_of_not_dvd d]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_prime u qp]
    exact Nat.zero_le _

lemma bounded_children_bound_index {b r C : ℕ} (res : r%24=19) (order : 2*b ∣ r-1)
    (sf : Squarefree ((r+1)/4)) (small : ∀ q : ℕ, q.Prime → q∣(r+1)/4 → q≤C) :
    b ≤ 2*C.factorial := by
  have c := Nat.le_of_dvd (Nat.factorial_pos C) (squarefree_dvd_factorial_bound sf small)
  have d := Nat.le_of_dvd (show 0<r-1 by omega) order
  omega

/-- Prime children whose successors are not divisible by three. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000^6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3*S = 2^a+1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬t*t ∣ S ∧ 2*a ∣ t-1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s*t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r+1)/4) → q.Prime → q ∣ (r+1)/4 →
    ¬q ∣ S → q ∣ n → q+1 ∣ 2*n → q % 3 = 1 → q ≤ C

/-- Prime children whose successors are divisible by three. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000^6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3*S = 2^a+1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬t*t ∣ S ∧ 2*a ∣ t-1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s*t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r+1)/4) → q.Prime → q ∣ (r+1)/4 →
    ¬q ∣ S → q ∣ n → q+1 ∣ 2*n → q % 3 = 2 → q ≤ C

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C₁, bound₁⟩ ⟨C₂, bound₂⟩
  refine ⟨2 * (max C₁ C₂).factorial, ?_⟩
  intro n a m b S r w index prime large perfect profile three five
    _ _ _ _ _ source _ chain orders pure root rootDiv rootRes _ _ _ rootIn _
  obtain ⟨rfl, rfl⟩ := pure_source_uncontracted source pure root rootDiv chain
  obtain ⟨allRoots, pair⟩ := orders prime
  obtain ⟨core, _⟩ := child_core_squarefree perfect profile root rootRes rootIn
  apply bounded_children_bound_index rootRes (allRoots r root rootDiv).2.2 core
  intro q qp qd
  obtain ⟨away, qn, succ⟩ := child_prime_separation perfect profile index prime.pos
    source root rootRes rootIn qp qd
  have residues : q % 3 = 1 ∨ q % 3 = 2 := by
    have q3 : q ≠ 3 := by rintro rfl; omega
    have nd : ¬3 ∣ q := fun h => q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three qp).mp h).symm
    omega
  rcases residues with h | h
  · exact (bound₁ _ _ _ _ _ index prime large perfect profile three five source pure
      allRoots pair root rootDiv rootRes core qp qd away qn succ h).trans (le_max_left _ _)
  · exact (bound₂ _ _ _ _ _ index prime large perfect profile three five source pure
      allRoots pair root rootDiv rootRes core qp qd away qn succ h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1
