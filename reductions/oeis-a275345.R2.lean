import OMAStatements.S_oeis_a275345

/-!
# Testing spectral equality along common fresh-prime extensions

For Granvik's divisor matrices, multiplying a size by a new prime adds one
singleton exponent to its signature. The first step asks for preservation of
spectral equality under one such extension. The second asks whether the radii
of two families agree at every extension height exactly when the two initial
signatures agree. The latter can be approached by asymptotically separating
the factor-count polynomials along these extensions.

The registered statement is due to @rgoldman73-dev. The divisor-block approach
in PR #174443 instead splits the converse by the total number of prime factors.
-/

namespace OMA.R_oeis_a275345_R2
open OMA.S_oeis_a275345

/-- Multiplying both sizes by the same fresh prime preserves equality of their spectral radii. -/
def H1 : Prop :=
  ∀ m n : ℕ, 0 < m → 0 < n → b m = b n →
    ∀ p : ℕ, p.Prime → ¬p ∣ m → ¬p ∣ n → b (p*m) = b (p*n)

/-- If each family adds exactly k singleton exponents at height k, agreement at
every height is equivalent to equality of the initial prime signatures. -/
def H2 : Prop :=
  ∀ (a b : ℕ) (m n : ℕ → ℕ), 0 < a → 0 < b →
    (∀ k, 0 < m k) → (∀ k, 0 < n k) →
    (∀ k, signature (m k) = signature a + Multiset.replicate k 1) →
    (∀ k, signature (n k) = signature b + Multiset.replicate k 1) →
    ((∀ k, OMA.S_oeis_a275345.b (m k) = OMA.S_oeis_a275345.b (n k)) ↔ signature a = signature b)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a275345.main := by
  intro stable identify a c ha hc
  classical
  have append_prime {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (fresh : ¬p ∣ m) :
      signature (p*m) = 1 ::ₘ signature m := by
    have hnot : p ∉ m.primeFactors := fun h => fresh (Nat.dvd_of_mem_primeFactors h)
    have primes : (p*m).primeFactors = insert p m.primeFactors := by
      rw [Nat.primeFactors_mul hp.ne_zero hm.ne', hp.primeFactors, Finset.singleton_union]
    have head : (p*m).factorization p = 1 := by
      rw [Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply, hp.factorization_self,
        Nat.factorization_eq_zero_of_not_dvd fresh, add_zero]
    have tail (q : ℕ) (hq : q ∈ m.primeFactors) : (p*m).factorization q = m.factorization q := by
      have hnq : p ≠ q := fun h => hnot (h ▸ hq)
      rw [Nat.factorization_mul hp.ne_zero hm.ne', Finsupp.add_apply, hp.factorization,
        Finsupp.single_eq_of_ne hnq.symm, zero_add]
    rw [signature, primes, Finset.insert_val_of_notMem hnot, Multiset.map_cons, head]
    congr 1
    exact Multiset.map_congr rfl tail
  have extend (k : ℕ) : ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      signature m = signature a + Multiset.replicate k 1 ∧
      signature n = signature c + Multiset.replicate k 1 ∧
      (k = 0 → m = a ∧ n = c) ∧ (b a = b c → b m = b n) := by
    induction k with
    | zero => exact ⟨a,c,ha,hc,by simp,by simp,fun _ => ⟨rfl,rfl⟩,id⟩
    | succ k ih =>
      obtain ⟨m,n,hm,hn,sm,sn,_,same⟩ := ih
      obtain ⟨p,large,prime⟩ := Nat.exists_infinite_primes (m+n+1)
      have fm : ¬p ∣ m := fun dvd => (by have := Nat.le_of_dvd hm dvd; omega)
      have fn : ¬p ∣ n := fun dvd => (by have := Nat.le_of_dvd hn dvd; omega)
      refine ⟨p*m,p*n,Nat.mul_pos prime.pos hm,Nat.mul_pos prime.pos hn,?_,?_,by omega,?_⟩
      · rw [append_prime hm prime fm,sm,Multiset.replicate_succ,Multiset.add_cons]
      · rw [append_prime hn prime fn,sn,Multiset.replicate_succ,Multiset.add_cons]
      · exact fun e => stable m n hm hn (same e) p prime fm fn
  choose m n hm hn sm sn base preserve using extend
  have test := identify a c m n ha hc hm hn sm sn
  constructor
  · exact fun eq => test.mp (fun k => preserve k eq)
  · intro sig
    have eq := test.mpr sig 0
    simpa only [(base 0 rfl).1,(base 0 rfl).2] using eq

end OMA.R_oeis_a275345_R2
