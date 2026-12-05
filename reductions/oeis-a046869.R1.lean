import OMAStatements.S_oeis_a046869
import Mathlib

/-!
# Good primes in singleton triangular intervals

Write a,b,c for consecutive primes and u=b−a, v=c−b. A mismatch requires
u²>a(v−u) and v≥u+2. The preceding and following gaps then reach across
the boundaries of the triangular interval containing b. We prove that b
is the only prime in that interval and restrict both outstanding cases
to such singleton intervals.

A046869 records Ordowski's conjecture. A006562 also states it as the union
of balanced and strong primes. The bin convention agrees with A065382.
https://oeis.org/A046869 · https://oeis.org/A006562 · https://oeis.org/A065382
-/

namespace OMA.R_oeis_a046869_R1

open OMA.S_oeis_a046869 (p)

/-- The smallest possible positive increase in even gaps, inside a singleton bin. -/
def H1 : Prop :=
  ∀ i j : ℕ, let a := p i; let b := p (i+1); let c := p (i+2)
    let inBin := fun n : ℕ => j*(j+1) < 2*n ∧ 2*n ≤ (j+1)*(j+2)
    inBin b → (∀ n, n.Prime → inBin n → n=b) →
      c-b = (b-a)+2 → (b-a)^2 ≤ 2*a

/-- Larger increases. A violation would also require b−a > 2√a. -/
def H2 : Prop :=
  ∀ i j : ℕ, let a := p i; let b := p (i+1); let c := p (i+2)
    let inBin := fun n : ℕ => j*(j+1) < 2*n ∧ 2*n ≤ (j+1)*(j+2)
    inBin b → (∀ n, n.Prime → inBin n → n=b) →
      (b-a)+4 ≤ c-b → (b-a)^2 ≤ ((c-b)-(b-a))*a

theorem primeMono : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime

theorem primeOdd {i : ℕ} (hi : 0 < i) : (p i)%2=1 := by
  have hm := primeMono hi
  have h0 : p 0=2 := Nat.nth_prime_zero_eq_two
  exact Nat.odd_iff.mp ((Nat.prime_nth_prime i).odd_of_ne_two (by change p i ≠ 2; omega))

theorem arithmetic_implies_geometric {a b c : ℕ} (hab : a < b) (h : a+c ≤ 2*b) :
    a*c < b^2 := by
  have h1 : 0 < (b-a)*(b-a) := Nat.mul_pos (by omega) (by omega)
  have h2 : 0 ≤ a*(2*b-(a+c)) := Nat.zero_le _
  have h3 : a+(b-a)=b := by omega
  have h4 : (a+c)+(2*b-(a+c))=2*b := by omega
  nlinarith only [h1,congrArg (fun x => (b-a)*x) h3,congrArg (fun x => a*x) h4,
    congrArg (fun x => a*x) h3,congrArg (fun x => b*x) h3,h2]

theorem triangular_bin {x : ℕ} (hx : 0 < x) :
    ∃ j : ℕ, j*(j+1) < 2*x ∧ 2*x ≤ (j+1)*(j+2) := by
  let j := Nat.findGreatest (fun n => n*(n+1) < 2*x) (2*x)
  refine ⟨j,Nat.findGreatest_spec (P:=fun n => n*(n+1) < 2*x) (Nat.zero_le _)
    (show 0*(0+1) < 2*x by omega),?_⟩
  by_contra! hh
  have hi : j+1 ≤ 2*x := by nlinarith [Nat.le_mul_self (j+1)]
  have h := Nat.le_findGreatest (P:=fun n => n*(n+1) < 2*x) hi hh
  change j+1 ≤ j at h
  omega

/-- A point flanked by the two large gaps has its whole triangular bin between
its two neighbors. -/
theorem bin_between {a b c u v j : ℕ} (hu : b=a+u) (hv : c=b+v)
    (hb : j*(j+1) < 2*b ∧ 2*b ≤ (j+1)*(j+2))
    (h₁ : 2*a < u^2) (h₂ : 2*b < v^2) :
    2*a ≤ j*(j+1) ∧ (j+1)*(j+2) < 2*c := by
  constructor
  · by_contra! hh
    have hj : j < u := by
      by_contra! hj
      nlinarith [Nat.mul_self_le_mul_self hj]
    nlinarith only [hh,hu,hj,hb.2]
  · have hj : j < v := by
      by_contra! hj
      nlinarith [Nat.mul_self_le_mul_self hj,hb.1]
    nlinarith only [hb.1,hv,hj]

theorem no_mismatch (h1 : H1) (h2 : H2) (i : ℕ)
    (hg : p i*p (i+2) < p (i+1)^2) : p i+p (i+2) ≤ 2*p (i+1) := by
  by_contra! ha
  have hi : 0 < i := by
    by_contra! hz
    have : i=0 := by omega
    subst i
    have h0 : p 0=2 := Nat.nth_prime_zero_eq_two
    have hp1 : p 1=3 := Nat.nth_prime_one_eq_three
    have hp2 : p 2=5 := Nat.nth_prime_two_eq_five
    simp [h0,hp1,hp2] at hg
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le (primeMono (show i < i+1 by omega)).le
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (primeMono (show i+1 < i+2 by omega)).le
  have o₀ := primeOdd hi
  have o₁ := primeOdd (show 0 < i+1 by omega)
  have o₂ := primeOdd (show 0 < i+2 by omega)
  have hd : u+2 ≤ v := by omega
  have he : (v-u)*p i < u^2 := by
    rw [hv,hu] at hg
    have hd' : v=(v-u)+u := by omega
    nlinarith only [hg,congrArg (fun x => x*p i) hd']
  have hlarge : 2*p i < u^2 := by
    have hm := Nat.mul_le_mul_right (p i) (show 2 ≤ v-u by omega)
    omega
  have hnext : 2*p (i+1) < v^2 := by
    nlinarith only [hlarge,hu,Nat.mul_self_le_mul_self hd]
  obtain ⟨j,hl,hh⟩ := triangular_bin (x:=p (i+1)) (Nat.prime_nth_prime _).pos
  obtain ⟨hleft,hright⟩ := bin_between hu hv ⟨hl,hh⟩ hlarge hnext
  have alone (n : ℕ) (hn : n.Prime)
      (hb : j*(j+1) < 2*n ∧ 2*n ≤ (j+1)*(j+2)) : n=p (i+1) := by
    have lo : p i < n := by omega
    have hi' : n < p ((i+1)+1) := by
      change n < p (i+2)
      omega
    have lift : n ≤ p (i+1) := Nat.le_nth_of_lt_nth_succ hi' hn
    by_contra! hne
    have lt' : n < p (i+1) := by omega
    have := Nat.le_nth_of_lt_nth_succ (p:=Nat.Prime) lt' hn
    change n ≤ p i at this
    omega
  have gu : p (i+1)-p i=u := by omega
  have gv : p (i+2)-p (i+1)=v := by omega
  by_cases hsmall : v=u+2
  · have h := h1 i j ⟨hl,hh⟩ alone (by omega)
    rw [gu] at h
    omega
  · have h := h2 i j ⟨hl,hh⟩ alone (by omega)
    rw [gu,gv] at h
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a046869.main := by
  intro h1 h2
  ext q
  constructor
  · rintro ⟨k,hk,hq,hg⟩
    refine ⟨k,hk,hq,?_⟩
    rcases k with _ | i
    · omega
    exact no_mismatch h1 h2 i hg
  · rintro ⟨k,hk,hq,ha⟩
    refine ⟨k,hk,hq,?_⟩
    exact arithmetic_implies_geometric (primeMono (show k-1 < k by omega)) ha

end OMA.R_oeis_a046869_R1
