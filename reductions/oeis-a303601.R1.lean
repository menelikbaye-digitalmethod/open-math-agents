import OMAStatements.S_oeis_a303601
import Mathlib.NumberTheory.SumTwoSquares

namespace OMA.R_oeis_a303601_R1

/-- After the three elementary Bell shifts have failed, choose a shift
with no odd-valuation obstruction up to the fourth root. -/
def H1 : Prop := ∀ n : ℕ, 4 ≤ n →
  (∀ s : ℕ, 2 ≤ s → s ≤ 4 → let M := 4*(n-s)+1
    ∃ p ∈ M.primeFactors, p%4=3 ∧ p^2 ≤ M ∧ ¬ Even (padicValNat p M)) →
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ Nat.bell i + Nat.bell j ≤ n ∧
    let M := 4*(n-(Nat.bell i+Nat.bell j))+1
    ∀ p ∈ M.primeFactors, p%4=3 → p^4 ≤ M → Even (padicValNat p M)

/-- Extend the local sieve from fourth-root primes to square-root primes.
The Bell indices may change during the extension. -/
def H2 : Prop := ∀ n : ℕ, 4 ≤ n →
  (∃ i j : ℕ, 0 < i ∧ 0 < j ∧ Nat.bell i + Nat.bell j ≤ n ∧
    let M := 4*(n-(Nat.bell i+Nat.bell j))+1
    ∀ p ∈ M.primeFactors, p%4=3 → p^4 ≤ M → Even (padicValNat p M)) →
  ∃ i j : ℕ, 0 < i ∧ 0 < j ∧ Nat.bell i + Nat.bell j ≤ n ∧
    let M := 4*(n-(Nat.bell i+Nat.bell j))+1
    ∀ p ∈ M.primeFactors, p%4=3 → p^2 ≤ M → Even (padicValNat p M)

lemma square_mod_four (x : ℕ) : x^2%4=0 ∨ x^2%4=1 := by
  rw [Nat.pow_mod]
  have h := Nat.mod_lt x (by decide : 0<4)
  interval_cases x%4 <;> decide

/-- Above the square root a bad prime would have a smaller cofactor.
The smaller-prime sieve makes that cofactor a sum of two squares,
whereas its residue would have to be 3 modulo 4. -/
lemma sq_pair {M : ℕ} (hm : M%4=1)
    (small : ∀ p ∈ M.primeFactors, p%4=3 → p^2 ≤ M → Even (padicValNat p M)) :
    ∃ x y : ℕ, M=x^2+y^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp modp
  by_cases h : p^2 ≤ M
  · exact small p hp modp h
  exfalso
  obtain ⟨prime,dvd,nz⟩ := Nat.mem_primeFactors.mp hp
  obtain ⟨c,eq⟩ := dvd
  have cp : c < p := by
    by_contra! hc
    exact h (by simpa [eq,pow_two] using Nat.mul_le_mul_left p hc)
  have cn : c ≠ 0 := by intro z; simp [z] at eq; contradiction
  obtain ⟨x,y,e⟩ : ∃ x y : ℕ, c=x^2+y^2 := by
    apply Nat.eq_sq_add_sq_iff.mpr
    intro q hq mq
    have qprime := Nat.prime_of_mem_primeFactors hq
    have qc := Nat.le_of_mem_primeFactors hq
    have qp : q ≠ p := by omega
    have nodiv : ¬ q ∣ p := fun hd => qp ((Nat.prime_dvd_prime_iff_eq qprime prime).mp hd)
    have mem : q ∈ M.primeFactors := qprime.mem_primeFactors
      ((Nat.dvd_of_mem_primeFactors hq).trans ⟨p,by rw [eq,mul_comm]⟩) nz
    have bound : q^2 ≤ M := by rw [eq,pow_two]; exact Nat.mul_le_mul (by omega) qc
    have good := small q mem mq bound
    let _ : Fact q.Prime := ⟨qprime⟩
    simpa only [eq,padicValNat.mul prime.ne_zero cn,padicValNat.eq_zero_of_not_dvd nodiv,zero_add] using good
  rw [eq,Nat.mul_mod,modp,e,Nat.add_mod] at hm
  rcases square_mod_four x with h|h <;> rcases square_mod_four y with t|t <;> simp [h,t] at hm

lemma triangle_pair_ordered {s x y : ℕ} (eq : 4*s+1=x^2+y^2) (le : y ≤ x) :
    ∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2=s := by
  have parity (u : ℕ) : u^2%2=u%2 := by
    rw [Nat.pow_mod]
    have hu := Nat.mod_lt u (by decide : 0<2)
    interval_cases u%2 <;> decide
  have odd : (x%2+y%2)%2=1 := by
    have h := congrArg (fun z : ℕ => z%2) eq
    simpa only [Nat.add_mod (x^2) (y^2),parity,show (4*s+1)%2=1 by omega] using h.symm
  let a := (x+y)/2
  let b := (x-y)/2
  have ha : 2*a+1=x+y := by dsimp [a]; omega
  have hb : 2*b+1=x-y := by dsimp [b]; omega
  have id : (2*a+1)^2+(2*b+1)^2=8*s+2 := by
    rw [ha,hb]
    zify [le] at eq ⊢
    nlinarith
  have ta := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self a)
  have tb := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self b)
  exact ⟨a,b,by nlinarith⟩

lemma triangle_pair {s : ℕ}
    (good : ∀ p ∈ (4*s+1).primeFactors, p%4=3 → p^2 ≤ 4*s+1 → Even (padicValNat p (4*s+1))) :
    ∃ a b : ℕ, a*(a+1)/2 + b*(b+1)/2=s := by
  obtain ⟨x,y,eq⟩ := sq_pair (M:=4*s+1) (by omega) good
  rcases le_total y x with h|h
  · exact triangle_pair_ordered eq h
  · exact triangle_pair_ordered (by simpa only [add_comm (x^2) (y^2)] using eq) h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a303601.main := by
  intro seed extend n hn
  by_cases big : 4 ≤ n
  swap
  · interval_cases n
    · exact ⟨0,0,1,1,by decide,by decide,by simp⟩
    · exact ⟨0,0,1,2,by decide,by decide,by simp⟩
  by_cases blocked : ∀ s : ℕ, 2 ≤ s → s ≤ 4 → let M := 4*(n-s)+1
      ∃ p ∈ M.primeFactors, p%4=3 ∧ p^2 ≤ M ∧ ¬ Even (padicValNat p M)
  · obtain ⟨i,j,hi,hj,hs,hg⟩ := extend n big (seed n big blocked)
    obtain ⟨a,b,h⟩ := triangle_pair hg
    exact ⟨a,b,i,j,hi,hj,by omega⟩
  · push Not at blocked
    obtain ⟨s,hs,hs',hg⟩ := blocked
    obtain ⟨a,b,h⟩ := triangle_pair (s:=n-s) (by
      intro p hpm hp hsq
      by_contra he
      exact hg ⟨p,hpm,hp,hsq,he⟩)
    interval_cases s
    · exact ⟨a,b,1,1,by decide,by decide,by simp; omega⟩
    · exact ⟨a,b,1,2,by decide,by decide,by simp; omega⟩
    · exact ⟨a,b,2,2,by decide,by decide,by simp; omega⟩

end OMA.R_oeis_a303601_R1
