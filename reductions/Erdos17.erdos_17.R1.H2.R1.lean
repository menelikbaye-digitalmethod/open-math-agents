import OMAReductions.R_Erdos17_erdos_17_R1

/-!
# Short prime-pair witnesses and the terminal interval at a prime

For a represented even difference `n`, a lower prime at most `sqrt n` gives
a witness below every endpoint `p ≥ n + sqrt n`. In the remaining interval,
a prime deficit `t = p - n` is its own witness. This leaves a finite test
on odd composite deficits for each candidate prime endpoint.

Reference for cluster primes: C. Elsholtz, On cluster primes,
Acta Arithmetica 109 (2003), 281–284, doi:10.4064/aa109-3-6.
-/
namespace OMA.R_Erdos17_erdos_17_R1_H2_R1

/-- For sufficiently large represented even differences, the lower prime
in some representation is at most the square root of the difference. -/
def H1 : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, Even n → (∃ r : ℕ, r.Prime ∧ (n+r).Prime) →
    ∃ r : ℕ, r.Prime ∧ (n+r).Prime ∧ r ≤ n.sqrt

/-- At arbitrarily large primes every odd composite deficit in the terminal
interval can be shifted to a smaller prime while keeping the upper endpoint prime. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p ≥ B, p.Prime ∧ ∀ t : ℕ, 9 ≤ t → Odd t → ¬t.Prime →
    t < (p-t).sqrt → ∃ r ≤ t, r.Prime ∧ (p-(t-r)).Prime

/-- Every ordinary cluster prime passes the terminal test. -/
theorem terminal_check_of_cluster {p t : ℕ} (hp : Erdos17.IsClusterPrime p)
    (h9 : 9 ≤ t) (hodd : Odd t) (hnear : t < (p-t).sqrt) :
    ∃ r ≤ t, r.Prime ∧ (p-(t-r)).Prime := by
  have hlt : t < p-t := hnear.trans_le (Nat.sqrt_le_self _)
  obtain ⟨i,hi⟩ := hp.1.odd_of_ne_two (by omega)
  obtain ⟨j,hj⟩ := hodd
  have he : Even (p-t) := ⟨i-j,by omega⟩
  obtain ⟨q,r,hq,hr,hqp,_,hdiff⟩ := hp.2 he (by omega)
  exact ⟨r,by omega,hr,(show q=p-(t-r) by omega) ▸ hq⟩

/-- Choose the last term that is at least three below the endpoint. Starting
the search beyond an arbitrary cutoff absorbs the exceptions in H1. -/
private theorem crossing {a : ℕ → ℕ} (ha : StrictMono a) {p N : ℕ}
    (h : a N+3 ≤ p) :
    ∃ k, N ≤ a k ∧ a k+3 ≤ p ∧ p < a (k+1)+3 := by
  classical
  have ex : ∃ j, p < a j+3 := ⟨p, by have hp : p ≤ a p := ha.id_le _; omega⟩
  have upper := Nat.find_spec ex
  have beyond : N < Nat.find ex := by
    by_contra! bad
    have := ha.monotone bad
    omega
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  have lower := Nat.find_min ex (show k < Nat.find ex by omega)
  have index : N ≤ k := by omega
  exact ⟨k,index.trans (ha.id_le k),by omega,by simpa only [hk] using upper⟩

theorem main : H1 → H2 → OMA.R_Erdos17_erdos_17_R1.H2 := by
  rintro ⟨N,short⟩ near a ha he hw
  obtain ⟨p,hpN,hp,test⟩ := near (a N+3)
  obtain ⟨k,hN,lo,hi⟩ := crossing ha hpN
  obtain ⟨s,hs,hq,_,_⟩ := hw k
  obtain ⟨r,hr,hu,small⟩ := short _ hN (he k) ⟨s,hs,hq⟩
  by_cases enough : (a k).sqrt ≤ p-a k
  · exact ⟨k,r,hr,hu,by omega⟩
  let t := p-a k
  have eq : a k+t=p := by dsimp [t]; omega
  by_cases ht : t.Prime
  · exact ⟨k,t,ht,eq.symm ▸ hp,by omega⟩
  have odd : Odd t := by
    obtain ⟨i,h⟩ := he k
    obtain ⟨j,hj⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨t/2,by omega⟩
  have nine : 9 ≤ t := by
    obtain ⟨j,hj⟩ := odd
    by_contra! small
    have cases : t=3 ∨ t=5 ∨ t=7 := by omega
    rcases cases with e | e | e <;> rw [e] at ht <;> norm_num at ht
  have back : p-t=a k := by omega
  obtain ⟨v,le,hv,hprime⟩ := test t nine odd ht (by rw [back]; exact lt_of_not_ge enough)
  have endpt : p-(t-v)=a k+v := by omega
  exact ⟨k,v,hv,endpt ▸ hprime,by omega⟩

end OMA.R_Erdos17_erdos_17_R1_H2_R1
