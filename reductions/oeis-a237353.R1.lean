import OMAStatements.S_oeis_a237353

namespace OMA.R_oeis_a237353_R1

open OMA.S_oeis_a237353

/-- The remaining even inputs require an odd prime power and an odd summand
with at most two distinct prime factors. -/
def H1 : Prop := ∀ n : ℕ, 331 < n → Even n → 3 < omega (n-1) →
  (∀ j : ℕ, 0 < j → 2^j < n → 2 < omega (n-2^j)) →
  ∃ p e : ℕ, p.Prime ∧ Odd p ∧ 0 < e ∧ p^e < n ∧ omega (n-p^e) ≤ 2

/-- On remaining odd inputs the even summand can have just one odd prime factor. -/
def H2 : Prop := ∀ n : ℕ, 331 < n → Odd n → 3 < omega (n-1) →
  (∀ j : ℕ, 0 < j → 2^j < n → 2 < omega (n-2^j)) →
  ∃ p q e s t : ℕ, p.Prime ∧ Odd p ∧ q.Prime ∧ 0 < e ∧ 0 < s ∧
    n = p^e + 2^s*q^t

lemma split_bound {n g : ℕ} (pos : 1 ≤ g) (lt : g < n) :
    a n ≤ omega g + omega (n-g) := Nat.sInf_le (s := {v : ℕ | ∃ k : ℕ,
      1 ≤ k ∧ k<n ∧ v=omega k+omega (n-k)}) ⟨g,pos,lt,rfl⟩

lemma power_bound {p : ℕ} (hp : p.Prime) (k : ℕ) : omega (p^k) ≤ 1 := by
  cases k with
  | zero => simp [omega]
  | succ i => simp [omega,Nat.primeFactors_prime_pow (Nat.succ_ne_zero _) hp]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
lemma initial {n : ℕ} (lo : 2 ≤ n) (hi : n ≤ 331) : a n ≤ 3 := by
  have checkAll : ∀ i : Fin 332, 2 ≤ i.val → ∃ g : Fin 332,
      1 ≤ g.val ∧ g.val < i.val ∧ omega g.val + omega (i.val-g.val) ≤ 3 := by decide +kernel
  obtain ⟨g,h₁,h₂,h₃⟩ := checkAll ⟨n,by omega⟩ lo
  exact (split_bound h₁ h₂).trans h₃

set_option maxRecDepth 4000 in
lemma sharp : a 331 = 3 := by
  refine le_antisymm (initial (by decide) le_rfl) ?_
  have checkAll : ∀ g : Fin 331, 1 ≤ g.val → 3 ≤ omega g.val + omega (331-g.val) := by decide +kernel
  apply le_csInf (show ({v : ℕ | ∃ g : ℕ, 1 ≤ g ∧ g<331 ∧ v=omega g+omega (331-g)}).Nonempty
    from ⟨_,1,by decide,by decide,rfl⟩)
  rintro v ⟨g,pos,lt,rfl⟩
  exact checkAll ⟨g,lt⟩ pos

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a237353.main := by
  intro he ho
  refine ⟨?_,⟨331,by decide,sharp⟩,?_⟩
  · intro n lo
    by_cases low : n ≤ 331
    · exact initial lo low
    by_cases unit : omega (n-1) ≤ 3
    · have h := split_bound (g := 1) le_rfl (by omega : 1<n)
      simpa [omega] using h.trans (by simpa [omega] using unit)
    by_cases two : ∀ j : ℕ, 0 < j → 2^j < n → 2 < omega (n-2^j)
    · rcases Nat.even_or_odd n with ev | od
      · obtain ⟨p,e,hp,_,_,lt,h⟩ := he n (by omega) ev (by omega) two
        have bound := split_bound (g := p^e) (Nat.one_le_pow _ _ hp.pos) lt
        have := power_bound hp e
        omega
      · obtain ⟨p,q,e,s,t,hp,_,hq,_,_,eq⟩ := ho n (by omega) od (by omega) two
        have hpos := pow_pos hp.pos e
        have qpos := pow_pos hq.pos t
        have rempos : 0 < 2^s*q^t := Nat.mul_pos (by positivity) qpos
        have bound := split_bound (g := p^e) hpos (by omega : p^e<n)
        have remnant : n-p^e = 2^s*q^t := by omega
        rw [remnant] at bound
        have hc : omega (2^s*q^t) ≤ omega (2^s) + omega (q^t) := by
          unfold omega
          rw [Nat.primeFactors_mul (by positivity) qpos.ne']
          exact Finset.card_union_le _ _
        have := power_bound hp e
        have := power_bound hq t
        have := power_bound Nat.prime_two s
        omega
    · push Not at two
      obtain ⟨j,_,lt,h⟩ := two
      have := split_bound (g := 2^j) (Nat.one_le_pow _ _ (by decide)) lt
      have := power_bound Nat.prime_two j
      omega
  · intro gold n lo even
    rcases eq_or_lt_of_le lo with rfl | lt
    · exact (split_bound (g := 1) le_rfl (by decide : 1<2)).trans (by decide +kernel)
    obtain ⟨p,q,hp,hq,rfl⟩ := gold n lt even
    have h := split_bound (g := p) hp.pos (by have := hq.pos; omega : p<p+q)
    simpa [omega,hp.primeFactors,hq.primeFactors] using h

end OMA.R_oeis_a237353_R1
