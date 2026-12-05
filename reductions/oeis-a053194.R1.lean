import OMAStatements.S_oeis_a053194

/-! Ordinary Goldbach permits an equal-prime partition. The product of two distinct
primes already gives a strict inverse-cototient bound. The only remaining centers
are primes with no distinct partition. At composite targets an inverse suffices.
For prime targets a squarefree inverse can be sought by removing one prime factor,
which gives a prime in a specified arithmetic progression.
Source of the distinct-prime product observation: OEIS A053194. -/

namespace OMA.R_oeis_a053194_R1

open OMA.S_oeis_a053194

/-- Every inverse of a cototient greater than one is bounded by its square.
Equality can occur only at a prime target. -/
def H1 : Prop := ∀ k : ℕ, 1 < cototient k →
  k ≤ (cototient k)^2 ∧ (k = (cototient k)^2 → (cototient k).Prime)

/-- At exceptional prime centers with composite target, find any inverse. -/
def H2 : Prop := Goldbach → ∀ n : ℕ, n.Prime → 3 < n →
  (∀ p q : ℕ, p.Prime → q.Prime → p + q = 2*n → p = q) →
  ¬(2*n-1).Prime → ∃ k : ℕ, 0 < k ∧ cototient k = 2*n-1

/-- At an exceptional prime center with prime target, represent the target
as totient d plus r times cototient d, for a prime r not dividing d. -/
def H3 : Prop := Goldbach → ∀ n : ℕ, n.Prime → 3 < n →
  (∀ p q : ℕ, p.Prime → q.Prime → p + q = 2*n → p = q) →
  (2*n-1).Prime → ∃ d r : ℕ, 1 < d ∧ r.Prime ∧ ¬r ∣ d ∧
    r * (d-d.totient) + d.totient = 2*n-1

lemma coprime_extension {d r : ℕ} (hr : r.Prime) (hnd : ¬ r ∣ d) :
    cototient (r*d) = r*(d-d.totient)+d.totient := by
  unfold cototient
  rw [Nat.totient_mul_of_prime_of_not_dvd hr hnd]
  have he : r*d = (r-1)*d.totient + (r*(d-d.totient)+d.totient) := calc
    r*d = r*((d-d.totient)+d.totient) := by rw [Nat.sub_add_cancel (Nat.totient_le d)]
    _ = r*(d-d.totient)+(r-1+1)*d.totient := by
      rw [Nat.sub_add_cancel hr.pos, Nat.mul_add]
    _ = _ := by ring
  omega

lemma strict_prime_inverses_squarefree {k m : ℕ} (hm : m.Prime)
    (ht : cototient k = m) (hk : 0 < k) (hlt : k < m^2) : Squarefree k := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hd
  obtain ⟨x,hx⟩ := hd
  have hrep : k=r*(r*x) := by rw [hx, Nat.mul_assoc]
  have hdiv : r ∣ m := by
    rw [← ht, hrep, cototient, Nat.totient_mul_of_prime_of_dvd hr (dvd_mul_right r x), ← Nat.mul_sub]
    exact dvd_mul_right _ _
  have he := (Nat.prime_dvd_prime_iff_eq hr hm).mp hdiv
  have hle : m^2 ≤ k := Nat.le_of_dvd hk (by simpa [he, pow_two] using (show r*r ∣ k from ⟨x,hx⟩))
  omega

lemma prime_product {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    cototient (p*q) = p+q-1 := by
  have hpq : p.Coprime q := hp.coprime_iff_not_dvd.mpr (fun d => hne ((Nat.prime_dvd_prime_iff_eq hp hq).mp d))
  unfold cototient
  rw [Nat.totient_mul hpq, Nat.totient_prime hp, Nat.totient_prime hq]
  have pp : p-1+1=p := by have := hp.two_le; omega
  have qq : q-1+1=q := by have := hq.two_le; omega
  have he : p*q = (p-1)*(q-1) + (p+q-1) := by
    have hs : p+q-1 = (p-1)+(q-1)+1 := by omega
    rw [hs]
    nlinarith [show ((p-1)+1)*((q-1)+1)=p*q by rw [pp,qq]]
  omega

lemma strict_witness (h₁ : H1) (h₂ : H2) (h₃ : H3) (g : Goldbach) {n : ℕ} (hn : 3 < n) :
    ∃ k : ℕ, 0 < k ∧ cototient k = 2*n-1 ∧ k < (2*n-1)^2 := by
  by_cases hall : ∀ p q : ℕ, p.Prime → q.Prime → p + q = 2*n → p = q
  · obtain ⟨p,q,hp,hq,hpq⟩ := g (2*n) (by omega) ⟨n, by omega⟩
    have he := hall p q hp hq hpq.symm
    have hnp : n.Prime := by
      have hcenter : n = p := by omega
      exact hcenter ▸ hp
    by_cases hm : (2*n-1).Prime
    · obtain ⟨d,r,hd,hr,hnd,he⟩ := h₃ g n hnp hn hall hm
      have ht := (coprime_extension hr hnd).trans he
      obtain ⟨hb,_⟩ := h₁ (r*d) (by rw [ht]; omega)
      rw [ht] at hb
      refine ⟨r*d, Nat.mul_pos hr.pos (by omega), ht, lt_of_le_of_ne hb ?_⟩
      intro heq
      have hrm : r ∣ 2*n-1 := hr.dvd_of_dvd_pow (show r ∣ (2*n-1)^2 by rw [← heq]; exact dvd_mul_right _ _)
      have hr' := (Nat.prime_dvd_prime_iff_eq hr hm).mp hrm
      have hd' : d = 2*n-1 := Nat.eq_of_mul_eq_mul_left hm.pos (by simpa only [hr',pow_two] using heq)
      exact hnd (by rw [hr',hd'])
    · obtain ⟨k,hk,ht⟩ := h₂ g n hnp hn hall hm
      obtain ⟨hb,hprime⟩ := h₁ k (by rw [ht]; omega)
      rw [ht] at hb hprime
      exact ⟨k,hk,ht,lt_of_le_of_ne hb (fun heq => hm (hprime heq))⟩
  · push Not at hall
    obtain ⟨p,q,hp,hq,hs,hne⟩ := hall
    have hpp : p < 2*n-1 := by have := hq.two_le; omega
    have hqq : q < 2*n-1 := by have := hp.two_le; omega
    exact ⟨p*q,Nat.mul_pos hp.pos hq.pos,by rw [prime_product hp hq hne, hs], by
      simpa [pow_two] using Nat.mul_lt_mul_of_lt_of_lt hpp hqq⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a053194.main := by
  intro h₁ h₂ h₃ g
  constructor
  · intro s hs
    by_cases h : 3 < s
    · obtain ⟨k,hk,ht,_⟩ := strict_witness h₁ h₂ h₃ g h
      exact ⟨k,hk,ht⟩
    · have hsmall : s=1 ∨ s=2 ∨ s=3 := by omega
      rcases hsmall with rfl | rfl | rfl
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨9, by decide, by decide⟩
      · exact ⟨25, by decide, by decide⟩
  · intro n hn
    obtain ⟨k,hk,ht,hlt⟩ := strict_witness h₁ h₂ h₃ g hn
    have hmin : a n ≤ k := Nat.sInf_le (show k ∈ {j : ℕ | 1 ≤ j ∧ cototient j = 2*n-1} from ⟨hk,ht⟩)
    exact hmin.trans_lt hlt

end OMA.R_oeis_a053194_R1
