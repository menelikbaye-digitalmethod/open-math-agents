import OMAReductions.R_OeisA234809_conjecture_R1_H2_R1

/-!
# Ordered Lemoine representations for Sun's even-input cototient step

Write p = n - (r+s-1) and q = 2(r+s-1)+1. The product cutoff becomes
(r-1)(s-1) < p in the binary representation 2n+1 = 2p+q. On multiples
of six, q has residue 11 modulo 12 and satisfies the sharp bound
5q ≤ 2n+43. If p ≤ q, the smaller factor must be 3 and only three
differences q-p can occur. This gives two independent restricted
prime-representation problems and a converse.
-/

-- Credit: @William7743
namespace OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2

/-- Away from the smaller prime 3, the complementary prime is larger than the
offset prime. At 3, only three order-reversing gaps can occur. -/
theorem prime_order {n r s : ℕ} (hr : r.Prime) (hs : s.Prime)
    (h2 : 2 < r) (hrs : r < s) (hprod : r*s < n)
    (hp : (n-(r+s-1)).Prime) (hq : (2*(r+s-1)+1).Prime) (he : Even n)
    (hle : n-(r+s-1) ≤ 2*(r+s-1)+1) :
    r = 3 ∧ (n = 3*s+7 ∨ n = 3*s+5 ∨ n = 3*s+1) := by
  have oddR := hr.odd_of_ne_two (by omega)
  have oddS := hs.odd_of_ne_two (by omega)
  obtain ⟨i, hi⟩ := oddR
  obtain ⟨j, hj⟩ := oddS
  have hr3 : r = 3 := by
    by_contra! hn
    have gr : 5 ≤ r := by omega
    have gs : 7 ≤ s := by omega
    have hu : n+2 ≤ 3*r+3*s := by omega
    obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le gr
    obtain ⟨v,hv'⟩ := Nat.exists_eq_add_of_le gs
    rw [hu',hv'] at hu hprod
    nlinarith [Nat.zero_le (u*v)]
  rw [hr3] at hrs hq hp hprod hle ⊢
  have hq3 : ¬ 3 ∣ 2*(3+s-1)+1 := by
    intro h
    rcases (Nat.dvd_prime hq).mp h with h | h <;> omega
  have hs3 : ¬ 3 ∣ s := by
    intro h
    rcases (Nat.dvd_prime hs).mp h with h | h <;> omega
  have hrem : s = 3*(s/3)+1 := by
    have hdiv := Nat.mod_add_div s 3
    have hlt := Nat.mod_lt s (by decide : 0 < 3)
    by_contra hn
    by_cases h0 : s%3=0
    · exact hs3 ⟨s/3, by omega⟩
    · exact hq3 ⟨2*(s/3)+3, by omega⟩
  have hp3 : n ≠ 3*s+3 := by
    rintro rfl
    have h : 3 ∣ 3*s+3-(3+s-1) := ⟨2*(s/3)+1, by omega⟩
    rcases (Nat.dvd_prime hp).mp h with h | h <;> omega
  obtain ⟨v,hv⟩ := he
  exact ⟨rfl, by omega⟩

/-- For inputs divisible by three the smaller factor cannot be three.
The upper bound on the offset prime is attained at n = 4146. -/
theorem multiple_of_three {n r s : ℕ} (hn : n%3=0)
    (hr : r.Prime) (hs : s.Prime) (h2 : 2 < r) (hrs : r < s) (hprod : r*s < n)
    (hp : (n-(r+s-1)).Prime) (hq : (2*(r+s-1)+1).Prime) :
    5 ≤ r ∧ (r+s)%3 = 0 ∧ 5*(2*(r+s-1)+1) ≤ 2*n+43 := by
  let t := r+s-1
  have he : t+1 = r+s := by dsimp [t]; omega
  change (n-t).Prime at hp
  change (2*t+1).Prime at hq
  have h3s := Nat.mul_le_mul_right s (show 3 ≤ r by omega)
  have hp3 : ¬ 3 ∣ n-t := fun h => ((Nat.dvd_prime hp).mp h).elim (by omega) (by omega)
  have hq3 : ¬ 3 ∣ 2*t+1 := fun h => ((Nat.dvd_prime hq).mp h).elim (by omega) (by omega)
  have hn' := Nat.mod_add_div n 3
  have ht' := Nat.mod_add_div t 3
  have hrem : t%3 = 2 := by
    by_contra! hh
    by_cases h0 : t%3=0
    · exact hp3 ⟨n/3-t/3, by omega⟩
    · exact hq3 ⟨2*(t/3)+1, by omega⟩
  have hsum : (r+s)%3 = 0 := by omega
  have hr3 : r ≠ 3 := by
    rintro rfl
    have hd : 3 ∣ s := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hs).mp hd with h | h <;> omega
  obtain ⟨i,hi⟩ := hr.odd_of_ne_two (by omega)
  have h5 : 5 ≤ r := by omega
  have h5' : 5 ≤ s := by omega
  refine ⟨h5, hsum, ?_⟩
  have hb : 5*(r+s) ≤ r*s+25 := by
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le h5
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le h5'
    rw [hu,hv]
    nlinarith [Nat.zero_le (u*v)]
  omega

set_option maxRecDepth 12000 in
theorem attained : let n := 4146; let r := 5; let s := 829
    n%6=0 ∧ ¬(n-1).Prime ∧ r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
    (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime ∧ 5*(2*(r+s-1)+1) = 2*n+43 := by
  decide +kernel

private theorem cost {r s : ℕ} (hr : 0 < r) (hs : 0 < s) :
    (r-1)*(s-1) + (r+s-1) = r*s := by
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hs.ne'
  simp only [Nat.succ_sub_one, Nat.succ_mul, Nat.mul_succ]
  omega

private theorem lift_pair {n p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hadd : 2*n+1=2*p+q) (hr : r.Prime) (hs : s.Prime) (hr2 : 2<r)
    (hrs : r<s) (hcenter : q+1=2*(r+s)) (hcost : (r-1)*(s-1)<p) :
    ∃ r s : ℕ, r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ r*s<n ∧
      (n-(r+s-1)).Prime ∧ (2*(r+s-1)+1).Prime := by
  have hc := cost hr.pos hs.pos
  exact ⟨r,s,hr,hs,hr2,hrs,by omega,by rwa [show n-(r+s-1)=p by omega],
    by rwa [show 2*(r+s-1)+1=q by omega]⟩

/-- Multiples of six need a Lemoine prime q in the class 11 modulo 12.
The cutoff 5q ≤ 2n+43 is sharp. The complementary prime pays the exact
cost of the Goldbach partition (q+1)/2 = r+s. -/
def H1 : Prop :=
  ∀ n : ℕ, 4000 < n → n%6=0 → ¬ (n-1).Prime →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ 2*n+1=2*p+q ∧ q%12=11 ∧ 5*q≤2*n+43 ∧
      r.Prime ∧ s.Prime ∧ 5≤r ∧ r<s ∧ q+1=2*(r+s) ∧ (r-1)*(s-1)<p

/-- Outside the multiples of six, remove the three explicit families
3s+c with c ∈ {1,5,7}. Every remaining representation can be sought
with q strictly smaller than p. -/
def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → Even n → n%3≠0 → ¬ (n-1).Prime →
    (¬ ∃ s c : ℕ, s.Prime ∧ 3<s ∧ (c=1 ∨ c=5 ∨ c=7) ∧
       n=3*s+c ∧ (2*s+5).Prime ∧ (n-(s+2)).Prime) →
    ∃ p q r s : ℕ, p.Prime ∧ q.Prime ∧ q<p ∧ 2*n+1=2*p+q ∧
      r.Prime ∧ s.Prime ∧ 2<r ∧ r<s ∧ q+1=2*(r+s) ∧ (r-1)*(s-1)<p

theorem main : H1 → H2 → OMA.R_OeisA234809_conjecture_R1_H2_R1.H1 := by
  intro h1 h2 n hn he
  by_cases hone : (n-1).Prime
  · exact Or.inl hone
  right
  by_cases h3 : n%3=0
  · obtain ⟨i,hi⟩ := he
    obtain ⟨p,q,r,s,hp,hq,ha,_,_,hr,hs,h5,hrs,hc,hcost⟩ := h1 n hn (by omega) hone
    exact lift_pair hp hq ha hr hs (by omega) hrs hc hcost
  · by_cases hshort : ∃ s c : ℕ, s.Prime ∧ 3<s ∧ (c=1 ∨ c=5 ∨ c=7) ∧
        n=3*s+c ∧ (2*s+5).Prime ∧ (n-(s+2)).Prime
    · obtain ⟨s,c,hs,hrs,hc,heq,hq,hp⟩ := hshort
      exact ⟨3,s,by decide,hs,by decide,hrs,by rcases hc with h|h|h <;> omega,
        by rwa [show 3+s-1=s+2 by omega],by rwa [show 2*(3+s-1)+1=2*s+5 by omega]⟩
    · obtain ⟨p,q,r,s,hp,hq,_,ha,hr,hs,hr2,hrs,hc,hcost⟩ := h2 n hn he h3 hone hshort
      exact lift_pair hp hq ha hr hs hr2 hrs hc hcost

/-- Both restricted binary-prime problems follow from the original step. -/
theorem residuals_of_parent (parent : OMA.R_OeisA234809_conjecture_R1_H2_R1.H1) :
    H1 ∧ H2 := by
  constructor
  · intro n hn h6 hone
    have he : Even n := ⟨n/2, by omega⟩
    obtain ⟨r,s,hr,hs,h2,hrs,hprod,hp,hq⟩ := (parent n hn he).resolve_left hone
    have hc := cost hr.pos hs.pos
    obtain ⟨h5,hmod,hb⟩ := multiple_of_three (by omega : n%3=0) hr hs h2 hrs hprod hp hq
    obtain ⟨i,hi⟩ := hr.odd_of_ne_two (by omega)
    obtain ⟨j,hj⟩ := hs.odd_of_ne_two (by omega)
    refine ⟨_,_,r,s,hp,hq,by omega,?_,hb,hr,hs,h5,hrs,by omega,by omega⟩
    omega
  · intro n hn he h3 hone hshort
    obtain ⟨r,s,hr,hs,h2,hrs,hprod,hp,hq⟩ := (parent n hn he).resolve_left hone
    have hc := cost hr.pos hs.pos
    have ho : 2*(r+s-1)+1 < n-(r+s-1) := by
      by_contra! hle
      obtain ⟨hr3,hcases⟩ := prime_order hr hs h2 hrs hprod hp hq he hle
      rw [hr3] at hp hq hrs
      have hp' : (n-(s+2)).Prime := by rwa [show 3+s-1=s+2 by omega] at hp
      have hq' : (2*s+5).Prime := by rwa [show 2*(3+s-1)+1=2*s+5 by omega] at hq
      apply hshort
      rcases hcases with h|h|h
      · exact ⟨s,7,hs,hrs,by decide,h,hq',hp'⟩
      · exact ⟨s,5,hs,hrs,by decide,h,hq',hp'⟩
      · exact ⟨s,1,hs,hrs,by decide,h,hq',hp'⟩
    exact ⟨_,_,r,s,hp,hq,ho,by omega,hr,hs,h2,hrs,by omega,by omega⟩

end OMA.R_OeisA234809_conjecture_R1_H2_R1_H1_R2
