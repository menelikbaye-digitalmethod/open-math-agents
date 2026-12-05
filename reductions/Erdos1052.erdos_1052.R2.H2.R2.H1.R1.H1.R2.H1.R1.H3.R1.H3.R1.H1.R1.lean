import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1
import Mathlib

/-!
At base exponent two, Sophie Germain factorization determines the two
marked primes up to swapping and assigning the fixed factor five.
Both marked primes therefore have the same dyadic scale. The other
dyadic base exponents are kept in a separate obligation.

The prime partition uses the two-factor lemma from PR #74287.
-/

open Finset Filter Topology

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1_H1_R1

private theorem sophie_pair {l p r : ℕ} (ho : Odd l) (hl : 5 < l)
    (hp : p.Prime) (hr : r.Prime)
    (h : 2^(2*l)+1 = p*r*5) :
    let U := 2^l+2^((l+1)/2)+1
    let V := 2^l+1-2^((l+1)/2)
    (U=5*p∧V=r)∨(U=p∧V=5*r)∨(U=5*r∧V=p)∨(U=r∧V=5*p) := by
  let A : ℕ := 2^l
  let t := (l+1)/2
  let B : ℕ := 2^t
  let U := A+B+1
  let V := A+1-B
  change (U=5*p∧V=r)∨(U=p∧V=5*r)∨(U=5*r∧V=p)∨(U=r∧V=5*p)
  have ht : 2*t=l+1 := by
    obtain ⟨k,hk⟩ := ho
    dsimp [t]
    omega
  have hBq : B^2=2*A := by
    dsimp [B,A]
    rw [←pow_mul,mul_comm t 2,ht,pow_succ,mul_comm]
  have hB : B≤2^(l-1) := Nat.pow_le_pow_right (by decide : 0<2) (by omega)
  have hA : A=2^(l-1)*2 := by
    dsimp [A]
    rw [←pow_succ,Nat.sub_add_cancel (by omega : 1≤l)]
  have hlower : (5:ℕ)<2^(l-1) := (by decide : (5:ℕ)<2^3).trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hU : 5<U := hlower.trans_le (by
    dsimp only [U]
    rw [hA,Nat.mul_two]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)))
  have hV : 5<V := hlower.trans_le (by
    dsimp only [V]
    rw [hA,Nat.mul_two]
    exact Nat.le_sub_of_add_le ((Nat.add_le_add_left hB _).trans (Nat.le_add_right _ _)))
  have hUV : U*V = 2^(2*l)+1 := by
    have hsplit := Nat.sq_sub_sq (A+1) B
    have hu : A+1+B=U := by dsimp [U]; omega
    rw [hu,hBq] at hsplit
    change (A+1)^2-2*A=U*V at hsplit
    have hsq : (A+1)^2=A^2+2*A+1 := by ring
    rw [hsq] at hsplit
    have hsub : A^2+2*A+1-2*A=A^2+1 := by omega
    rw [hsub] at hsplit
    rw [mul_comm 2 l,pow_mul]
    exact hsplit.symm
  obtain ⟨c₁,c₂,hc,hcase⟩ := OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1Aux.two_factor_partition hp hr
    (by decide : 0<5) hU hV (hUV.trans h)
  have hc₁ : c₁=1∨c₁=5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp ⟨c₂,hc.symm⟩
  rcases hc₁ with rfl|rfl
  · have hc₂ : c₂=5 := by simpa using hc
    subst c₂
    rcases hcase with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inr (Or.inl ⟨by simpa using h1,by simpa [mul_comm] using h2⟩)
    · exact Or.inr (Or.inr (Or.inr ⟨by simpa using h1,by simpa [mul_comm] using h2⟩))
  · have hc₂ : c₂=1 := by
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0<5) (hc.trans (mul_one 5).symm)
    subst c₂
    rcases hcase with ⟨h1,h2⟩|⟨h1,h2⟩
    · exact Or.inl ⟨by simpa [mul_comm] using h1,by simpa using h2⟩
    · exact Or.inr (Or.inr (Or.inl ⟨by simpa [mul_comm] using h1,by simpa using h2⟩))

open Classical in
def H1 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∃ u b : ℕ, b = 2^u ∧ 0 < b ∧ b ≠ 2 ∧ ∀ n, 2^(a n)+1 = p n*r n*(2^b+1) ∧
      ∃ l : ℕ, l.Prime ∧ Odd l ∧ 2^b+1<l ∧ a n=b*l) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

open Classical in
def H2 : Prop :=
  let σ (m : ℕ) := ∏ q ∈ m.primeFactors, (1+q^m.factorization q)
  ∀ (c : ℕ) (a : ℕ → ℕ) (S : ℕ → Finset ℕ) (p r : ℕ → ℕ) (L : Set ℕ),
    Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    (∀ n, let b := 2^(a n)*c
      let u := σ b
      5 ≤ a n ∧ 4 ≤ (S n).card ∧ S n ⊆ Finset.Icc 3 u ∧
      (∀ q ∈ S n, q.Prime ∧ ¬q ∣ b) ∧ u*(∏ q ∈ S n, (1+q)) = (2*b)*(∏ q ∈ S n, q) ∧
      p n ∈ S n ∧ r n ∈ S n ∧ p n ≠ r n ∧ p n*r n ∣ 2^(a n)+1 ∧ 3 < p n ∧ 3 < r n ∧
      1 < ordCompl[2] (1+p n) ∧ 1 < ordCompl[2] (1+r n) ∧
      (¬Nat.Coprime (1+p n) c ∨ ¬Nat.Coprime (1+r n) c)) →
    (∀ q, ∀ᶠ n in atTop, q ∈ S n ↔ q ∈ L) →
    Tendsto (fun K : ℕ => ∏ q ∈ (Finset.range (2^K)).filter (· ∈ L), ((q:ℝ)+1)/q)
        atTop (𝓝 (2*(c:ℝ)/(σ c:ℝ))) →
    (∃ t ∈ c.primeFactors, ∀ D : Finset ℕ, (D : Set ℕ) ⊆ L →
        (σ c*(∏ q ∈ D, (1+q))).factorization t < c.factorization t) →
    (∃ (I D : Finset ℕ) (Q e : ℕ → ℕ → ℕ), 2 ≤ I.card ∧
        L = (D : Set ℕ) ∪ {q | ∃ i ∈ I, q ∈ Set.range (Q i)} ∧
        (∀ i ∈ I, ∀ n, Q i n ∉ D) ∧
        (∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (Set.range (Q i)) (Set.range (Q j))) ∧
        (∀ i ∈ I, ∀ n : ℕ, 0 < e i n ∧ Q i (n+1)+1 = 2^(e i n)*Q i n)) →
    (∀ n, ∃ l : ℕ, l.Prime ∧ Odd l ∧ 5<l ∧ a n=2*l ∧
      2^(a n)+1=5*(p n*r n) ∧
      let U := 2^l+2^((l+1)/2)+1
      let V := 2^l+1-2^((l+1)/2)
      (U=5*p n∧V=r n)∨(U=p n∧V=5*r n)∨
      (U=5*r n∧V=p n)∨(U=r n∧V=5*p n)) →
    ¬Tendsto (fun n => min (p n) (r n)) atTop atTop

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1.H1 := by
  intro h1 h2 c a S p r L hc hpow hGood hStable hLim hDebt hChains ⟨u,b,hbu,hb,hseed⟩
  by_cases hb2 : b=2
  · rw [hb2] at hseed
    apply h2 c a S p r L hc hpow hGood hStable hLim hDebt hChains
    intro n
    obtain ⟨he,l,hlp,hlo,hl,ha⟩ := hseed n
    obtain ⟨_,_,_,hq,_,hp,hr,_⟩ := hGood n
    have hEq : 2^(2*l)+1=p n*r n*5 := by simpa [ha] using he
    have hl' : 5<l := by simpa using hl
    exact ⟨l,hlp,hlo,hl',ha,by simpa [ha,mul_comm] using hEq,
      sophie_pair hlo hl' (hq _ hp).1 (hq _ hr).1 hEq⟩
  · exact h1 c a S p r L hc hpow hGood hStable hLim hDebt hChains ⟨u,b,hbu,hb,hb2,hseed⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H1_R1_H3_R1_H3_R1_H1_R1
