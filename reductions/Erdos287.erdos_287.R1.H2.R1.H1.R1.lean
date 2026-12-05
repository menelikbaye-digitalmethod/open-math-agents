import OMAReductions.R_Erdos287_erdos_287_R1_H2_R1

/-!
If either obligatory denominator is prime, the reciprocal sum cannot be an integer.
For a prime p among 2q − 1 and 2q + 1, the only possible multiples below 4q are p
and 2p. Their combined numerator over 2p is 2 or 3. The other denominators are
coprime to p, so they cannot cancel this numerator. The remaining cases have both
obligatory denominators composite.
-/

namespace OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1

open Finset


private theorem prime_not_dvd_lcm {p : ℕ} (hp : p.Prime) (S : Finset ℕ)
    (h : ∀ d ∈ S, ¬ p ∣ d) : ¬ p ∣ S.lcm id := by
  induction S using Finset.induction_on with
  | empty => simpa using hp.not_dvd_one
  | @insert d S hd ih =>
    rw [Finset.lcm_insert, id_eq]
    change ¬ p ∣ Nat.lcm d (S.lcm id)
    rw [hp.dvd_lcm]
    exact not_or.mpr ⟨h d (mem_insert_self _ _), ih (fun x hx => h x (mem_insert_of_mem hx))⟩

private theorem prime_obstruction (p : ℕ) (hp : p.Prime) (hp3 : 3 < p)
    (S : Finset ℕ) (hm : p ∈ S) (hb : ∀ d ∈ S, 0 < d ∧ d < 3*p) :
    ∑ d ∈ S, 1/(d:ℝ) ≠ 1 := by
  intro hsum
  let B := (S.erase p).erase (2*p)
  let L := B.lcm id
  let k : ℕ := if 2*p ∈ S then 3 else 2
  have hsub : ∀ d ∈ B, d ∈ S := fun d hd => mem_of_mem_erase (mem_of_mem_erase hd)
  have hL : ¬ p ∣ L := prime_not_dvd_lcm hp B (by
    intro d hd hpd
    obtain ⟨i, rfl⟩ := hpd
    have hbounds := hb (p*i) (hsub _ hd)
    have hi1 : 0 < i := by
      by_contra! h
      have : i = 0 := by omega
      simp [this] at hbounds
    have hi3 : i < 3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left p h
      omega
    have hc : i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl
    · have hn := (mem_erase.mp (mem_of_mem_erase hd)).1
      simp at hn
    · have hn := (mem_erase.mp hd).1
      exact hn (Nat.mul_comm _ _))
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hsplit : (k:ℝ)/(2*(p:ℝ)) + (∑ d ∈ B, 1/(d:ℝ)) = 1 := by
    have hfirst := add_sum_erase S (fun d : ℕ => 1/(d:ℝ)) hm
    rw [hsum] at hfirst
    by_cases hmem : 2*p ∈ S
    · have hne : 2*p ≠ p := by omega
      have hsecond := add_sum_erase (S.erase p) (fun d : ℕ => 1/(d:ℝ))
        (mem_erase.mpr ⟨hne,hmem⟩)
      rw [← hsecond] at hfirst
      simp only [k, if_pos hmem, Nat.cast_ofNat]
      have heq : (3:ℝ)/(2*(p:ℝ)) = 1/(p:ℝ) + 1/((2*p:ℕ):ℝ) := by
        push_cast
        field_simp
        <;> ring
      rw [heq, add_assoc]
      exact hfirst
    · have he : B = S.erase p := erase_eq_of_notMem (fun h => hmem (mem_of_mem_erase h))
      have heq : (2:ℝ)/(2*(p:ℝ)) = 1/(p:ℝ) := by field_simp
      simp only [k, if_neg hmem, Nat.cast_ofNat]
      rw [heq, he]
      exact hfirst
  have clear : k*L + (2*p)*(∑ d ∈ B, L/d) = (2*p)*L := by
    apply Nat.cast_injective (R := ℝ)
    push_cast
    have he := congrArg (fun z : ℝ => (2*(p:ℝ))*(L:ℝ)*z) hsplit
    rw [mul_add, mul_one, show (2*(p:ℝ))*(L:ℝ)*((k:ℝ)/(2*(p:ℝ))) =
      (k:ℝ)*(L:ℝ) by field_simp] at he
    rw [← he, add_right_inj]
    simp only [Finset.mul_sum]
    apply sum_congr rfl
    intro d hd
    have hdiv : d ∣ L := dvd_lcm hd
    rw [Nat.cast_div hdiv (by exact_mod_cast (hb d (hsub d hd)).1.ne')]
    ring
  have hdv : p ∣ k*L + (2*p)*(∑ d ∈ B, L/d) := clear ▸ dvd_mul_of_dvd_left (dvd_mul_left p 2) L
  have hterm : p ∣ (2*p)*(∑ d ∈ B, L/d) := dvd_mul_of_dvd_left (dvd_mul_left p 2) _
  have hd := (Nat.dvd_add_left hterm).mp hdv
  rcases hp.dvd_mul.mp hd with hk | hl
  · have hk0 : 0 < k := by dsimp [k]; split <;> omega
    have hk3 : k ≤ 3 := by dsimp [k]; split <;> omega
    have := Nat.le_of_dvd hk0 hk
    omega
  · exact hL hl

def H1 : Prop :=
  ∀ e : ℕ, 0 < e → Even e → let q := 2^e
    ¬ (2*q-1).Prime → ¬ (2*q+1).Prime →
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
    ∑ d ∈ R, 1/(d:ℝ) ≠ 1

def H2 : Prop :=
  ∀ e : ℕ, 0 < e → Odd e → let q := 2^e
    ¬ (2*q-1).Prime → ¬ (2*q+1).Prime →
    ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
    ∑ d ∈ R, 1/(d:ℝ) ≠ 1

theorem main : H1 → H2 → OMA.R_Erdos287_erdos_287_R1_H2_R1.H1 := by
  intro h1 h2 e he
  dsimp only
  let q : ℕ := 2^e
  change ∀ R : Finset ℕ, (∀ d ∈ R, 2 ≤ d ∧ d < 4*q ∧ ¬ q ∣ d) →
    2*q-1 ∈ R → 2*q+1 ∈ R →
    (∀ a ∈ R, ∀ b ∈ R, ∀ x, a ≤ x → x < b → x ∈ R ∨ x+1 ∈ R) →
    ∑ d ∈ R, 1/(d:ℝ) ≠ 1
  intro R hb hm hp hgap
  have hq2 : 2 ≤ q := by
    change 2^1 ≤ 2^e
    exact Nat.pow_le_pow_right (by decide) he
  by_cases hplus : (2*q+1).Prime
  · exact prime_obstruction _ hplus (by omega) R hp
      (fun d hd => by have := hb d hd; omega)
  by_cases hminus : (2*q-1).Prime
  · have hq3 : 3 ≤ q := by
      by_contra! h
      have hq : q = 2 := by omega
      exact hplus (by rw [hq]; decide)
    exact prime_obstruction _ hminus (by omega) R hm
      (fun d hd => by have := hb d hd; omega)
  rcases Nat.even_or_odd e with h | h
  · exact h1 e he h hminus hplus R hb hm hp hgap
  · exact h2 e he h hminus hplus R hb hm hp hgap

end OMA.R_Erdos287_erdos_287_R1_H2_R1_H1_R1
