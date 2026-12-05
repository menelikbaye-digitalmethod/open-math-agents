import OMAReductions.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1

-- Reduction Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H1.R1 of step Erdos373.erdos_373.variants.maximal_solution.R1.H2.R1.H1
-- Credit: @GodGMN

namespace OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1

/-- Exclude prime-free terminal triples surviving the prime-factorial sieve. -/
def H1 : Prop := ∀ n : ℕ, 64 < n →
    (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n-3) →
    let D := n.descFactorial 3
    (∀ p : ℕ, p.Prime → p ∣ D → p.factorial ∣ D) →
    ∀ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a ≤ n-3) → D ≠ (l.map Nat.factorial).prod

/-- The same sieve for prime-free terminal blocks of length at least four. -/
def H2 : Prop := ∀ n d : ℕ, 64 < n → 4 ≤ d → d ≤ n →
    (∀ p : ℕ, p.Prime → p ≤ n → p ≤ n-d) →
    let D := n.descFactorial d
    (∀ p : ℕ, p.Prime → p ∣ D → p.factorial ∣ D) →
    ∀ l : List ℕ, (∀ a ∈ l, 2 ≤ a ∧ a ≤ n-d) → D ≠ (l.map Nat.factorial).prod

private lemma sieve_small : ∀ n a : Fin 65, 16 < n.val → a.val + 2 < n.val →
    ∃ p : Fin 65, p.val.Prime ∧
      (a.val < p.val ∧ p.val ≤ n.val ∨
       p.val ∣ n.val.descFactorial (n.val-a.val) ∧
       ¬ p.val.factorial ∣ n.val.descFactorial (n.val-a.val)) := by
  decide +kernel

private lemma prime_le_of_prod {p a : ℕ} (hp : p.Prime) (l : List ℕ)
    (hle : ∀ b ∈ l, b ≤ a) (hd : p ∣ (l.map Nat.factorial).prod) : p ≤ a := by
  induction l with
  | nil => exact (hp.not_dvd_one (by simpa using hd)).elim
  | cons b l ih =>
    rcases hp.dvd_mul.mp hd with hb | ht
    · exact (hp.dvd_factorial.mp hb).trans (hle b (by simp))
    · exact ih (fun x hx => hle x (by simp [hx])) ht

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1.H1 := by
  intro triple longer n l hs hgap
  by_contra! hlarge
  cases l with
  | nil =>
    have hf : n.factorial = 1 := hs.1
    have := Nat.factorial_dvd_factorial (show 2 ≤ n by omega)
    rw [hf] at this
    norm_num at this
  | cons a l =>
    change a + 2 < n at hgap
    have hf : n.factorial = a.factorial * (l.map Nat.factorial).prod := hs.1
    have hle := (List.pairwise_cons.mp hs.2.1).1
    have hall : ∀ b ∈ l, 2 ≤ b ∧ b ≤ a :=
      fun b hb => ⟨hs.2.2.2 b (by simp [hb]), hle b hb⟩
    have hsub : n - (n-a) = a := by omega
    have hD : n.descFactorial (n-a) = (l.map Nat.factorial).prod := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.factorial_pos a)
      simpa only [hsub, hf] using Nat.factorial_mul_descFactorial (Nat.sub_le n a)
    have hprime (p : ℕ) (hp : p.Prime) (hpn : p ≤ n) : p ≤ a := by
      apply prime_le_of_prod hp (a::l)
      · simpa using hle
      · change p ∣ a.factorial * (l.map Nat.factorial).prod
        rw [← hf]
        exact hp.dvd_factorial.mpr hpn
    have hsieve (p : ℕ) (hp : p.Prime) (hd : p ∣ n.descFactorial (n-a)) :
        p.factorial ∣ n.descFactorial (n-a) := by
      rw [hD] at hd ⊢
      exact HickersonBudget.prime_factorial_dvd l p hp hd
    have h64 : 64 < n := by
      by_contra! hn
      obtain ⟨p,hp,h | h⟩ := sieve_small ⟨n,by omega⟩ ⟨a,by omega⟩ hlarge hgap
      · exact (Nat.not_le_of_lt h.1) (hprime p hp h.2)
      · exact h.2 (hsieve p hp h.1)
    by_cases h3 : n-a = 3
    · have ha : n-3 = a := by omega
      exact triple n h64 (by simpa only [ha] using hprime)
        (by simpa only [h3] using hsieve) l (by simpa only [ha] using hall)
        (by simpa only [h3] using hD)
    · exact longer n (n-a) h64 (by omega) (Nat.sub_le n a)
        (by simpa only [hsub] using hprime) hsieve l (by simpa only [hsub] using hall) hD

end OMA.R_Erdos373_erdos_373_variants_maximal_solution_R1_H2_R1_H1_R1
