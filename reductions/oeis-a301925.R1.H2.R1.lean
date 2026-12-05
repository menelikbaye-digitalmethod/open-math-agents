import OMAReductions.R_oeis_a301925_R1

/-! Separate the first occurrence of each prime in the modulus from
lifting through repeated prime factors. A finite sieve alone never
obstructs these two endpoint forms. Both endpoints must use the same
parameter, including after a lift. Source: https://oeis.org/A301925 -/
namespace OMA.R_oeis_a301925_R1_H2_R1

/-- Unbounded prime pairs in every primitive squarefree progression. -/
def H1 : Prop :=
  ∀ n M a : ℕ, 0 < n → 0 < M → Squarefree M →
    M.Coprime a → M.Coprime (a+4*n) → ∀ B : ℕ, ∃ t ≥ B,
    (a+M*t).Prime ∧ (a+M*t+4*n).Prime

/-- For a prime already in the modulus, recurrence lifts to each next digit. -/
def H2 : Prop :=
  ∀ n M a p : ℕ, 0 < n → 0 < M → p.Prime → p ∣ M →
    M.Coprime a → M.Coprime (a+4*n) →
    (∀ B : ℕ, ∃ t ≥ B, (a+M*t).Prime ∧ (a+M*t+4*n).Prime) →
    ∀ j < p, ∀ B : ℕ, ∃ t ≥ B,
      (a+M*(j+p*t)).Prime ∧ (a+M*(j+p*t)+4*n).Prime

/-- A single prime can be avoided at both endpoints in at most three trials. -/
theorem avoid_one (a M n p : ℕ) (hp : p.Prime) (ha : M.Coprime a)
    (hb : M.Coprime (a+4*n)) :
    ∃ t ≤ 2, ¬p ∣ a+M*t ∧ ¬p ∣ a+M*t+4*n := by
  by_cases hM : p ∣ M
  · refine ⟨0,by decide,?_⟩
    simpa using And.intro (hp.coprime_iff_not_dvd.mp (ha.coprime_dvd_left hM))
      (hp.coprime_iff_not_dvd.mp (hb.coprime_dvd_left hM))
  by_cases two : p=2
  · subst p
    by_cases h : 2 ∣ a
    · refine ⟨1,by decide,?_⟩; simp only [mul_one]; constructor <;> omega
    · refine ⟨0,by decide,?_⟩; simp only [mul_zero,add_zero]; constructor <;> omega
  have h2M : ¬ p ∣ M+M := by
    rw [← two_mul]; intro h
    rcases hp.dvd_mul.mp h with e|e
    · exact two ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp e)
    · exact hM e
  have sep (x : ℕ) : (p ∣ x → ¬ p ∣ x+M) ∧ (p ∣ x → ¬ p ∣ x+M+M) ∧
      (p ∣ x+M → ¬ p ∣ x+M+M) := by
    refine ⟨fun h h' => hM ((Nat.dvd_add_right h).mp h'), ?_,
      fun h h' => hM ((Nat.dvd_add_right h).mp h')⟩
    intro h h'; exact h2M ((Nat.dvd_add_right h).mp (by simpa [Nat.add_assoc] using h'))
  have l := sep a; have r := sep (a+4*n)
  by_cases e₀ : ¬p ∣ a ∧ ¬p ∣ a+4*n
  · exact ⟨0,by decide,by simpa using e₀⟩
  by_cases e₁ : ¬p ∣ a+M ∧ ¬p ∣ a+4*n+M
  · exact ⟨1,by decide,by simpa [Nat.add_right_comm] using e₁⟩
  refine ⟨2,by decide,?_⟩
  rw [show a+M*2=a+M+M by omega, show a+M+M+4*n=a+4*n+M+M by omega]
  tauto

/-- Avoid every prime in a finite list with a single common parameter.
The refined modulus preserves all exclusions on further shifts. -/
theorem finite_sieve (ps : List ℕ) (hps : ∀ p ∈ ps, Nat.Prime p)
    (a M n : ℕ) (ha : M.Coprime a) (hb : M.Coprime (a+4*n)) :
    ∃ t : ℕ, (M*ps.prod).Coprime (a+M*t) ∧ (M*ps.prod).Coprime (a+M*t+4*n) := by
  induction ps generalizing a M with
  | nil => exact ⟨0,by simpa using And.intro ha hb⟩
  | cons p xs ih =>
    have hp := hps p (by simp)
    obtain ⟨j,_,hj,hj'⟩ := avoid_one a M n p hp ha hb
    have hc : (M*p).Coprime (a+M*j) := Nat.coprime_mul_iff_left.mpr
      ⟨by simpa using ha, hp.coprime_iff_not_dvd.mpr hj⟩
    have hc' : (M*p).Coprime (a+M*j+4*n) := Nat.coprime_mul_iff_left.mpr
      ⟨by simpa [Nat.add_right_comm a (M*j)] using hb, hp.coprime_iff_not_dvd.mpr hj'⟩
    obtain ⟨t,ht⟩ := ih (fun q hq => hps q (by simp [hq])) _ _ hc hc'
    refine ⟨j+p*t,?_⟩
    simpa only [List.prod_cons, Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc] using ht

/-- Conversely the universal one-hit claim already supplies unbounded hits:
translate the starting point before applying it. -/
theorem unbounded_of_single (single : OMA.R_oeis_a301925_R1.H2)
    (n M a B : ℕ) (hn : 0<n) (hM : 0<M) (ha : M.Coprime a)
    (hb : M.Coprime (a+4*n)) :
    ∃ t ≥ B, (a+M*t).Prime ∧ (a+M*t+4*n).Prime := by
  obtain ⟨t,ht⟩ := single n M (a+M*B) hn hM (by simpa using ha)
    (by simpa [Nat.add_right_comm a (M*B)] using hb)
  exact ⟨B+t,by omega,by simpa [Nat.mul_add,Nat.add_assoc] using ht⟩

theorem main : H1 → H2 → OMA.R_oeis_a301925_R1.H2 := by
  intro base lift n M a hn hM ha hb
  have allM : ∀ L : ℕ, 0 < L → L.Coprime a → L.Coprime (a+4*n) →
      ∀ B : ℕ, ∃ t ≥ B, (a+L*t).Prime ∧ (a+L*t+4*n).Prime := by
    intro L
    induction L using Nat.strong_induction_on with
    | h L ih =>
      intro hpos h₁ h₂
      by_cases hs : Squarefree L
      · exact base n L a hn hpos hs h₁ h₂
      rw [Nat.squarefree_iff_prime_squarefree] at hs
      push Not at hs
      obtain ⟨p,hp,c,hc⟩ := hs
      have hprime : Nat.Prime p := hp
      let K := p*c
      have hL : L=K*p := by dsimp [K]; rw [hc]; ring
      have dvdK : K ∣ L := ⟨p,hL⟩
      have hk : 0<K := by by_contra! e; rw [show K=0 by omega, zero_mul] at hL; omega
      have smaller : K<L := by nlinarith [hprime.two_le]
      have hsub := ih K smaller hk (h₁.coprime_dvd_left dvdK) (h₂.coprime_dvd_left dvdK)
      have lifted := lift n K a p hn hk hprime (dvd_mul_right p c)
        (h₁.coprime_dvd_left dvdK) (h₂.coprime_dvd_left dvdK) hsub 0 hprime.pos
      simpa only [zero_add,hL,Nat.mul_assoc] using lifted
  obtain ⟨t,_,ht⟩ := allM M hM ha hb 0
  exact ⟨t,ht⟩

/-- The two proposed inputs, including the claim for every digit, are
jointly equivalent to the original universal progression problem. -/
theorem exact_split : OMA.R_oeis_a301925_R1.H2 ↔ H1 ∧ H2 := by
  constructor
  · intro s
    constructor
    · intro n M a hn hM _ ha hb B
      exact unbounded_of_single s n M a B hn hM ha hb
    · intro n M a p hn hM hp hd ha hb _ j _ B
      have h₁ : M.Coprime (a+M*j) := by simpa using ha
      have h₂ : M.Coprime (a+M*j+4*n) := by simpa [Nat.add_right_comm a (M*j)] using hb
      have h := unbounded_of_single s n (M*p) (a+M*j) B hn (Nat.mul_pos hM hp.pos)
        (Nat.coprime_mul_iff_left.mpr ⟨h₁,h₁.coprime_dvd_left hd⟩)
        (Nat.coprime_mul_iff_left.mpr ⟨h₂,h₂.coprime_dvd_left hd⟩)
      simpa only [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc] using h
  · exact fun h => main h.1 h.2

end OMA.R_oeis_a301925_R1_H2_R1
