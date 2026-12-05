import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Tactic

/-!
Extend a single eightfold predecessor above a maximal low-multiplier segment
to a maximal eightfold ladder in the finite prime support. Since multiplying
by 8 and subtracting 1 steps down by 1 modulo 7, and the low-multiplier edge
out of the starting prime forbids residue 6 modulo 7, any eightfold ladder
above the start has length between 1 and 4 and keeps every rung congruent to
343 modulo 480. Classifying the supplier of the top rung splits the open core
into three bounded-ladder entrance cases: low-multiplier, high stationary,
and mixed-factor.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Nat Finset
open scoped BigOperators Classical

/-- Every prime congruent to 343 modulo 480 above the fixed odd seed with no
eightfold supplier admits a low-multiplier, high-stationary, or mixed-factor
supplier in the completion. -/
def H1 : Prop := ∀ a c : ℕ, ∀ S : Finset ℕ,
  let b := 2^a*c
  let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
  0 < a → Odd c → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
  u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
  ∀ t ∈ S, t % 480 = 343 →
  (∏ q ∈ c.primeFactors, (1+q^c.factorization q)) < t →
  (∀ w ∈ S, 1+w ≠ 8*t) →
  (∃ w ∈ S, w % 480 = 223 ∧ (1+w = 128*t ∨ 1+w = 2048*t)) ∨
  (∃ w ∈ S, ∃ v : ℕ, 15 ≤ v ∧ v % 4 = 3 ∧ w % 480 = 223 ∧ 1+w = 2^v*t) ∨
  (∃ w ∈ S, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ t ∧ (r ∣ c ∨ r ∈ S) ∧ t*r ∣ 1+w)

/-- Low segments whose maximal eightfold ladder of length at most 4 is entered
by a low-multiplier supplier. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) →
    (∀ i < L, g i % 480 = 223 ∧ 1 + g i = M i * g (i+1) ∧ (M i = 128 ∨ M i = 2048)) →
    (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s ∈ S, 1 + s ≠ 128 * g 0 ∧ 1 + s ≠ 2048 * g 0) →
    (∃ m : ℕ, ∃ e : ℕ → ℕ, 1 ≤ m ∧ m ≤ 4 ∧ e 0 = g 0 ∧
      (∀ k ≤ m, e k ∈ S) ∧ (∀ k < m, 1 + e (k+1) = 8 * e k) ∧
      e m % 480 = 343 ∧ (∀ w ∈ S, 1 + w ≠ 8 * e m) ∧
      ∃ w ∈ S, w % 480 = 223 ∧ (1 + w = 128 * e m ∨ 1 + w = 2048 * e m)) →
    ((range L).filter (fun i => i+4 < L ∧ M i ≠ M (i+1) ∧ M (i+1) = M (i+2) ∧
      M (i+2) ≠ M (i+3) ∧ M (i+3) ≠ M (i+4))).card ≤ K

/-- Low segments whose maximal eightfold ladder of length at most 4 is entered
by a high stationary jump. -/
def H3 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) →
    (∀ i < L, g i % 480 = 223 ∧ 1 + g i = M i * g (i+1) ∧ (M i = 128 ∨ M i = 2048)) →
    (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s ∈ S, 1 + s ≠ 128 * g 0 ∧ 1 + s ≠ 2048 * g 0) →
    (∃ m : ℕ, ∃ e : ℕ → ℕ, 1 ≤ m ∧ m ≤ 4 ∧ e 0 = g 0 ∧
      (∀ k ≤ m, e k ∈ S) ∧ (∀ k < m, 1 + e (k+1) = 8 * e k) ∧
      e m % 480 = 343 ∧ (∀ w ∈ S, 1 + w ≠ 8 * e m) ∧
      ∃ w ∈ S, ∃ v : ℕ, 15 ≤ v ∧ v % 4 = 3 ∧ w % 480 = 223 ∧ 1 + w = 2^v * e m) →
    ((range L).filter (fun i => i+4 < L ∧ M i ≠ M (i+1) ∧ M (i+1) = M (i+2) ∧
      M (i+2) ≠ M (i+3) ∧ M (i+3) ≠ M (i+4))).card ≤ K

/-- Low segments whose maximal eightfold ladder of length at most 4 is entered
by a mixed-factor supplier. -/
def H4 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
  ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
    let b := 2^a*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    5 ≤ a → 4 ≤ S.card → S ⊆ Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
    u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
    ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) →
    (∀ i < L, g i % 480 = 223 ∧ 1 + g i = M i * g (i+1) ∧ (M i = 128 ∨ M i = 2048)) →
    (∏ p ∈ c.primeFactors, (1+p^c.factorization p)) < g 0 →
    (∀ s ∈ S, 1 + s ≠ 128 * g 0 ∧ 1 + s ≠ 2048 * g 0) →
    (∃ m : ℕ, ∃ e : ℕ → ℕ, 1 ≤ m ∧ m ≤ 4 ∧ e 0 = g 0 ∧
      (∀ k ≤ m, e k ∈ S) ∧ (∀ k < m, 1 + e (k+1) = 8 * e k) ∧
      e m % 480 = 343 ∧ (∀ w ∈ S, 1 + w ≠ 8 * e m) ∧
      ∃ w ∈ S, ∃ r : ℕ, r.Prime ∧ r ≠ 2 ∧ r ≠ e m ∧ (r ∣ c ∨ r ∈ S) ∧ e m * r ∣ 1 + w) →
    ((range L).filter (fun i => i+4 < L ∧ M i ≠ M (i+1) ∧ M (i+1) = M (i+2) ∧
      M (i+2) ≠ M (i+3) ∧ M (i+3) ≠ M (i+4))).card ≤ K

theorem prime_mod_seven_ne_zero {p : ℕ} (hp : p.Prime) (h7 : 7 < p) : p % 7 ≠ 0 := by
  intro h
  have hd : 7 ∣ p := Nat.dvd_of_mod_eq_zero h
  rcases (Nat.dvd_prime hp).mp hd with h1 | h2 <;> omega

theorem start_mod_seven_ne_six {p q M : ℕ} (hq : q.Prime)
    (hp480 : p % 480 = 223) (hedge : 1 + p = M * q) (hM : M = 128 ∨ M = 2048) :
    p % 7 ≠ 6 := by
  intro h6
  have h7 : 7 ∣ M * q := by
    rw [← hedge]
    exact Nat.dvd_of_mod_eq_zero (by omega)
  have h7p : Nat.Prime 7 := by decide
  rcases h7p.dvd_mul.mp h7 with hM7 | hq7
  · rcases hM with rfl | rfl <;> omega
  · have hqeq : q = 7 := ((Nat.dvd_prime hq).mp hq7).resolve_left (by decide) |>.symm
    subst hqeq
    rcases hM with rfl | rfl <;> omega

theorem step_mod_seven {x y : ℕ} (h : 1 + y = 8 * x) : y % 7 = (x % 7 + 6) % 7 := by
  omega

theorem step_mod_480 {x y : ℕ} (hx : x % 480 = 223 ∨ x % 480 = 343) (h : 1 + y = 8 * x) :
    y % 480 = 343 ∧ x < y := by
  rcases hx with hx | hx <;> omega

theorem no_five_eightfold {a0 a1 a2 a3 a4 a5 : ℕ}
    (h0 : a0 % 7 ≠ 0) (h06 : a0 % 7 ≠ 6)
    (h1 : a1 % 7 ≠ 0) (h2 : a2 % 7 ≠ 0) (h3 : a3 % 7 ≠ 0) (h4 : a4 % 7 ≠ 0) (h5 : a5 % 7 ≠ 0)
    (e1 : 1 + a1 = 8 * a0) (e2 : 1 + a2 = 8 * a1) (e3 : 1 + a3 = 8 * a2)
    (e4 : 1 + a4 = 8 * a3) (e5 : 1 + a5 = 8 * a4) : False := by
  have m1 := step_mod_seven e1
  have m2 := step_mod_seven e2
  have m3 := step_mod_seven e3
  have m4 := step_mod_seven e4
  have m5 := step_mod_seven e5
  clear e1 e2 e3 e4 e5
  omega

theorem maximal_eightfold_ladder {S : Finset ℕ}
    (hprime : ∀ p ∈ S, p.Prime)
    {p q M s1 : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (hs1S : s1 ∈ S)
    (hp480 : p % 480 = 223) (hedge : 1 + p = M * q) (hM : M = 128 ∨ M = 2048)
    (hs1 : 1 + s1 = 8 * p) :
    ∃ m : ℕ, ∃ e : ℕ → ℕ, 1 ≤ m ∧ m ≤ 4 ∧ e 0 = p ∧
      (∀ k ≤ m, e k ∈ S) ∧ (∀ k < m, 1 + e (k+1) = 8 * e k) ∧
      e m % 480 = 343 ∧ p < e m ∧ (∀ w ∈ S, 1 + w ≠ 8 * e m) := by
  have hp7 : p % 7 ≠ 0 := prime_mod_seven_ne_zero (hprime p hpS) (by omega)
  have hp6 : p % 7 ≠ 6 := start_mod_seven_ne_six (hprime q hqS) hp480 hedge hM
  obtain ⟨hs1_480, hlt1⟩ := step_mod_480 (Or.inl hp480) hs1
  have hs1_7 : s1 % 7 ≠ 0 := prime_mod_seven_ne_zero (hprime s1 hs1S) (by omega)
  by_cases h2 : ∃ s2 ∈ S, 1 + s2 = 8 * s1
  · obtain ⟨s2, hs2S, hs2⟩ := h2
    obtain ⟨hs2_480, hlt2⟩ := step_mod_480 (Or.inr hs1_480) hs2
    have hs2_7 : s2 % 7 ≠ 0 := prime_mod_seven_ne_zero (hprime s2 hs2S) (by omega)
    by_cases h3 : ∃ s3 ∈ S, 1 + s3 = 8 * s2
    · obtain ⟨s3, hs3S, hs3⟩ := h3
      obtain ⟨hs3_480, hlt3⟩ := step_mod_480 (Or.inr hs2_480) hs3
      have hs3_7 : s3 % 7 ≠ 0 := prime_mod_seven_ne_zero (hprime s3 hs3S) (by omega)
      by_cases h4 : ∃ s4 ∈ S, 1 + s4 = 8 * s3
      · obtain ⟨s4, hs4S, hs4⟩ := h4
        obtain ⟨hs4_480, hlt4⟩ := step_mod_480 (Or.inr hs3_480) hs4
        have hs4_7 : s4 % 7 ≠ 0 := prime_mod_seven_ne_zero (hprime s4 hs4S) (by omega)
        have hno5 : ∀ w ∈ S, 1 + w ≠ 8 * s4 := by
          intro s5 hs5S hs5
          obtain ⟨hs5_480, _⟩ := step_mod_480 (Or.inr hs4_480) hs5
          have hs5_7 : s5 % 7 ≠ 0 := prime_mod_seven_ne_zero (hprime s5 hs5S) (by omega)
          exact no_five_eightfold hp7 hp6 hs1_7 hs2_7 hs3_7 hs4_7 hs5_7 hs1 hs2 hs3 hs4 hs5
        refine ⟨4, fun k => match k with | 0 => p | 1 => s1 | 2 => s2 | 3 => s3 | _ => s4,
          by omega, by omega, rfl, ?_, ?_, hs4_480,
          hlt1.trans (hlt2.trans (hlt3.trans hlt4)), hno5⟩
        · intro k hk
          interval_cases k <;> assumption
        · intro k hk
          interval_cases k <;> assumption
      · refine ⟨3, fun k => match k with | 0 => p | 1 => s1 | 2 => s2 | _ => s3,
          by omega, by omega, rfl, ?_, ?_, hs3_480,
          hlt1.trans (hlt2.trans hlt3), fun w hw hEq => h4 ⟨w, hw, hEq⟩⟩
        · intro k hk
          interval_cases k <;> assumption
        · intro k hk
          interval_cases k <;> assumption
    · refine ⟨2, fun k => match k with | 0 => p | 1 => s1 | _ => s2,
        by omega, by omega, rfl, ?_, ?_, hs2_480,
        hlt1.trans hlt2, fun w hw hEq => h3 ⟨w, hw, hEq⟩⟩
      · intro k hk
        interval_cases k <;> assumption
      · intro k hk
        interval_cases k <;> assumption
  · refine ⟨1, fun k => match k with | 0 => p | _ => s1,
      by omega, by omega, rfl, ?_, ?_, hs1_480,
      hlt1, fun w hw hEq => h2 ⟨w, hw, hEq⟩⟩
    · intro k hk
      interval_cases k <;> assumption
    · intro k hk
      interval_cases k <;> assumption

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro supplier lowIn highIn forkIn c odd powerful
  obtain ⟨A, hA⟩ := lowIn c odd powerful
  obtain ⟨B, hB⟩ := highIn c odd powerful
  obtain ⟨C, hC⟩ := forkIn c odd powerful
  refine ⟨max A (max B C), ?_⟩
  intro a S b u a5 four sub prime balance L g M member chain above noLow eight
  by_cases hL : L = 0
  · subst hL
    simp
  have hLpos : 0 < L := Nat.pos_of_ne_zero hL
  obtain ⟨s1, hs1S, _, hs1eq⟩ := eight
  obtain ⟨hg0_480, hg0_edge, hg0_M⟩ := chain 0 hLpos
  obtain ⟨m, e, hm1, hm4, he0, heS, hestep, hm343, hgt, hmax⟩ :=
    maximal_eightfold_ladder (fun p hp => (prime p hp).1)
      (member 0 (by omega)) (member 1 (by omega)) hs1S hg0_480 hg0_edge hg0_M hs1eq
  have habove : (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) < e m := above.trans hgt
  rcases supplier a c S (by omega) odd prime balance (e m) (heS m le_rfl) hm343 habove hmax with
      hlow | hhigh | hfork
  · exact (hA a S a5 four sub prime balance L g M member chain above noLow
      ⟨m, e, hm1, hm4, he0, heS, hestep, hm343, hmax, hlow⟩).trans (le_max_left ..)
  · exact (hB a S a5 four sub prime balance L g M member chain above noLow
      ⟨m, e, hm1, hm4, he0, heS, hestep, hm343, hmax, hhigh⟩).trans
      ((le_max_left ..).trans (le_max_right ..))
  · exact (hC a S a5 four sub prime balance L g M member chain above noLow
      ⟨m, e, hm1, hm4, he0, heS, hestep, hm343, hmax, hfork⟩).trans
      ((le_max_right ..).trans (le_max_right ..))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
