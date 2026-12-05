import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3

open ArithmeticFunction

theorem omega_chain_bound {x B : ℕ} (hx : 1 < x) (hB : 0 < B) (m : ℕ)
    (hm : Odd m)
    (hb : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ B) :
    m ≤ B ^ cardFactors (x^m+1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h1 : m = 1
    · subst m
      exact Nat.one_le_pow _ _ hB
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime h1
    have hpm : p ∣ m := Nat.minFac_dvd m
    obtain ⟨t,eq⟩ := hpm
    have hot : Odd t := (Nat.odd_mul.mp (eq ▸ hm)).2
    have ht : 0 < t := by obtain ⟨k,hk⟩ := hot; omega
    have hlt : t < m := by rw [eq]; nlinarith [hp.one_lt]
    have hdiv : x^t+1 ∣ x^m+1 := by
      rw [eq, mul_comm p t, pow_mul]
      simpa using (Nat.odd_mul.mp (eq ▸ hm)).1.nat_add_dvd_pow_add_pow (x^t) 1
    have small := ih t hlt hot
      (fun r hr hd => hb r hr (hd.trans (eq ▸ dvd_mul_left t p)))
    obtain ⟨z,hz⟩ := hdiv
    have hdiv' : x^t+1 ∣ x^m+1 := ⟨z,hz⟩
    have bigger : x^t < x^m := Nat.pow_lt_pow_right hx hlt
    have hz1 : z ≠ 1 := by rintro rfl; simp at hz; omega
    have hz0 : z ≠ 0 := by rintro rfl; simp at hz
    have hpos : 0 < cardFactors z := Nat.pos_of_ne_zero fun h =>
      ((@cardFactors_eq_zero_iff_eq_zero_or_one z).mp h).elim hz0 hz1
    have cnt : cardFactors (x^t+1) + 1 ≤ cardFactors (x^m+1) := by
      rw [hz, cardFactors_mul (by positivity) hz0]
      omega
    calc m = p*t := eq
         _ ≤ B * B^(cardFactors (x^t+1)) := Nat.mul_le_mul (hb p hp (Nat.minFac_dvd m)) small
         _ = B^(cardFactors (x^t+1)+1) := by rw [pow_succ, mul_comm]
         _ ≤ B^(cardFactors (x^m+1)) := Nat.pow_le_pow_right hB cnt

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let a := padicValNat 2 n; ∀ t m : ℕ, Odd m → a = 2^t*m → t ≤ A ∧ padicValNat 3 a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let s := 2^(padicValNat 2 n)+1; cardFactors s - padicValNat 3 s ≤ A

def H4 : Prop := ∀ a : ℕ, padicValNat 3 (2^a+1) ≤ padicValNat 3 a + 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨T,hT⟩ ⟨B,hB⟩ ⟨K,hK⟩ hv
  refine ⟨2^T * (B+1)^(K+T+1), ?_⟩
  intro n hn hu he he4 h1 h2 h3 h4
  let a := padicValNat 2 n
  change a ≤ _
  by_cases ha : a = 0
  · simp [ha]
  obtain ⟨t,m,hm,hde⟩ := Nat.exists_eq_two_pow_mul_odd ha
  obtain ⟨ht,hv3⟩ := hT n hn hu he he4 h1 h2 h3 h4 t m hm hde
  have hcount := hK n hn hu he he4 h1 h2 h3 h4
  change cardFactors (2^a+1) - padicValNat 3 (2^a+1) ≤ K at hcount
  change padicValNat 3 a ≤ T at hv3
  have v := hv a
  have bound : cardFactors (2^a+1) ≤ K+T+1 := by omega
  have ind := omega_chain_bound (x := 2^(2^t)) (B := B+1)
    (Nat.one_lt_pow (by positivity) (by decide)) (by omega) m hm (fun p hp hd => by
      have hpa : p ∣ a := hde ▸ hd.trans (dvd_mul_left m _)
      exact Nat.le_succ_of_le (hB n hn hu he he4 h1 h2 h3 h4 p hp hpa))
  rw [← pow_mul, ← hde] at ind
  rw [hde]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht)
    (ind.trans (Nat.pow_le_pow_right (by omega) bound))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R3
