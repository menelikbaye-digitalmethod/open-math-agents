import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3

/-! Seventy-three newly found cyclotomic seed-chain exclusions and four previously reported numerical exclusions (team note #310602), all certified in Lean. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (setup5)

-- Same odd-half divisibility identity as the merged R1.H2...H2.R1 reduction.
private theorem half_div {m d : ℕ} (hm : m % 4 = 2) (hd : d ∣ m / 2) :
    4 ^ d + 1 ∣ 2 ^ m + 1 := by
  obtain ⟨k, hk⟩ := hd
  have ho : Odd (d * k) := Nat.odd_iff.mpr (by omega)
  have h := Odd.nat_add_dvd_pow_add_pow (4 ^ d) 1 (Nat.Odd.of_mul_right ho)
  rw [one_pow] at h
  have hmk : m = 2 * (d * k) := by omega
  rw [hmk, pow_mul, pow_mul]
  exact h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem extended_sieve {m e z d : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hz : z.Prime)
    (hl : z ∈ ({23, 41, 53, 97} : Finset ℕ))
    (E : (2 ^ m + 1) * (1 + z ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * z ^ e * ∏ p ∈ P, p) (hm : m % 4 = 2)
    (hd : d ∈ ({1129, 1153, 1201, 1217, 1249, 1289, 1297, 1321, 1361, 1409, 1481, 1489, 1601, 1609, 1657, 1697, 1721, 1753, 1777, 1873, 1889, 1993, 2017, 2081, 2089, 2113, 2137, 2153, 2273, 2281, 2297, 2377, 2393, 2417, 2441, 2473, 2593, 2609, 2617, 2633, 2689, 2713, 2729, 2753, 2777, 2801, 2833, 2857, 2953, 2969, 3001, 3049, 3089, 3121, 3137, 3169, 3209, 3257, 3313, 3329, 3361, 3449, 3457, 3529, 3593, 3673, 3697, 3769, 3793, 3833, 3881, 3889, 3929, 1009, 1033, 1049, 1097} : Finset ℕ)) : ¬ d ∣ m / 2 := by
  intro hdm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hl
  have hz7 : 7 ≤ z := by omega
  obtain ⟨_, _, h5, h3⟩ := setup5 hP hz hz7 E hm
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ e → c ∈ ({z} : Finset ℕ) :=
    fun c hc h => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow h))
  obtain ⟨hnxt, hroot, _⟩ := facts hP hK E
  have hroot' (q : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z) (h : q ∣ 4 ^ d + 1) : q ∈ P :=
    hroot q hp h2 (by simpa using hne) (h.trans (half_div hm hdm))
  have hnxt' (q p : ℕ) (hp : q.Prime) (h2 : q ≠ 2) (hne : q ≠ z) (h : q ∣ p + 1) (hmem : p ∈ P) : q ∈ P :=
    hnxt q hp h2 (by simpa using hne) p hmem h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hq0 := hroot' 4517 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 4517 hq0 (by decide)
    omega
  · have hq0 := hroot' 152197 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 76099 152197 (by norm_num) (by decide) (by omega) (by decide) hq0
    exact h5 76099 hq1 (by decide)
  · have hq0 := hroot' 2786321 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 2786321 hq0 (by decide)
    omega
  · have hq0 := hroot' 116833 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 58417 116833 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 29209 58417 (by norm_num) (by decide) (by omega) (by decide) hq1
    exact h5 29209 hq2 (by decide)
  · have hq0 := hroot' 529577 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 529577 hq0 (by decide)
    omega
  · have hq0 := hroot' 10313 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 10313 hq0 (by decide)
    omega
  · have hq0 := hroot' 5189 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 5189 hq0 (by decide)
  · have hq0 := hroot' 592880653 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 47 592880653 (by norm_num) (by decide) (by omega) (by decide) hq0
    have := h3 47 hq1 (by decide)
    omega
  · have hq0 := hroot' 157877 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 157877 hq0 (by decide)
    omega
  · have hq0 := hroot' 11273 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 11273 hq0 (by decide)
    omega
  · have hq0 := hroot' 3424073 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 3424073 hq0 (by decide)
    omega
  · have hq0 := hroot' 59561 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 59561 hq0 (by decide)
    omega
  · have hq0 := hroot' 12809 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 12809 hq0 (by decide)
  · have hq0 := hroot' 19309 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 19309 hq0 (by decide)
  · have hq0 := hroot' 26513 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 26513 hq0 (by decide)
    omega
  · have hq0 := hroot' 13577 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 13577 hq0 (by decide)
    omega
  · have hq0 := hroot' 96377 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 96377 hq0 (by decide)
    omega
  · have hq0 := hroot' 7013 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 7013 hq0 (by decide)
    omega
  · have hq0 := hroot' 7109 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 7109 hq0 (by decide)
  · have hq0 := hroot' 44953 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 19 44953 (by norm_num) (by decide) (by omega) (by decide) hq0
    exact h5 19 hq1 (by decide)
  · have hq0 := hroot' 45337 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 22669 45337 (by norm_num) (by decide) (by omega) (by decide) hq0
    exact h5 22669 hq1 (by decide)
  · have hq0 := hroot' 1299437 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 1299437 hq0 (by decide)
    omega
  · have hq0 := hroot' 8069 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 8069 hq0 (by decide)
  · have hq0 := hroot' 41621 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 41621 hq0 (by decide)
    omega
  · have hq0 := hroot' 83561 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 83561 hq0 (by decide)
    omega
  · have hq0 := hroot' 189662881 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 94831441 189662881 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 79 94831441 (by norm_num) (by decide) (by omega) (by decide) hq1
    exact h5 79 hq2 (by decide)
  · have hq0 := hroot' 641101 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 11 641101 (by norm_num) (by decide) (by omega) (by decide) hq0
    have := h3 11 hq1 (by decide)
    omega
  · have hq0 := hroot' 51673 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 3691 51673 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 71 3691 (by norm_num) (by decide) (by omega) (by decide) hq1
    have := h3 71 hq2 (by decide)
    omega
  · have hq0 := hroot' 27277 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 593 27277 (by norm_num) (by decide) (by omega) (by decide) hq0
    have := h3 593 hq1 (by decide)
    omega
  · have hq0 := hroot' 164233 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 11731 164233 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 419 11731 (by norm_num) (by decide) (by omega) (by decide) hq1
    exact h5 419 hq2 (by decide)
  · have hq0 := hroot' 275641 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 283 275641 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 71 283 (by norm_num) (by decide) (by omega) (by decide) hq1
    have := h3 71 hq2 (by decide)
    omega
  · have hq0 := hroot' 237701 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 237701 hq0 (by decide)
    omega
  · have hq0 := hroot' 20464937 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 20464937 hq0 (by decide)
    omega
  · have hq0 := hroot' 48341 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 48341 hq0 (by decide)
    omega
  · have hq0 := hroot' 380797 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 11 380797 (by norm_num) (by decide) (by omega) (by decide) hq0
    have := h3 11 hq1 (by decide)
    omega
  · have hq0 := hroot' 4540429 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 4540429 hq0 (by decide)
  · have hq0 := hroot' 19115597 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 19115597 hq0 (by decide)
    omega
  · have hq0 := hroot' 52181 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 52181 hq0 (by decide)
    omega
  · have hq0 := hroot' 73277 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 73277 hq0 (by decide)
    omega
  · have hq0 := hroot' 4202269 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 4202269 hq0 (by decide)
  · have hq0 := hroot' 548557 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 157 548557 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 79 157 (by norm_num) (by decide) (by omega) (by decide) hq1
    exact h5 79 hq2 (by decide)
  · have hq0 := hroot' 10853 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 10853 hq0 (by decide)
    omega
  · have hq0 := hroot' 54581 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 54581 hq0 (by decide)
    omega
  · have hq0 := hroot' 99109 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 99109 hq0 (by decide)
  · have hq0 := hroot' 2288249 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 2288249 hq0 (by decide)
  · have hq0 := hroot' 22409 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 22409 hq0 (by decide)
  · have hq0 := hroot' 45329 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 45329 hq0 (by decide)
  · have hq0 := hroot' 1279937 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 1279937 hq0 (by decide)
    omega
  · have hq0 := hroot' 11813 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 11813 hq0 (by decide)
    omega
  · have hq0 := hroot' 23753 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 23753 hq0 (by decide)
    omega
  · have hq0 := hroot' 48017 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 48017 hq0 (by decide)
    omega
  · have hq0 := hroot' 12197 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 12197 hq0 (by decide)
    omega
  · have hq0 := hroot' 17273689 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 17273689 hq0 (by decide)
  · have hq0 := hroot' 162293 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 162293 hq0 (by decide)
    omega
  · have hq0 := hroot' 25097 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 25097 hq0 (by decide)
    omega
  · have hq0 := hroot' 126761 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 126761 hq0 (by decide)
    omega
  · have hq0 := hroot' 77017 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 397 77017 (by norm_num) (by decide) (by omega) (by decide) hq0
    have hq2 := hnxt' 199 397 (by norm_num) (by decide) (by omega) (by decide) hq1
    exact h5 199 hq2 (by decide)
  · have hq0 := hroot' 860772989 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 860772989 hq0 (by decide)
  · have hq0 := hroot' 6692261 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 6692261 hq0 (by decide)
    omega
  · have hq0 := hroot' 25846357 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 17 25846357 (by norm_num) (by decide) (by omega) (by decide) hq0
    have := h3 17 hq1 (by decide)
    omega
  · have hq0 := hroot' 148784749 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 148784749 hq0 (by decide)
  · have hq0 := hroot' 41389 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 41389 hq0 (by decide)
  · have hq0 := hroot' 13829 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 13829 hq0 (by decide)
  · have hq0 := hroot' 84697 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 42349 84697 (by norm_num) (by decide) (by omega) (by decide) hq0
    exact h5 42349 hq1 (by decide)
  · have hq0 := hroot' 71861 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 71861 hq0 (by decide)
    omega
  · have hq0 := hroot' 187469921 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 187469921 hq0 (by decide)
    omega
  · have hq0 := hroot' 621097 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have hq1 := hnxt' 79 621097 (by norm_num) (by decide) (by omega) (by decide) hq0
    exact h5 79 hq1 (by decide)
  · have hq0 := hroot' 15077 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 15077 hq0 (by decide)
    omega
  · have hq0 := hroot' 15173 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 15173 hq0 (by decide)
    omega
  · have hq0 := hroot' 20360897 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 20360897 hq0 (by decide)
    omega
  · have hq0 := hroot' 124193 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 124193 hq0 (by decide)
    omega
  · have hq0 := hroot' 108893 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 108893 hq0 (by decide)
    omega
  · have hq0 := hroot' 181079753 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 181079753 hq0 (by decide)
    omega
  · have hq0 := hroot' 12109 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 12109 hq0 (by decide)
  · have hq0 := hroot' 4133 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 4133 hq0 (by decide)
    omega
  · have hq0 := hroot' 4640777 (by norm_num) (by decide) (by omega) (by decide +kernel)
    have := h3 4640777 hq0 (by decide)
    omega
  · have hq0 := hroot' 114089 (by norm_num) (by decide) (by omega) (by decide +kernel)
    exact h5 114089 hq0 (by decide)


/-- Finite residual index range after the certified exclusions. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 127 < p → p % 8 = 1 →
    p ∉ ({137, 193, 233, 241, 257, 281, 313, 337, 401, 409, 433, 449, 457, 521, 569, 577, 601, 617, 641, 673, 761, 809, 881, 929, 937} : Finset ℕ) → p ≤ 4000 →
    p ∉ ({1129, 1153, 1201, 1217, 1249, 1289, 1297, 1321, 1361, 1409, 1481, 1489, 1601, 1609, 1657, 1697, 1721, 1753, 1777, 1873, 1889, 1993, 2017, 2081, 2089, 2113, 2137, 2153, 2273, 2281, 2297, 2377, 2393, 2417, 2441, 2473, 2593, 2609, 2617, 2633, 2689, 2713, 2729, 2753, 2777, 2801, 2833, 2857, 2953, 2969, 3001, 3049, 3089, 3121, 3137, 3169, 3209, 3257, 3313, 3329, 3361, 3449, 3457, 3529, 3593, 3673, 3697, 3769, 3793, 3833, 3881, 3889, 3929, 1009, 1033, 1049, 1097} : Finset ℕ) →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

/-- The unbounded prime-index tail. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 4000 < p → p % 8 = 1 →
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime →
    z ∈ ({23, 41, 53, 97} : Finset ℕ) →
    (∀ q, q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n ↔ q = z) →
    n.factorization z % 32 = 0 →
    padicValNat 2 n % 20 ≠ 10 → padicValNat 2 n % 28 ≠ 14 →
    padicValNat 2 n % 4 = 2 →
    p ∣ padicValNat 2 n / 2 → padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3.H2 := by
  intro h1 h2 p hp hp127 hp8 hold
  by_cases hlarge : 4000 < p
  · exact h2 p hp hlarge hp8
  by_cases hnew : p ∈ ({1129, 1153, 1201, 1217, 1249, 1289, 1297, 1321, 1361, 1409, 1481, 1489, 1601, 1609, 1657, 1697, 1721, 1753, 1777, 1873, 1889, 1993, 2017, 2081, 2089, 2113, 2137, 2153, 2273, 2281, 2297, 2377, 2393, 2417, 2441, 2473, 2593, 2609, 2617, 2633, 2689, 2713, 2729, 2753, 2777, 2801, 2833, 2857, 2953, 2969, 3001, 3049, 3089, 3121, 3137, 3169, 3209, 3257, 3313, 3329, 3361, 3449, 3457, 3529, 3593, 3673, 3697, 3769, 3793, 3833, 3881, 3889, 3929, 1009, 1033, 1049, 1097} : Finset ℕ)
  · refine ⟨0, ?_⟩
    intro n hn z hz hz4 hS he h20 h28 hm hpd
    obtain ⟨hzn, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
    obtain ⟨hP, E⟩ := kernel_balance_one hn
      (Nat.mem_primeFactors.mpr ⟨hz, hzn, hn.2.ne'⟩) ((hS z).mpr rfl).2.1 hs
    rw [Nat.factorization_def n Nat.prime_two] at E
    exact False.elim (extended_sieve hP hz hz4 E hm hnew hpd)
  · exact h1 p hp hp127 hp8 hold (by omega) hnew

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R3_H2_R1
