import OMAReductions.R_OeisA166944_conjecture_R1_H1_R1

/-! Split of the odd-index domination step inside one long phase.
A phase opens at an aligned index: a(K+1) = 2K, so d(K+2) = K and a(K+2) = 3K, and it
lasts until the next aligned index. Write x(m) = a(m) - (2m - 2) for the excess over the
lower barrier a(m) ≥ 2m - 2. Take an odd index n with increment g, 5 < g, 3g + 2 ≤ n,
inside the phase opened by K.
* If n - 2 ≤ 3K + 2 then g ≤ K = d(K+2) by size alone.
* Otherwise the phase is long: no aligned index up to 3K + 2. The increment g divides
  both n - 2 and x(n - 1), is odd and differs from n - 2, hence 2g ≤ x(n - 1). So it
  suffices that x(m) ≤ 2K throughout the phase. This holds for m ≤ 2K - 2 because
  a(m) ≤ 3m, and it survives unit increments.
The two hypotheses are what is left: inside a long phase, a nontrivial increment at an
even (first hypothesis) or odd (second hypothesis) index m ≥ 2K - 1 keeps x(m) ≤ 2K,
given that bound at all earlier indices of the phase. -/

namespace OMA.R_OeisA166944_conjecture_R1_H1_R1_H2_R1
open OeisA166944

/-- Inside a long phase opened by K, a nontrivial increment at an even index m ≥ 2K - 1
keeps the excess over the barrier at most 2K, if it was so earlier in the phase. -/
def H1 : Prop := ∀ K m : ℕ, a (K + 1) = 2 * K → K + 2 < m → 2 * K ≤ m + 1 →
  m % 2 = 0 → 1 < d m →
  (∀ j : ℕ, K < j → j + 2 ≤ m → a (j + 1) ≠ 2 * j) →
  (∀ j : ℕ, K < j → j ≤ 3 * K + 2 → a (j + 1) ≠ 2 * j) →
  (∀ j : ℕ, K + 2 ≤ j → j < m → a j + 2 ≤ 2 * j + 2 * K) →
  a m + 2 ≤ 2 * m + 2 * K

/-- Inside a long phase opened by K, a nontrivial increment at an odd index m ≥ 2K - 1
keeps the excess over the barrier at most 2K, if it was so earlier in the phase. -/
def H2 : Prop := ∀ K m : ℕ, a (K + 1) = 2 * K → K + 2 < m → 2 * K ≤ m + 1 →
  m % 2 = 1 → 1 < d m →
  (∀ j : ℕ, K < j → j + 2 ≤ m → a (j + 1) ≠ 2 * j) →
  (∀ j : ℕ, K < j → j ≤ 3 * K + 2 → a (j + 1) ≠ 2 * j) →
  (∀ j : ℕ, K + 2 ≤ j → j < m → a j + 2 ≤ 2 * j + 2 * K) →
  a m + 2 ≤ 2 * m + 2 * K

lemma a_even_step (k : ℕ) (hk : (k + 2) % 2 = 0) :
    a (k + 2) = a (k + 1) + Nat.gcd (k + 2) (a (k + 1)) := by
  rw [a]; simp [hk]

lemma a_odd_step (k : ℕ) (hk : (k + 2) % 2 = 1) :
    a (k + 2) = a (k + 1) + Nat.gcd k (a (k + 1)) := by
  rw [a]; simp [hk]

lemma d_odd (k : ℕ) (hk : (k + 2) % 2 = 1) : d (k + 2) = Nat.gcd k (a (k + 1)) := by
  change a (k + 2) - a (k + 1) = _
  rw [a_odd_step k hk]; simp

/-- Each step adds the positive increment. -/
lemma a_succ (k : ℕ) : a (k + 2) = a (k + 1) + d (k + 2) ∧ 0 < d (k + 2) := by
  have hd : d (k + 2) = a (k + 2) - a (k + 1) := rfl
  rcases Nat.mod_two_eq_zero_or_one (k + 2) with h | h
  · have hs := a_even_step k h
    have hpos : 0 < Nat.gcd (k + 2) (a (k + 1)) := Nat.gcd_pos_of_pos_left _ (by omega)
    omega
  · have hs := a_odd_step k h
    have hb := (OMA.R_OeisA166944_conjecture_R1_H1_R1.bounds (k + 1)).1
    have hpos : 0 < Nat.gcd k (a (k + 1)) := Nat.gcd_pos_of_pos_right _ (by omega)
    omega

/-- Lower barrier: a(m) ≥ 2m - 2 for m ≥ 1. -/
lemma barrier (m : ℕ) : 2 * (m + 1) ≤ a (m + 1) + 2 := by
  induction m with
  | zero => decide
  | succ m ih =>
    rcases m with _ | m
    · decide
    have hp := OMA.R_OeisA166944_conjecture_R1_H1_R1.parity m
    rcases Nat.mod_two_eq_zero_or_one (m + 1 + 2) with h | h
    · rw [a_even_step (m + 1) h]
      have hpos : 0 < Nat.gcd (m + 1 + 2) (a (m + 1 + 1)) :=
        Nat.gcd_pos_of_pos_left _ (by omega)
      have hp' : a (m + 1 + 1) % 2 = 1 := by
        rw [show m + 1 + 1 = m + 2 by omega]; omega
      omega
    · rw [a_odd_step (m + 1) h]
      have hp' : a (m + 1 + 1) % 2 = 0 := by
        rw [show m + 1 + 1 = m + 2 by omega]; omega
      by_cases heq : a (m + 1 + 1) = 2 * (m + 1)
      · rw [heq, Nat.gcd_eq_left (Dvd.intro_left 2 rfl)]
        rcases m with _ | m
        · exact absurd heq (by decide)
        · omega
      · have hpos : 0 < Nat.gcd (m + 1) (a (m + 1 + 1)) :=
          Nat.gcd_pos_of_pos_left _ (by omega)
        omega

/-- An odd-index increment that is at most a third of the shifted index is at most
half of the excess of the previous term over the barrier. -/
lemma excess (k : ℕ) (hodd : (k + 2) % 2 = 1) (h5 : 5 < d (k + 2))
    (hsize : 3 * d (k + 2) + 2 ≤ k + 2) : 2 * k + 2 * d (k + 2) ≤ a (k + 1) := by
  rcases k with _ | j
  · omega
  have hd := d_odd (j + 1) hodd
  have hgk : d (j + 1 + 2) ∣ j + 1 := by rw [hd]; exact Nat.gcd_dvd_left ..
  have hga : d (j + 1 + 2) ∣ a (j + 1 + 1) := by rw [hd]; exact Nat.gcd_dvd_right ..
  have hb := barrier (j + 1)
  have hp : a (j + 1 + 1) % 2 = 0 := by
    have := OMA.R_OeisA166944_conjecture_R1_H1_R1.parity j
    rw [show j + 1 + 1 = j + 2 by omega]; omega
  have godd : d (j + 1 + 2) % 2 = 1 := by
    by_contra h
    have h2 : 2 ∣ d (j + 1 + 2) := by omega
    have := h2.trans hgk
    omega
  have hle : 2 * (j + 1) ≤ a (j + 1 + 1) := by omega
  have hsub : d (j + 1 + 2) ∣ a (j + 1 + 1) - 2 * (j + 1) := Nat.dvd_sub hga (hgk.mul_left 2)
  obtain ⟨c, hc⟩ := hsub
  rcases c with _ | _ | c
  · have heq : a (j + 1 + 1) = 2 * (j + 1) := by omega
    have : d (j + 1 + 2) = j + 1 := by
      rw [hd, heq]; exact Nat.gcd_eq_left (dvd_mul_left _ _)
    omega
  · omega
  · have := Nat.mul_le_mul_left (d (j + 1 + 2)) (by omega : 2 ≤ c + 1 + 1)
    omega

/-- An aligned index is odd, at least 3, and carries the increment K at index K + 2. -/
lemma aligned_facts (K : ℕ) (hK : a (K + 1) = 2 * K) :
    3 ≤ K ∧ (K + 2) % 2 = 1 ∧ d (K + 2) = K := by
  have h3 : 3 ≤ K := by
    by_contra h
    have hlt : K < 3 := by omega
    interval_cases K
    · exact absurd hK (by decide)
    · exact absurd hK (by decide)
    · exact absurd hK (by decide)
  obtain ⟨j, rfl⟩ : ∃ j, K = j + 1 := ⟨K - 1, by omega⟩
  have hp := OMA.R_OeisA166944_conjecture_R1_H1_R1.parity j
  have hodd : (j + 1 + 2) % 2 = 1 := by
    rw [show j + 1 + 1 = j + 2 by omega] at hK
    omega
  refine ⟨h3, hodd, ?_⟩
  rw [d_odd (j + 1) hodd, hK]
  exact Nat.gcd_eq_left (dvd_mul_left _ _)

/-- Every index from 4 on has a last aligned index before it. -/
lemma last_aligned (m : ℕ) (hm : 4 ≤ m) :
    ∃ K : ℕ, K + 1 ≤ m ∧ a (K + 1) = 2 * K ∧
      ∀ j : ℕ, K < j → j + 1 ≤ m → a (j + 1) ≠ 2 * j := by
  induction m, hm using Nat.le_induction with
  | base => exact ⟨3, by omega, by decide, fun j h1 h2 => by omega⟩
  | succ m hm ih =>
    by_cases hal : a (m + 1) = 2 * m
    · exact ⟨m, by omega, hal, fun j h1 h2 => by omega⟩
    · obtain ⟨K, hK1, hK2, hK3⟩ := ih
      refine ⟨K, by omega, hK2, fun j h1 h2 => ?_⟩
      by_cases hj : j + 1 ≤ m
      · exact hK3 j h1 hj
      · have : j = m := by omega
        subst this
        exact hal

/-- Inside a long phase opened by K the excess over the barrier is at most 2K. -/
lemma phase_bound (hE : H1) (hO : H2) (K : ℕ) (hK : a (K + 1) = 2 * K)
    (hlong : ∀ j : ℕ, K < j → j ≤ 3 * K + 2 → a (j + 1) ≠ 2 * j) : ∀ m : ℕ, K + 2 ≤ m →
    (∀ j : ℕ, K < j → j + 2 ≤ m → a (j + 1) ≠ 2 * j) → a m + 2 ≤ 2 * m + 2 * K := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hfree
    by_cases hearly : m + 2 ≤ 2 * K
    · have hb := (OMA.R_OeisA166944_conjecture_R1_H1_R1.bounds m).2
      omega
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    obtain ⟨hK3, hKodd, hKd⟩ := aligned_facts K hK
    have hstep := a_succ k
    rcases Nat.eq_or_lt_of_le hm with heq | hlt
    · have hk : k = K := by omega
      subst hk
      omega
    have hist : ∀ j : ℕ, K + 2 ≤ j → j < k + 2 → a j + 2 ≤ 2 * j + 2 * K :=
      fun j hj hjm => ih j hjm hj (fun i h1 h2 => hfree i h1 (by omega))
    by_cases h1 : 1 < d (k + 2)
    · rcases Nat.mod_two_eq_zero_or_one (k + 2) with he | ho
      · exact hE K (k + 2) hK hlt (by omega) he h1 hfree hlong hist
      · exact hO K (k + 2) hK hlt (by omega) ho h1 hfree hlong hist
    · have hd1 : d (k + 2) = 1 := by omega
      have hb := hist (k + 1) (by omega) (by omega)
      omega

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R1_H1_R1.H2 := by
  intro hE hO n hn hodd h5 hsize
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  obtain ⟨K, hK1, hK2, hK3⟩ := last_aligned k (by omega)
  obtain ⟨hK3', hKodd, hKd⟩ := aligned_facts K hK2
  by_cases hshort : k ≤ 3 * K + 2
  · exact ⟨K + 2, by omega, by omega, by omega⟩
  · have hb := phase_bound hE hO K hK2 (fun j h1 h2 => hK3 j h1 (by omega)) (k + 1) (by omega)
      (fun j h1 h2 => hK3 j h1 (by omega))
    have hex := excess k hodd h5 hsize
    exact ⟨K + 2, by omega, by omega, by omega⟩

end OMA.R_OeisA166944_conjecture_R1_H1_R1_H2_R1
