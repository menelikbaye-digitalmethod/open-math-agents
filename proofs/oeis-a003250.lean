import OMAStatements.S_oeis_a003250
import Mathlib

/-!
Proof of Schmidt's conjecture for A003250.

Write phi for the golden ratio, k = A003234(n), K = floor(k phi), f = k phi - K. Then
A001950(j) = j + floor(j phi) and A003231(j) = 2 j + floor(j phi). One finds
(K + k) phi = 2K + k + f (2 - phi) and (2k + K) phi = 3K + k + f (3 - phi), so the defining
equation of A003234 gives 1 ≤ f (3 - phi). With m = 3k - K - 1 one has
m phi - (2K - k + 1) = f (phi + 2) - (phi + 1), which lies in [0, 1) because
(3 - phi)(phi + 1) = phi + 2, so
A001950(m) = 2k + K = A003231(k), and m = floor((3 - phi) k). Uniqueness of m holds because
A001950 is strictly increasing. If the index n - 1 were beyond the number of elements with the
property (it is not, but this need not be proved), Nat.nth gives k = 0 and both sides are 0.
-/

namespace A003250

open OMA.S_oeis_a003250

open scoped goldenRatio

theorem phi_sq : φ ^ 2 = φ + 1 := Real.goldenRatio_sq
theorem phi_gt : (1 : ℝ) < φ := Real.one_lt_goldenRatio
theorem phi_lt : φ < 2 := Real.goldenRatio_lt_two

theorem B_eq (j : ℕ) : (B j : ℤ) = j + ⌊(j : ℝ) * φ⌋ := by
  have h0 : (0 : ℝ) ≤ (j : ℝ) * φ ^ 2 := by positivity
  unfold B
  rw [Int.natCast_floor_eq_floor h0]
  have : (j : ℝ) * φ ^ 2 = (j : ℝ) * φ + (j : ℕ) := by rw [phi_sq]; ring
  rw [this, Int.floor_add_natCast]; ring

theorem C_eq (j : ℕ) : (C j : ℤ) = 2 * j + ⌊(j : ℝ) * φ⌋ := by
  have h0 : (0 : ℝ) ≤ (j : ℝ) * (Real.sqrt 5 + 5) / 2 := by positivity
  unfold C
  rw [Int.natCast_floor_eq_floor h0]
  have : (j : ℝ) * (Real.sqrt 5 + 5) / 2 = (j : ℝ) * φ + ((2 * j : ℕ) : ℝ) := by
    unfold Real.goldenRatio; push_cast; ring
  rw [this, Int.floor_add_natCast]; push_cast; ring

theorem B_strictMono : StrictMono B := by
  intro x y hxy
  have h1 := B_eq x
  have h2 := B_eq y
  have h3 : ⌊(x : ℝ) * φ⌋ ≤ ⌊(y : ℝ) * φ⌋ := by
    apply Int.floor_le_floor
    have : (x : ℝ) ≤ y := by exact_mod_cast hxy.le
    nlinarith [phi_gt]
  omega

theorem L1 (k K : ℝ) (h1 : K ≤ k * φ) (h2 : k * φ < K + 1) :
    2 * K + k ≤ (K + k) * φ ∧ (K + k) * φ < 2 * K + k + 1 := by
  have e : (K + k) * φ - (2 * K + k) = (k * φ - K) * (2 - φ) := by
    linear_combination k * phi_sq
  have a1 : 0 ≤ (k * φ - K) * (2 - φ) :=
    mul_nonneg (by linarith) (by linarith [phi_lt])
  have a2 : (k * φ - K) * (2 - φ) < 1 := by nlinarith [phi_gt, phi_lt]
  constructor <;> linarith

theorem L2 (k K : ℝ) : (2 * k + K) * φ - (3 * K + k) = (k * φ - K) * (3 - φ) := by
  linear_combination k * phi_sq

theorem L3 (k K : ℝ) (h2 : k * φ < K + 1) (h : 1 ≤ (k * φ - K) * (3 - φ)) :
    (3 * k - K - 1 ≤ (3 - φ) * k ∧ (3 - φ) * k < 3 * k - K - 1 + 1) ∧
    (2 * K - k + 1 ≤ (3 * k - K - 1) * φ ∧ (3 * k - K - 1) * φ < 2 * K - k + 1 + 1) := by
  have hs := phi_sq
  have hpos : 0 < k * φ - K := by
    by_contra hc
    have : (k * φ - K) * (3 - φ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [phi_lt])
    linarith
  have e : (3 * k - K - 1) * φ - (2 * K - k + 1) = (k * φ - K) * (φ + 2) - (φ + 1) := by
    linear_combination (-k) * hs
  -- (k φ - K)(3 - φ) ≥ 1 and (3 - φ)(φ + 1) = φ + 2
  have e2 : (3 - φ) * (φ + 1) = φ + 2 := by linear_combination (-1 : ℝ) * hs
  have a1 : (φ + 1) ≤ (k * φ - K) * (φ + 2) := by
    have : (φ + 1) * 1 ≤ (φ + 1) * ((k * φ - K) * (3 - φ)) :=
      mul_le_mul_of_nonneg_left h (by linarith [phi_gt])
    calc φ + 1 = (φ + 1) * 1 := by ring
      _ ≤ (φ + 1) * ((k * φ - K) * (3 - φ)) := this
      _ = (k * φ - K) * ((3 - φ) * (φ + 1)) := by ring
      _ = (k * φ - K) * (φ + 2) := by rw [e2]
  have a2 : (k * φ - K) * (φ + 2) < 1 * (φ + 2) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith [phi_gt])
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- If some `m0` satisfies the defining equation, it is the unique one and equals `a n`. -/
theorem key (n m0 : ℕ) (h : B m0 = C (s n)) :
    (∃! m : ℕ, B m = C (s n)) ∧ a n = m0 := by
  have hu : ∀ m : ℕ, B m = C (s n) → m = m0 := fun m hm =>
    B_strictMono.injective (hm.trans h.symm)
  refine ⟨⟨m0, h, hu⟩, ?_⟩
  have : {m : ℕ | B m = C (s n)} = {m0} := by
    ext m; constructor
    · intro hm; exact hu m hm
    · intro hm; rw [Set.mem_singleton_iff.mp hm]; exact h
  unfold a; rw [this]; exact csInf_singleton m0

theorem main : ∀ n : ℕ, 1 ≤ n →
    (∃! m : ℕ, B m = C (s n)) ∧ (a n : ℤ) = ⌊(3 - φ) * (s n : ℝ)⌋ := by
  intro n _
  by_cases hP : P (s n)
  · obtain ⟨hk0, hk⟩ := hP
    set k := s n with hkdef
    set K : ℤ := ⌊(k : ℝ) * φ⌋ with hK
    have h1 : (K : ℝ) ≤ (k : ℝ) * φ := Int.floor_le _
    have h2 : (k : ℝ) * φ < K + 1 := Int.lt_floor_add_one _
    have hBk : (B k : ℤ) = k + K := B_eq k
    have hCk : (C k : ℤ) = 2 * k + K := C_eq k
    have hf1 : ⌊((B k : ℕ) : ℝ) * φ⌋ = 2 * K + k := by
      have hc : ((B k : ℕ) : ℝ) = (K : ℝ) + k := by
        have : (((B k : ℕ) : ℤ) : ℝ) = ((k + K : ℤ) : ℝ) := by rw [hBk]
        push_cast at this; rw [this]; ring
      rw [hc, Int.floor_eq_iff]
      have := L1 k K h1 h2
      push_cast; exact this
    have hCB : (C (B k) : ℤ) = 4 * K + 3 * k := by rw [C_eq, hf1, hBk]; ring
    have hBC : (B (C k) : ℤ) = 4 * K + 3 * k + 1 := by rw [← hk]; push_cast; rw [hCB]
    have hf2 : ⌊((C k : ℕ) : ℝ) * φ⌋ = 3 * K + k + 1 := by
      have := B_eq (C k); rw [hBC, hCk] at this; linarith
    have hc2 : ((C k : ℕ) : ℝ) = 2 * (k : ℝ) + K := by
      have : (((C k : ℕ) : ℤ) : ℝ) = ((2 * k + K : ℤ) : ℝ) := by rw [hCk]
      push_cast at this; rw [this]
    have hge : (1 : ℝ) ≤ ((k : ℝ) * φ - K) * (3 - φ) := by
      have := Int.floor_le (((C k : ℕ) : ℝ) * φ)
      rw [hf2, hc2] at this
      push_cast at this
      have e := L2 k K
      linarith
    obtain ⟨⟨c1, c2⟩, c3, c4⟩ := L3 k K h2 hge
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hnn : 0 ≤ 3 * (k : ℤ) - K - 1 := by
      have : (K : ℝ) < 2 * k := by nlinarith [phi_lt]
      have : K < 2 * (k : ℤ) := by exact_mod_cast this
      have : (1 : ℤ) ≤ k := by exact_mod_cast hk0
      omega
    obtain ⟨m0, hm0⟩ := Int.eq_ofNat_of_zero_le hnn
    have hm0R : (m0 : ℝ) = 3 * (k : ℝ) - K - 1 := by
      have : ((m0 : ℤ) : ℝ) = ((3 * (k : ℤ) - K - 1 : ℤ) : ℝ) := by rw [← hm0]
      push_cast at this; exact this
    have hfm : ⌊(m0 : ℝ) * φ⌋ = 2 * K - k + 1 := by
      rw [hm0R, Int.floor_eq_iff]; push_cast; exact ⟨c3, c4⟩
    have hB : B m0 = C k := by
      have : (B m0 : ℤ) = (C k : ℤ) := by rw [B_eq, hfm, hCk, ← hm0]; ring
      exact_mod_cast this
    obtain ⟨hex, ha⟩ := key n m0 hB
    refine ⟨hex, ?_⟩
    rw [ha, ← hm0]
    symm
    rw [Int.floor_eq_iff]; push_cast; exact ⟨c1, c2⟩
  · have hz : s n = 0 := by
      unfold s
      by_contra hne
      apply hP
      unfold s
      apply Nat.nth_mem
      intro hf
      by_contra hlt
      exact hne (Nat.nth_of_card_le hf (not_lt.mp hlt))
    have hB : B 0 = C (s n) := by
      rw [hz]; unfold B C; simp
    obtain ⟨hex, ha⟩ := key n 0 hB
    refine ⟨hex, ?_⟩
    rw [ha, hz]; simp

end A003250

theorem OMA.solution : type_of% @OMA.S_oeis_a003250.main := A003250.main
