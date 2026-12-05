import OMAStatements.S_oeis_a156628
import Mathlib

namespace OMA.A156628H
open OMA.S_oeis_a156628

lemma tri_two' (m : ℕ) : m * (m + 1) / 2 * 2 = m * (m + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd

lemma f_bounds (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ f k ∧ (f k - 1) * f k < 2 * k ∧ 2 * k ≤ f k * (f k + 1) := by
  have hspec : k ≤ f k * (f k + 1) / 2 := by unfold f; exact Nat.find_spec (p := fun s : ℕ => k ≤ s * (s + 1) / 2) _
  have hminA : ∀ m < f k, ¬ (k ≤ m * (m + 1) / 2) := by
    intro m hm; unfold f at hm; exact Nat.find_min (p := fun s : ℕ => k ≤ s * (s + 1) / 2) _ hm
  have hpos : 0 < f k := by
    rcases Nat.eq_zero_or_pos (f k) with h0 | h0
    · rw [h0] at hspec; simp at hspec; omega
    · exact h0
  have hmin := hminA (f k - 1) (by omega)
  refine ⟨hpos, ?_, ?_⟩
  · have := tri_two' (f k - 1)
    have e : f k - 1 + 1 = f k := by omega
    rw [e] at this hmin
    omega
  · have := tri_two' (f k)
    omega

lemma f_eq (k s : ℕ) (hk : 1 ≤ k) (h1 : (s - 1) * s < 2 * k) (h2 : 2 * k ≤ s * (s + 1)) :
    f k = s := by
  obtain ⟨hf1, hf2, hf3⟩ := f_bounds k hk
  set t := f k
  rcases lt_trichotomy t s with h | h | h
  · exfalso
    have : t * (t + 1) ≤ (s - 1) * s := by
      have : t + 1 ≤ s := h
      have : t ≤ s - 1 := by omega
      exact Nat.mul_le_mul this (by omega)
    omega
  · exact h
  · exfalso
    have : s * (s + 1) ≤ (t - 1) * t := by
      exact Nat.mul_le_mul (by omega) (by omega)
    omega

lemma f_zero : f 0 = 0 := by
  unfold f; simp


lemma f_spec (k : ℕ) (hk : 1 ≤ k) :
    ∃ u, f k = u + 1 ∧ u * (u + 1) < 2 * k ∧ 2 * k ≤ (u + 1) * (u + 2) := by
  obtain ⟨h1, h2, h3⟩ := f_bounds k hk
  refine ⟨f k - 1, by omega, ?_, ?_⟩
  · have : f k - 1 + 1 = f k := by omega
    rw [this]; exact h2
  · have : f k - 1 + 1 = f k := by omega
    rw [this, show f k - 1 + 2 = f k + 1 by omega]; exact h3

lemma f_eq' (k u : ℕ) (hk : 1 ≤ k) (h1 : u * (u + 1) < 2 * k) (h2 : 2 * k ≤ (u + 1) * (u + 2)) :
    f k = u + 1 := by
  apply f_eq k (u + 1) hk
  · simpa using h1
  · simpa [add_assoc] using h2

/-- the kept column -/
def c (k : ℕ) : ℕ := k + f k

lemma f_c (k : ℕ) (hk : 1 ≤ k) : f (c k) = f k + 1 := by
  obtain ⟨u, hu, h1, h2⟩ := f_spec k hk
  rw [c, hu]
  apply f_eq' _ _ (by omega)
  · nlinarith
  · nlinarith

lemma c_sub_f_c (k : ℕ) (hk : 1 ≤ k) : c k - f (c k) = k - 1 := by
  rw [f_c k hk, c]; omega

lemma f_pred (k : ℕ) (hk : 2 ≤ k) : f (k - 1) = f k ∨ (f (k - 1) + 1 = f k ∧ k - 1 - f (k - 1) = k - f k) := by
  obtain ⟨u, hu, h1, h2⟩ := f_spec k (by omega)
  by_cases h : u * (u + 1) < 2 * (k - 1)
  · left
    rw [hu]
    apply f_eq' _ _ (by omega) h
    omega
  · right
    have hu1 : 1 ≤ u := by
      rcases Nat.eq_zero_or_pos u with h0 | h0
      · subst h0; omega
      · exact h0
    obtain ⟨w, rfl⟩ : ∃ w, u = w + 1 := ⟨u - 1, by omega⟩
    have : f (k - 1) = w + 1 := by
      have hid : w * (w + 1) + 2 * (w + 1) = (w + 1) * (w + 1 + 1) := by ring
      apply f_eq' _ _ (by omega)
      · omega
      · have := not_lt.mp h
        have e2 : (w + 1) * (w + 1 + 1) = (w + 1) * (w + 2) := by ring
        omega
    rw [this, hu]
    omega

lemma f_back (k : ℕ) (hk : 2 ≤ k) (hf : f (k - 1) = f k) :
    1 ≤ k - f k ∧ c (k - f k) = k - 1 := by
  obtain ⟨u, hu, h1, h2⟩ := f_spec k (by omega)
  obtain ⟨v, hv, h3, h4⟩ := f_spec (k - 1) (by omega)
  rw [hu] at hf ⊢
  have huv : v = u := by omega
  subst huv
  have hev : 2 ∣ v * (v + 1) := (Nat.even_mul_succ_self v).two_dvd
  obtain ⟨e, he⟩ := hev
  have hk1 : 1 ≤ k - (v + 1) := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · subst h0; omega
    · have : 2 * v ≤ v * (v + 1) := by nlinarith
      omega
  refine ⟨hk1, ?_⟩
  rcases Nat.eq_zero_or_pos v with h0 | h0
  · subst h0; omega
  obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
  have : f (k - (w + 1 + 1)) = w + 1 := by
    apply f_eq' _ _ hk1
    · have : w * (w + 1) + 2 * (w + 1) = (w + 1) * (w + 1 + 1) := by ring
      omega
    · have : (w + 1) * (w + 2) + 2 * (w + 2) = (w + 1 + 1) * (w + 1 + 2) := by ring
      omega
  rw [c, this]
  omega


lemma B_zero_left (k : ℕ) : B 0 k = 1 := by rw [B]
lemma B_zero_right (n : ℕ) : B (n + 1) 0 = 0 := by rw [B]
lemma B_succ (n k : ℕ) (hk : 1 ≤ k) : B (n + 1) k = B (n + 1) (k - f k) + (n + f k) * B n k := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [B]

lemma f_le (k : ℕ) (hk : 1 ≤ k) : f k ≤ k := by
  obtain ⟨u, hu, h1, h2⟩ := f_spec k hk
  rw [hu]
  nlinarith

lemma B_one (k : ℕ) : B 1 k = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h; exact B_zero_right 0
    · rw [B_succ 0 k h, ih (k - f k) (by obtain ⟨u, hu, _⟩ := f_spec k h; omega), B_zero_left]
      have := f_le k h
      omega

lemma Q (n : ℕ) : ∀ k, 1 ≤ k → B (n + 1) k = B (n + 1) (k - 1) + B n (c k) := by
  induction n with
  | zero =>
    intro k hk
    rw [B_one, B_one, B_zero_left]; omega
  | succ n ihn =>
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ihk =>
      intro hk
      -- B(N, c k) = B(N, k-1) + (N + s) * B(n, c k), with N = n+1
      have hc1 : 1 ≤ c k := by rw [c]; omega
      have e1 : B (n + 1) (c k) = B (n + 1) (k - 1) + (n + 1 + f k) * B n (c k) := by
        rw [B_succ n (c k) hc1, c_sub_f_c k hk, f_c k hk]; ring_nf
      have e2 := ihn k hk
      have e3 : B (n + 1 + 1) k = B (n + 1 + 1) (k - f k) + (n + 1 + f k) * B (n + 1) k :=
        B_succ (n + 1) k hk
      -- reduce to: B(N+1, k-1) = B(N+1, k-s) + (N+s-1) B(N, k-1)
      have key : B (n + 1 + 1) (k - 1) = B (n + 1 + 1) (k - f k) + (n + f k) * B (n + 1) (k - 1) := by
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · have hk1 : k = 1 := by omega
          subst hk1
          have hf1 : f 1 = 1 := f_eq' 1 0 le_rfl (by norm_num) (by norm_num)
          rw [hf1, B_zero_right n]; simp
        · rcases f_pred k hk2 with hf | ⟨hf1, hf2⟩
          · obtain ⟨hks, hcks⟩ := f_back k hk2 hf
            have ih' := ihk (k - f k) (by have := f_spec k hk; omega) hks
            rw [hcks] at ih'
            rw [B_succ (n + 1) (k - 1) (by omega), hf, ih']
            have : k - f k - 1 = k - 1 - f k := by omega
            rw [this]
            obtain ⟨u, hu, _⟩ := f_spec k hk
            rw [hu]; ring
          · rw [B_succ (n + 1) (k - 1) (by omega), hf2]
            rw [← hf1]; ring
      rw [e3, e1, e2]
      rw [key]
      ring



/-- non-triangular positions -/
def p (j : ℕ) : Prop := ∀ m, 1 ≤ m → j ≠ m * (m + 1) / 2

lemma tri_two (m : ℕ) : m * (m + 1) / 2 * 2 = m * (m + 1) :=
  Nat.div_mul_cancel (Nat.even_mul_succ_self m).two_dvd

lemma p_iff (j : ℕ) : p j ↔ ∀ m, 1 ≤ m → 2 * j ≠ m * (m + 1) := by
  unfold p
  constructor
  · intro h m hm heq
    apply h m hm
    have := tri_two m
    omega
  · intro h m hm heq
    apply h m hm
    have := tri_two m
    omega

lemma p_c (i : ℕ) : p (c i) := by
  rw [p_iff]
  intro m hm heq
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    rw [c, f_zero] at heq
    have : 1 ≤ m * (m + 1) := Nat.one_le_iff_ne_zero.2 (by positivity)
    omega
  · obtain ⟨u, hu, h1, h2⟩ := f_spec i h0
    rw [c, hu] at heq
    rcases Nat.lt_or_ge m (u + 2) with hm2 | hm2
    · have : m * (m + 1) ≤ (u + 1) * (u + 2) := Nat.mul_le_mul (by omega) (by omega)
      have hid : u * (u + 1) + 2 * (u + 1) = (u + 1) * (u + 2) := by ring
      omega
    · have : (u + 2) * (u + 3) ≤ m * (m + 1) := Nat.mul_le_mul hm2 (by omega)
      nlinarith

lemma c_succ (i : ℕ) : (c (i + 1) = c i + 1) ∨ (c (i + 1) = c i + 2 ∧ ¬ p (c i + 1)) := by
  rcases Nat.eq_zero_or_pos i with h0 | h0
  · subst h0
    right
    have h1 : f 1 = 1 := f_eq' 1 0 le_rfl (by norm_num) (by norm_num)
    refine ⟨by simp [c, h1, f_zero], ?_⟩
    rw [p_iff]; push Not
    exact ⟨1, le_rfl, by simp [c, f_zero]⟩
  · rcases f_pred (i + 1) (by omega) with hf | ⟨hf1, _⟩
    · left
      simp only [Nat.add_sub_cancel] at hf
      rw [c, c, ← hf]; ring
    · right
      simp only [Nat.add_sub_cancel] at hf1
      obtain ⟨u, hu, h1, h2⟩ := f_spec i h0
      obtain ⟨v, hv, h3, h4⟩ := f_spec (i + 1) (by omega)
      have hvu : v = u + 1 := by omega
      subst hvu
      refine ⟨by rw [c, c, hu, hv]; ring, ?_⟩
      rw [p_iff]; push Not
      refine ⟨u + 2, by omega, ?_⟩
      have hev : 2 ∣ (u + 1) * (u + 2) := (Nat.even_mul_succ_self (u + 1)).two_dvd
      obtain ⟨e, he⟩ := hev
      have h5 : 2 * i = (u + 1) * (u + 2) := by
        have : (u + 1) * (u + 1 + 1) = (u + 1) * (u + 2) := by ring
        omega
      rw [c, hu]
      have : (u + 2) * (u + 2 + 1) = (u + 1) * (u + 2) + 2 * (u + 2) := by ring
      omega

lemma kept_iff (j : ℕ) : Kept j ↔ j ≠ 0 ∧ p (j + 2) := by
  rw [p_iff]
  unfold Kept
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    intro m hm heq
    rcases Nat.lt_or_ge m 2 with hm2 | hm2
    · have : m = 1 := by omega
      subst this; omega
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := ⟨m - 1, by omega⟩
      apply h t (by omega)
      have := tri_two' (t + 1)
      have e : (t + 1) * (t + 1 + 1) = (t + 1) * (t + 2) := by ring
      rw [e] at this heq
      omega
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    intro m hm heq
    apply h (m + 1) (by omega)
    have := tri_two' (m + 1)
    have e : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 2) := by ring
    rw [e] at this
    omega

def d (i : ℕ) : ℕ := c (i + 2) - 2

lemma c_ge (k : ℕ) (hk : 1 ≤ k) : k + 1 ≤ c k := by
  have := (f_bounds k hk).1; rw [c]; omega

lemma d_add (i : ℕ) : d i + 2 = c (i + 2) := by
  have := c_ge (i + 2) (by omega); rw [d]; omega

lemma kept_d (i : ℕ) : Kept (d i) := by
  rw [kept_iff, d_add]
  refine ⟨?_, p_c _⟩
  have := c_ge (i + 2) (by omega); rw [d]; omega

lemma c_two : c 2 = 4 := by
  have : f 2 = 2 := f_eq' 2 1 (by norm_num) (by norm_num) (by norm_num)
  rw [c, this]

lemma not_kept_zero : ¬ Kept 0 := fun h => h.1 rfl
lemma not_kept_one : ¬ Kept 1 := fun h => h.2 1 (by norm_num) (by norm_num)

open Classical in
lemma count_d (i : ℕ) : Nat.count Kept (d i) = i := by
  induction i with
  | zero =>
    rw [d, c_two]
    simp [Nat.count_succ, not_kept_zero, not_kept_one]
  | succ i ih =>
    rcases c_succ (i + 2) with h | ⟨h, hn⟩
    · have : d (i + 1) = d i + 1 := by
        have := d_add i; have := d_add (i + 1)
        rw [show i + 1 + 2 = i + 2 + 1 by omega] at this; omega
      rw [this, Nat.count_succ, ih, if_pos (kept_d i)]
    · have : d (i + 1) = d i + 1 + 1 := by
        have := d_add i; have := d_add (i + 1)
        rw [show i + 1 + 2 = i + 2 + 1 by omega] at this; omega
      have hk : ¬ Kept (d i + 1) := by
        rw [kept_iff]; rintro ⟨_, hp⟩
        apply hn; have := d_add i
        rw [show c (i + 2) + 1 = d i + 1 + 2 by omega]; exact hp
      rw [this, Nat.count_succ, Nat.count_succ, ih, if_pos (kept_d i), if_neg hk]

open Classical in
lemma nth_eq (i : ℕ) : Nat.nth Kept i = d i := by
  have := Nat.nth_count (p := Kept) (kept_d i)
  rwa [count_d] at this

lemma d_zero : d 0 = 2 := by rw [d, c_two]

lemma A_succ_zero (n : ℕ) : A (n + 1) 0 = A n 2 := by
  rw [A]; simp [nth_eq, d_zero]

lemma A_succ_succ (n k : ℕ) : A (n + 1) (k + 1) = A (n + 1) k + A n (d (k + 1)) := by
  rw [A, A, Finset.sum_range_succ, nth_eq]

lemma A_zero (k : ℕ) : A 0 k = 1 := by rw [A]

noncomputable def W (n k : ℕ) : ℕ := ∑ j ∈ Finset.range (n + 1), (n - j).factorial * A j k

lemma W_succ (n k : ℕ) :
    W (n + 1) k = (n + 1).factorial + ∑ j ∈ Finset.range (n + 1), (n - j).factorial * A (j + 1) k := by
  rw [W, Finset.sum_range_succ', A_zero]
  simp only [Nat.sub_zero, mul_one]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  congr 2
  omega

lemma B_col1 (n : ℕ) : B n 1 = n.factorial := by
  induction n with
  | zero => rw [B_zero_left]; rfl
  | succ n ih =>
    have hf1 : f 1 = 1 := f_eq' 1 0 le_rfl (by norm_num) (by norm_num)
    rw [B_succ n 1 le_rfl, hf1, ih]
    simp [B_zero_right, Nat.factorial_succ]

lemma W_eq (n : ℕ) : ∀ k, W n k = B n (k + 2) := by
  induction n with
  | zero => intro k; simp [W, A_zero, B_zero_left]
  | succ n ihn =>
    intro k
    induction k with
    | zero =>
      rw [W_succ]
      simp only [A_succ_zero]
      have h1 : ∑ j ∈ Finset.range (n + 1), (n - j).factorial * A j 2 = W n 2 := rfl
      rw [h1, ihn, Q n 2 (by norm_num), c_two, B_col1]
    | succ k ihk =>
      have e : W (n + 1) (k + 1) = W (n + 1) k + W n (d (k + 1)) := by
        rw [W_succ, W_succ, W]
        simp only [A_succ_succ, mul_add, Finset.sum_add_distrib]
        ring
      rw [e, ihk, ihn, d_add, Q n (k + 1 + 2) (by omega), show k + 1 + 2 - 1 = k + 2 by omega]

end OMA.A156628H

open OMA.A156628H in
theorem OMA.solution : type_of% @OMA.S_oeis_a156628.main := by
  intro n k
  have h := W_eq n k
  rw [W, Finset.sum_range_succ] at h
  simp only [Nat.sub_self, Nat.factorial_zero, one_mul] at h
  rw [← h]
  push_cast
  ring
