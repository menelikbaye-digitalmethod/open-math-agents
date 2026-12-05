import OMAStatements.S_oeis_a354538
import Mathlib

/-!
Proof of the box conjecture of A354538 (contents of the level sets of A322523), following the sketch of
Jianing Song in the entry of A322523: the closed form `f` (f = 0 on 1 mod 3 and on 2, f(3q) = f(q) + 1,
f(3m+5) = g(m) + 1 with g the number of trailing nonzero ternary digits) satisfies the greedy rule, hence
equals A322523; its level sets are unions of residue classes modulo 3^(n+1) (sets `R n`, of size 2^n, with
largest element 5*3^(n-1)) plus the single number 2*3^n.
-/

namespace OMA.P_oeis_a354538

open OMA.S_oeis_a354538

/-- Number of trailing nonzero ternary digits. -/
def g : ℕ → ℕ
  | m => if m % 3 = 0 then 0 else g (m / 3) + 1
decreasing_by omega

theorem g_zero {m : ℕ} (h : m % 3 = 0) : g m = 0 := by
  rw [g]; simp [h]

theorem g_succ {m : ℕ} (h : m % 3 ≠ 0) : g m = g (m / 3) + 1 := by
  rw [g]; simp [h]

theorem g_eq_zero_iff {m : ℕ} : g m = 0 ↔ m % 3 = 0 := by
  constructor
  · intro h
    by_contra h'
    rw [g_succ h'] at h
    omega
  · exact g_zero

theorem g_eq_succ_iff {m s : ℕ} : g m = s + 1 ↔ m % 3 ≠ 0 ∧ g (m / 3) = s := by
  constructor
  · intro h
    by_cases h' : m % 3 = 0
    · rw [g_zero h'] at h; omega
    · rw [g_succ h'] at h; exact ⟨h', by omega⟩
  · rintro ⟨h', h⟩
    rw [g_succ h', h]

/-- The closed form of A322523. -/
def f : ℕ → ℕ
  | n => if n % 3 = 1 ∨ n ≤ 2 then 0
         else if n % 3 = 0 then f (n / 3) + 1
         else g ((n - 5) / 3) + 1
decreasing_by omega

theorem f_zero {n : ℕ} (h : n % 3 = 1 ∨ n ≤ 2) : f n = 0 := by
  rw [f]; simp [h]

theorem f_three {q : ℕ} (hq : 1 ≤ q) : f (3 * q) = f q + 1 := by
  rw [f]
  have h1 : ¬ ((3 * q) % 3 = 1 ∨ 3 * q ≤ 2) := by omega
  have h2 : (3 * q) % 3 = 0 := by omega
  have h3 : 3 * q / 3 = q := by omega
  rw [if_neg h1, if_pos h2, h3]

theorem f_five (m : ℕ) : f (3 * m + 5) = g m + 1 := by
  rw [f]
  have h1 : ¬ ((3 * m + 5) % 3 = 1 ∨ 3 * m + 5 ≤ 2) := by omega
  have h2 : ¬ ((3 * m + 5) % 3 = 0) := by omega
  have h3 : (3 * m + 5 - 5) / 3 = m := by omega
  rw [if_neg h1, if_neg h2, h3]

theorem f_eq_zero {n : ℕ} (h : f n = 0) : n % 3 = 1 ∨ n ≤ 2 := by
  by_contra h1
  by_cases h2 : n % 3 = 0
  · have : n = 3 * (n / 3) := by omega
    rw [this, f_three (by omega)] at h
    omega
  · have : n = 3 * ((n - 5) / 3) + 5 := by omega
    rw [this, f_five] at h
    omega

theorem f_pow (e q : ℕ) (hq : 1 ≤ q) : f (3 ^ e * q) = f q + e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have h1 : 3 ^ (e + 1) * q = 3 * (3 ^ e * q) := by ring
    have h2 : 1 ≤ 3 ^ e * q := Nat.mul_pos (by positivity) hq
    rw [h1, f_three h2, ih]
    omega

theorem claimE : ∀ s v w : ℕ, g v = s → g w = s → g (v + w + 1) ≠ s := by
  intro s
  induction s with
  | zero =>
    intro v w hv hw h
    rw [g_eq_zero_iff] at hv hw h
    omega
  | succ s ih =>
    intro v w hv hw h
    rw [g_eq_succ_iff] at hv hw h
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨h1, h2⟩ := h
    have h3 : (v + w + 1) / 3 = v / 3 + w / 3 + 1 := by omega
    rw [h3] at h2
    exact ih _ _ hv2 hw2 h2

theorem claimD : ∀ s v w : ℕ, g v = s → g w = s → g (w + v + 2) ≠ s := by
  intro s
  cases s with
  | zero =>
    intro v w hv hw h
    rw [g_eq_zero_iff] at hv hw h
    omega
  | succ s =>
    intro v w hv hw h
    rw [g_eq_succ_iff] at hv hw h
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨hw1, hw2⟩ := hw
    obtain ⟨h1, h2⟩ := h
    have h3 : (w + v + 2) / 3 = v / 3 + w / 3 + 1 := by omega
    rw [h3] at h2
    exact claimE s _ _ hv2 hw2 h2

theorem claimC : ∀ t u v : ℕ, 1 ≤ u → g v = t → g (u + v) = t → f u ≠ t := by
  intro t
  induction t with
  | zero =>
    intro u v hu hv huv h
    rw [g_eq_zero_iff] at hv huv
    have := f_eq_zero h
    omega
  | succ t ih =>
    intro u v hu hv huv h
    rw [g_eq_succ_iff] at hv huv
    obtain ⟨hv1, hv2⟩ := hv
    obtain ⟨h1, h2⟩ := huv
    by_cases c1 : u % 3 = 1 ∨ u ≤ 2
    · rw [f_zero c1] at h; omega
    by_cases c0 : u % 3 = 0
    · have hu3 : u = 3 * (u / 3) := by omega
      have hq : 1 ≤ u / 3 := by omega
      rw [hu3, f_three hq] at h
      have h3 : (u + v) / 3 = u / 3 + v / 3 := by omega
      rw [h3] at h2
      exact ih (u / 3) (v / 3) hq hv2 h2 (by omega)
    · have hu3 : u = 3 * ((u - 5) / 3) + 5 := by omega
      rw [hu3, f_five] at h
      have h3 : (u + v) / 3 = (u - 5) / 3 + v / 3 + 2 := by omega
      rw [h3] at h2
      exact claimD t (v / 3) ((u - 5) / 3) hv2 (by omega) h2

theorem claimW : ∀ e m : ℕ, e < g m →
    ∃ d m' : ℕ, (d = 1 ∨ d = 2) ∧ m = m' + d * 3 ^ e ∧ g m' = e := by
  intro e
  induction e with
  | zero =>
    intro m h
    have hm : m % 3 ≠ 0 := by
      intro h0; rw [g_zero h0] at h; omega
    refine ⟨m % 3, 3 * (m / 3), by omega, by omega, g_zero (by omega)⟩
  | succ e ih =>
    intro m h
    have hm : m % 3 ≠ 0 := by
      intro h0; rw [g_zero h0] at h; omega
    rw [g_succ hm] at h
    obtain ⟨d, q, hd, hq, hgq⟩ := ih (m / 3) (by omega)
    refine ⟨d, 3 * q + m % 3, hd, ?_, ?_⟩
    · have h3 : d * 3 ^ (e + 1) = 3 * (d * 3 ^ e) := by ring
      rw [h3]
      omega
    · rw [g_succ (by omega)]
      have : (3 * q + m % 3) / 3 = q := by omega
      rw [this, hgq]

/-- Pairs with residues 0 and 2 never both have the level of `3 * m + 5`. -/
theorem no_pair {m i j : ℕ} (hi : 1 ≤ i) (hi0 : i % 3 = 0) (hj2 : j % 3 = 2)
    (hs : i + j = 3 * m + 5) : ¬ (f i = g m + 1 ∧ f j = g m + 1) := by
  rintro ⟨h1, h2⟩
  by_cases hj : j ≤ 2
  · rw [f_zero (Or.inr hj)] at h2; omega
  have hi3 : i = 3 * (i / 3) := by omega
  have hj3 : j = 3 * ((j - 5) / 3) + 5 := by omega
  have hq : 1 ≤ i / 3 := by omega
  rw [hi3, f_three hq] at h1
  rw [hj3, f_five] at h2
  have hm : i / 3 + (j - 5) / 3 = m := by omega
  refine claimC (g m) (i / 3) ((j - 5) / 3) hq (by omega) ?_ (by omega)
  rw [hm]

/-- The closed form satisfies the greedy rule. -/
theorem greedy : ∀ n : ℕ, 1 ≤ n →
    (∀ i j : ℕ, 1 ≤ i → i < j → i + j = n → ¬ (f i = f n ∧ f j = f n)) ∧
    (∀ e : ℕ, e < f n → ∃ i j : ℕ, 1 ≤ i ∧ i < j ∧ i + j = n ∧ f i = e ∧ f j = e) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases c1 : n % 3 = 1 ∨ n ≤ 2
    · rw [f_zero c1]
      refine ⟨?_, fun e he => by omega⟩
      rintro i j hi hij hs ⟨h1, h2⟩
      have := f_eq_zero h1
      have := f_eq_zero h2
      omega
    by_cases c0 : n % 3 = 0
    · have hn3 : n = 3 * (n / 3) := by omega
      have hq : 1 ≤ n / 3 := by omega
      obtain ⟨ih1, ih2⟩ := ih (n / 3) (by omega) hq
      have hf : f n = f (n / 3) + 1 := by
        conv_lhs => rw [hn3]
        exact f_three hq
      rw [hf]
      constructor
      · rintro i j hi hij hs ⟨h1, h2⟩
        have hi' : ¬ (i % 3 = 1 ∨ i ≤ 2) := by
          intro h; rw [f_zero h] at h1; omega
        have hj' : ¬ (j % 3 = 1 ∨ j ≤ 2) := by
          intro h; rw [f_zero h] at h2; omega
        have hi3 : i = 3 * (i / 3) := by omega
        have hj3 : j = 3 * (j / 3) := by omega
        rw [hi3, f_three (by omega)] at h1
        rw [hj3, f_three (by omega)] at h2
        exact ih1 (i / 3) (j / 3) (by omega) (by omega) (by omega) ⟨by omega, by omega⟩
      · intro e he
        cases e with
        | zero =>
          by_cases h3 : n = 3
          · exact ⟨1, 2, by omega, by omega, by omega, f_zero (by omega), f_zero (by omega)⟩
          · exact ⟨2, n - 2, by omega, by omega, by omega, f_zero (by omega), f_zero (by omega)⟩
        | succ e =>
          obtain ⟨i, j, hi, hij, hs, h1, h2⟩ := ih2 e (by omega)
          refine ⟨3 * i, 3 * j, by omega, by omega, by omega, ?_, ?_⟩
          · rw [f_three hi, h1]
          · rw [f_three (by omega), h2]
    · have hn3 : n = 3 * ((n - 5) / 3) + 5 := by omega
      have hf : f n = g ((n - 5) / 3) + 1 := by
        conv_lhs => rw [hn3]
        exact f_five _
      rw [hf]
      constructor
      · rintro i j hi hij hs ⟨h1, h2⟩
        have hi' : ¬ (i % 3 = 1 ∨ i ≤ 2) := by
          intro h; rw [f_zero h] at h1; omega
        have hj' : ¬ (j % 3 = 1 ∨ j ≤ 2) := by
          intro h; rw [f_zero h] at h2; omega
        by_cases hi0 : i % 3 = 0
        · exact no_pair hi hi0 (by omega) (by omega) ⟨h1, h2⟩
        · exact no_pair (i := j) (j := i) (by omega) (by omega) (by omega) (by omega) ⟨h2, h1⟩
      · intro e he
        cases e with
        | zero =>
          exact ⟨1, n - 1, by omega, by omega, by omega, f_zero (by omega), f_zero (by omega)⟩
        | succ e =>
          obtain ⟨d, m', hd, hm, hg⟩ := claimW e ((n - 5) / 3) (by omega)
          have hA : f (3 ^ (e + 1) * d) = e + 1 := by
            rw [f_pow _ _ (by omega), f_zero (by omega)]; omega
          have hB : f (3 * m' + 5) = e + 1 := by rw [f_five, hg]
          have hsum : 3 ^ (e + 1) * d + (3 * m' + 5) = n := by
            have h3 : 3 ^ (e + 1) * d = 3 * (d * 3 ^ e) := by ring
            rw [h3]; omega
          have hmod : (3 ^ (e + 1) * d) % 3 = 0 := by
            have h3 : 3 ^ (e + 1) * d = 3 * (d * 3 ^ e) := by ring
            rw [h3]; omega
          have hpos : 1 ≤ 3 ^ (e + 1) * d := Nat.mul_pos (by positivity) (by omega)
          rcases Nat.lt_or_ge (3 ^ (e + 1) * d) (3 * m' + 5) with hlt | hge
          · exact ⟨_, _, hpos, hlt, hsum, hA, hB⟩
          · exact ⟨3 * m' + 5, 3 ^ (e + 1) * d, by omega, by omega, by omega, hB, hA⟩

/-- A322523 agrees with the closed form on the positive integers. -/
theorem A_eq_f : ∀ n : ℕ, 1 ≤ n → A322523 n = f n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    obtain ⟨g1, g2⟩ := greedy n hn
    have hset : {k : ℕ | ∀ i j : ℕ, 1 ≤ i → i < j → i + j = n →
        ¬ (A322523 i = k ∧ A322523 j = k)} =
        {k : ℕ | ∀ i j : ℕ, 1 ≤ i → i < j → i + j = n → ¬ (f i = k ∧ f j = k)} := by
      ext k
      constructor
      · intro h i j hi hij hs
        have := h i j hi hij hs
        rwa [ih i (by omega) hi, ih j (by omega) (by omega)] at this
      · intro h i j hi hij hs
        rw [ih i (by omega) hi, ih j (by omega) (by omega)]
        exact h i j hi hij hs
    rw [A322523, hset]
    have hmem : f n ∈ {k : ℕ | ∀ i j : ℕ, 1 ≤ i → i < j → i + j = n → ¬ (f i = k ∧ f j = k)} := g1
    apply le_antisymm (Nat.sInf_le hmem)
    by_contra hge
    have hlt := not_le.mp hge
    have hmem2 := Nat.sInf_mem (⟨_, hmem⟩ : Set.Nonempty _)
    obtain ⟨i, j, hi, hij, hs, h1, h2⟩ := g2 _ hlt
    exact hmem2 i j hi hij hs ⟨h1, h2⟩

/-- Residues `m` modulo `3 ^ (n + 1)` with `g m = n`. -/
def Gs : ℕ → Finset ℕ
  | 0 => {0}
  | n + 1 => (Gs n).image (fun x => 3 * x + 1) ∪ (Gs n).image (fun x => 3 * x + 2)

/-- Residues modulo `3 ^ (n + 1)` of the n-th box. -/
def R : ℕ → Finset ℕ
  | 0 => {1}
  | n + 1 => (R n).image (fun x => 3 * x) ∪ (Gs n).image (fun x => 3 * x + 5)

theorem Gs_lt : ∀ n x : ℕ, x ∈ Gs n → x < 3 ^ n := by
  intro n
  induction n with
  | zero => intro x hx; simp [Gs] at hx; simp [hx]
  | succ n ih =>
    intro x hx
    simp only [Gs, Finset.mem_union, Finset.mem_image] at hx
    have h3 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩ <;>
    · have := ih y hy
      omega

theorem Gs_card : ∀ n : ℕ, (Gs n).card = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [Gs]
  | succ n ih =>
    have hd : Disjoint ((Gs n).image (fun x => 3 * x + 1)) ((Gs n).image (fun x => 3 * x + 2)) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨y, _, rfl⟩ := h1
      obtain ⟨z, _, hz⟩ := h2
      omega
    have i1 : Function.Injective (fun x : ℕ => 3 * x + 1) := fun a b h => by
      simp only at h; omega
    have i2 : Function.Injective (fun x : ℕ => 3 * x + 2) := fun a b h => by
      simp only at h; omega
    rw [Gs, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ i1,
      Finset.card_image_of_injective _ i2, ih]
    ring

theorem R_bd : ∀ n x : ℕ, x ∈ R n → 1 ≤ x ∧ x < 3 ^ (n + 1) := by
  intro n
  induction n with
  | zero => intro x hx; simp [R] at hx; simp [hx]
  | succ n ih =>
    intro x hx
    simp only [R, Finset.mem_union, Finset.mem_image] at hx
    have h3 : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by ring
    have h4 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
    · have := ih y hy
      omega
    · have := Gs_lt n y hy
      have : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
      omega

theorem R_card : ∀ n : ℕ, (R n).card = 2 ^ n := by
  intro n
  induction n with
  | zero => simp [R]
  | succ n ih =>
    have hd : Disjoint ((R n).image (fun x => 3 * x)) ((Gs n).image (fun x => 3 * x + 5)) := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [Finset.mem_image] at h1 h2
      obtain ⟨y, _, rfl⟩ := h1
      obtain ⟨z, _, hz⟩ := h2
      omega
    have i1 : Function.Injective (fun x : ℕ => 3 * x) := fun a b h => by
      simp only at h; omega
    have i2 : Function.Injective (fun x : ℕ => 3 * x + 5) := fun a b h => by
      simp only at h; omega
    rw [R, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ i1,
      Finset.card_image_of_injective _ i2, ih, Gs_card]
    ring

theorem R_pow : ∀ n : ℕ, 3 ^ n ∈ R n := by
  intro n
  induction n with
  | zero => simp [R]
  | succ n ih =>
    simp only [R, Finset.mem_union, Finset.mem_image]
    exact Or.inl ⟨3 ^ n, ih, by ring⟩

theorem R_max : ∀ n : ℕ, 5 * 3 ^ n ∈ R (n + 1) ∧ ∀ x ∈ R (n + 1), x ≤ 5 * 3 ^ n := by
  intro n
  induction n with
  | zero =>
    constructor
    · simp [R, Gs]
    · intro x hx
      simp [R, Gs] at hx
      omega
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    constructor
    · rw [R]
      simp only [Finset.mem_union, Finset.mem_image]
      exact Or.inl ⟨5 * 3 ^ n, ih1, by ring⟩
    · intro x hx
      rw [R] at hx
      simp only [Finset.mem_union, Finset.mem_image] at hx
      have h4 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
      rcases hx with ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩
      · have := ih2 y hy
        omega
      · have := Gs_lt (n + 1) y hy
        have : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
        omega

theorem mod_split (m n : ℕ) : m % 3 ^ (n + 1 + 1) = m % 3 + 3 * ((m / 3) % 3 ^ (n + 1)) := by
  have h3 : 3 ^ (n + 1 + 1) = 3 * 3 ^ (n + 1) := by ring
  rw [h3, Nat.mod_mul]

theorem Gs_iff : ∀ n m : ℕ, g m = n ↔ m % 3 ^ (n + 1) ∈ Gs n := by
  intro n
  induction n with
  | zero => intro m; simp [Gs, g_eq_zero_iff]
  | succ n ih =>
    intro m
    rw [g_eq_succ_iff, ih, mod_split, Gs]
    simp only [Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2⟩
      have : m % 3 = 1 ∨ m % 3 = 2 := by omega
      rcases this with h | h
      · exact Or.inl ⟨_, h2, by omega⟩
      · exact Or.inr ⟨_, h2, by omega⟩
    · rintro (⟨y, hy, h⟩ | ⟨y, hy, h⟩)
      · have : y = (m / 3) % 3 ^ (n + 1) := by omega
        exact ⟨by omega, this ▸ hy⟩
      · have : y = (m / 3) % 3 ^ (n + 1) := by omega
        exact ⟨by omega, this ▸ hy⟩

theorem succ_mod (m N : ℕ) (h : m % N + 1 < N) : (m + 1) % N = m % N + 1 := by
  have h1 : (m + 1) % N = (m % N + 1) % N := ((Nat.mod_modEq m N).symm.add_right 1)
  rw [h1, Nat.mod_eq_of_lt h]

theorem succ_mod' (m N : ℕ) (h : m % N + 1 = N) : (m + 1) % N = 0 := by
  have h1 : (m + 1) % N = (m % N + 1) % N := ((Nat.mod_modEq m N).symm.add_right 1)
  rw [h1, h, Nat.mod_self]

theorem R_iff : ∀ n k : ℕ, 1 ≤ k → (f k = n ↔ k % 3 ^ (n + 1) ∈ R n ∨ k = 2 * 3 ^ n) := by
  intro n
  induction n with
  | zero =>
    intro k hk
    simp only [R, Finset.mem_singleton, zero_add, pow_one, pow_zero, mul_one]
    constructor
    · intro h
      have := f_eq_zero h
      omega
    · intro h
      exact f_zero (by omega)
  | succ n ih =>
    intro k hk
    have h4 : 3 ^ (n + 1) = 3 * 3 ^ n := by ring
    have hN : 0 < 3 ^ (n + 1) := by positivity
    have hmod : (k / 3) % 3 ^ (n + 1) < 3 ^ (n + 1) := Nat.mod_lt _ hN
    rw [mod_split, R]
    simp only [Finset.mem_union, Finset.mem_image]
    by_cases c1 : k % 3 = 1 ∨ k ≤ 2
    · rw [f_zero c1]
      constructor
      · intro h; omega
      · rintro ((⟨y, hy, h⟩ | ⟨y, hy, h⟩) | h)
        · omega
        · have : k / 3 = 0 := by omega
          rw [this, Nat.zero_mod] at h
          omega
        · omega
    by_cases c0 : k % 3 = 0
    · have hk3 : k = 3 * (k / 3) := by omega
      have hq : 1 ≤ k / 3 := by omega
      have hf : f k = f (k / 3) + 1 := by
        conv_lhs => rw [hk3]
        exact f_three hq
      rw [hf]
      have ih' := ih (k / 3) hq
      constructor
      · intro h
        rcases ih'.mp (by omega) with h' | h'
        · exact Or.inl (Or.inl ⟨_, h', by omega⟩)
        · exact Or.inr (by omega)
      · rintro ((⟨y, hy, h⟩ | ⟨y, hy, h⟩) | h)
        · have : y = (k / 3) % 3 ^ (n + 1) := by omega
          have := ih'.mpr (Or.inl (this ▸ hy))
          omega
        · omega
        · have := ih'.mpr (Or.inr (by omega))
          omega
    · have hk3 : k = 3 * ((k - 5) / 3) + 5 := by omega
      have hf : f k = g ((k - 5) / 3) + 1 := by
        conv_lhs => rw [hk3]
        exact f_five _
      rw [hf]
      have hG := Gs_iff n ((k - 5) / 3)
      have hdiv : k / 3 = (k - 5) / 3 + 1 := by omega
      rw [hdiv]
      constructor
      · intro h
        have h' := hG.mp (by omega)
        have hlt := Gs_lt n _ h'
        have hpos : 1 ≤ 3 ^ n := Nat.one_le_pow _ _ (by norm_num)
        have := succ_mod ((k - 5) / 3) (3 ^ (n + 1)) (by omega)
        exact Or.inl (Or.inr ⟨_, h', by omega⟩)
      · rintro ((⟨y, hy, h⟩ | ⟨y, hy, h⟩) | h)
        · omega
        · have hy' : ((k - 5) / 3) % 3 ^ (n + 1) = y := by
            have hm2 : ((k - 5) / 3) % 3 ^ (n + 1) < 3 ^ (n + 1) := Nat.mod_lt _ hN
            by_cases hw : ((k - 5) / 3) % 3 ^ (n + 1) + 1 = 3 ^ (n + 1)
            · have := succ_mod' ((k - 5) / 3) (3 ^ (n + 1)) hw
              omega
            · have := succ_mod ((k - 5) / 3) (3 ^ (n + 1)) (by omega)
              omega
          have := hG.mpr (hy' ▸ hy)
          omega
        · omega

end OMA.P_oeis_a354538

open OMA.S_oeis_a354538 OMA.P_oeis_a354538 in
theorem OMA.solution : type_of% @OMA.S_oeis_a354538.main := by
  intro n
  let emb := (R n).orderEmbOfFin (R_card n)
  let b : ℕ → ℕ := fun i => if h : i - 1 < 2 ^ n then emb ⟨i - 1, h⟩ else 0
  have hb : ∀ i : ℕ, (h1 : 1 ≤ i) → (hi : i ≤ 2 ^ n) → b i = emb ⟨i - 1, by omega⟩ := by
    intro i h1 hi
    have h : i - 1 < 2 ^ n := by omega
    simp only [b, dif_pos h]
  have hmono : ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ 2 ^ n → b i < b j := by
    intro i j hi hij hj
    rw [hb i hi (by omega), hb j (by omega) hj]
    apply emb.strictMono
    rw [Fin.mk_lt_mk]
    omega
  have hmem : ∀ i : ℕ, 1 ≤ i → i ≤ 2 ^ n → b i ∈ R n := by
    intro i hi hi2
    rw [hb i hi hi2]
    exact Finset.orderEmbOfFin_mem _ _ _
  have hsurj : ∀ x ∈ R n, ∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ n ∧ b i = x := by
    intro x hx
    have hr : x ∈ Set.range emb := by
      rw [Finset.range_orderEmbOfFin]; exact hx
    obtain ⟨⟨i, hi⟩, rfl⟩ := hr
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [hb (i + 1) (by omega) (by omega)]
    rfl
  have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
  have hle : ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ 2 ^ n → b i ≤ b j := by
    intro i j hi hij hj
    rcases Nat.eq_or_lt_of_le hij with h | h
    · rw [h]
    · exact (hmono i j hi h hj).le
  have hbox : ∀ k : ℕ, 1 ≤ k →
      (A322523 k = n ↔ (∃ i : ℕ, 1 ≤ i ∧ i ≤ 2 ^ n ∧ k ≡ b i [MOD 3 ^ (n + 1)]) ∨ k = 2 * 3 ^ n) := by
    intro k hk
    rw [A_eq_f k hk, R_iff n k hk]
    constructor
    · rintro (h | h)
      · obtain ⟨i, h1, h2, h3⟩ := hsurj _ h
        refine Or.inl ⟨i, h1, h2, ?_⟩
        rw [h3]
        exact (Nat.mod_modEq k _).symm
      · exact Or.inr h
    · rintro (⟨i, h1, h2, h3⟩ | h)
      · left
        have hm := hmem i h1 h2
        have h4 : k % 3 ^ (n + 1) = b i := by
          have h5 : k % 3 ^ (n + 1) = b i % 3 ^ (n + 1) := h3
          rw [h5, Nat.mod_eq_of_lt (R_bd n _ hm).2]
        rw [h4]; exact hm
      · exact Or.inr h
  refine ⟨b, hmono, ?_, ?_, hbox⟩
  · have hm1 := hmem 1 le_rfl hpow
    have hbd := R_bd n _ hm1
    have hleast : IsLeast {k : ℕ | 1 ≤ k ∧ A322523 k = n} (b 1) := by
      constructor
      · refine ⟨hbd.1, ?_⟩
        rw [A_eq_f _ hbd.1, R_iff n _ hbd.1, Nat.mod_eq_of_lt hbd.2]
        exact Or.inl hm1
      · rintro k ⟨hk, hk2⟩
        rw [A_eq_f k hk, R_iff n k hk] at hk2
        rcases hk2 with h | h
        · obtain ⟨i, h1, h2, h3⟩ := hsurj _ h
          have := hle 1 i le_rfl h1 h2
          have := Nat.mod_le k (3 ^ (n + 1))
          omega
        · obtain ⟨i, h1, h2, h3⟩ := hsurj _ (R_pow n)
          have := hle 1 i le_rfl h1 h2
          omega
    exact hleast.csInf_eq.symm
  · intro hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨h1, h2⟩ := R_max m
    obtain ⟨i, hi1, hi2, hi3⟩ := hsurj _ h1
    have := hle i _ hi1 hi2 le_rfl
    have := h2 _ (hmem _ hpow le_rfl)
    simp only [Nat.add_sub_cancel]
    omega
