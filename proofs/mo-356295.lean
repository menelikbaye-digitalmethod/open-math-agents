import OMAStatements.S_mo_356295
import Mathlib

namespace OMA.P_mo_356295

open OMA.S_mo_356295

/-- multiplication by 7 + 24 i, written on pairs (x, Y) standing for x + 24 Y i -/
def step (p : ℤ × ℤ) : ℤ × ℤ := (7 * p.1 - 576 * p.2, p.1 + 7 * p.2)

/-- (7 + 24 i)^k = x + 24 Y i -/
def sq : ℕ → ℤ × ℤ
  | 0 => (1, 0)
  | k + 1 => step (sq k)

lemma norm_sq (k : ℕ) : (sq k).1 ^ 2 + 576 * (sq k).2 ^ 2 = 625 ^ k := by
  induction k with
  | zero => simp [sq]
  | succ k ih =>
    simp only [sq, step]
    rw [pow_succ (625 : ℤ) k, ← ih]
    ring

lemma mod5 (k : ℕ) : (sq (k + 1)).1 % 5 = (2 * (sq (k + 1)).2) % 5 ∧ (sq (k + 1)).2 % 5 ≠ 0 := by
  induction k with
  | zero => simp [sq, step]
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have e1 : (sq (k + 1 + 1)).1 = 7 * (sq (k + 1)).1 - 576 * (sq (k + 1)).2 := rfl
    have e2 : (sq (k + 1 + 1)).2 = (sq (k + 1)).1 + 7 * (sq (k + 1)).2 := rfl
    rw [e1, e2]
    omega

lemma bal1 (x Y : ℤ) (h : 100 * x ^ 2 ≤ 576 * Y ^ 2) (hY : Y ≠ 0) :
    576 * (x + 7 * Y) ^ 2 < 100 * (7 * x - 576 * Y) ^ 2 ∧
    (7 * x - 576 * Y) ^ 2 < 100 * (576 * (x + 7 * Y) ^ 2) := by
  have hp : 0 < Y ^ 2 := by positivity
  constructor <;> nlinarith [sq_nonneg (10 * x - 24 * Y), sq_nonneg (10 * x + 24 * Y)]

lemma bal2 (x Y : ℤ) (h : 100 * (576 * Y ^ 2) ≤ x ^ 2) (hx : x ≠ 0) :
    576 * (x + 7 * Y) ^ 2 < 100 * (7 * x - 576 * Y) ^ 2 ∧
    (7 * x - 576 * Y) ^ 2 < 100 * (576 * (x + 7 * Y) ^ 2) := by
  have hp : 0 < x ^ 2 := by positivity
  constructor <;> nlinarith [sq_nonneg (x - 240 * Y), sq_nonneg (x + 240 * Y)]

/-- absolute values -/
def X (k : ℕ) : ℕ := (sq k).1.natAbs
def Yn (k : ℕ) : ℕ := (sq k).2.natAbs

lemma X_cast (k : ℕ) : ((X k : ℕ) : ℤ) ^ 2 = (sq k).1 ^ 2 := by simp [X]
lemma Yn_cast (k : ℕ) : ((Yn k : ℕ) : ℤ) ^ 2 = (sq k).2 ^ 2 := by simp [Yn]

lemma nsum (k : ℕ) : X k ^ 2 + 576 * Yn k ^ 2 = 625 ^ k := by
  have h := norm_sq k
  rw [← X_cast, ← Yn_cast] at h
  exact_mod_cast h

lemma X_mod (k : ℕ) (hk : 1 ≤ k) : ¬ 5 ∣ X k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := mod5 j
  intro hd
  have : (5 : ℤ) ∣ (sq (j + 1)).1 := by
    have := Int.natCast_dvd.mpr hd
    simpa using this
  omega

lemma Yn_ne (k : ℕ) (hk : 1 ≤ k) : Yn k ≠ 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have h := mod5 j
  intro h0
  have : (sq (j + 1)).2 = 0 := by simpa [Yn] using h0
  omega

lemma X_ne (k : ℕ) (hk : 1 ≤ k) : X k ≠ 0 := by
  intro h0
  exact X_mod k hk (by simp [h0])

/-- balanced index -/
def good (k : ℕ) : Prop :=
  576 * Yn k ^ 2 < 100 * X k ^ 2 ∧ X k ^ 2 < 100 * (576 * Yn k ^ 2)

lemma good_or (k : ℕ) (hk : 1 ≤ k) : good k ∨ good (k + 1) := by
  have key : ∀ j, good j ↔ (576 * (sq j).2 ^ 2 < 100 * (sq j).1 ^ 2 ∧
      (sq j).1 ^ 2 < 100 * (576 * (sq j).2 ^ 2)) := by
    intro j
    unfold good
    rw [← X_cast, ← Yn_cast]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  have hY : (sq k).2 ≠ 0 := by
    have := Yn_ne k hk
    simpa [Yn] using this
  have hx : (sq k).1 ≠ 0 := by
    have := X_ne k hk
    simpa [X] using this
  rw [key, key]
  have e1 : (sq (k + 1)).1 = 7 * (sq k).1 - 576 * (sq k).2 := rfl
  have e2 : (sq (k + 1)).2 = (sq k).1 + 7 * (sq k).2 := rfl
  rw [e1, e2]
  by_cases c1 : 100 * (sq k).1 ^ 2 ≤ 576 * (sq k).2 ^ 2
  · exact Or.inr (bal1 _ _ c1 hY)
  · by_cases c2 : 100 * (576 * (sq k).2 ^ 2) ≤ (sq k).1 ^ 2
    · exact Or.inr (bal2 _ _ c2 hx)
    · exact Or.inl ⟨by omega, by omega⟩

lemma rad_le (n m : ℕ) (hm : 0 < m) (h : ∀ p, p.Prime → p ∣ n → p ∣ m) : rad n ≤ m := by
  apply Nat.le_of_dvd hm
  unfold rad
  refine dvd_trans (Finset.prod_dvd_prod_of_subset _ m.primeFactors _ ?_)
    (Nat.prod_primeFactors_dvd m)
  intro p hp
  rw [Nat.mem_primeFactors] at hp ⊢
  exact ⟨hp.1, h p hp.1 hp.2.1, hm.ne'⟩

lemma rad_bound (k : ℕ) (hk : 1 ≤ k) :
    rad (X k ^ 2 * (576 * Yn k ^ 2) * 625 ^ k) < 625 ^ k := by
  have hX := Nat.pos_of_ne_zero (X_ne k hk)
  have hY := Nat.pos_of_ne_zero (Yn_ne k hk)
  have hle : rad (X k ^ 2 * (576 * Yn k ^ 2) * 625 ^ k) ≤ 30 * X k * Yn k := by
    apply rad_le _ _ (by positivity)
    intro p hp hd
    rcases (Nat.Prime.dvd_mul hp).mp hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp).mp h1 with h2 | h2
      · exact Dvd.dvd.mul_right (Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h2) _) _
      · rcases (Nat.Prime.dvd_mul hp).mp h2 with h3 | h3
        · have e : (576 : ℕ) = 2 ^ 6 * 3 ^ 2 := by norm_num
          rw [e] at h3
          rcases (Nat.Prime.dvd_mul hp).mp h3 with h4 | h4
          · have := hp.dvd_of_dvd_pow h4
            exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_trans this (by norm_num)) _) _
          · have := hp.dvd_of_dvd_pow h4
            exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_trans this (by norm_num)) _) _
        · exact Dvd.dvd.mul_left (hp.dvd_of_dvd_pow h3) _
    · have h2 := hp.dvd_of_dvd_pow h1
      have e : (625 : ℕ) = 5 ^ 4 := by norm_num
      rw [e] at h2
      have := hp.dvd_of_dvd_pow h2
      exact Dvd.dvd.mul_right (Dvd.dvd.mul_right (dvd_trans this (by norm_num)) _) _
  have hs := nsum k
  have h48 : 48 * (X k * Yn k) ≤ X k ^ 2 + 576 * Yn k ^ 2 := by
    zify
    nlinarith [sq_nonneg ((X k : ℤ) - 24 * (Yn k : ℤ))]
  have hpos : 0 < X k * Yn k := Nat.mul_pos hX hY
  have e30 : 30 * X k * Yn k = 30 * (X k * Yn k) := by ring
  omega

lemma coprime_AB (k : ℕ) (hk : 1 ≤ k) : Nat.Coprime (X k ^ 2) (576 * Yn k ^ 2) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hne
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hne
  have h1 : p ∣ X k ^ 2 := dvd_trans hd (Nat.gcd_dvd_left _ _)
  have h2 : p ∣ 576 * Yn k ^ 2 := dvd_trans hd (Nat.gcd_dvd_right _ _)
  have h3 : p ∣ 625 ^ k := by
    rw [← nsum k]
    exact dvd_add h1 h2
  have h4 := hp.dvd_of_dvd_pow h3
  have e : (625 : ℕ) = 5 ^ 4 := by norm_num
  rw [e] at h4
  have h5 := hp.dvd_of_dvd_pow h4
  have h6 : p = 5 := (Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h5
  rw [h6] at h1
  exact X_mod k hk ((by norm_num : Nat.Prime 5).dvd_of_dvd_pow h1)

/-- the ordered triple -/
noncomputable def t (k : ℕ) : ℕ × ℕ × ℕ :=
  if X k ^ 2 < 576 * Yn k ^ 2 then (X k ^ 2, 576 * Yn k ^ 2, 625 ^ k)
  else (576 * Yn k ^ 2, X k ^ 2, 625 ^ k)

lemma t_c (k : ℕ) : (t k).2.2 = 625 ^ k := by
  unfold t
  split_ifs <;> rfl

lemma t_mem (k : ℕ) (hk : 1 ≤ k) (hg : good k) :
    t k ∈ {t : ℕ × ℕ × ℕ | IsABCTriple t.1 t.2.1 t.2.2 ∧ (1 / 100 : ℝ) < (t.1 : ℝ) / (t.2.1 : ℝ)} := by
  have hX := Nat.pos_of_ne_zero (X_ne k hk)
  have hY := Nat.pos_of_ne_zero (Yn_ne k hk)
  have hXX : 0 < X k ^ 2 := by positivity
  have hYY : 0 < 576 * Yn k ^ 2 := by positivity
  have hs := nsum k
  have hc := coprime_AB k hk
  have hr := rad_bound k hk
  obtain ⟨g1, g2⟩ := hg
  have hodd : Odd (625 ^ k) := Odd.pow (by decide)
  have hne : X k ^ 2 ≠ 576 * Yn k ^ 2 := by
    intro he
    rw [he] at hs
    rw [← hs] at hodd
    rcases hodd with ⟨m, hm⟩
    omega
  unfold t
  split_ifs with hlt
  · refine ⟨⟨hXX, hlt, hs, hc, hr⟩, ?_⟩
    show (1 / 100 : ℝ) < ((X k ^ 2 : ℕ) : ℝ) / ((576 * Yn k ^ 2 : ℕ) : ℝ)
    have hb : (0 : ℝ) < ((576 * Yn k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hYY
    rw [lt_div_iff₀ hb]
    have : ((576 * Yn k ^ 2 : ℕ) : ℝ) < ((100 * X k ^ 2 : ℕ) : ℝ) := by exact_mod_cast g1
    push_cast at this ⊢
    linarith
  · have hlt2 : 576 * Yn k ^ 2 < X k ^ 2 := by omega
    have hr2 : rad (576 * Yn k ^ 2 * X k ^ 2 * 625 ^ k) < 625 ^ k := by
      rw [mul_comm (576 * Yn k ^ 2) (X k ^ 2)]
      exact hr
    refine ⟨⟨hYY, hlt2, (by rw [add_comm]; exact hs), hc.symm, hr2⟩, ?_⟩
    show (1 / 100 : ℝ) < ((576 * Yn k ^ 2 : ℕ) : ℝ) / ((X k ^ 2 : ℕ) : ℝ)
    have hb : (0 : ℝ) < ((X k ^ 2 : ℕ) : ℝ) := by exact_mod_cast hXX
    rw [lt_div_iff₀ hb]
    have : ((X k ^ 2 : ℕ) : ℝ) < ((100 * (576 * Yn k ^ 2) : ℕ) : ℝ) := by exact_mod_cast g2
    push_cast at this ⊢
    linarith

lemma inf_good : {k : ℕ | 1 ≤ k ∧ good k}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  rcases good_or (n + 1) (by omega) with h | h
  · exact ⟨n + 1, ⟨by omega, h⟩, by omega⟩
  · exact ⟨n + 2, ⟨by omega, h⟩, by omega⟩

end OMA.P_mo_356295

open OMA.P_mo_356295 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356295.main) := by
  intro h
  have hf := h (1 / 100) (by norm_num) (by norm_num)
  have hinj : Set.InjOn t {k : ℕ | 1 ≤ k ∧ good k} := by
    intro i _ j _ hij
    have h1 : (t i).2.2 = (t j).2.2 := by rw [hij]
    rw [t_c, t_c] at h1
    exact Nat.pow_right_injective (by norm_num) h1
  have himg := inf_good.image hinj
  apply himg
  apply hf.subset
  rintro _ ⟨k, ⟨hk, hg⟩, rfl⟩
  exact t_mem k hk hg
