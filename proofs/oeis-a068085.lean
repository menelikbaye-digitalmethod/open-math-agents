import OMAStatements.S_oeis_a068085
import Mathlib

-- Problem: A068085: Numbers k such that k and 10*k are both triangular numbers.
-- With x = 2t+1, y = 2s+1 the condition becomes the Pell-type equation y^2 + 9 = 10 x^2,
-- whose positive solutions form three orbits of (x, y) -> (19x + 6y, 60x + 19y).

namespace OMA.A068085

def g : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (3, 9)
  | 2 => (13, 41)
  | n + 3 => (19 * (g n).1 + 6 * (g n).2, 60 * (g n).1 + 19 * (g n).2)

lemma g_add (n : ℕ) :
    g (n + 3) = (19 * (g n).1 + 6 * (g n).2, 60 * (g n).1 + 19 * (g n).2) := by
  rw [g]

lemma g_eq (n : ℕ) : (g n).2 ^ 2 + 9 = 10 * (g n).1 ^ 2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => norm_num [g]
    | 1, _ => norm_num [g]
    | 2, _ => norm_num [g]
    | m + 3, ih =>
      have h := ih m (by omega)
      rw [g_add]
      dsimp only
      nlinarith [h]

lemma g_lt (n : ℕ) : (g n).1 < (g (n + 1)).1 ∧ (g n).2 < (g (n + 1)).2 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => norm_num [g]
    | 1, _ => norm_num [g]
    | 2, _ => norm_num [g]
    | m + 3, ih =>
      have h := ih m (by omega)
      rw [show m + 3 + 1 = (m + 1) + 3 by omega, g_add, g_add]
      dsimp only
      omega

lemma g_surj (x : ℕ) : ∀ y : ℕ, y ^ 2 + 9 = 10 * x ^ 2 → ∃ n, g n = (x, y) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
    intro y h
    by_cases hx : x ≤ 18
    · have hy : y ≤ 57 := by nlinarith
      have key : ∀ x ≤ 18, ∀ y ≤ 57, y ^ 2 + 9 = 10 * x ^ 2 →
          (x, y) = (1, 1) ∨ (x, y) = (3, 9) ∨ (x, y) = (13, 41) := by
        decide +kernel
      rcases key x hx y hy h with h | h | h
      · exact ⟨0, by rw [h, g]⟩
      · exact ⟨1, by rw [h, g]⟩
      · exact ⟨2, by rw [h, g]⟩
    · rw [not_le] at hx
      have h1 : 6 * y < 19 * x := by nlinarith
      have h2 : 60 * x < 19 * y := by nlinarith
      have h3 : 3 * x < y := by nlinarith
      obtain ⟨u, hu⟩ : ∃ u, 19 * x = 6 * y + u := ⟨19 * x - 6 * y, by omega⟩
      obtain ⟨v, hv⟩ : ∃ v, 19 * y = 60 * x + v := ⟨19 * y - 60 * x, by omega⟩
      have e1 : x = 19 * u + 6 * v := by omega
      have e2 : y = 60 * u + 19 * v := by omega
      have huv : v ^ 2 + 9 = 10 * u ^ 2 := by
        subst e1 e2
        nlinarith [h]
      obtain ⟨n, hn⟩ := ih u (by omega) v huv
      exact ⟨n + 3, by rw [g_add, hn, e1, e2]⟩

def kk (n : ℕ) : ℕ := ((g n).1 ^ 2 - 1) / 8

lemma odd_of_eq {x y : ℕ} (h : y ^ 2 + 9 = 10 * x ^ 2) : x % 2 = 1 ∧ y % 2 = 1 := by
  have key : ∀ a < 8, ∀ b < 8, (b ^ 2 + 9) % 8 = (10 * a ^ 2) % 8 → a % 2 = 1 ∧ b % 2 = 1 := by
    decide
  have h' : ((y % 8) ^ 2 + 9) % 8 = (10 * (x % 8) ^ 2) % 8 := by
    have := congrArg (· % 8) h
    simpa [Nat.add_mod, Nat.mul_mod, Nat.pow_mod] using this
  have := key (x % 8) (Nat.mod_lt _ (by norm_num)) (y % 8) (Nat.mod_lt _ (by norm_num)) h'
  omega

lemma odd_form {x : ℕ} (h : x % 2 = 1) : ∃ t, x = 2 * t + 1 := ⟨x / 2, by omega⟩

lemma sq_form (t : ℕ) : 8 ∣ (2 * t + 1) ^ 2 - 1 := by
  have h : (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) := by
    have : (2 * t + 1) ^ 2 = 4 * (t * (t + 1)) + 1 := by ring
    omega
  rw [h]
  obtain ⟨c, hc⟩ := (Nat.even_mul_succ_self t).two_dvd
  exact ⟨c, by omega⟩

lemma kk_eq (n : ℕ) : 8 * kk n + 1 = (g n).1 ^ 2 := by
  obtain ⟨t, ht⟩ := odd_form (odd_of_eq (g_eq n)).1
  have hd : 8 ∣ (g n).1 ^ 2 - 1 := by rw [ht]; exact sq_form t
  have hpos : 1 ≤ (g n).1 ^ 2 := by rw [ht]; exact Nat.one_le_pow _ _ (by omega)
  have := Nat.mul_div_cancel' hd
  unfold kk
  omega

lemma kk_mono : StrictMono kk := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  have h1 := kk_eq n
  have h2 := kk_eq (n + 1)
  have h3 := (g_lt n).1
  have : (g n).1 ^ 2 < (g (n + 1)).1 ^ 2 := Nat.pow_lt_pow_left h3 (by norm_num)
  omega

def P (k : ℕ) : Prop := OMA.S_oeis_a068085.triangular k ∧ OMA.S_oeis_a068085.triangular (10 * k)

lemma range_kk : Set.range kk = {k | P k} := by
  ext k
  constructor
  · rintro ⟨n, rfl⟩
    have hk := kk_eq n
    have he := g_eq n
    obtain ⟨t, ht⟩ := odd_form (odd_of_eq he).1
    obtain ⟨s, hs⟩ := odd_form (odd_of_eq he).2
    rw [ht] at hk he
    rw [hs] at he
    refine ⟨⟨t, ?_⟩, ⟨s, ?_⟩⟩ <;> nlinarith
  · rintro ⟨⟨t, ht⟩, ⟨s, hs⟩⟩
    obtain ⟨n, hn⟩ := g_surj (2 * t + 1) (2 * s + 1) (by nlinarith)
    refine ⟨n, ?_⟩
    have hk := kk_eq n
    rw [hn] at hk
    dsimp only at hk
    nlinarith

lemma nth_eq : Nat.nth P = kk := by
  have hinf : {k | P k}.Infinite := by
    rw [← range_kk]; exact Set.infinite_range_of_injective kk_mono.injective
  exact ((Nat.nth_strictMono hinf).range_inj kk_mono).1
    (by rw [Nat.range_nth_of_infinite hinf, range_kk])

lemma step (n : ℕ) : (kk (n + 6) : ℤ) = 1442 * kk (n + 3) - kk n + 99 := by
  have h0 : (8 * kk n + 1 : ℤ) = (g n).1 ^ 2 := by exact_mod_cast kk_eq n
  have h3 : (8 * kk (n + 3) + 1 : ℤ) = (g (n + 3)).1 ^ 2 := by exact_mod_cast kk_eq (n + 3)
  have h6 : (8 * kk (n + 6) + 1 : ℤ) = (g (n + 6)).1 ^ 2 := by exact_mod_cast kk_eq (n + 6)
  have he : ((g n).2 ^ 2 + 9 : ℤ) = 10 * (g n).1 ^ 2 := by exact_mod_cast g_eq n
  rw [show n + 6 = (n + 3) + 3 by omega] at h6 ⊢
  rw [g_add, g_add] at h6
  rw [g_add] at h3
  push_cast at h3 h6
  linarith [h0, h3, h6, he]

end OMA.A068085

theorem OMA.solution : type_of% @OMA.S_oeis_a068085.main := by
  intro n
  have ha : ∀ m, OMA.S_oeis_a068085.a m = (OMA.A068085.kk m : ℤ) := fun m => by
    rw [← OMA.A068085.nth_eq]; rfl
  simp only [ha]
  have h1 := OMA.A068085.step n
  have h2 := OMA.A068085.step (n + 1)
  rw [show n + 1 + 6 = n + 7 by omega, show n + 1 + 3 = n + 4 by omega] at h2
  linarith
