import OMAStatements.S_oeis_a272617
import Mathlib

namespace OMA.R_oeis_a272617_R1

open OMA.S_oeis_a272617
lemma foldl_mod3 (l : List ℕ) : ∀ acc : ℕ,
    (l.foldl (fun acc m => acc * 10 ^ (Nat.digits 10 m).length + m) acc) % 3 = (acc + l.sum) % 3 := by
  induction l with
  | nil => intro acc; simp
  | cons m l ih =>
    intro acc
    rw [List.foldl_cons, ih, List.sum_cons]
    have h : 10 ^ (Nat.digits 10 m).length % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    rw [← add_assoc, Nat.add_mod, Nat.add_mod (acc * _), Nat.mul_mod, h]
    simp [Nat.add_mod]

lemma foldl_ge (l : List ℕ) : ∀ acc : ℕ,
    acc ≤ l.foldl (fun acc m => acc * 10 ^ (Nat.digits 10 m).length + m) acc := by
  induction l with
  | nil => intro acc; simp
  | cons m l ih =>
    intro acc
    rw [List.foldl_cons]
    refine le_trans ?_ (ih _)
    have : 1 ≤ 10 ^ (Nat.digits 10 m).length := Nat.one_le_pow _ _ (by norm_num)
    nlinarith

lemma sum_range_map (n : ℕ) : 2 * ((List.range n).map (· + 1)).sum = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, mul_add, ih]
    ring

lemma a_mod3 (n : ℕ) : a n % 3 = (n * (n + 1)) % 3 := by
  unfold a concatDigits
  rw [foldl_mod3]
  have hs : ((List.range n).reverse.map (· + 1) ++ (List.range n).map (· + 1)).sum
      = 2 * ((List.range n).map (· + 1)).sum := by
    simp [List.sum_append, List.sum_reverse, two_mul]
  rw [hs, sum_range_map]
  simp

lemma a_succ (k : ℕ) : ∃ X d : ℕ, 1 ≤ X ∧ 1 ≤ d ∧ a (k + 1) = X * 10 ^ d + (k + 1) := by
  unfold a concatDigits
  have e1 : (List.range (k + 1)).reverse.map (· + 1) ++ (List.range (k + 1)).map (· + 1)
      = (k + 1) :: ((List.range k).reverse.map (· + 1) ++ (List.range k).map (· + 1)) ++ [k + 1] := by
    simp [List.range_succ, List.reverse_append]
  rw [e1, List.foldl_append, List.foldl_cons, List.foldl_cons, List.foldl_nil]
  refine ⟨_, _, ?_, ?_, rfl⟩
  · refine le_trans ?_ (foldl_ge _ _)
    simp
  · have h := (Nat.digits_ne_nil_iff_ne_zero (b := 10) (n := k + 1)).mpr (by omega)
    cases hl : Nat.digits 10 (k + 1) with
    | nil => exact absurd hl h
    | cons _ _ => simp

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 6 = 1 → n % 5 ≠ 0 → n < 1000 → ¬ (a n).Prime
def H2 : Prop := ∀ n : ℕ, 1000 ≤ n → n % 6 = 1 → n % 5 ≠ 0 → ¬ (a n).Prime

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a272617.main := by
  intro h1 h2 n hn
  constructor
  · intro hp
    by_contra hne
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨X, d, hX, hd, ha⟩ := a_succ k
    have hbig : 10 ≤ a (k + 1) := by
      rw [ha]
      have : 10 ≤ 10 ^ d := by
        calc 10 = 10 ^ 1 := by norm_num
          _ ≤ 10 ^ d := Nat.pow_le_pow_right (by norm_num) hd
      nlinarith
    have h10 : a (k + 1) % 10 = (k + 1) % 10 := by
      obtain ⟨c, hc⟩ : 10 ∣ 10 ^ d := dvd_pow_self 10 (by omega)
      rw [ha, hc, show X * (10 * c) + (k + 1) = (k + 1) + 10 * (X * c) by ring,
        Nat.add_mul_mod_self_left]
    have m3 := a_mod3 (k + 1)
    have small : ∀ q : ℕ, q ∣ a (k + 1) → q < 10 → q = 1 := by
      intro q hq hq10
      rcases hp.eq_one_or_self_of_dvd q hq with h | h
      · exact h
      · omega
    by_cases e2 : (k + 1) % 2 = 0
    · have := small 2 (Nat.dvd_of_mod_eq_zero (by omega)) (by norm_num); omega
    by_cases e5 : (k + 1) % 5 = 0
    · have := small 5 (Nat.dvd_of_mod_eq_zero (by omega)) (by norm_num); omega
    obtain h | h | h : (k + 1) % 3 = 0 ∨ (k + 1) % 3 = 1 ∨ (k + 1) % 3 = 2 := by omega
    · have hd3 : 3 ∣ (k + 1) * (k + 1 + 1) := dvd_mul_of_dvd_left (by omega) _
      rw [Nat.mod_eq_zero_of_dvd hd3] at m3
      have := small 3 (Nat.dvd_of_mod_eq_zero m3) (by norm_num); omega
    · by_cases hb : k + 1 < 1000
      · exact h1 (k + 1) (by omega) (by omega) e5 hb hp
      · exact h2 (k + 1) (by omega) (by omega) e5 hp
    · have hd3 : 3 ∣ (k + 1) * (k + 1 + 1) := dvd_mul_of_dvd_right (by omega) _
      rw [Nat.mod_eq_zero_of_dvd hd3] at m3
      have := small 3 (Nat.dvd_of_mod_eq_zero m3) (by norm_num); omega
  · rintro rfl
    have : a 1 = 11 := by simp [a, concatDigits]
    rw [this]; norm_num


end OMA.R_oeis_a272617_R1
