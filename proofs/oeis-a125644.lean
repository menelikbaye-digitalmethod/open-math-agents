import OMAStatements.S_oeis_a125644
import Mathlib

open OMA.S_oeis_a125644

def flipF : List Bool → List Bool
  | [] => []
  | false :: w => true :: w
  | true :: w => true :: flipF w

theorem flipF_length (w : List Bool) : (flipF w).length = w.length := by
  induction w with
  | nil => rfl
  | cons d w ih => cases d <;> simp [flipF, ih]

theorem walks_add (w : List Bool) : ∀ g1 g2 : ℕ → ℕ,
    walks w (fun h => g1 h + g2 h) = walks w g1 + walks w g2 := by
  induction w with
  | nil => intro g1 g2; rfl
  | cons d w ih =>
    intro g1 g2
    cases d
    · exact ih (fun h => g1 (h + 1)) (fun h => g2 (h + 1))
    · show walks w (fun h => ∑ j ∈ Finset.range (h + 1), (g1 j + g2 j)) = _
      simp only [Finset.sum_add_distrib]
      exact ih _ _

theorem walks_P (w : List Bool) (hw : false ∈ w) : ∀ f : ℕ → ℕ,
    walks w (fun h => ∑ j ∈ Finset.range (h + 1), f j) = walks w f + walks (flipF w) f := by
  induction w with
  | nil => simp at hw
  | cons d v ih =>
    intro f
    cases d
    · show walks v (fun h => ∑ j ∈ Finset.range (h + 1 + 1), f j) =
        walks v (fun h => f (h + 1)) + walks v (fun h => ∑ j ∈ Finset.range (h + 1), f j)
      simp only [Finset.sum_range_succ _ (_ + 1)]
      rw [← walks_add]
      congr 1
      funext h
      ring
    · have hv : false ∈ v := by simpa using hw
      show walks v (fun h => ∑ j ∈ Finset.range (h + 1), ∑ i ∈ Finset.range (j + 1), f i) =
        walks v (fun h => ∑ j ∈ Finset.range (h + 1), f j) +
          walks (flipF v) (fun h => ∑ j ∈ Finset.range (h + 1), f j)
      exact ih hv _

theorem walks_true (w : List Bool) (hw : false ∉ w) : ∀ f : ℕ → ℕ, walks w f = f 0 := by
  induction w with
  | nil => intro f; rfl
  | cons d v ih =>
    intro f
    cases d
    · simp at hw
    · have hv : false ∉ v := by simpa using hw
      show walks v (fun h => ∑ j ∈ Finset.range (h + 1), f j) = f 0
      rw [ih hv]
      simp

theorem invL_zero (w : List Bool) (hw : false ∉ w) : inverted w = 0 := by
  induction w with
  | nil => rfl
  | cons d v ih =>
    cases d
    · simp at hw
    · have hv : false ∉ v := by simpa using hw
      simp [inverted, ih hv]

theorem invL_pos (w : List Bool) (hw : false ∈ w) : 1 ≤ inverted w := by
  induction w with
  | nil => simp at hw
  | cons d v ih =>
    cases d
    · simp [inverted]
    · have hv : false ∈ v := by simpa using hw
      have := ih hv
      simp [inverted]; omega

theorem lo_eq (n : ℕ) : leastOne n = if n = 0 then 0 else if n % 2 = 1 then 1 else 2 * leastOne (n / 2) := by
  rw [leastOne]

theorem lo_le (n : ℕ) : leastOne n ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [lo_eq]
    split_ifs with h0 h1
    · omega
    · omega
    · have := ih (n / 2) (by omega)
      omega

theorem invL_flip (w : List Bool) (hw : false ∈ w) :
    inverted (flipF w) = inverted w - leastOne (inverted w) := by
  induction w with
  | nil => simp at hw
  | cons d v ih =>
    cases d
    · simp only [flipF, inverted]
      rw [lo_eq, if_neg (by omega), if_pos (by omega)]
      omega
    · have hv : false ∈ v := by simpa using hw
      simp only [flipF, inverted]
      have hm := invL_pos v hv
      rw [ih hv, lo_eq (2 * inverted v), if_neg (by omega), if_neg (by omega),
        show 2 * inverted v / 2 = inverted v by omega]
      have := lo_le (inverted v)
      omega

theorem b_eq (n : ℕ) : b n = if n = 0 then 1 else if n % 2 = 1 then b (n / 2)
    else b (n / 2) + b (n / 2 - leastOne (n / 2)) := by
  rw [b]

theorem key (L : ℕ) : ∀ w : List Bool, w.length = L → walks w (fun _ => 1) = b (inverted w) := by
  induction L using Nat.strong_induction_on with
  | _ L ih =>
    intro w hL
    rcases w with _ | ⟨d, v⟩
    · simp [walks, inverted, b_eq]
    · simp only [List.length_cons] at hL
      cases d
      · show walks v (fun _ => 1) = b (2 * inverted v + 1)
        rw [ih v.length (by omega) v rfl, b_eq (2 * inverted v + 1), if_neg (by omega),
          if_pos (by omega), show (2 * inverted v + 1) / 2 = inverted v by omega]
      · show walks v (fun h => ∑ j ∈ Finset.range (h + 1), (fun _ => 1) j) = b (2 * inverted v)
        by_cases hv : false ∈ v
        · have hm := invL_pos v hv
          rw [walks_P v hv, ih v.length (by omega) v rfl,
            ih (flipF v).length (by rw [flipF_length]; omega) (flipF v) rfl, invL_flip v hv,
            b_eq (2 * inverted v), if_neg (by omega), if_neg (by omega),
            show 2 * inverted v / 2 = inverted v by omega]
        · rw [walks_true v hv, invL_zero v hv]
          simp [b_eq]

theorem OMA.solution : type_of% @OMA.S_oeis_a125644.main := by
  intro n
  unfold a complementIndex
  by_cases h : n = 0
  · subst h; simp [b_eq]
  · rw [if_neg h, if_neg h]
    exact key _ _ rfl
