import OMAStatements.S_mo_480589
import Mathlib

open BigOperators Polynomial OMA.S_mo_480589

private noncomputable def diagonal : ℕ → Polynomial ℕ
  | 0 => 1
  | n + 1 => triangle n n

private theorem expand_triangle (k n : ℕ) (hk : k ≤ n) :
    X ^ ((n + 1 - k).choose 2) * triangle k n =
      ∑ i ∈ Finset.range (k + 1), X ^ ((n + 1 - i).choose 2) * diagonal i := by
  induction k with
  | zero => simp [triangle, diagonal]
  | succ k ih =>
    have hsub : n + 1 - (k + 1) = n - k := by omega
    have hsub' : n + 1 - k = (n - k) + 1 := by omega
    have hchoose : (n + 1 - (k + 1)).choose 2 + (n - k) =
        (n + 1 - k).choose 2 := by
      rw [hsub, hsub', Nat.choose_succ_succ' (n - k) 1, Nat.choose_one_right]
      exact add_comm _ _
    rw [triangle, if_neg (by omega), Finset.sum_range_succ, mul_add, ← mul_assoc, ← pow_add,
      hchoose, ih (by omega)]
    rfl

private theorem diagonal_recurrence (n : ℕ) :
    diagonal (n + 1) =
      ∑ i ∈ Finset.range (n + 1), X ^ ((n + 1 - i).choose 2) * diagonal i := by
  have h := expand_triangle n n le_rfl
  have hsub : n + 1 - n = 1 := by omega
  simpa [hsub, diagonal] using h

private theorem support_step (n d : ℕ) :
    d ∈ (diagonal (n + 1)).support ↔
      ∃ i ∈ Finset.range (n + 1),
        (n + 1 - i).choose 2 ≤ d ∧ d - (n + 1 - i).choose 2 ∈ (diagonal i).support := by
  rw [diagonal_recurrence]
  simp only [Polynomial.mem_support_iff, Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow_mul',
    ← Nat.pos_iff_ne_zero]
  rw [Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · rintro ⟨i, hi, hpos⟩
    by_cases hle : (n + 1 - i).choose 2 ≤ d
    · exact ⟨i, hi, hle, by simpa [hle] using hpos⟩
    · simp [hle] at hpos
  · rintro ⟨i, hi, hle, hpos⟩
    exact ⟨i, hi, by simpa [hle] using hpos⟩

private theorem support_iff_parts (n d : ℕ) :
    d ∈ (diagonal n).support ↔
      ∃ parts : List ℕ, parts.sum = n ∧ (∀ a ∈ parts, 0 < a) ∧
        d = (parts.map fun a => a.choose 2).sum := by
  induction n using Nat.strong_induction_on generalizing d with
  | h n ih =>
    cases n with
    | zero =>
      simp only [diagonal, Polynomial.mem_support_iff, Polynomial.coeff_one,
        ite_ne_right_iff]
      constructor
      · rintro ⟨rfl, _⟩
        exact ⟨[], rfl, by simp, rfl⟩
      · rintro ⟨parts, hs, hp, hd⟩
        cases parts with
        | nil => exact ⟨hd, by decide⟩
        | cons a as =>
          have ha := hp a (by simp)
          simp only [List.sum_cons] at hs
          omega
    | succ n =>
      rw [support_step]
      constructor
      · rintro ⟨i, hi, hle, hd⟩
        have hil := Finset.mem_range.mp hi
        obtain ⟨parts, hs, hp, hdeg⟩ := (ih i hil _).mp hd
        refine ⟨(n + 1 - i) :: parts, ?_, ?_, ?_⟩
        · simp only [List.sum_cons, hs]
          omega
        · intro a ha
          rcases List.mem_cons.mp ha with hhead | htail
          · omega
          · exact hp a htail
        · simp only [List.map_cons, List.sum_cons]
          omega
      · rintro ⟨parts, hs, hp, hd⟩
        cases parts with
        | nil =>
          simp only [List.sum_nil] at hs
          omega
        | cons a as =>
          have ha := hp a (by simp)
          simp only [List.sum_cons, List.map_cons] at hs hd
          have hi : as.sum < n + 1 := by omega
          have hfirst : n + 1 - as.sum = a := by omega
          refine ⟨as.sum, Finset.mem_range.mpr hi, ?_, ?_⟩
          · rw [hfirst]
            omega
          · have he : d - (n + 1 - as.sum).choose 2 = (as.map fun x => x.choose 2).sum := by
              rw [hfirst]
              omega
            rw [he]
            exact (ih as.sum hi _).mpr ⟨as, rfl, fun x hx => hp x (List.mem_cons_of_mem _ hx), rfl⟩

private theorem square_eq_choose (n : ℕ) : n ^ 2 = n + 2 * n.choose 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    nlinarith

private theorem sum_square_eq (parts : List ℕ) :
    (parts.map fun a => a ^ 2).sum = parts.sum + 2 * (parts.map fun a => a.choose 2).sum := by
  induction parts with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, square_eq_choose a, ih]
    omega

theorem OMA.solution : type_of% @OMA.S_mo_480589.main := by
  intro n
  let toSquare : ℕ → ℕ := fun d => n + 1 + 2 * d
  have hinj : Function.Injective toSquare := by
    intro a b hab
    dsimp [toSquare] at hab
    omega
  have himage :
      squareSums (n + 1) = toSquare '' ((diagonal (n + 1)).support : Set ℕ) := by
    ext s
    constructor
    · rintro ⟨parts, hs, hp, rfl⟩
      refine ⟨(parts.map fun a => a.choose 2).sum, ?_, ?_⟩
      · exact (support_iff_parts _ _).mpr ⟨parts, hs, hp, rfl⟩
      · dsimp [toSquare]
        rw [sum_square_eq, hs]
    · rintro ⟨d, hd, rfl⟩
      obtain ⟨parts, hs, hp, hdeg⟩ :=
        (support_iff_parts _ _).mp (show d ∈ (diagonal (n + 1)).support from hd)
      refine ⟨parts, hs, hp, ?_⟩
      dsimp [toSquare]
      rw [sum_square_eq, hs, hdeg]
  rw [himage, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]
  rfl
