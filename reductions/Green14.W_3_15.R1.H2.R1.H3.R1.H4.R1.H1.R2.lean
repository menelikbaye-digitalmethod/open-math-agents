import OMAReductions.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1
import Mathlib

/-!
Four exhaustive families of finite colour patterns for the 108/121 endpoint case.
All four families are supplied with proofs in the same submission. The partition
balances the saved search certificate so every part can be checked within the
ordinary per-file time limit. No claim is made to a new van der Waerden number.

Endpoint argument adapted from @Genbox, merged PR #37885.
Original target reduction: @minimumnz, merged PR #98988.
New case partition and certificates: @Egor-971 with Codex.
-/

namespace OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2

/-- Finite colour-pattern family 1; every colouring in it has a forbidden progression. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false) ∨
    (c 91 = true ∧ c 122 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = true) ∨
    (c 91 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = true)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

/-- Finite colour-pattern family 2; every colouring in it has a forbidden progression. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = false ∧ c 126 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false ∧ c 126 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = false ∧ c 126 = true)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

/-- Finite colour-pattern family 3; every colouring in it has a forbidden progression. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = true ∧ c 122 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false) ∨
    (c 91 = false ∧ c 93 = true ∧ c 122 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = false ∧ c 128 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = true)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

/-- Finite colour-pattern family 4; every colouring in it has a forbidden progression. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 108 = true → c 121 = true → c 217 = false →
    (∀ p : ℕ, 108 < p → p < 121 → c p = false) →
    ((c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false ∧ c 126 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = true) ∨
    (c 91 = true ∧ c 122 = false ∧ c 128 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = true)) →
    ∃ (b : Bool) (a d : ℕ), 0 < d ∧ a + (if b then 2 else 14) * d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a + t.val * d) = b

theorem colour_cases (c : ℕ → Bool) :
  ((c 91 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false) ∨
    (c 91 = true ∧ c 122 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = true) ∨
    (c 91 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = true)) ∨
  ((c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = false ∧ c 126 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false ∧ c 126 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = false ∧ c 126 = true)) ∨
  ((c 91 = false ∧ c 93 = true ∧ c 122 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false) ∨
    (c 91 = false ∧ c 93 = true ∧ c 122 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = true ∧ c 122 = false ∧ c 128 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = false ∧ c 124 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = true)) ∨
  ((c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = false ∧ c 124 = false ∧ c 126 = false) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = true) ∨
    (c 91 = true ∧ c 122 = false ∧ c 128 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = true ∧ c 122 = false ∧ c 128 = true) ∨
    (c 91 = false ∧ c 93 = false ∧ c 97 = false ∧ c 99 = false ∧ c 101 = false ∧ c 107 = true ∧ c 122 = true)) := by
  exact (match c 91 with
    | false => (match c 93 with
      | false => (match c 97 with
        | false => (match c 99 with
          | false => (match c 101 with
            | false => (match c 107 with
              | false => Or.inr (Or.inl (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))))
              | true => (match c 122 with
                | false => (match c 124 with
                  | false => (match c 126 with
                    | false => Or.inr (Or.inl (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))
                    | true => Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))
                  | true => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))
                | true => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))
            | true => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl⟩))))))
          | true => (match c 122 with
            | false => (match c 128 with
              | false => (match c 124 with
                | false => (match c 126 with
                  | false => Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩))))
                  | true => Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))
                | true => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)))))))))
              | true => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))))))))
            | true => Or.inl (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl⟩))))))
        | true => (match c 122 with
          | false => (match c 128 with
            | false => (match c 124 with
              | false => Or.inr (Or.inr (Or.inl (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)))))
              | true => Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))))))
            | true => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl, rfl⟩))))))))
          | true => Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl⟩)))))))
      | true => (match c 122 with
        | false => Or.inr (Or.inr (Or.inl (Or.inl (⟨rfl, rfl, rfl⟩))))
        | true => Or.inr (Or.inr (Or.inl (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩))))))))
    | true => (match c 122 with
      | false => (match c 128 with
        | false => (match c 124 with
          | false => Or.inl (Or.inl (⟨rfl, rfl, rfl, rfl⟩))
          | true => Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl, rfl⟩))))))
        | true => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (⟨rfl, rfl, rfl⟩)))))))
      | true => Or.inl (Or.inr (Or.inl (⟨rfl, rfl⟩)))))

theorem endpoint_blocked_blue (r : Fin 217 → Bool) (c : Nat → Bool)
    (agree : ∀ i : Fin 217, c i.val = r i) (endpoint : c 217 = false)
    (noRed : ∀ a d : Fin 217, 0 < d.val → a.val + 2 * d.val < 217 →
      ¬ ∀ t : Fin 3, r (Fin.ofNat 217 (a.val + t.val * d.val)) = true)
    (noBlue : ∀ a d : Fin 217, 0 < d.val → a.val + 14 * d.val < 217 →
      ¬ ∀ t : Fin 15, r (Fin.ofNat 217 (a.val + t.val * d.val)) = false)
    (forces : ∃ (b : Bool) (a d : Nat), 0 < d ∧ a + (if b then 2 else 14)*d < 218 ∧
      ∀ t : Fin 15, t.val ≤ (if b then 2 else 14) → c (a+t.val*d) = b) :
    ∃ d : Fin 16, 0 < d.val ∧ ∀ t : Fin 14,
      r (Fin.ofNat 217 (217 - (14 - t.val) * d.val)) = false := by
  have color_at (p : Nat) (hp : p < 217) : c p = r (Fin.ofNat 217 p) := by
    have index : Fin.ofNat 217 p = ⟨p, hp⟩ := Fin.ext (Nat.mod_eq_of_lt hp)
    rw [index]
    exact agree ⟨p, hp⟩
  obtain ⟨b,a,d,positive,bounded,mono⟩ := forces
  cases b
  · simp only [Bool.false_eq_true, if_false] at bounded mono
    by_cases inside : a+14*d < 217
    · have ha : a < 217 := by omega
      have hd : d < 217 := by omega
      exfalso
      apply noBlue ⟨a,ha⟩ ⟨d,hd⟩ positive inside
      intro t
      have ht : t.val ≤ 14 := by omega
      have within : a+t.val*d < 217 :=
        (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
      rw [← color_at _ within]
      exact mono t ht
    · have last : a+14*d = 217 := by omega
      refine ⟨⟨d, by omega⟩, positive, ?_⟩
      intro t
      have ht : t.val ≤ 13 := by omega
      have scaled := Nat.mul_le_mul_right d ht
      have within : a+t.val*d < 217 := by omega
      have same : 217 - (14-t.val)*d = a+t.val*d := by
        rw [Nat.sub_mul]
        omega
      rw [show 217-(14-t.val)*d = a+t.val*d from same, ← color_at _ within]
      exact mono ⟨t.val, by omega⟩ (by change t.val ≤ 14; omega)
  · simp only [if_true] at bounded mono
    have inside : a+2*d < 217 := by
      by_contra! outside
      have last : a+2*d = 217 := by omega
      have endRed := mono (2 : Fin 15) (by decide)
      change c (a+2*d) = true at endRed
      rw [last, endpoint] at endRed
      contradiction
    have ha : a < 217 := by omega
    have hd : d < 217 := by omega
    exfalso
    apply noRed ⟨a,ha⟩ ⟨d,hd⟩ positive inside
    intro t
    have ht : t.val ≤ 2 := by omega
    have within : a+t.val*d < 217 :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right d ht) a).trans_lt inside
    rw [← color_at _ within]
    exact mono ⟨t.val, by omega⟩ ht


theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1.H1 := by
  exact fun h1 h2 h3 h4 r h108 h121 gap noRed noBlue =>
    let c : ℕ → Bool := fun i => if h : i < 217 then r ⟨i, h⟩ else false
    let agree : ∀ i : Fin 217, c i.val = r i := fun i => by simp [c, i.isLt]
    let hEnd : c 217 = false := by simp [c]
    let h108' : c 108 = true := (agree 108).trans h108
    let h121' : c 121 = true := (agree 121).trans h121
    let between : ∀ i : ℕ, 108 < i → i < 121 → c i = false :=
      fun i hl hu => (agree ⟨i, by omega⟩).trans (gap ⟨i, by omega⟩ hl hu)
    endpoint_blocked_blue r c agree hEnd noRed noBlue
      ((colour_cases c).elim
        (fun h => h1 c h108' h121' hEnd between h)
        (fun h => h.elim
          (fun h => h2 c h108' h121' hEnd between h)
          (fun h => h.elim
            (fun h => h3 c h108' h121' hEnd between h)
            (fun h => h4 c h108' h121' hEnd between h))))

end OMA.R_Green14_W_3_15_R1_H2_R1_H3_R1_H4_R1_H1_R2
