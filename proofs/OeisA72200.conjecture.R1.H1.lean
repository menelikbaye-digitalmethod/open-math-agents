import OMAReductions.R_OeisA72200_conjecture_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.IntervalCases

-- Step OeisA72200.conjecture.R1.H1: no k! with k ≤ 10000 has exactly 24 sixes.
-- Credit: @WhiteNoiseGuy
-- Method: for k ≤ 194 the sixes of k! are counted in full. For larger k the kernel keeps k! with its
-- trailing zeros removed and finds at least 25 sixes among its lowest 900 digits.

namespace SixCount

def c (x : ℕ) : ℕ := (Nat.digits 10 x).count 6

lemma c_step (x : ℕ) : c x = (if x % 10 = 6 then 1 else 0) + c (x / 10) := by
  rcases Nat.eq_zero_or_pos x with h | h
  · subst h; simp [c]
  · unfold c
    rw [Nat.digits_def' (by norm_num : 1 < 10) h, List.count_cons, Nat.add_comm]
    simp

lemma c_mod_le (m : ℕ) : ∀ y, c (y % 10 ^ m) ≤ c y := by
  induction m with
  | zero => intro y; simp [Nat.mod_one, c]
  | succ m ih =>
    intro y
    have h : y % 10 ^ (m + 1) = y % 10 + 10 * (y / 10 % 10 ^ m) := by
      rw [pow_succ']; exact Nat.mod_mul
    have h1 : (y % 10 + 10 * (y / 10 % 10 ^ m)) % 10 = y % 10 := by omega
    have h2 : (y % 10 + 10 * (y / 10 % 10 ^ m)) / 10 = y / 10 % 10 ^ m := by omega
    rw [h, c_step, h1, h2, c_step y]
    exact Nat.add_le_add_left (ih (y / 10)) _

lemma c_mul_pow (x z : ℕ) : c (x * 10 ^ z) = c x := by
  induction z with
  | zero => simp
  | succ z ih =>
    have h1 : x * 10 ^ (z + 1) % 10 = 0 := by rw [pow_succ, ← Nat.mul_assoc]; omega
    have h2 : x * 10 ^ (z + 1) / 10 = x * 10 ^ z := by rw [pow_succ, ← Nat.mul_assoc]; omega
    rw [c_step, h1, h2, ih]; simp

def has : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ need => Nat.beq need 0)
    (fun _ ih x need => bif Nat.beq need 0 then true else
      ih (x / 10) (bif Nat.beq (x % 10) 6 then need - 1 else need))

lemma has_sound (f : ℕ) : ∀ x need, has f x need = true → need ≤ c x := by
  induction f with
  | zero =>
    intro x need h
    have : need = 0 := Nat.eq_of_beq_eq_true h
    omega
  | succ f ih =>
    intro x need h
    change (bif Nat.beq need 0 then true else
      has f (x / 10) (bif Nat.beq (x % 10) 6 then need - 1 else need)) = true at h
    cases h0 : Nat.beq need 0
    · rw [h0, cond_false] at h
      have h' := ih _ _ h
      rw [c_step]
      cases h6 : Nat.beq (x % 10) 6
      · rw [h6, cond_false] at h'
        omega
      · rw [h6, cond_true] at h'
        rw [if_pos (Nat.eq_of_beq_eq_true h6)]
        omega
    · have : need = 0 := Nat.eq_of_beq_eq_true h0
      omega

def strip : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun x => x)
    (fun _ ih x => bif Nat.beq (x % 10) 0 then ih (x / 10) else x)

lemma strip_sound (f : ℕ) : ∀ x, ∃ z, strip f x * 10 ^ z = x := by
  induction f with
  | zero => intro x; exact ⟨0, by simp [strip]⟩
  | succ f ih =>
    intro x
    change ∃ z, (bif Nat.beq (x % 10) 0 then strip f (x / 10) else x) * 10 ^ z = x
    cases h : Nat.beq (x % 10) 0
    · exact ⟨0, by simp⟩
    · have h0 : x % 10 = 0 := Nat.eq_of_beq_eq_true h
      obtain ⟨z, hz⟩ := ih (x / 10)
      refine ⟨z + 1, ?_⟩
      rw [cond_true, pow_succ, ← Nat.mul_assoc, hz]
      omega

def run : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → Bool) (fun _ _ => true)
    (fun _ ih k b =>
      let b' := strip 8 (b * (k + 1))
      bif has 900 (b' % 10 ^ 900) 25 || Nat.ble (k + 1) 194 then ih (k + 1) b' else false)

lemma run_sound (n : ℕ) : ∀ k b, run n k b = true → (∃ z, b * 10 ^ z = k.factorial) →
    ∀ j, k < j → j ≤ k + n → 194 < j → 25 ≤ c j.factorial := by
  induction n with
  | zero => intro k b _ _ j h1 h2 _; omega
  | succ n ih =>
    intro k b h ⟨z, hz⟩ j h1 h2 h3
    change (bif has 900 (strip 8 (b * (k + 1)) % 10 ^ 900) 25 || Nat.ble (k + 1) 194
      then run n (k + 1) (strip 8 (b * (k + 1))) else false) = true at h
    generalize hb : strip 8 (b * (k + 1)) = b' at h
    obtain ⟨w, hw⟩ := strip_sound 8 (b * (k + 1))
    rw [hb] at hw
    have hinv : b' * 10 ^ (w + z) = (k + 1).factorial := by
      rw [pow_add, ← Nat.mul_assoc, hw, Nat.factorial_succ, ← hz]
      ring
    cases hc : (has 900 (b' % 10 ^ 900) 25 || Nat.ble (k + 1) 194)
    · rw [hc, cond_false] at h
      exact absurd h Bool.false_ne_true
    · rw [hc, cond_true] at h
      rcases Nat.lt_or_ge (k + 1) j with hj | hj
      · exact ih (k + 1) b' h ⟨_, hinv⟩ j hj (by omega) h3
      · have e : j = k + 1 := by omega
        subst e
        rcases (Bool.or_eq_true _ _).mp hc with hh | hh
        · rw [← hinv, c_mul_pow]
          exact (has_sound _ _ _ hh).trans (c_mod_le _ _)
        · have := Nat.le_of_ble_eq_true hh
          omega

def cnt : ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun _ => 0)
    (fun _ ih x => (bif Nat.beq (x % 10) 6 then 1 else 0) + ih (x / 10))

lemma cnt_sound (f : ℕ) : ∀ x, c x = cnt f x + c (x / 10 ^ f) := by
  induction f with
  | zero => intro x; simp [cnt]
  | succ f ih =>
    intro x
    change c x = ((bif Nat.beq (x % 10) 6 then 1 else 0) + cnt f (x / 10)) + c (x / 10 ^ (f + 1))
    rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_assoc, ← ih, c_step x]
    congr 1
    cases h : Nat.beq (x % 10) 6
    · rw [if_neg (Nat.ne_of_beq_eq_false h)]; rfl
    · rw [if_pos (Nat.eq_of_beq_eq_true h)]; rfl

lemma small : ∀ k < 195, k.factorial / 10 ^ 400 = 0 ∧ cnt 400 k.factorial ≠ 24 := by
  decide +kernel

def go : ℕ → ℕ → ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ) (fun _ b => b)
    (fun _ ih k b => let b' := strip 8 (b * (k + 1)); bif Nat.beq b' 0 then 0 else ih (k + 1) b')

lemma go_sound (n : ℕ) : ∀ k b, (∃ z, b * 10 ^ z = k.factorial) →
    ∃ z, go n k b * 10 ^ z = (k + n).factorial := by
  induction n with
  | zero => intro k b h; exact h
  | succ n ih =>
    intro k b ⟨z, hz⟩
    change ∃ z, (bif Nat.beq (strip 8 (b * (k + 1))) 0 then 0
      else go n (k + 1) (strip 8 (b * (k + 1)))) * 10 ^ z = (k + (n + 1)).factorial
    obtain ⟨w, hw⟩ := strip_sound 8 (b * (k + 1))
    have hinv : strip 8 (b * (k + 1)) * 10 ^ (w + z) = (k + 1).factorial := by
      rw [pow_add, ← Nat.mul_assoc, hw, Nat.factorial_succ, ← hz]; ring
    cases h0 : Nat.beq (strip 8 (b * (k + 1))) 0
    · rw [cond_false, show k + (n + 1) = k + 1 + n by omega]; exact ih _ _ ⟨_, hinv⟩
    · rw [Nat.eq_of_beq_eq_true h0, zero_mul] at hinv; exact absurd hinv.symm (Nat.factorial_ne_zero _)

lemma b0 : run 1000 0 (go 0 0 1) = true := by
  decide +kernel

lemma b1 : run 1000 1000 (go 1000 0 1) = true := by
  decide +kernel

lemma b2 : run 1000 2000 (go 2000 0 1) = true := by
  decide +kernel

lemma b3 : run 1000 3000 (go 3000 0 1) = true := by
  decide +kernel

lemma b4 : run 1000 4000 (go 4000 0 1) = true := by
  decide +kernel

lemma b5 : run 1000 5000 (go 5000 0 1) = true := by
  decide +kernel

lemma b6 : run 1000 6000 (go 6000 0 1) = true := by
  decide +kernel

lemma b7 : run 1000 7000 (go 7000 0 1) = true := by
  decide +kernel

lemma b8 : run 1000 8000 (go 8000 0 1) = true := by
  decide +kernel

lemma b9 : run 1000 9000 (go 9000 0 1) = true := by
  decide +kernel

end SixCount

theorem OMA.solution : OMA.R_OeisA72200_conjecture_R1.H1 := by
  intro k hk
  show SixCount.c k.factorial ≠ 24
  rcases Nat.lt_or_ge k 195 with h | h
  · obtain ⟨h1, h2⟩ := SixCount.small k h
    rw [SixCount.cnt_sound 400, h1]
    simpa [SixCount.c] using h2
  · have hs : ∀ i < 10, SixCount.run 1000 (1000 * i) (SixCount.go (1000 * i) 0 1) = true := by
      intro i hi; interval_cases i
      exacts [SixCount.b0, SixCount.b1, SixCount.b2, SixCount.b3, SixCount.b4,
        SixCount.b5, SixCount.b6, SixCount.b7, SixCount.b8, SixCount.b9]
    have := SixCount.run_sound 1000 _ _ (hs ((k - 1) / 1000) (by omega))
      (by simpa using SixCount.go_sound (1000 * ((k - 1) / 1000)) 0 1 ⟨0, by simp⟩) k
      (by omega) (by omega) (by omega)
    omega
