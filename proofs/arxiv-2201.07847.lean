import OMAStatements.S_arxiv_2201_07847
import Mathlib

open OMA.S_arxiv_2201_07847

theorem OMA.hj_gt_one : ∀ xs : List ℕ, xs ≠ [] → (∀ a ∈ xs, 2 ≤ a) → 1 < hjValue xs := by
  intro xs
  induction xs with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _ hall
    have ha : (2:ℚ) ≤ a := by exact_mod_cast hall a (by simp)
    rcases eq_or_ne t [] with rfl | ht
    · have h2a := hall a (by simp)
      simp only [hjValue, inv_zero, sub_zero]
      have : (2:ℚ) ≤ a := by exact_mod_cast h2a
      linarith
    · have hv := ih ht (fun b hb => hall b (by simp [hb]))
      simp only [hjValue]
      have : (hjValue t)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hv
      linarith

theorem OMA.hj_rep : ∀ n : ℕ, hjValue (List.replicate (n+1) 2) = ((n:ℚ)+2)/((n:ℚ)+1) := by
  intro n
  induction n with
  | zero => simp [hjValue]
  | succ k ih =>
    rw [List.replicate_succ, hjValue, ih]
    push_cast
    have h1 : ((k:ℚ)+1) ≠ 0 := by positivity
    have h2 : ((k:ℚ)+2) ≠ 0 := by positivity
    have h3 : ((k:ℚ)+1+1) ≠ 0 := by positivity
    field_simp
    ring

theorem OMA.hj_fwd : ∀ xs : List ℕ, ∀ r : ℕ, 2 ≤ r → xs ≠ [] → (∀ a ∈ xs, 2 ≤ a) →
    hjValue xs = (r : ℚ) / ((r : ℚ) - 1) → xs = List.replicate (r - 1) 2 := by
  intro xs
  induction xs with
  | nil => intro r _ h; exact absurd rfl h
  | cons a t ih =>
    intro r hr _ hall hv
    have ha : (2:ℚ) ≤ a := by exact_mod_cast hall a (by simp)
    have hrq : (2:ℚ) ≤ r := by exact_mod_cast hr
    have hr1 : (0:ℚ) < (r:ℚ) - 1 := by linarith
    simp only [hjValue] at hv
    have key : ((a:ℚ) - (hjValue t)⁻¹) * ((r:ℚ) - 1) = r := by
      rw [hv]; field_simp
    rcases eq_or_ne t [] with rfl | ht
    · simp only [hjValue, inv_zero, sub_zero] at key
      have hr2 : (r:ℚ) ≤ 2 := by nlinarith
      have hreq : r = 2 := by
        have : r ≤ 2 := by exact_mod_cast hr2
        omega
      subst hreq
      have : (a:ℚ) = 2 := by norm_num at key; linarith
      have : a = 2 := by exact_mod_cast this
      subst this
      simp
    · have hvt := OMA.hj_gt_one t ht (fun b hb => hall b (by simp [hb]))
      set v := hjValue t with hvdef
      have hv0 : (0:ℚ) < v := by linarith
      have hw1 : v⁻¹ < 1 := inv_lt_one_of_one_lt₀ hvt
      have hw0 : 0 < v⁻¹ := inv_pos.mpr hv0
      have ha3 : (a:ℚ) < 3 := by
        by_contra hc
        push Not at hc
        have : 2 * ((r:ℚ) - 1) < ((a:ℚ) - v⁻¹) * ((r:ℚ) - 1) :=
          mul_lt_mul_of_pos_right (by linarith) hr1
        linarith
      have ha2 : a = 2 := by
        have : a < 3 := by exact_mod_cast ha3
        have : 2 ≤ a := hall a (by simp)
        omega
      subst ha2
      push_cast at key
      have hr3 : 3 ≤ r := by
        rcases Nat.lt_or_ge r 3 with h | h
        · have : r = 2 := by omega
          subst this
          norm_num at key
          linarith
        · exact h
      have hrq3 : (3:ℚ) ≤ r := by exact_mod_cast hr3
      have hmul : v * ((r:ℚ) - 2) = (r:ℚ) - 1 := by
        have e : v * v⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hv0)
        have : v⁻¹ * ((r:ℚ) - 1) = (r:ℚ) - 2 := by linarith
        calc v * ((r:ℚ) - 2) = v * (v⁻¹ * ((r:ℚ) - 1)) := by rw [this]
          _ = (v * v⁻¹) * ((r:ℚ) - 1) := by ring
          _ = (r:ℚ) - 1 := by rw [e]; ring
      have hih := ih (r - 1) (by omega) ht (fun b hb => hall b (by simp [hb])) (by
        rw [Nat.cast_sub (by omega : 1 ≤ r)]
        push_cast
        rw [eq_div_iff (by linarith)]
        linarith)
      rw [hih]
      obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      have e1 : m + 2 - 1 = m + 1 := by omega
      have e2 : m + 1 - 1 = m := by omega
      rw [e1, e2, List.replicate_succ]

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_07847.main := by
  intro r hr xs
  constructor
  · rintro ⟨hne, hall, hv⟩
    exact OMA.hj_fwd xs r hr hne hall hv
  · rintro rfl
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      simp
    · intro a ha
      exact (List.eq_of_mem_replicate ha).symm ▸ le_refl 2
    · obtain ⟨m, rfl⟩ : ∃ m, r = m + 2 := ⟨r - 2, by omega⟩
      have : m + 2 - 1 = m + 1 := by omega
      rw [this, OMA.hj_rep]
      push_cast
      have h1 : ((m:ℚ)+1) ≠ 0 := by positivity
      have h2 : ((m:ℚ)+2-1) ≠ 0 := by
        have : ((m:ℚ)+2-1) = (m:ℚ)+1 := by ring
        rw [this]; exact h1
      field_simp
      ring
