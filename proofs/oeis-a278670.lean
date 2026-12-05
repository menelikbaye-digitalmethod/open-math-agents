import OMAStatements.S_oeis_a278670
import Mathlib

/-!
Credit: @follperson with Codex for the shorter proof. A Codex worker (gpt-6.1-sol)
constructed the finite-state certificate. The coordinating agent (gpt-6.2-astra) verified
and submitted the proof. The original Lean proof was contributed by Cyril.

The finite array-count bridge (`St` through `a4`) and the generating-function coefficient
expansion are adapted from the previously merged proof at commit
2d69c00f6b5ad05886bdd1c366ea92233a7b312c (Apache-2.0):
https://github.com/lefttosolve2/open-math-agents/blob/2d69c00f6b5ad05886bdd1c366ea92233a7b312c/proofs/oeis-a278670.lean

The new finite walk-count certificate replaces the explicit polynomial formulas for all 36
auxiliary states. It checks eight terminal vectors and propagates their seventh-difference
identity on the transition-closed states reachable from genuine first rows.
-/
open OMA.S_oeis_a278670 PowerSeries

namespace P278670

abbrev St := Fin 2 × Fin 2 × Fin 3 × Fin 3

def stp (s : St) (c : Fin 2 × Fin 2) : St :=
  (c.1, c.2, inc s.2.2.1 (decide (code c < code (s.1, s.2.1))), cmp s.2.2.2 c.1 c.2)

def C (m : ℕ) (s : St) : ℕ :=
  ∑ y : Fin m → Fin 2 × Fin 2, if ok s.1 s.2.1 s.2.2.1 s.2.2.2 (List.ofFn y) = true then 1 else 0

theorem sum_cons {n : ℕ} (f : (Fin (n + 1) → Fin 2 × Fin 2) → ℕ) :
    ∑ x, f x = ∑ c : Fin 2 × Fin 2, ∑ y : Fin n → Fin 2 × Fin 2, f (Fin.cons c y) := by
  rw [← (Fin.consEquiv (fun _ => Fin 2 × Fin 2)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem C_succ (m : ℕ) (s : St) : C (m + 1) s = ∑ c, C m (stp s c) := by
  rw [C, sum_cons]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [C]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

def G : ℕ → St → ℕ
  | 0, s => if ok s.1 s.2.1 s.2.2.1 s.2.2.2 [] = true then 1 else 0
  | m + 1, s => ∑ c, G m (stp s c)

theorem CG (m : ℕ) : C m = G m := by
  induction m with
  | zero =>
    funext s
    rw [C, Fintype.sum_unique]
    rfl
  | succ m ih =>
    funext s
    rw [C_succ, ih]
    rfl

theorem a_succ (m : ℕ) : a (m + 1) = ∑ c : Fin 2 × Fin 2, G m (c.1, c.2, 0, cmp 0 c.1 c.2) := by
  unfold a
  rw [Finset.card_filter, sum_cons, ← CG]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [C]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rfl

theorem a_zero : a 0 = 0 := by decide

theorem G4 (m : ℕ) (s : St) : G (m + 1) s =
    G m (stp s (0, 0)) + G m (stp s (0, 1)) + G m (stp s (1, 0)) + G m (stp s (1, 1)) := by
  show (∑ c, G m (stp s c)) = _
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  ring

theorem a4 (m : ℕ) : a (m + 1) = G m (0, 0, 0, 0) + G m (0, 1, 0, 2) + (G m (1, 0, 0, 1) + G m (1, 1, 0, 0)) := by
  rw [a_succ]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

-- The sole exceptional state cannot be reached from a genuine first row.
def live (s : St) : Prop := s ≠ (0, 0, 0, 1)
instance (s : St) : Decidable (live s) := inferInstanceAs (Decidable (s ≠ _))

def Rec (m : ℕ) (s : St) : Prop :=
  (G (m+7) s : ℤ) = 7*(G (m+6) s : ℤ) - 21*(G (m+5) s : ℤ) +
    35*(G (m+4) s : ℤ) - 35*(G (m+3) s : ℤ) + 21*(G (m+2) s : ℤ) -
    7*(G (m+1) s : ℤ) + (G m s : ℤ)

-- A finite transition certificate; each row is one further scan step.
def index (s : St) : Fin 36 :=
  ⟨18*s.1.val + 9*s.2.1.val + 3*s.2.2.1.val + s.2.2.2.val, by
    have := s.1.isLt; have := s.2.1.isLt
    have := s.2.2.1.isLt; have := s.2.2.2.isLt
    omega⟩

def table : Fin 8 → St → ℕ :=
  ![fun s => ![0,0,1,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0,0,0,1,1,1,0,0,0,0] (index s),
    fun s => ![1,0,4,3,4,0,0,0,0,2,1,3,2,3,0,0,0,0,1,2,2,2,2,0,0,0,0,2,3,1,1,1,0,0,0,0] (index s),
    fun s => ![8,6,10,6,10,0,0,0,0,10,10,6,3,6,0,0,0,0,7,12,3,3,3,0,0,0,0,7,12,1,1,1,0,0,0,0] (index s),
    fun s => ![33,40,20,10,20,0,0,0,0,31,44,10,4,10,0,0,0,0,25,40,4,4,4,0,0,0,0,16,31,1,1,1,0,0,0,0] (index s),
    fun s => ![99,155,35,15,35,0,0,0,0,76,135,15,5,15,0,0,0,0,66,101,5,5,5,0,0,0,0,30,65,1,1,1,0,0,0,0] (index s),
    fun s => ![245,456,56,21,56,0,0,0,0,161,336,21,6,21,0,0,0,0,146,216,6,6,6,0,0,0,0,50,120,1,1,1,0,0,0,0] (index s),
    fun s => ![532,1128,84,28,84,0,0,0,0,308,728,28,7,28,0,0,0,0,287,413,7,7,7,0,0,0,0,77,203,1,1,1,0,0,0,0] (index s),
    fun s => ![1050,2472,120,36,120,0,0,0,0,546,1428,36,8,36,0,0,0,0,518,728,8,8,8,0,0,0,0,112,322,1,1,1,0,0,0,0] (index s)]

theorem table_base : ∀ s : St, table 0 s = G 0 s := by
  intro ⟨a,b,k,e⟩
  fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases e <;> decide

set_option maxHeartbeats 0 in
theorem table_step : ∀ i : Fin 7, ∀ s : St,
    table ⟨i.val+1, by omega⟩ s =
      ∑ c : Fin 2 × Fin 2, table ⟨i.val, by omega⟩ (stp s c) := by
  intro i ⟨a,b,k,e⟩
  fin_cases i <;> fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases e <;> decide

theorem G_table (n : ℕ) (hn : n < 8) : ∀ s : St, G n s = table ⟨n,hn⟩ s := by
  induction n with
  | zero => exact fun s => (table_base s).symm
  | succ n ih =>
    intro s
    rw [G]
    simp_rw [ih (by omega)]
    exact (table_step ⟨n,by omega⟩ s).symm

set_option maxHeartbeats 0 in
theorem certificate : ∀ s : St, live s → Rec 0 s := by
  intro s hs
  unfold Rec
  simp only [G_table 7 (by omega), G_table 6 (by omega), G_table 5 (by omega),
    G_table 4 (by omega), G_table 3 (by omega), G_table 2 (by omega),
    G_table 1 (by omega), G_table 0 (by omega)]
  rcases s with ⟨a,b,k,e⟩
  fin_cases a <;> fin_cases b <;> fin_cases k <;> fin_cases e <;> revert hs <;> decide

theorem live_step : ∀ s : St, live s → ∀ c : Fin 2 × Fin 2, live (stp s c) := by decide

theorem recurrence (m : ℕ) : ∀ s : St, live s → Rec m s := by
  induction m with
  | zero => exact certificate
  | succ m ih =>
    intro s hs
    have h0 := ih (stp s (0,0)) (live_step s hs (0,0))
    have h1 := ih (stp s (0,1)) (live_step s hs (0,1))
    have h2 := ih (stp s (1,0)) (live_step s hs (1,0))
    have h3 := ih (stp s (1,1)) (live_step s hs (1,1))
    simp only [Rec] at *
    rw [G4 (m+7) s, G4 (m+6) s, G4 (m+5) s, G4 (m+4) s, G4 (m+3) s, G4 (m+2) s, G4 (m+1) s, G4 m s]
    push_cast
    linear_combination h0+h1+h2+h3

theorem a_rec (m : ℕ) :
    (a (m+8) : ℤ) = 7*(a (m+7) : ℤ) - 21*(a (m+6) : ℤ) +
      35*(a (m+5) : ℤ) - 35*(a (m+4) : ℤ) + 21*(a (m+3) : ℤ) -
      7*(a (m+2) : ℤ) + (a (m+1) : ℤ) := by
  have h0 := recurrence m (0,0,0,0) (by decide)
  have h1 := recurrence m (0,1,0,2) (by decide)
  have h2 := recurrence m (1,0,0,1) (by decide)
  have h3 := recurrence m (1,1,0,0) (by decide)
  simp only [Rec] at *
  rw [a4 (m+7), a4 (m+6), a4 (m+5), a4 (m+4), a4 (m+3), a4 (m+2), a4 (m+1), a4 m]
  push_cast
  linear_combination h0+h1+h2+h3

end P278670
open P278670 in
theorem OMA.solution : type_of% @OMA.S_oeis_a278670.main := by
  have v1 : (a 1 : ℚ) = 1 := by exact_mod_cast (show a 1 = 1 by rw [a4]; simp only [G_table 0 (by omega)]; decide)
  have v2 : (a 2 : ℚ) = 8 := by exact_mod_cast (show a 2 = 8 by rw [a4]; simp only [G_table 1 (by omega)]; decide)
  have v3 : (a 3 : ℚ) = 33 := by exact_mod_cast (show a 3 = 33 by rw [a4]; simp only [G_table 2 (by omega)]; decide)
  have v4 : (a 4 : ℚ) = 99 := by exact_mod_cast (show a 4 = 99 by rw [a4]; simp only [G_table 3 (by omega)]; decide)
  have v5 : (a 5 : ℚ) = 245 := by exact_mod_cast (show a 5 = 245 by rw [a4]; simp only [G_table 4 (by omega)]; decide)
  have v6 : (a 6 : ℚ) = 532 := by exact_mod_cast (show a 6 = 532 by rw [a4]; simp only [G_table 5 (by omega)]; decide)
  have v7 : (a 7 : ℚ) = 1050 := by exact_mod_cast (show a 7 = 1050 by rw [a4]; simp only [G_table 6 (by omega)]; decide)
  refine ⟨?_, ?_⟩
  · have hL : ((PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) * (1 - X) ^ 7 : PowerSeries ℚ) =
        (PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) - C (7 : ℚ) * ((PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) * X ^ 1) + C (21 : ℚ) * ((PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) * X ^ 2) - C (35 : ℚ) * ((PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) * X ^ 3) + C (35 : ℚ) * ((PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) * X ^ 4) - C (21 : ℚ) * ((PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) * X ^ 5) + C (7 : ℚ) * ((PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) * X ^ 6) - ((PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else a n)) * X ^ 7) := by
      (try simp only [map_ofNat]) <;> ring
    have hR : (X * (1 + X - 2 * X ^ 2 + X ^ 3) : PowerSeries ℚ) = X ^ 1 + X ^ 2 - C (2 : ℚ) * X ^ 3 + X ^ 4 := by
      (try simp only [map_ofNat, pow_one]) <;> ring
    rw [hL, hR]
    ext n
    simp only [map_sub, map_add, map_neg, coeff_mul_X_pow', coeff_C_mul, coeff_mk,
      coeff_C_mul_X_pow, coeff_X_pow, coeff_one, coeff_C]
    rcases n with _ | _ | _ | _ | _ | _ | _ | _ | n
    · norm_num [v1, v2, v3, v4, v5, v6, v7]
    · norm_num [v1, v2, v3, v4, v5, v6, v7]
    · norm_num [v1, v2, v3, v4, v5, v6, v7]
    · norm_num [v1, v2, v3, v4, v5, v6, v7]
    · norm_num [v1, v2, v3, v4, v5, v6, v7]
    · norm_num [v1, v2, v3, v4, v5, v6, v7]
    · norm_num [v1, v2, v3, v4, v5, v6, v7]
    · norm_num [v1, v2, v3, v4, v5, v6, v7]
    · simp only [show n + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 = n + 8 by omega]
      have e : ∀ k : ℕ, k ≤ 7 → (n + 8 = k) = False := fun k hk => by
        simp only [eq_iff_iff, iff_false]; omega
      have e2 : ∀ k : ℕ, k ≤ 7 → (n + 8 - k = 0) = False := fun k hk => by
        simp only [eq_iff_iff, iff_false]; omega
      have e3 : ∀ k : ℕ, k ≤ 8 → (k ≤ n + 8) = True := fun k hk => by
        simp only [eq_iff_iff, iff_true]; omega
      simp only [e 0 (by omega), e 1 (by omega), e 2 (by omega), e 3 (by omega), e 4 (by omega), e 5 (by omega), e 6 (by omega), e 7 (by omega), e2 1 (by omega), e2 2 (by omega), e2 3 (by omega), e2 4 (by omega), e2 5 (by omega), e2 6 (by omega), e2 7 (by omega), e3 1 (by omega), e3 2 (by omega), e3 3 (by omega), e3 4 (by omega), e3 5 (by omega), e3 6 (by omega), e3 7 (by omega), if_true, if_false]
      have hr := a_rec n
      have hrq : (a (n+8) : ℚ) = 7*(a (n+7) : ℚ) - 21*(a (n+6) : ℚ) +
          35*(a (n+5) : ℚ) - 35*(a (n+4) : ℚ) + 21*(a (n+3) : ℚ) -
          7*(a (n+2) : ℚ) + (a (n+1) : ℚ) := by exact_mod_cast hr
      simp only [show n+8-1=n+7 by omega, show n+8-2=n+6 by omega,
        show n+8-3=n+5 by omega, show n+8-4=n+4 by omega,
        show n+8-5=n+3 by omega, show n+8-6=n+2 by omega,
        show n+8-7=n+1 by omega]
      linarith

  · intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 8 := ⟨n - 8, by omega⟩
    simpa using a_rec m
