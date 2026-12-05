import OMAReductions.R_oeis_a229610_R1

-- Credit: @Cameron-Lyons

/-! For each row, certificates of compositeness supply lower bounds on the
iterates of the least-prime-above-triple function. The target decimals are
reached by iterations 15, 15, 16 and 14. Monotonicity of the ratios then gives
the bounds at iteration 22. -/

namespace A229610Lower

open OMA.S_oeis_a229610 OMA.R_oeis_a229610_R1

private theorem step_eq_near {s q : ℕ} (hprime : q.Prime) (hlo : 3*s < q)
    (hgap : ∀ t, 3*s < t → t < q → ¬ t.Prime) : step s = q := by
  have h := step_upper hprime hlo
  have hs := step_mem s
  by_contra hne
  exact hgap _ hs.2 (by omega) hs.1

private theorem step_two : step 2 = 7 := by
  apply step_eq_near (by decide) (by decide)
  omega

private theorem step_three : step 3 = 11 := by
  apply step_eq_near (by decide) (by decide)
  intro t lo hi
  have : t = 10 := by omega
  subst t
  decide

private theorem step_five : step 5 = 17 := by
  apply step_eq_near (by decide) (by decide)
  intro t lo hi
  have : t = 16 := by omega
  subst t
  decide

private theorem orbit_avoids {s m : ℕ} (hs : 2 ≤ s) (hm : m ≤ 13) :
    (∀ k : ℕ, m ≠ step^[k] s) ↔ m ≠ s ∧ m ≠ step s := by
  constructor
  · intro h
    exact ⟨h 0, h 1⟩
  · rintro ⟨h0,h1⟩ k
    rcases k with _ | k
    · exact h0
    rcases k with _ | k
    · exact h1
    have mono : Monotone (fun j : ℕ => step^[j] s) := by
      apply monotone_nat_of_le_succ
      intro j
      rw [Function.iterate_succ_apply']
      have := (step_mem (step^[j] s)).2
      omega
    change m ≠ step^[k+2] s
    have h := mono (show 2 ≤ k+2 by omega)
    change step (step s) ≤ step^[k+2] s at h
    have := (step_mem s).2
    have := (step_mem (step s)).2
    omega

private noncomputable def firstMissing (L : List ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ s ∈ L, ∀ k : ℕ, p ≠ step^[k] s}

private theorem first_eq (L : List ℕ) (p : ℕ) (bound : p ≤ 13) (hs : ∀ s ∈ L, 2 ≤ s)
    (finiteTest : ∀ m ≤ p, (m.Prime ∧ ∀ s ∈ L, m ≠ s ∧ m ≠ step s) ↔ m = p) :
    firstMissing L = p := by
  let S := {q : ℕ | q.Prime ∧ ∀ s ∈ L, ∀ k : ℕ, q ≠ step^[k] s}
  have test (m : ℕ) (hm : m ≤ p) : m ∈ S ↔ m = p := by
    change (m.Prime ∧ ∀ s ∈ L, ∀ k : ℕ, m ≠ step^[k] s) ↔ m = p
    rw [← finiteTest m hm]
    exact and_congr_right fun _ => forall_congr' fun s =>
      forall_congr' fun h => orbit_avoids (hs s h) (hm.trans bound)
  have hin : p ∈ S := (test p le_rfl).mpr rfl
  exact (test (sInf S) (csInf_le' hin)).mp (Nat.sInf_mem ⟨p, hin⟩)

private theorem starts_succ (r : ℕ) :
    starts (r+1) = starts r ++ [firstMissing (starts r)] := rfl

theorem start_values : ∀ i : Fin 4, (![2,3,5,13] : Fin 4 → ℕ) i = start i.val := by
  have m0 : firstMissing [] = 2 := by
    apply first_eq [] 2 (by decide) (by norm_num [List.forall_mem_cons])
    intro m hm
    interval_cases m <;> norm_num [List.forall_mem_cons]
  have m1 : firstMissing [2] = 3 := by
    apply first_eq [2] 3 (by decide) (by norm_num [List.forall_mem_cons])
    intro m hm
    interval_cases m <;> norm_num [List.forall_mem_cons, step_two]
  have m2 : firstMissing [2,3] = 5 := by
    apply first_eq [2,3] 5 (by decide) (by norm_num [List.forall_mem_cons])
    intro m hm
    interval_cases m <;> norm_num [List.forall_mem_cons, step_two, step_three]
  have m3 : firstMissing [2,3,5] = 13 := by
    apply first_eq [2,3,5] 13 (by decide) (by norm_num [List.forall_mem_cons])
    intro m hm
    interval_cases m <;> norm_num [List.forall_mem_cons, step_two, step_three, step_five]
  have a0 : starts 0 = [] := rfl
  have a1 : starts 1 = [2] := by simpa only [Nat.reduceAdd, a0, m0, List.cons_append, List.nil_append] using starts_succ 0
  have a2 : starts 2 = [2,3] := by simpa only [Nat.reduceAdd, a1, m1, List.cons_append, List.nil_append] using starts_succ 1
  have a3 : starts 3 = [2,3,5] := by simpa only [Nat.reduceAdd, a2, m2, List.cons_append, List.nil_append] using starts_succ 2
  have a4 : starts 4 = [2,3,5,13] := by simpa only [Nat.reduceAdd, a3, m3, List.cons_append, List.nil_append] using starts_succ 3
  intro i
  fin_cases i <;> norm_num [start, a1, a2, a3, a4]

private def checkGap (n : ℕ) : List ℕ → Bool
  | [] => true
  | d :: ds => decide (2 ≤ d ∧ d < n ∧ d ∣ n) && checkGap (n + 1) ds

private theorem checkGap_sound {n q : ℕ} {ds : List ℕ} (h : checkGap n ds = true)
    (lo : n ≤ q) (hi : q < n + ds.length) : ¬ q.Prime := by
  induction ds generalizing n with
  | nil => simp at hi; omega
  | cons d ds ih =>
    simp only [checkGap, Bool.and_eq_true, decide_eq_true_eq] at h
    simp only [List.length_cons] at hi
    rcases eq_or_lt_of_le lo with rfl | hlt
    · exact Nat.not_prime_of_dvd_of_lt h.1.2.2 h.1.1 h.1.2.1
    · exact ih h.2 (by omega) (by omega)

private def run (s : ℕ) : List (List ℕ) → ℕ
  | [] => s
  | ds :: rest => run (3*s + 1 + ds.length) rest

private def checkPath (s : ℕ) : List (List ℕ) → Bool
  | [] => true
  | ds :: rest => checkGap (3*s+1) ds && checkPath (3*s+1+ds.length) rest

private theorem run_lower {s r k : ℕ} {path : List (List ℕ)} (hs : s ≤ T r k)
    (hc : checkPath s path = true) : run s path ≤ T r (k + path.length) := by
  induction path generalizing s k with
  | nil => simpa [run] using hs
  | cons ds rest ih =>
    simp only [checkPath, Bool.and_eq_true] at hc
    have hp := step_mem (T r k)
    have hstep : 3*s + 1 + ds.length ≤ step (T r k) := by
      by_contra! hbad
      exact checkGap_sound hc.1 (by omega) hbad hp.1
    have hnext : 3*s + 1 + ds.length ≤ T r (k+1) := by rwa [succ_eq]
    have h := ih hnext hc.2
    simpa [run, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h

private theorem coverRow (s r : ℕ) (x : ℝ) (path : List (List ℕ))
    (hs : s ≤ start r) (hc : checkPath s path = true) (hk : path.length ≤ 22)
    (hnum : x * 3^(path.length+1) ≤ (run s path : ℝ)) :
    x ≤ (T r 22 : ℝ) / 3^23 := by
  have h := run_lower (r := r) (k := 0) (s := s) (by simpa [T] using hs) hc
  simp only [Nat.zero_add] at h
  have h' : (run s path : ℝ) ≤ T r path.length := by exact_mod_cast h
  apply le_trans _ (ratio_mono r hk)
  exact (le_div_iff₀ (by positivity)).mpr (hnum.trans h')

/-- One list per step, with a proper divisor for each skipped integer
starting at three times the current lower bound plus one. -/
private def row0 : List (List ℕ) :=
  [[],
   [2],
   [2],
   [2, 5, 2, 7, 2, 3, 2, 13, 2],
   [2, 11, 2],
   [2, 43, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2],
   [2],
   [2, 23, 2, 59, 2, 3, 2, 5, 2, 7, 2, 3, 2, 13, 2, 73, 2, 3, 2, 109, 2],
   [2, 13, 2, 103, 2, 3, 2, 5, 2, 271, 2, 3, 2, 179, 2],
   [2, 23, 2, 79, 2, 3, 2, 41, 2, 13, 2, 3, 2],
   [2],
   [2, 5, 2, 7, 2, 3, 2],
   [2, 5, 2, 79, 2, 3, 2],
   [2, 5, 2, 17, 2, 3, 2, 47, 2, 7, 2, 3, 2, 673, 2, 11, 2, 3, 2, 13, 2, 5, 2, 3, 2, 83, 2, 23, 2, 3, 2, 5, 2, 709, 2, 3, 2, 7, 2]]

private def row1 : List (List ℕ) :=
  [[2],
   [2, 5, 2],
   [2],
   [2, 11, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2],
   [2, 47, 2, 23, 2, 3, 2, 5, 2, 7, 2, 3, 2, 29, 2],
   [2],
   [2, 5, 2],
   [2, 37, 2, 5, 2, 3, 2],
   [2, 7, 2, 13, 2, 3, 2, 5, 2, 137, 2, 3, 2, 29, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2],
   [2],
   [2],
   [2, 43, 2],
   [2, 5, 2, 7, 2, 3, 2, 13, 2]]

private def row2 : List (List ℕ) :=
  [[2],
   [2],
   [2, 7, 2],
   [2],
   [2, 5, 2, 7, 2, 3, 2],
   [2, 5, 2],
   [2, 11, 2, 5, 2, 3, 2, 7, 2, 13, 2, 3, 2, 5, 2, 19, 2, 3, 2, 31, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2, 19, 2],
   [2, 5, 2, 7, 2, 3, 2, 13, 2, 17, 2, 3, 2, 151, 2],
   [2, 13, 2, 173, 2, 3, 2, 5, 2, 19, 2, 3, 2, 127, 2, 17, 2, 3, 2, 7, 2],
   [2, 19, 2],
   [2, 5, 2, 31, 2, 3, 2],
   [2, 5, 2],
   [2, 17, 2, 5, 2, 3, 2, 11, 2, 7, 2, 3, 2, 5, 2],
   [2, 13, 2, 5, 2, 3, 2, 29, 2, 7, 2, 3, 2, 5, 2],
   [2, 23, 2, 5, 2, 3, 2]]

private def row3 : List (List ℕ) :=
  [[2],
   [2, 5, 2],
   [2],
   [2],
   [2, 5, 2],
   [2, 11, 2, 5, 2, 3, 2, 97, 2, 7, 2, 3, 2, 5, 2, 13, 2, 3, 2],
   [2, 5, 2],
   [2, 11, 2, 5, 2, 3, 2, 89, 2, 7, 2, 3, 2, 5, 2, 139, 2, 3, 2, 17, 2],
   [2, 43, 2, 59, 2, 3, 2, 467, 2, 23, 2, 3, 2],
   [2],
   [2, 5, 2, 23, 2, 3, 2, 61, 2, 11, 2, 3, 2],
   [2, 13, 2, 5, 2, 3, 2],
   [2, 7, 2, 53, 2, 3, 2, 5, 2, 2281, 2, 3, 2, 227, 2, 7, 2, 3, 2],
   [2, 7, 2, 5, 2, 3, 2, 613, 2, 17, 2, 3, 2, 5, 2, 7, 2, 3, 2, 103, 2, 71, 2, 3, 2, 571, 2, 181, 2, 3, 2, 19, 2, 5, 2, 3, 2]]

private theorem finiteRows : H1 := by
  intro i
  fin_cases i
  · change (0.928655 : ℝ) ≤ (T 0 22 : ℝ) / 3^23
    apply coverRow 2 0 0.928655 row0 (start_values 0).le (by decide) (by decide)
    change (0.928655 : ℝ) * 3^16 ≤ (39975553 : ℝ)
    norm_num
  · change (1.447047 : ℝ) ≤ (T 1 22 : ℝ) / 3^23
    apply coverRow 3 1 1.447047 row1 (start_values 1).le (by decide) (by decide)
    change (1.447047 : ℝ) * 3^16 ≤ (62290633 : ℝ)
    norm_num
  · change (2.038260 : ℝ) ≤ (T 2 22 : ℝ) / 3^23
    apply coverRow 5 2 2.038260 row2 (start_values 2).le (by decide) (by decide)
    change (2.038260 : ℝ) * 3^17 ≤ (263221229 : ℝ)
    norm_num
  · change (4.753271 : ℝ) ≤ (T 3 22 : ℝ) / 3^23
    apply coverRow 13 3 4.753271 row3 (start_values 3).le (by decide) (by decide)
    change (4.753271 : ℝ) * 3^15 ≤ (68204249 : ℝ)
    norm_num

end A229610Lower

theorem OMA.solution : OMA.R_oeis_a229610_R1.H1 :=
  A229610Lower.finiteRows
