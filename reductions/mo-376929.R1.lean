import OMAStatements.S_mo_376929

/-!
The least value occurring infinitely often eventually has no proper divisors in the
sequence. Its divisor count then increases by exactly one at each return, so its
successors contain a whole tail of the natural numbers. The observation that new
primes are followed by 3, and successive 3s generate every value from 3 onward,
was recorded by @sarrazola, @goncalomsdias and @perturbedmuffin in the problem notes.
-/

-- Credit: @n1stal
namespace OMA.R_mo_376929_R1

open OMA.S_mo_376929

private lemma pre_succ (n : ℕ) : pre (n + 1) = pre n ++ [F (n + 1)] := by
  simp [pre, F]

lemma successor_eq_divisor_count (n : ℕ) : F (n + 1) = (pre n).countP (fun x => decide (x ∣ (F n))) := by
  simp [F, pre, OMA.S_mo_376929.next]

lemma divisor_count_succ (d n : ℕ) : (pre (n + 1)).countP (fun x => decide (x ∣ d)) = (pre n).countP (fun x => decide (x ∣ d)) + (if F (n + 1) ∣ d then 1 else 0) := by
  simp [pre_succ]

private lemma length_pre (n : ℕ) : (pre n).length = n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pre_succ, ih]

private lemma bounded (n : ℕ) : F n ≤ n + 1 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [successor_eq_divisor_count]
    have h := List.countP_le_length (l := pre n) (p := fun x => decide (x ∣ F n))
    rw [length_pre] at h
    exact le_trans h (by omega)

private lemma prefix_ones (n : ℕ) : ∃ t, pre (n + 1) = [1, 1] ++ t := by
  induction n with
  | zero => exact ⟨[], by decide⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ [F (n+2)], by rw [pre_succ (n+1), ht, List.append_assoc]⟩

lemma two_le_term {n : ℕ} (h : 2 ≤ n) : 2 ≤ F n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  obtain ⟨t, ht⟩ := prefix_ones k
  rw [successor_eq_divisor_count]
  rw [ht]
  simp

lemma divisor_count_eq_of_gap {a b d : ℕ} (hab : a ≤ b) (h : ∀ j, a < j → j ≤ b → ¬ F j ∣ d) :
    (pre b).countP (fun x => decide (x ∣ d)) = (pre a).countP (fun x => decide (x ∣ d)) := by
  induction b with
  | zero =>
    have e : a = 0 := by omega
    rw [e]
  | succ b ih =>
    by_cases e : a = b+1
    · rw [e]
    · have h' := ih (by omega) (fun j hj hle => h j hj (by omega))
      rw [divisor_count_succ, if_neg (h _ (by omega) (by omega)), Nat.add_zero, h']

private lemma returns {d i : ℕ} (fi : F i = d) (inf : ∀ N, ∃ n > N, F n = d)
    (stable : ∀ n > i, F n ∣ d → F n = d) (k : ℕ) :
    ∃ n ≥ i, F n = d ∧ (pre n).countP (fun x => decide (x ∣ d)) = (pre i).countP (fun x => decide (x ∣ d)) + k := by
  induction k with
  | zero => exact ⟨i, le_rfl, fi, by simp⟩
  | succ k ih =>
    obtain ⟨n, hn, fn, sn⟩ := ih
    classical
    let j := Nat.find (inf n)
    have hj : n < j ∧ F j = d := Nat.find_spec (inf n)
    obtain ⟨b, hb⟩ : ∃ b, j = b + 1 := ⟨j-1, by omega⟩
    have same : (pre b).countP (fun x => decide (x ∣ d)) = (pre n).countP (fun x => decide (x ∣ d)) := by
      apply divisor_count_eq_of_gap (by omega)
      intro t ht hb' div
      have ft := stable t (by omega) div
      have hj' : j ≤ t := Nat.find_min' (inf n) ⟨ht, ft⟩
      omega
    refine ⟨j, by omega, hj.2, ?_⟩
    have fb : F (b+1) = d := hb ▸ hj.2
    rw [hb, divisor_count_succ, fb, if_pos (dvd_refl _), same, sn]
    omega

private lemma cutoff (d : ℕ) (h : ∀ t < d, ¬ ∀ N : ℕ, ∃ n > N, F n = t) :
    ∃ N, ∀ n > N, d ≤ F n := by
  induction d with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ d ih =>
    obtain ⟨a, ha⟩ := ih (fun t ht => h t (by omega))
    have hd := h d (by omega)
    push Not at hd
    obtain ⟨b, hb⟩ := hd
    exact ⟨max a b, fun n hn => by have := ha n (by omega); have := hb n (by omega); omega⟩

/-- The successor to the first occurrence of a prime. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ i, F i = p → (∀ j < i, F j ≠ p) → F (i + 1) = 3

/-- Some value recurs arbitrarily late. -/
def H2 : Prop := ∃ d : ℕ, ∀ N : ℕ, ∃ n > N, F n = d

theorem main : H1 → H2 → type_of% @OMA.S_mo_376929.main := by
  intro firstPrime recurrent
  classical
  let d := Nat.find recurrent
  have hd : ∀ N, ∃ n > N, F n = d := Nat.find_spec recurrent
  obtain ⟨N, hN⟩ := cutoff d (fun t ht => Nat.find_min recurrent ht)
  obtain ⟨i, hi, fi⟩ := hd (max N 2)
  have dp : 0 < d := by have := two_le_term (n := i) (by omega); omega
  have tail : ∀ k ≥ (pre i).countP (fun x => decide (x ∣ d)), ∃ n, F n = k := by
    intro k hk
    have stable (n : ℕ) (hn : i < n) (div : F n ∣ d) : F n = d :=
      le_antisymm (Nat.le_of_dvd dp div) (hN n (by omega))
    obtain ⟨j, _, fj, sj⟩ := returns fi hd stable (k - (pre i).countP (fun x => decide (x ∣ d)))
    exact ⟨j+1, by rw [successor_eq_divisor_count, fj, sj]; omega⟩
  have threes (M : ℕ) : ∃ n > M, F n = 3 := by
    obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (max ((pre i).countP (fun x => decide (x ∣ d))) (M+2))
    have occurs := tail p (by omega)
    let t := Nat.find occurs
    have ft : F t = p := Nat.find_spec occurs
    have bound := bounded t
    exact ⟨t+1, by omega, firstPrime p prime t ft (fun j hj => Nat.find_min occurs hj)⟩
  intro m hm
  by_cases small : m < 3
  · have hm' : m = 1 ∨ m = 2 := by omega
    rcases hm' with rfl | rfl
    · exact ⟨0, by decide⟩
    · exact ⟨2, by decide⟩
  · have stable (n : ℕ) (hn : 3 < n) (div : F n ∣ 3) : F n = 3 := by
      rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp div with h | h
      · have := two_le_term (n := n) (by omega); omega
      · exact h
    obtain ⟨j, _, fj, sj⟩ := returns (i := 3) (d := 3) (by decide) threes stable (m-3)
    have init : (pre 3).countP (fun x => decide (x ∣ 3)) = 3 := by decide
    exact ⟨j+1, by rw [successor_eq_divisor_count, fj, sj, init]; omega⟩

end OMA.R_mo_376929_R1
