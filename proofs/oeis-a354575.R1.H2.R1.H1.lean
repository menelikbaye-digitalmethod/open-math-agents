import OMAReductions.R_oeis_a354575_R1_H2_R1

-- Credit: @csjune
namespace OMA.R_oeis_a354575_R1_H2_R1

open OMA.S_oeis_a354575

private theorem diffs_cons (x : ℕ) (L : List ℕ) (h : L ≠ []) :
    diffs (x :: L) = ((x : ℤ) - L.headD 0) :: diffs L := by
  cases L with
  | nil => contradiction
  | cons y ys => rfl

private theorem diff_is_edge {d : ℤ} {n : ℕ} (hd : d ∈ diffs (terms n)) :
    ∃ i < n, d = (a (i + 2) : ℤ) - a (i + 1) := by
  induction n with
  | zero => simp [terms, diffs] at hd
  | succ n ih =>
    have hn : terms n ≠ [] := by cases n <;> simp [terms]
    rw [terms, diffs_cons _ _ hn, List.mem_cons, ← term_next, ← term_head] at hd
    rcases hd with h | h
    · exact ⟨n, by omega, h⟩
    · obtain ⟨i, hi, he⟩ := ih h
      exact ⟨i, by omega, he⟩

/-- Near a running maximum the proposed jump to any fixed target eventually
lies strictly below every old signed jump. -/
theorem below_all_old_differences (m K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K) →
      ∀ d ∈ diffs (terms n), (m : ℤ) - a (n + 1) < d := by
  obtain ⟨T, hT⟩ := eventually_exceeds (m + K)
  let B := (Finset.range T).sup (fun i => a (i + 1))
  obtain ⟨N, hN⟩ := eventually_exceeds (m + B)
  refine ⟨N, ?_⟩
  intro n hn hband d hd
  obtain ⟨i, hi, rfl⟩ := diff_is_edge hd
  by_cases early : i < T
  · have hsource : a (i + 1) ≤ B :=
      Finset.le_sup (f := fun j => a (j + 1)) (Finset.mem_range.mpr early)
    have hcur := hN n hn
    omega
  · have hdest : m + K < a (i + 2) := hT (i + 1) (Nat.le_succ_of_le (Nat.le_of_not_gt early))
    have hsource := hband i hi.le
    omega

private theorem fresh_differences : H1 := by
  intro m K
  obtain ⟨N, hN⟩ := below_all_old_differences m K
  exact ⟨N, fun n hn hb hd => (lt_irrefl _) (hN n hn hb _ hd)⟩

/-- A prime which never appears must divide every sufficiently late term
within any specified distance of the running maximum. -/
theorem omitted_prime (p K : ℕ) (hp : p.Prime)
    (missing : ∀ i : ℕ, a (i + 1) ≠ p) :
    ∃ N : ℕ, ∀ n ≥ N, (∀ i ≤ n, a (i + 1) ≤ a (n + 1) + K) → p ∣ a (n + 1) := by
  obtain ⟨N, hN⟩ := coprime_obstruction fresh_differences p K hp.pos missing
  refine ⟨N, fun n hn hband => ?_⟩
  by_contra h
  exact hN n hn hband (hp.coprime_iff_not_dvd.mpr h)

end OMA.R_oeis_a354575_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a354575_R1_H2_R1.H1 :=
  OMA.R_oeis_a354575_R1_H2_R1.fresh_differences
