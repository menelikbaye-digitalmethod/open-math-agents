import OMAStatements.S_oeis_a349825
open OMA.S_oeis_a349825 Nat Function

lemma A (l : List ℕ) (h : ∀ p ∈ l, p.Prime) : f l.prod = l.length * l.sum := by
  have := primeFactorsList_unique rfl h; simp [f, ← this.length_eq, ← this.sum_eq]

lemma B : ∀ l : List ℕ, (∀ x ∈ l, x.Prime) → ∃ t, l.sum = 2*l.length + t ∧ 2^l.length*(t+2) ≤ 2*l.prod
  | [], _ => ⟨0, rfl, le_rfl⟩
  | x::l, h => by
    simp at h
    have ⟨t, e, b⟩ := B l h.2
    obtain ⟨y, rfl⟩ := le.dest h.1.two_le
    exact ⟨y + t, by simp [e]; ring, by simp [pow_succ]; nlinarith [(2^l.length*y*t).zero_le]⟩

lemma T (l : List ℕ) (h : ∀ x ∈ l, x.Prime) (_ : 3 ≤ l.length) (_ : 99 ≤ l.prod) : f l.prod + 9 ≤ l.prod := by
  have g : ∀ k ≥ 7, 2*k*k+9 ≤ 2^k := le_induction (by decide) fun k _ h => by rw [pow_succ]; nlinarith
  have ⟨t, e, b⟩ := B l h
  rw [A l h, e]
  obtain c|c := lt_or_ge l.length 7
  · interval_cases l.length <;> omega
  · nlinarith [Nat.mul_le_mul_right t (g _ c), Nat.mul_le_mul_right (l.length*t) c, g _ c]

lemma F (r) (h : r.Prime) : f (2*r) = 2*(2+r) := by simpa using A [2,r] (by simp [h, prime_two])

lemma U (x) (_ : 50 ≤ x) (_ : ¬ x.Prime) : f (2*x) + 9 ≤ 2*x := by
  have e := prod_primeFactorsList (show x ≠ 0 by omega)
  have q := @prime_of_mem_primeFactorsList x
  simpa [e] using T (2 :: x.primeFactorsList) (by simp_all [prime_two]) (by rcases h : x.primeFactorsList with _|⟨p,_|_⟩ <;> simp_all <;> omega) (by simp [e]; omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a349825.main := fun n => n.strong_induction_on fun n I => by
  by_cases n < 99
  · exact ⟨12, by clear I; revert n; decide +kernel⟩
  by_cases p : n.Prime
  · exact ⟨0, .inl p⟩
  suffices ∃ k, f^[k] n < n from
    let ⟨k, K⟩ := this; let ⟨j, J⟩ := I _ K; ⟨j+k, by rwa [iterate_add_apply]⟩
  have e := prod_primeFactorsList (show n ≠ 0 by omega)
  have q := @prime_of_mem_primeFactorsList n
  rcases h : n.primeFactorsList with _|⟨a,_|⟨b,_|_⟩⟩
  · simp_all; omega
  · simp_all
  · have := (h ▸ primeFactorsList_sorted n).pairwise
    simp [h] at e this q; subst e
    rcases q.1.two_le.eq_or_lt with rfl|_
    · by_cases i : (2+b).Prime
      · have := U (2+(2+b)) (by omega) fun j => by
          have : _ ∧ _ ∧ _ := ⟨(prime_def.1 q.2).2 3, (prime_def.1 i).2 3, (prime_def.1 j).2 3⟩; omega
        exact ⟨3, show f (f (f _)) < _ by rw [F b q.2, F _ i]; omega⟩
      · exact ⟨2, show f (f _) < _ by have := U (2+b) (by omega) i; rw [F b q.2]; omega⟩
    exact ⟨1, show f (a*b) < a*b by simp [f, h]; nlinarith⟩
  · have := e ▸ T _ (fun _ => q) (by simp [h]) (by omega); exact ⟨1, (by omega : f n < n)⟩
