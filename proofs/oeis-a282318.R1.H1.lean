import OMAReductions.R_oeis_a282318_R1

-- Step oeis-a282318.R1.H1: hypothesis H1 of reduction oeis-a282318.R1
-- Credit: @shenxicao
-- A finite check: one explicit witness for each n in range.

lemma semi (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    Squarefree (p * q) ∧ (p * q).IsSemiprime :=
  ⟨Nat.squarefree_mul_iff.mpr ⟨(Nat.coprime_primes hp hq).mpr hpq, hp.prime.squarefree,
    hq.prime.squarefree⟩, hp.isAlmostPrime_one.mul hq.isAlmostPrime_one⟩

theorem OMA.solution : OMA.R_oeis_a282318_R1.H1 := by
  intro n hn h0
  interval_cases n
  · exact ⟨5, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨11, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨7, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨13, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨5, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨2, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨11, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨17, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨13, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨19, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨11, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨7, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨17, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨23, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨19, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨11, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨17, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨13, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨23, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨29, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨17, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨31, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨23, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨19, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨29, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨3, 3 * 11, by norm_num, (semi 3 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨31, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨37, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨29, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨19, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨31, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨41, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨37, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨43, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨31, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨31, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨41, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨47, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨43, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨29, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨41, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨37, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨47, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨53, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨41, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨41, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨47, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨43, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨53, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨59, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨47, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨61, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨53, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨43, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨59, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨31, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨61, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨67, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨59, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨37, 3 * 11, by norm_num, (semi 3 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨61, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨71, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨67, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨73, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨61, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨61, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨71, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨43, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨73, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨79, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨71, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨67, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨73, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨83, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨79, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨71, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨73, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨73, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨83, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨89, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨53, 2 * 19, by norm_num, (semi 2 19 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨71, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨83, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨79, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨89, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨61, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨83, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨97, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨89, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨79, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨79, 2 * 11, by norm_num, (semi 2 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨101, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨97, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨103, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨83, 2 * 11, by norm_num, (semi 2 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨73, 3 * 11, by norm_num, (semi 3 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨101, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨107, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨103, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨109, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨101, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨97, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨107, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨113, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨109, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨101, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨107, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨103, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨113, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨43, 7 * 11, by norm_num, (semi 7 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨107, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨107, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨113, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨109, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨103, 2 * 11, by norm_num, (semi 2 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨71, 5 * 11, by norm_num, (semi 5 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨113, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨127, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨107, 2 * 11, by norm_num, (semi 2 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨109, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨109, 2 * 11, by norm_num, (semi 2 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨131, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨127, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨113, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨113, 2 * 11, by norm_num, (semi 2 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨103, 3 * 11, by norm_num, (semi 3 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨131, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨137, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨113, 2 * 13, by norm_num, (semi 2 13 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨139, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨131, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨127, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨137, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨109, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨139, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨131, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨137, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨127, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨139, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨149, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨137, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨151, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨139, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨139, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨149, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨101, 5 * 11, by norm_num, (semi 5 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨151, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨157, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨149, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨139, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨151, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨127, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨157, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨163, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨151, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨151, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨157, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨167, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨163, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨149, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨157, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨157, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨167, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨173, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨149, 2 * 13, by norm_num, (semi 2 13 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨137, 3 * 13, by norm_num, (semi 3 13 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨167, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨163, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨173, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨179, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨167, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨181, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨173, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨163, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨179, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨151, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨181, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨173, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨179, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨157, 3 * 11, by norm_num, (semi 3 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨181, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨191, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨179, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨193, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨181, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨181, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨191, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨197, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨193, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨199, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨191, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨181, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨197, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨149, 5 * 11, by norm_num, (semi 5 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨199, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨191, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨197, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨193, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨199, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨67, 11 * 13, by norm_num, (semi 11 13 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨197, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨211, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨199, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨199, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨193, 2 * 11, by norm_num, (semi 2 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨181, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨211, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨197, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨197, 2 * 11, by norm_num, (semi 2 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨199, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨211, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨167, 5 * 11, by norm_num, (semi 5 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨197, 2 * 13, by norm_num, (semi 2 13 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨223, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨211, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨211, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨193, 2 * 17, by norm_num, (semi 2 17 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨227, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨223, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨229, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨197, 2 * 17, by norm_num, (semi 2 17 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨211, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨227, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨233, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨229, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨197, 3 * 13, by norm_num, (semi 3 13 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨227, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨223, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨233, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨239, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨227, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨233, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨229, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨239, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨211, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨233, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨239, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨229, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨251, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨239, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨239, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨251, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨257, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨233, 2 * 13, by norm_num, (semi 2 13 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨239, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨251, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨257, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨263, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨251, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨251, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨257, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨233, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨263, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨269, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨257, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨271, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨263, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 3 * 11, by norm_num, (semi 3 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨269, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 5 * 7, by norm_num, (semi 5 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨271, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨277, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨269, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨241, 3 * 13, by norm_num, (semi 3 13 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨271, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨281, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨277, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨283, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨271, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨271, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨281, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨233, 5 * 11, by norm_num, (semi 5 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨283, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨269, 3 * 7, by norm_num, (semi 3 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨281, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨277, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨283, 2 * 5, by norm_num, (semi 2 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨293, 1, by norm_num, squarefree_one, Nat.not_prime_one, by norm_num⟩
  · exact ⟨281, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨281, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨283, 2 * 7, by norm_num, (semi 2 7 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨283, 3 * 5, by norm_num, (semi 3 5 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨293, 2 * 3, by norm_num, (semi 2 3 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
  · exact ⟨223, 7 * 11, by norm_num, (semi 7 11 (by norm_num) (by norm_num) (by norm_num)).1, by norm_num, by norm_num⟩
