import OMAStatements.S_arxiv_1910_01961

open OMA.S_arxiv_1910_01961

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma truncation_value :
    exampleTwo 11 =
      3384580643240403871597955562244599134657843177287325841284954389199457223166494773051889820555290169 /
      116710422143972770680311776298141332041306271251497252565431212163727360000000000000000000000000000 := by
  norm_num [exampleTwo, hyper, rising, Finset.sum_range_succ, Finset.prod_range_succ, List.replicate]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private lemma l_value : L5 8 = 722 := by
  have b3' : bernoulli' 3 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have b5' : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have b7' : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd (by decide) (by decide)
  have b6' : bernoulli' 6 = 1/42 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b3', b5']
  have b8' : bernoulli' 8 = -1/30 := by
    rw [bernoulli'_def]
    norm_num [Finset.sum_range_succ, Nat.choose, b3', b5', b6', b7']
  have b2 : bernoulli 2 = 1/6 := by norm_num
  have b3 : bernoulli 3 = 0 := by norm_num [bernoulli, b3']
  have b4 : bernoulli 4 = -1/30 := by norm_num [bernoulli, bernoulli'_four]
  have b5 : bernoulli 5 = 0 := by norm_num [bernoulli, b5']
  have b6 : bernoulli 6 = 1/42 := by norm_num [bernoulli, b6']
  have b7 : bernoulli 7 = 0 := by norm_num [bernoulli, b7']
  have b8 : bernoulli 8 = -1/30 := by norm_num [bernoulli, b8']
  norm_num [L5, specialL, bernoulliAt, symbol, Finset.sum_range_succ, b2, b3, b4, b5, b6, b7, b8,
    Nat.choose]

private lemma right_value :
    29 * (symbol 5 11 : ℚ) * (11 : ℚ)^2 - (35/216) * L5 (11-3) * (11 : ℚ)^3 = -16438213/108 := by
  rw [show (11 : ℕ) - 3 = 8 by decide, l_value]
  norm_num [symbol]

private lemma p11 :
    ¬ PadicCongruence 11 4 (exampleTwo 11)
      (29 * (symbol 5 11 : ℚ) * (11 : ℚ)^2 - (35/216) * L5 (11-3) * (11 : ℚ)^3) := by
  let N : ℤ :=
    17767373270666768835752337633314084600974632704916994794224198865459025546183166494773051889820555290169
  let D : ℤ :=
    116710422143972770680311776298141332041306271251497252565431212163727360000000000000000000000000000
  have diff :
      exampleTwo 11 - (29 * (symbol 5 11 : ℚ) * (11 : ℚ)^2 -
        (35/216) * L5 (11-3) * (11 : ℚ)^3) = (N : ℚ) / (D : ℚ) := by
    rw [truncation_value, right_value]
    norm_num [N, D]
  have numerator : ((N : ℚ) / (D : ℚ)).num = N :=
    Rat.num_div_eq_of_coprime (by norm_num [D]) (by
      change Nat.gcd N.natAbs D.natAbs = 1
      dsimp [N, D])
  intro h
  unfold PadicCongruence at h
  rw [diff, numerator] at h
  have hfail : ¬ (11^4 : ℕ) ∣ N.natAbs := by
    dsimp [N]
    decide
  exact hfail h.1

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1910_01961.main) := by
  intro h
  exact p11 ((h 11 (by decide) (by decide)).2.2.1 (by decide))
