import OMAStatements.S_arxiv_2006_11634

/-!
The interval starting at 3/2 comes from the fractional Collatz paper by Brier
and coauthors, arXiv 2006.11634.
Its 29 rational images place each iterate in the required integer interval.
The prescribed list of floors begins seven iterates after entry.

Adjacent interval certificates extend the two basins to cover the interval
from negative five to five, with its right endpoint excluded. Outside this
interval, one occurrence of the lower branch among the first two steps gives
a descent of at least one unit in magnitude. The floor of the magnitude
therefore supplies the induction for the two remaining descent hypotheses.

Lean proof contributed by thehalvo.
-/

namespace OMA.R_arxiv_2006_11634_R1

open OMA.S_arxiv_2006_11634 Filter
open scoped Topology

lemma lower_branch {x : ℝ} (z : ℤ) (hl : (z : ℝ) ≤ x) (hu : x < z + 1 / 2) : step x = x / 2 := by
  have hf : ⌊x⌋ = z := Int.floor_eq_iff.mpr ⟨hl, by linarith⟩
  have h : Int.fract x < 1 / 2 := by rw [Int.fract, hf]; linarith
  exact if_pos h

lemma upper_branch {x : ℝ} (z : ℤ) (hl : (z : ℝ) + 1 / 2 ≤ x) (hu : x < z + 1) :
    step x = (3 * x + 1) / 2 := by
  have hf : ⌊x⌋ = z := Int.floor_eq_iff.mpr ⟨by linarith, hu⟩
  have h : ¬ Int.fract x < 1 / 2 := by rw [Int.fract, hf]; linarith
  exact if_neg h

lemma zero_basin (x : ℝ) (hx : x ∈ Set.Ico 0 (1 / 2 : ℝ)) :
    Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0) := by
  have orbit (n : ℕ) : step^[n] x = (1 / 2 : ℝ) ^ n * x ∧
      step^[n] x ∈ Set.Ico 0 (1 / 2 : ℝ) := by
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply', lower_branch 0 (by simpa using ih.2.1) (by simpa using ih.2.2)]
      refine ⟨by rw [ih.1, pow_succ]; ring, ?_, ?_⟩
      · linarith [ih.2.1]
      · linarith [ih.2.2]
  simp_rw [fun n => (orbit n).1]
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
    (by norm_num)).mul_const x

lemma certified_phase {l u a b : ℚ} {x : ℝ} (z : ℤ)
    (bounds : (z : ℚ) ≤ l ∧ u ≤ z + 1 ∧
      (u ≤ z + 1 / 2 ∧ a ≤ l / 2 ∧ u / 2 ≤ b ∨
       (z : ℚ) + 1 / 2 ≤ l ∧ a ≤ (3 * l + 1) / 2 ∧ (3 * u + 1) / 2 ≤ b))
    (hx : x ∈ Set.Ico (l : ℝ) (u : ℝ)) :
    ⌊x⌋ = z ∧ step x ∈ Set.Ico (a : ℝ) (b : ℝ) := by
  have lift (p q : ℚ) (h : p ≤ q) : (p : ℝ) ≤ (q : ℝ) := by exact_mod_cast h
  rcases bounds with ⟨hlo, hhi, branches⟩
  have hl := lift _ _ hlo
  have hu := lift _ _ hhi
  push_cast at hl hu
  rcases hx with ⟨hxl, hxu⟩
  refine ⟨Int.floor_eq_iff.mpr ⟨hl.trans hxl, lt_of_lt_of_le hxu hu⟩, ?_⟩
  rcases branches with ⟨hm, ha, hb⟩ | ⟨hm, ha, hb⟩
  · have mid := lift _ _ hm
    have lo := lift _ _ ha
    have hi := lift _ _ hb
    push_cast at mid lo hi
    rw [lower_branch z (hl.trans hxl) (lt_of_lt_of_le hxu mid)]
    exact ⟨by linarith, by linarith⟩
  · have mid := lift _ _ hm
    have lo := lift _ _ ha
    have hi := lift _ _ hb
    push_cast at mid lo hi
    rw [upper_branch z (mid.trans hxl) (lt_of_lt_of_le hxu hu)]
    exact ⟨by linarith, by linarith⟩

lemma cycle_basin (x : ℝ) (hx : x ∈ Set.Ico (3 / 2 : ℝ) (41 / 27)) :
    ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N + m] x⌋ = floorCycle ⟨m % 29, Nat.mod_lt _ (by decide)⟩ := by
  let boxes : Fin 29 → ℚ × ℚ :=
    ![(389 / 256, 49 / 32),
      (1423 / 512, 179 / 64),
      (4781 / 1024, 601 / 128),
      (15367 / 2048, 1931 / 256),
      (48149 / 4096, 6049 / 512),
      (148543 / 8192, 18659 / 1024),
      (148543 / 16384, 18659 / 2048),
      (148543 / 32768, 18659 / 4096),
      (478397 / 65536, 60073 / 8192),
      (478397 / 131072, 60073 / 16384),
      (1566263 / 262144, 196603 / 32768),
      (4960933 / 524288, 622577 / 65536),
      (4960933 / 1048576, 622577 / 131072),
      (15931375 / 2097152, 1998803 / 262144),
      (49891277 / 4194304, 6258553 / 524288),
      (153868135 / 8388608, 19299947 / 1048576),
      (153868135 / 16777216, 19299947 / 2097152),
      (153868135 / 33554432, 19299947 / 4194304),
      (495158837 / 67108864, 62094145 / 8388608),
      (495158837 / 134217728, 62094145 / 16777216),
      (1619694239 / 268435456, 203059651 / 33554432),
      (1619694239 / 536870912, 203059651 / 67108864),
      (3 / 2, 41 / 27),
      (11 / 4, 25 / 9),
      (37 / 8, 14 / 3),
      (119 / 16, 15 / 2),
      (119 / 32, 15 / 4),
      (389 / 64, 49 / 8),
      (389 / 128, 49 / 16)]
  have cert : ∀ i : Fin 29, let z := floorCycle i; let l := (boxes i).1; let u := (boxes i).2
      let a := (boxes (i + 1)).1; let b := (boxes (i + 1)).2
      (z : ℚ) ≤ l ∧ u ≤ z + 1 ∧
        (u ≤ z + 1 / 2 ∧ a ≤ l / 2 ∧ u / 2 ≤ b ∨
        (z : ℚ) + 1 / 2 ≤ l ∧ a ≤ (3 * l + 1) / 2 ∧ (3 * u + 1) / 2 ≤ b) := by
    decide +kernel
  let index (n : ℕ) : Fin 29 := ⟨(22 + n) % 29, Nat.mod_lt _ (by decide)⟩
  have index_succ (n : ℕ) : index (n + 1) = index n + 1 := by
    apply Fin.ext
    simp [index, Fin.val_add]
    omega
  have orbit (n : ℕ) : step^[n] x ∈ Set.Ico ((boxes (index n)).1 : ℝ) ((boxes (index n)).2 : ℝ) := by
    induction n with
    | zero => simpa [index, boxes] using hx
    | succ n ih =>
      rw [Function.iterate_succ_apply', index_succ]
      exact (certified_phase _ (cert (index n)) ih).2
  refine ⟨7, fun m => ?_⟩
  have hi : index (7 + m) = ⟨m % 29, Nat.mod_lt _ (by decide)⟩ := by
    apply Fin.ext
    change (22 + (7 + m)) % 29 = m % 29
    omega
  rw [← hi]
  exact (certified_phase _ (cert (index (7 + m))) (orbit (7 + m))).1


lemma backward_iterate (P : ℝ → Prop) (back : ∀ x, P (step x) → P x)
    (n : ℕ) (x : ℝ) (h : P (step^[n] x)) : P x := by
  induction n generalizing x with
  | zero => exact h
  | succ n ih => exact back x (ih (step x) h)

/-- Immediately left of negative one there is no uniform escape time. Iteration
expands the distance to negative one until a halving step becomes available. -/
lemma negative_base (P : ℝ → Prop) (back : ∀ x, P (step x) → P x)
    (small : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2), P x) : ∀ x ∈ Set.Ico (-2 : ℝ) (1 / 2), P x := by
  have first (x : ℝ) (hl : -(1 / 3) ≤ x) (hu : x < 1 / 2) : P x := by
    by_cases hp : 0 ≤ x
    · exact small x ⟨hp, hu⟩
    · apply back
      rw [upper_branch (-1) (by norm_num; linarith) (by norm_num; linarith)]
      exact small _ ⟨by linarith, by linarith⟩
  have second (x : ℝ) (hl : -(1 / 2) ≤ x) (hu : x < 1 / 2) : P x := by
    by_cases h : -(1 / 3) ≤ x
    · exact first _ h hu
    · apply back
      rw [upper_branch (-1) (by norm_num; linarith) (by norm_num; linarith)]
      apply first <;> linarith
  have third (x : ℝ) (hl : -1 ≤ x) (hu : x < 1 / 2) : P x := by
    by_cases h : -(1 / 2) ≤ x
    · exact second _ h hu
    · apply back
      rw [lower_branch (-1) (by norm_num; linarith) (by norm_num; linarith)]
      apply second <;> linarith
  have below (x : ℝ) (hl : -2 ≤ x) (hu : x < -(3 / 2)) : P x := by
    apply back
    rw [lower_branch (-2) (by norm_num; linarith) (by norm_num; linarith)]
    apply third <;> linarith
  have exit_left (n : ℕ) : ∀ x : ℝ, -2 ≤ x → x < -1 - (2 / 3 : ℝ) ^ n / 2 → P x := by
    induction n with
    | zero => intro x hl hu; apply below x hl; norm_num at hu; linarith
    | succ n ih =>
      intro x hl hu
      by_cases h : x < -(3 / 2)
      · exact below x hl h
      · have hpow : 0 < (2 / 3 : ℝ) ^ n := by positivity
        rw [pow_succ] at hu
        apply back
        rw [upper_branch (-2) (by norm_num; linarith) (by norm_num; linarith)]
        apply ih <;> linarith
  rintro x ⟨hl, hu⟩
  by_cases h : -1 ≤ x
  · exact third _ h hu
  · obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by linarith : 0 < -2 * (x + 1))
        (by norm_num : (2 / 3 : ℝ) < 1)
    apply exit_left n x hl
    linarith

lemma outcome_back (x : ℝ) (h :
    Tendsto (fun n : ℕ => step^[n] (step x)) atTop (𝓝 0) ∨
      ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N + m] (step x)⌋ = floorCycle ⟨m % 29, Nat.mod_lt _ (by decide)⟩) :
    Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0) ∨
      ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N + m] x⌋ = floorCycle ⟨m % 29, Nat.mod_lt _ (by decide)⟩ := by
  rcases h with hz | ⟨N, hN⟩
  · exact Or.inl ((tendsto_add_atTop_iff_nat (f := fun n => step^[n] x) 1).mp hz)
  · refine Or.inr ⟨N + 1, fun m => ?_⟩
    rw [show N + 1 + m = (N + m) + 1 by omega]
    exact hN m

/-- Each adjacent pair of rational boxes certifies one application of the map. -/
lemma certified_trace (P : ℝ → Prop) (back : ∀ x, P (step x) → P x)
    (source target : ℤ × ℚ × ℚ) (path : List (ℤ × ℚ × ℚ))
    (h : (source :: (path ++ [target])).IsChain (fun i j =>
      let z := i.1; let l := i.2.1; let u := i.2.2; let a := j.2.1; let b := j.2.2
      (z : ℚ) ≤ l ∧ u ≤ z + 1 ∧
        (u ≤ z + 1 / 2 ∧ a ≤ l / 2 ∧ u / 2 ≤ b ∨
         (z : ℚ) + 1 / 2 ≤ l ∧ a ≤ (3 * l + 1) / 2 ∧ (3 * u + 1) / 2 ≤ b)))
    (last : ∀ x ∈ Set.Ico (target.2.1 : ℝ) (target.2.2 : ℝ), P x) :
    ∀ x ∈ Set.Ico (source.2.1 : ℝ) (source.2.2 : ℝ), P x := by
  induction path generalizing source with
  | nil =>
    intro x hx
    exact back x (last _ (certified_phase _ (List.isChain_cons_cons.mp h).1 hx).2)
  | cons next rest ih =>
    intro x hx
    obtain ⟨first, tail⟩ := List.isChain_cons_cons.mp h
    exact back x (ih next tail _ (certified_phase _ first hx).2)

lemma join_intervals (P : ℝ → Prop) {a b c : ℚ}
    (left : ∀ x ∈ Set.Ico (a : ℝ) (b : ℝ), P x)
    (right : ∀ x ∈ Set.Ico (b : ℝ) (c : ℝ), P x) :
    ∀ x ∈ Set.Ico (a : ℝ) (c : ℝ), P x := by
  rintro x ⟨hl, hu⟩
  by_cases h : x < (b : ℝ)
  · exact left x ⟨hl, h⟩
  · exact right x ⟨le_of_not_gt h, hu⟩

lemma negative_interval (P : ℝ → Prop) (back : ∀ x, P (step x) → P x)
    (covered0 : ∀ x ∈ Set.Ico ((-2 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x) :
    ∀ x ∈ Set.Ico ((-5 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x := by
  have part1 : ∀ x ∈ Set.Ico ((-7 / 3 : ℚ) : ℝ) ((-2 : ℚ) : ℝ), P x :=
    certified_trace P back (-3, -7 / 3, -2) (0, -2, 1 / 2)
      [(-3, -3, -5 / 2)] (by decide +kernel) covered0
  have covered1 : ∀ x ∈ Set.Ico ((-7 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part1 covered0
  have part2 : ∀ x ∈ Set.Ico ((-67 / 27 : ℚ) : ℝ) ((-7 / 3 : ℚ) : ℝ), P x :=
    certified_trace P back (-3, -67 / 27, -7 / 3) (0, -7 / 3, 1 / 2)
      [(-4, -29 / 9, -3),
       (-5, -13 / 3, -4),
       (-6, -6, -11 / 2),
       (-3, -3, -11 / 4)] (by decide +kernel) covered1
  have covered2 : ∀ x ∈ Set.Ico ((-67 / 27 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part2 covered1
  have part3 : ∀ x ∈ Set.Ico ((-5 / 2 : ℚ) : ℝ) ((-67 / 27 : ℚ) : ℝ), P x :=
    certified_trace P back (-3, -5 / 2, -67 / 27) (0, -67 / 27, 1 / 2)
      [(-4, -13 / 4, -29 / 9),
       (-5, -35 / 8, -13 / 3),
       (-7, -97 / 16, -6),
       (-9, -275 / 32, -17 / 2),
       (-5, -275 / 64, -17 / 4),
       (-6, -761 / 128, -47 / 8),
       (-3, -761 / 256, -47 / 16)] (by decide +kernel) covered2
  have covered3 : ∀ x ∈ Set.Ico ((-5 / 2 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part3 covered2
  have part4 : ∀ x ∈ Set.Ico ((-3 : ℚ) : ℝ) ((-5 / 2 : ℚ) : ℝ), P x :=
    certified_trace P back (-3, -3, -5 / 2) (0, -5 / 2, 1 / 2)
      [] (by decide +kernel) covered3
  have covered4 : ∀ x ∈ Set.Ico ((-3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part4 covered3
  have part5 : ∀ x ∈ Set.Ico ((-29 / 9 : ℚ) : ℝ) ((-3 : ℚ) : ℝ), P x :=
    certified_trace P back (-4, -29 / 9, -3) (0, -3, 1 / 2)
      [(-5, -13 / 3, -4),
       (-6, -6, -11 / 2)] (by decide +kernel) covered4
  have covered5 : ∀ x ∈ Set.Ico ((-29 / 9 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part5 covered4
  have part6 : ∀ x ∈ Set.Ico ((-265 / 81 : ℚ) : ℝ) ((-29 / 9 : ℚ) : ℝ), P x :=
    certified_trace P back (-4, -265 / 81, -29 / 9) (0, -29 / 9, 1 / 2)
      [(-5, -119 / 27, -13 / 3),
       (-7, -55 / 9, -6),
       (-9, -26 / 3, -17 / 2),
       (-5, -13 / 3, -17 / 4),
       (-6, -6, -47 / 8)] (by decide +kernel) covered5
  have covered6 : ∀ x ∈ Set.Ico ((-265 / 81 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part6 covered5
  have part7 : ∀ x ∈ Set.Ico ((-2417 / 729 : ℚ) : ℝ) ((-265 / 81 : ℚ) : ℝ), P x :=
    certified_trace P back (-4, -2417 / 729, -265 / 81) (0, -265 / 81, 1 / 2)
      [(-5, -1087 / 243, -119 / 27),
       (-7, -503 / 81, -55 / 9),
       (-9, -238 / 27, -26 / 3),
       (-5, -119 / 27, -13 / 3),
       (-7, -55 / 9, -6),
       (-9, -26 / 3, -17 / 2),
       (-5, -13 / 3, -17 / 4),
       (-6, -6, -47 / 8)] (by decide +kernel) covered6
  have covered7 : ∀ x ∈ Set.Ico ((-2417 / 729 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part7 covered6
  have part8 : ∀ x ∈ Set.Ico ((-10 / 3 : ℚ) : ℝ) ((-2417 / 729 : ℚ) : ℝ), P x :=
    certified_trace P back (-4, -10 / 3, -2417 / 729) (0, -2417 / 729, 1 / 2)
      [(-5, -9 / 2, -1087 / 243),
       (-7, -25 / 4, -503 / 81),
       (-9, -71 / 8, -238 / 27),
       (-5, -71 / 16, -119 / 27),
       (-7, -197 / 32, -55 / 9),
       (-9, -559 / 64, -26 / 3),
       (-5, -559 / 128, -13 / 3),
       (-7, -1549 / 256, -6),
       (-9, -4391 / 512, -17 / 2),
       (-5, -4391 / 1024, -17 / 4),
       (-6, -12149 / 2048, -47 / 8)] (by decide +kernel) covered7
  have covered8 : ∀ x ∈ Set.Ico ((-10 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part8 covered7
  have part9 : ∀ x ∈ Set.Ico ((-7 / 2 : ℚ) : ℝ) ((-10 / 3 : ℚ) : ℝ), P x :=
    certified_trace P back (-4, -7 / 2, -10 / 3) (0, -10 / 3, 1 / 2)
      [(-5, -19 / 4, -9 / 2)] (by decide +kernel) covered8
  have covered9 : ∀ x ∈ Set.Ico ((-7 / 2 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part9 covered8
  have part10 : ∀ x ∈ Set.Ico ((-4 : ℚ) : ℝ) ((-7 / 2 : ℚ) : ℝ), P x :=
    certified_trace P back (-4, -4, -7 / 2) (0, -7 / 2, 1 / 2)
      [] (by decide +kernel) covered9
  have covered10 : ∀ x ∈ Set.Ico ((-4 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part10 covered9
  have part11 : ∀ x ∈ Set.Ico ((-13 / 3 : ℚ) : ℝ) ((-4 : ℚ) : ℝ), P x :=
    certified_trace P back (-5, -13 / 3, -4) (0, -4, 1 / 2)
      [(-6, -6, -11 / 2)] (by decide +kernel) covered10
  have covered11 : ∀ x ∈ Set.Ico ((-13 / 3 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part11 covered10
  have part12 : ∀ x ∈ Set.Ico ((-119 / 27 : ℚ) : ℝ) ((-13 / 3 : ℚ) : ℝ), P x :=
    certified_trace P back (-5, -119 / 27, -13 / 3) (0, -13 / 3, 1 / 2)
      [(-7, -55 / 9, -6),
       (-9, -26 / 3, -17 / 2)] (by decide +kernel) covered11
  have covered12 : ∀ x ∈ Set.Ico ((-119 / 27 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part12 covered11
  have part13 : ∀ x ∈ Set.Ico ((-1087 / 243 : ℚ) : ℝ) ((-119 / 27 : ℚ) : ℝ), P x :=
    certified_trace P back (-5, -1087 / 243, -119 / 27) (0, -119 / 27, 1 / 2)
      [(-7, -503 / 81, -55 / 9),
       (-9, -238 / 27, -26 / 3)] (by decide +kernel) covered12
  have covered13 : ∀ x ∈ Set.Ico ((-1087 / 243 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part13 covered12
  have part14 : ∀ x ∈ Set.Ico ((-9 / 2 : ℚ) : ℝ) ((-1087 / 243 : ℚ) : ℝ), P x :=
    certified_trace P back (-5, -9 / 2, -1087 / 243) (0, -1087 / 243, 1 / 2)
      [(-7, -25 / 4, -503 / 81),
       (-9, -71 / 8, -238 / 27)] (by decide +kernel) covered13
  have covered14 : ∀ x ∈ Set.Ico ((-9 / 2 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part14 covered13
  have part15 : ∀ x ∈ Set.Ico ((-5 : ℚ) : ℝ) ((-9 / 2 : ℚ) : ℝ), P x :=
    certified_trace P back (-5, -5, -9 / 2) (0, -9 / 2, 1 / 2)
      [] (by decide +kernel) covered14
  have covered15 : ∀ x ∈ Set.Ico ((-5 : ℚ) : ℝ) ((1 / 2 : ℚ) : ℝ), P x :=
    join_intervals P part15 covered14
  exact covered15

lemma positive_interval (P : ℝ → Prop) (back : ∀ x, P (step x) → P x)
    (covered0 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((41 / 27 : ℚ) : ℝ), P x) :
    ∀ x ∈ Set.Ico ((1 / 2 : ℚ) : ℝ) ((5 : ℚ) : ℝ), P x := by
  have part1 : ∀ x ∈ Set.Ico ((41 / 27 : ℚ) : ℝ) ((3349 / 2187 : ℚ) : ℝ), P x :=
    certified_trace P back (1, 41 / 27, 3349 / 2187) (0, 3 / 2, 41 / 27)
      [(2, 25 / 9, 2039 / 729),
       (4, 14 / 3, 1141 / 243),
       (7, 15 / 2, 611 / 81),
       (11, 47 / 4, 319 / 27),
       (18, 145 / 8, 164 / 9),
       (9, 145 / 16, 82 / 9),
       (4, 145 / 32, 41 / 9),
       (7, 467 / 64, 22 / 3),
       (3, 467 / 128, 11 / 3),
       (5, 1529 / 256, 6),
       (9, 4843 / 512, 19 / 2),
       (4, 4843 / 1024, 19 / 4),
       (7, 15553 / 2048, 61 / 8),
       (11, 48707 / 4096, 191 / 16),
       (18, 150217 / 8192, 589 / 32),
       (9, 150217 / 16384, 589 / 64),
       (4, 150217 / 32768, 589 / 128),
       (7, 483419 / 65536, 1895 / 256),
       (3, 483419 / 131072, 1895 / 512),
       (6, 1581329 / 262144, 6197 / 1024),
       (3, 1581329 / 524288, 6197 / 2048)] (by decide +kernel) covered0
  have covered1 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((3349 / 2187 : ℚ) : ℝ), P x :=
    join_intervals P covered0 part1
  have part2 : ∀ x ∈ Set.Ico ((3349 / 2187 : ℚ) : ℝ) ((127 / 81 : ℚ) : ℝ), P x :=
    certified_trace P back (1, 3349 / 2187, 127 / 81) (0, 3 / 2, 3349 / 2187)
      [(2, 2039 / 729, 77 / 27),
       (4, 1141 / 243, 43 / 9),
       (7, 611 / 81, 23 / 3),
       (11, 319 / 27, 12),
       (18, 164 / 9, 37 / 2),
       (9, 82 / 9, 37 / 4),
       (4, 41 / 9, 37 / 8),
       (7, 22 / 3, 119 / 16),
       (3, 11 / 3, 119 / 32),
       (6, 6, 389 / 64),
       (3, 3, 389 / 128)] (by decide +kernel) covered1
  have covered2 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((127 / 81 : ℚ) : ℝ), P x :=
    join_intervals P covered1 part2
  have part3 : ∀ x ∈ Set.Ico ((127 / 81 : ℚ) : ℝ) ((5 / 3 : ℚ) : ℝ), P x :=
    certified_trace P back (1, 127 / 81, 5 / 3) (0, 3 / 2, 127 / 81)
      [(2, 77 / 27, 3),
       (4, 43 / 9, 5),
       (7, 23 / 3, 8),
       (12, 12, 25 / 2),
       (6, 6, 25 / 4),
       (3, 3, 25 / 8)] (by decide +kernel) covered2
  have covered3 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((5 / 3 : ℚ) : ℝ), P x :=
    join_intervals P covered2 part3
  have part4 : ∀ x ∈ Set.Ico ((5 / 3 : ℚ) : ℝ) ((17 / 9 : ℚ) : ℝ), P x :=
    certified_trace P back (1, 5 / 3, 17 / 9) (0, 3 / 2, 5 / 3)
      [(3, 3, 10 / 3)] (by decide +kernel) covered3
  have covered4 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((17 / 9 : ℚ) : ℝ), P x :=
    join_intervals P covered3 part4
  have part5 : ∀ x ∈ Set.Ico ((17 / 9 : ℚ) : ℝ) ((2 : ℚ) : ℝ), P x :=
    certified_trace P back (1, 17 / 9, 2) (0, 3 / 2, 17 / 9)
      [(3, 10 / 3, 7 / 2)] (by decide +kernel) covered4
  have covered5 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((2 : ℚ) : ℝ), P x :=
    join_intervals P covered4 part5
  have part6 : ∀ x ∈ Set.Ico ((2 : ℚ) : ℝ) ((20 / 9 : ℚ) : ℝ), P x :=
    certified_trace P back (2, 2, 20 / 9) (0, 3 / 2, 2)
      [(1, 1, 10 / 9),
       (0, 1 / 2, 5 / 9),
       (1, 5 / 4, 4 / 3),
       (0, 5 / 8, 2 / 3),
       (1, 23 / 16, 3 / 2),
       (0, 23 / 32, 3 / 4)] (by decide +kernel) covered5
  have covered6 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((20 / 9 : ℚ) : ℝ), P x :=
    join_intervals P covered5 part6
  have part7 : ∀ x ∈ Set.Ico ((20 / 9 : ℚ) : ℝ) ((5 / 2 : ℚ) : ℝ), P x :=
    certified_trace P back (2, 20 / 9, 5 / 2) (0, 3 / 2, 20 / 9)
      [(1, 10 / 9, 5 / 4),
       (0, 5 / 9, 5 / 8),
       (1, 4 / 3, 23 / 16),
       (0, 2 / 3, 23 / 32)] (by decide +kernel) covered6
  have covered7 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((5 / 2 : ℚ) : ℝ), P x :=
    join_intervals P covered6 part7
  have part8 : ∀ x ∈ Set.Ico ((5 / 2 : ℚ) : ℝ) ((8 / 3 : ℚ) : ℝ), P x :=
    certified_trace P back (2, 5 / 2, 8 / 3) (0, 3 / 2, 5 / 2)
      [(4, 17 / 4, 9 / 2)] (by decide +kernel) covered7
  have covered8 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((8 / 3 : ℚ) : ℝ), P x :=
    join_intervals P covered7 part8
  have part9 : ∀ x ∈ Set.Ico ((8 / 3 : ℚ) : ℝ) ((73 / 27 : ℚ) : ℝ), P x :=
    certified_trace P back (2, 8 / 3, 73 / 27) (0, 3 / 2, 8 / 3)
      [(4, 9 / 2, 41 / 9),
       (7, 29 / 4, 22 / 3),
       (3, 29 / 8, 11 / 3),
       (5, 95 / 16, 6),
       (9, 301 / 32, 19 / 2),
       (4, 301 / 64, 19 / 4),
       (7, 967 / 128, 61 / 8),
       (11, 3029 / 256, 191 / 16),
       (18, 9343 / 512, 589 / 32),
       (9, 9343 / 1024, 589 / 64),
       (4, 9343 / 2048, 589 / 128),
       (7, 30077 / 4096, 1895 / 256),
       (3, 30077 / 8192, 1895 / 512),
       (6, 98423 / 16384, 6197 / 1024),
       (3, 98423 / 32768, 6197 / 2048)] (by decide +kernel) covered8
  have covered9 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((73 / 27 : ℚ) : ℝ), P x :=
    join_intervals P covered8 part9
  have part10 : ∀ x ∈ Set.Ico ((73 / 27 : ℚ) : ℝ) ((25 / 9 : ℚ) : ℝ), P x :=
    certified_trace P back (2, 73 / 27, 25 / 9) (0, 3 / 2, 73 / 27)
      [(4, 41 / 9, 14 / 3),
       (7, 22 / 3, 15 / 2),
       (3, 11 / 3, 15 / 4),
       (6, 6, 49 / 8),
       (3, 3, 49 / 16)] (by decide +kernel) covered9
  have covered10 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((25 / 9 : ℚ) : ℝ), P x :=
    join_intervals P covered9 part10
  have part11 : ∀ x ∈ Set.Ico ((25 / 9 : ℚ) : ℝ) ((2039 / 729 : ℚ) : ℝ), P x :=
    certified_trace P back (2, 25 / 9, 2039 / 729) (0, 3 / 2, 25 / 9)
      [(4, 14 / 3, 1141 / 243),
       (7, 15 / 2, 611 / 81),
       (11, 47 / 4, 319 / 27),
       (18, 145 / 8, 164 / 9),
       (9, 145 / 16, 82 / 9),
       (4, 145 / 32, 41 / 9),
       (7, 467 / 64, 22 / 3),
       (3, 467 / 128, 11 / 3),
       (5, 1529 / 256, 6),
       (9, 4843 / 512, 19 / 2),
       (4, 4843 / 1024, 19 / 4),
       (7, 15553 / 2048, 61 / 8),
       (11, 48707 / 4096, 191 / 16),
       (18, 150217 / 8192, 589 / 32),
       (9, 150217 / 16384, 589 / 64),
       (4, 150217 / 32768, 589 / 128),
       (7, 483419 / 65536, 1895 / 256),
       (3, 483419 / 131072, 1895 / 512),
       (6, 1581329 / 262144, 6197 / 1024),
       (3, 1581329 / 524288, 6197 / 2048)] (by decide +kernel) covered10
  have covered11 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((2039 / 729 : ℚ) : ℝ), P x :=
    join_intervals P covered10 part11
  have part12 : ∀ x ∈ Set.Ico ((2039 / 729 : ℚ) : ℝ) ((77 / 27 : ℚ) : ℝ), P x :=
    certified_trace P back (2, 2039 / 729, 77 / 27) (0, 3 / 2, 2039 / 729)
      [(4, 1141 / 243, 43 / 9),
       (7, 611 / 81, 23 / 3),
       (11, 319 / 27, 12),
       (18, 164 / 9, 37 / 2),
       (9, 82 / 9, 37 / 4),
       (4, 41 / 9, 37 / 8),
       (7, 22 / 3, 119 / 16),
       (3, 11 / 3, 119 / 32),
       (6, 6, 389 / 64),
       (3, 3, 389 / 128)] (by decide +kernel) covered11
  have covered12 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((77 / 27 : ℚ) : ℝ), P x :=
    join_intervals P covered11 part12
  have part13 : ∀ x ∈ Set.Ico ((77 / 27 : ℚ) : ℝ) ((3 : ℚ) : ℝ), P x :=
    certified_trace P back (2, 77 / 27, 3) (0, 3 / 2, 77 / 27)
      [(4, 43 / 9, 5),
       (7, 23 / 3, 8),
       (12, 12, 25 / 2),
       (6, 6, 25 / 4),
       (3, 3, 25 / 8)] (by decide +kernel) covered12
  have covered13 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((3 : ℚ) : ℝ), P x :=
    join_intervals P covered12 part13
  have part14 : ∀ x ∈ Set.Ico ((3 : ℚ) : ℝ) ((7 / 2 : ℚ) : ℝ), P x :=
    certified_trace P back (3, 3, 7 / 2) (0, 3 / 2, 3)
      [] (by decide +kernel) covered13
  have covered14 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((7 / 2 : ℚ) : ℝ), P x :=
    join_intervals P covered13 part14
  have part15 : ∀ x ∈ Set.Ico ((7 / 2 : ℚ) : ℝ) ((97 / 27 : ℚ) : ℝ), P x :=
    certified_trace P back (3, 7 / 2, 97 / 27) (0, 3 / 2, 7 / 2)
      [(5, 23 / 4, 53 / 9),
       (9, 73 / 8, 28 / 3),
       (4, 73 / 16, 14 / 3),
       (7, 235 / 32, 15 / 2),
       (3, 235 / 64, 15 / 4),
       (6, 769 / 128, 49 / 8)] (by decide +kernel) covered14
  have covered15 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((97 / 27 : ℚ) : ℝ), P x :=
    join_intervals P covered14 part15
  have part16 : ∀ x ∈ Set.Ico ((97 / 27 : ℚ) : ℝ) ((7913 / 2187 : ℚ) : ℝ), P x :=
    certified_trace P back (3, 97 / 27, 7913 / 2187) (0, 3 / 2, 97 / 27)
      [(5, 53 / 9, 4321 / 729),
       (9, 28 / 3, 2282 / 243),
       (4, 14 / 3, 1141 / 243),
       (7, 15 / 2, 611 / 81),
       (11, 47 / 4, 319 / 27),
       (18, 145 / 8, 164 / 9),
       (9, 145 / 16, 82 / 9),
       (4, 145 / 32, 41 / 9),
       (7, 467 / 64, 22 / 3),
       (3, 467 / 128, 11 / 3),
       (5, 1529 / 256, 6),
       (9, 4843 / 512, 19 / 2),
       (4, 4843 / 1024, 19 / 4),
       (7, 15553 / 2048, 61 / 8),
       (11, 48707 / 4096, 191 / 16),
       (18, 150217 / 8192, 589 / 32),
       (9, 150217 / 16384, 589 / 64),
       (4, 150217 / 32768, 589 / 128),
       (7, 483419 / 65536, 1895 / 256),
       (3, 483419 / 131072, 1895 / 512),
       (6, 1581329 / 262144, 6197 / 1024)] (by decide +kernel) covered15
  have covered16 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((7913 / 2187 : ℚ) : ℝ), P x :=
    join_intervals P covered15 part16
  have part17 : ∀ x ∈ Set.Ico ((7913 / 2187 : ℚ) : ℝ) ((11 / 3 : ℚ) : ℝ), P x :=
    certified_trace P back (3, 7913 / 2187, 11 / 3) (0, 3 / 2, 7913 / 2187)
      [(5, 4321 / 729, 6),
       (9, 2282 / 243, 19 / 2),
       (4, 1141 / 243, 19 / 4),
       (7, 611 / 81, 61 / 8),
       (11, 319 / 27, 191 / 16),
       (18, 164 / 9, 589 / 32),
       (9, 82 / 9, 589 / 64),
       (4, 41 / 9, 589 / 128),
       (7, 22 / 3, 1895 / 256),
       (3, 11 / 3, 1895 / 512),
       (6, 6, 6197 / 1024)] (by decide +kernel) covered16
  have covered17 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((11 / 3 : ℚ) : ℝ), P x :=
    join_intervals P covered16 part17
  have part18 : ∀ x ∈ Set.Ico ((11 / 3 : ℚ) : ℝ) ((4 : ℚ) : ℝ), P x :=
    certified_trace P back (3, 11 / 3, 4) (0, 3 / 2, 11 / 3)
      [(6, 6, 13 / 2)] (by decide +kernel) covered17
  have covered18 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((4 : ℚ) : ℝ), P x :=
    join_intervals P covered17 part18
  have part19 : ∀ x ∈ Set.Ico ((4 : ℚ) : ℝ) ((9 / 2 : ℚ) : ℝ), P x :=
    certified_trace P back (4, 4, 9 / 2) (0, 3 / 2, 4)
      [] (by decide +kernel) covered18
  have covered19 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((9 / 2 : ℚ) : ℝ), P x :=
    join_intervals P covered18 part19
  have part20 : ∀ x ∈ Set.Ico ((9 / 2 : ℚ) : ℝ) ((14 / 3 : ℚ) : ℝ), P x :=
    certified_trace P back (4, 9 / 2, 14 / 3) (0, 3 / 2, 9 / 2)
      [(7, 29 / 4, 15 / 2)] (by decide +kernel) covered19
  have covered20 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((14 / 3 : ℚ) : ℝ), P x :=
    join_intervals P covered19 part20
  have part21 : ∀ x ∈ Set.Ico ((14 / 3 : ℚ) : ℝ) ((43 / 9 : ℚ) : ℝ), P x :=
    certified_trace P back (4, 14 / 3, 43 / 9) (0, 3 / 2, 14 / 3)
      [(7, 15 / 2, 23 / 3),
       (11, 47 / 4, 12),
       (18, 145 / 8, 37 / 2),
       (9, 145 / 16, 37 / 4)] (by decide +kernel) covered20
  have covered21 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((43 / 9 : ℚ) : ℝ), P x :=
    join_intervals P covered20 part21
  have part22 : ∀ x ∈ Set.Ico ((43 / 9 : ℚ) : ℝ) ((5 : ℚ) : ℝ), P x :=
    certified_trace P back (4, 43 / 9, 5) (0, 3 / 2, 43 / 9)
      [(7, 23 / 3, 8),
       (12, 12, 25 / 2),
       (6, 6, 25 / 4)] (by decide +kernel) covered21
  have covered22 : ∀ x ∈ Set.Ico ((3 / 2 : ℚ) : ℝ) ((5 : ℚ) : ℝ), P x :=
    join_intervals P covered21 part22
  have part23 : ∀ x ∈ Set.Ico ((4 / 3 : ℚ) : ℝ) ((3 / 2 : ℚ) : ℝ), P x :=
    certified_trace P back (1, 4 / 3, 3 / 2) (0, 3 / 2, 5)
      [(0, 2 / 3, 3 / 4)] (by decide +kernel) covered22
  have covered23 : ∀ x ∈ Set.Ico ((4 / 3 : ℚ) : ℝ) ((5 : ℚ) : ℝ), P x :=
    join_intervals P part23 covered22
  have part24 : ∀ x ∈ Set.Ico ((10 / 9 : ℚ) : ℝ) ((4 / 3 : ℚ) : ℝ), P x :=
    certified_trace P back (1, 10 / 9, 4 / 3) (0, 4 / 3, 5)
      [(0, 5 / 9, 2 / 3)] (by decide +kernel) covered23
  have covered24 : ∀ x ∈ Set.Ico ((10 / 9 : ℚ) : ℝ) ((5 : ℚ) : ℝ), P x :=
    join_intervals P part24 covered23
  have part25 : ∀ x ∈ Set.Ico ((1 : ℚ) : ℝ) ((10 / 9 : ℚ) : ℝ), P x :=
    certified_trace P back (1, 1, 10 / 9) (0, 10 / 9, 5)
      [(0, 1 / 2, 5 / 9)] (by decide +kernel) covered24
  have covered25 : ∀ x ∈ Set.Ico ((1 : ℚ) : ℝ) ((5 : ℚ) : ℝ), P x :=
    join_intervals P part25 covered24
  have part26 : ∀ x ∈ Set.Ico ((1 / 2 : ℚ) : ℝ) ((1 : ℚ) : ℝ), P x :=
    certified_trace P back (0, 1 / 2, 1) (0, 1, 5)
      [] (by decide +kernel) covered25
  have covered26 : ∀ x ∈ Set.Ico ((1 / 2 : ℚ) : ℝ) ((5 : ℚ) : ℝ), P x :=
    join_intervals P part26 covered25
  exact covered26

/-- A large positive seed that takes the upper branch twice eventually loses one unit in magnitude. -/
def H1 : Prop :=
  ∀ x : ℝ, 5 ≤ x → 1 / 2 ≤ Int.fract x → 1 / 2 ≤ Int.fract (step x) →
    ∃ n : ℕ, |step^[n] x| + 1 ≤ |x|

/-- The corresponding descent for seeds below the certified negative interval. -/
def H2 : Prop :=
  ∀ x : ℝ, x < -5 → 1 / 2 ≤ Int.fract x → 1 / 2 ≤ Int.fract (step x) →
    ∃ n : ℕ, |step^[n] x| + 1 ≤ |x|

lemma automatic_descent (x : ℝ) (far : x < -5 ∨ 5 ≤ x)
    (h : Int.fract x < 1 / 2 ∨ Int.fract (step x) < 1 / 2) :
    ∃ n : ℕ, |step^[n] x| + 1 ≤ |x| := by
  by_cases first : Int.fract x < 1 / 2
  · refine ⟨1, ?_⟩
    change |step x| + 1 ≤ |x|
    rw [show step x = x / 2 from if_pos first, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    rcases far with neg | pos
    · rw [abs_of_neg (by linarith : x < 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ x)]
      linarith
  · refine ⟨2, ?_⟩
    change |step (step x)| + 1 ≤ |x|
    rw [show step (step x) = step x / 2 from if_pos (h.resolve_left first),
      show step x = (3 * x + 1) / 2 from if_neg first]
    rcases far with neg | pos
    · rw [abs_of_neg (by linarith : (3 * x + 1) / 2 / 2 < 0), abs_of_neg (by linarith : x < 0)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ (3 * x + 1) / 2 / 2), abs_of_nonneg (by linarith : 0 ≤ x)]
      linarith

lemma central_basins :
    (∀ x ∈ Set.Ico (-5 : ℝ) (1 / 2), Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0)) ∧
    (∀ x ∈ Set.Ico (1 / 2 : ℝ) 5,
      ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N + m] x⌋ = floorCycle ⟨m % 29, Nat.mod_lt _ (by decide)⟩) := by
  constructor
  · let P (x : ℝ) := Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0)
    have back (x : ℝ) (h : P (step x)) : P x :=
      (tendsto_add_atTop_iff_nat (f := fun n => step^[n] x) 1).mp h
    have inner := negative_base P back zero_basin
    simpa using negative_interval P back (by simpa using inner)
  · let P (x : ℝ) := ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N + m] x⌋ =
        floorCycle ⟨m % 29, Nat.mod_lt _ (by decide)⟩
    have back (x : ℝ) (h : P (step x)) : P x := by
      obtain ⟨N, hN⟩ := h
      refine ⟨N + 1, fun m => ?_⟩
      rw [show N + 1 + m = (N + m) + 1 by omega]
      exact hN m
    simpa using positive_interval P back (by simpa using cycle_basin)

/-- Each proposed descent follows pointwise from either of the conjectured orbit outcomes. -/
lemma descent_of_outcome (x : ℝ) (far : 5 ≤ |x|) (outcome :
    Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0) ∨
    ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N + m] x⌋ = floorCycle ⟨m % 29, Nat.mod_lt _ (by decide)⟩) :
    ∃ n : ℕ, |step^[n] x| + 1 ≤ |x| := by
  rcases outcome with zero | ⟨N, period⟩
  · obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.mp zero) 1 (by norm_num)).exists
    have small : |step^[n] x| < 1 := by simpa [Real.dist_eq] using hn
    exact ⟨n, by linarith⟩
  · have first : ⌊step^[N] x⌋ = 1 := by simpa [floorCycle] using period 0
    obtain ⟨lo, hi⟩ := Int.floor_eq_iff.mp first
    norm_num at lo hi
    refine ⟨N, ?_⟩
    rw [abs_of_nonneg (by linarith : 0 ≤ step^[N] x)]
    linarith

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2006_11634.main := by
  intro positive negative
  let P (x : ℝ) := Tendsto (fun n : ℕ => step^[n] x) atTop (𝓝 0) ∨
    ∃ N : ℕ, ∀ m : ℕ, ⌊step^[N + m] x⌋ = floorCycle ⟨m % 29, Nat.mod_lt _ (by decide)⟩
  have far_descent (x : ℝ) (far : x < -5 ∨ 5 ≤ x) : ∃ n : ℕ, |step^[n] x| + 1 ≤ |x| := by
    by_cases first : Int.fract x < 1 / 2
    · exact automatic_descent x far (Or.inl first)
    by_cases second : Int.fract (step x) < 1 / 2
    · exact automatic_descent x far (Or.inr second)
    rcases far with h | h
    · exact negative x h (le_of_not_gt first) (le_of_not_gt second)
    · exact positive x h (le_of_not_gt first) (le_of_not_gt second)
  have all_seeds (k : ℕ) : ∀ x : ℝ, ⌊|x|⌋₊ = k → P x := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x rank_eq
      by_cases far : x < -5 ∨ 5 ≤ x
      · obtain ⟨n, drop⟩ := far_descent x far
        have smaller := Nat.floor_le_floor drop
        rw [Nat.floor_add_one (abs_nonneg _), rank_eq] at smaller
        exact backward_iterate P outcome_back n x (ih _ smaller _ rfl)
      · push Not at far
        by_cases h : x < 1 / 2
        · exact Or.inl (central_basins.1 x ⟨far.1, h⟩)
        · exact Or.inr (central_basins.2 x ⟨le_of_not_gt h, far.2⟩)
  exact fun x => all_seeds _ x rfl

end OMA.R_arxiv_2006_11634_R1
