import OMAStatements.S_oeis_a218616

open OMA.S_oeis_a218616

namespace OMA.A218616Proof

private theorem ones_le (x : ℕ) : ones x ≤ x :=
  Nat.digit_sum_le 2 x

private theorem ones_split (x : ℕ) : ones x = x % 2 + ones (x / 2) := by
  by_cases hx : x = 0
  · subst x
    simp [ones]
  · unfold ones
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 2) hx, List.sum_cons]

private theorem ones_high (m : ℕ) (r : ℕ) (hr : r < 2 ^ m) :
    ones (2 ^ m + r) = 1 + ones r := by
  induction m generalizing r with
  | zero =>
    have : r = 0 := by simpa using hr
    subst r
    decide
  | succ m ih =>
    have hlt : r / 2 < 2 ^ m := by rw [pow_succ] at hr; omega
    have hmod : (2 ^ (m + 1) + r) % 2 = r % 2 := by rw [pow_succ]; omega
    have hdiv : (2 ^ (m + 1) + r) / 2 = 2 ^ m + r / 2 := by rw [pow_succ]; omega
    rw [ones_split (2 ^ (m + 1) + r), hmod, hdiv, ih _ hlt, ones_split r]
    omega

private theorem step_power (m : ℕ) : step (2 ^ m) = top m := by
  have h := ones_high m 0 (by positivity)
  simp [step, top, ones] at h ⊢
  rw [h]

private theorem sub_ones_bounds {r : ℕ} (hr : 2 ≤ r) :
    ones r + 1 ≤ r ∧ (r - (ones r + 1) = 0 ∨ 2 ≤ r - (ones r + 1)) := by
  by_cases hsmall : r ≤ 3
  · interval_cases r <;> decide
  · have hq := ones_le (r / 2)
    rw [ones_split r]
    by_cases htwo : r / 2 = 2
    · rw [htwo]
      have : ones 2 = 1 := by decide
      omega
    · omega

private theorem step_high (m : ℕ) (r : ℕ) (hr : r < 2 ^ m) (h2 : 2 ≤ r) :
    step (2 ^ m + r) = 2 ^ m + (r - (ones r + 1)) := by
  have hle := (sub_ones_bounds h2).1
  unfold step
  rw [ones_high m r hr]
  omega

private theorem hits_power (m : ℕ) (r : ℕ) (hr : r < 2 ^ m) (h1 : r ≠ 1) :
    ∃ j : ℕ, (step^[j]) (2 ^ m + r) = 2 ^ m := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases hz : r = 0
    · subst r
      exact ⟨0, rfl⟩
    · have h2 : 2 ≤ r := by omega
      have hgap := (sub_ones_bounds h2).2
      have hlt : r - (ones r + 1) < r := by omega
      have hne : r - (ones r + 1) ≠ 1 := by omega
      obtain ⟨j, hj⟩ := ih _ hlt (hlt.trans hr) hne
      exact ⟨j + 1, by rw [Function.iterate_succ_apply, step_high m r hr h2, hj]⟩

private def endpoint (m : ℕ) : ℕ := if m = 1 then 3 else 2 ^ m

private theorem hit_endpoint (m : ℕ) :
    ∃ j : ℕ, (step^[j]) (top (m + 1)) = endpoint m := by
  by_cases hm : m = 1
  · subst m
    exact ⟨0, by decide⟩
  · have hp : 0 < (2 : ℕ) ^ m := by positivity
    have ht : top (m + 1) = 2 ^ m + (2 ^ m - 1) := by
      unfold top
      rw [pow_succ]
      omega
    have hne : (2 : ℕ) ^ m - 1 ≠ 1 := by
      rcases m with _ | _ | m
      · decide
      · exact (hm rfl).elim
      · rw [pow_succ, pow_succ]
        have : 0 < (2 : ℕ) ^ m := by positivity
        omega
    rw [ht, endpoint, if_neg hm]
    exact hits_power m _ (by omega) hne

private theorem endpoint_step (m : ℕ) : step (endpoint m) = top m := by
  by_cases hm : m = 1
  · subst m
    decide
  · rw [endpoint, if_neg hm]
    exact step_power m

private theorem endpoint_pos (m : ℕ) : 0 < endpoint m := by
  unfold endpoint
  split <;> positivity

private theorem depth_zero : depth 0 = 0 := by rw [depth]; simp

private theorem depth_pos_step {x : ℕ} (hx : x ≠ 0) :
    depth x = depth (step x) + 1 := by
  rw [depth]
  simp [hx]

private theorem depth_step (x : ℕ) : depth (step x) = depth x - 1 := by
  by_cases hx : x = 0
  · subst x
    have : step 0 = 0 := by decide
    rw [this, depth_zero]
  · rw [depth_pos_step hx]
    omega

private theorem depth_iterate (x j : ℕ) : depth ((step^[j]) x) = depth x - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', depth_step, ih]
    omega

private theorem block_descent (m : ℕ) :
    0 < a213709 m ∧
    (step^[a213709 m - 1]) (top (m + 1)) = endpoint m ∧
    (step^[a213709 m]) (top (m + 1)) = top m := by
  obtain ⟨j, hj⟩ := hit_endpoint m
  have h := depth_iterate (top (m + 1)) j
  rw [hj, depth_pos_step (endpoint_pos m).ne', endpoint_step] at h
  have hlen : a213709 m = j + 1 := by unfold a213709; omega
  rw [hlen]
  refine ⟨by omega, ?_, ?_⟩
  · rwa [Nat.add_sub_cancel]
  · rw [Function.iterate_succ_apply', hj, endpoint_step]

private theorem top_depth_lt (m : ℕ) : depth (top m) < depth (top (m + 1)) := by
  have h := (block_descent m).1
  unfold a213709 at h
  omega

private theorem top_depth_mono : Monotone (fun m => depth (top m)) :=
  (strictMono_nat_of_lt_succ top_depth_lt).monotone

private theorem index_le_top_depth (m : ℕ) : m ≤ depth (top m) := by
  induction m with
  | zero => omega
  | succ m ih =>
    have h := top_depth_lt m
    omega

private theorem descend_adjacent (m i : ℕ) (hi : i ≤ depth (top m)) :
    (step^[depth (top (m + 1)) - i]) (top (m + 1)) =
      (step^[depth (top m) - i]) (top m) := by
  have hlt := top_depth_lt m
  have hsum : depth (top (m + 1)) - i = (depth (top m) - i) + a213709 m := by
    unfold a213709
    omega
  rw [hsum, Function.iterate_add_apply, (block_descent m).2.2]

private theorem descend_coherent {m n : ℕ} (hmn : m ≤ n) (i : ℕ)
    (hi : i ≤ depth (top m)) :
    (step^[depth (top n) - i]) (top n) = (step^[depth (top m) - i]) (top m) := by
  induction hmn with
  | refl => rfl
  | @step n hmn ih =>
    rw [descend_adjacent n i (hi.trans (top_depth_mono hmn)), ih]

private theorem trunk_at (n i : ℕ) (hi : i ≤ depth (top n)) :
    a179016 i = (step^[depth (top n) - i]) (top n) := by
  unfold a179016
  rcases le_total i n with hin | hni
  · exact (descend_coherent hin i (index_le_top_depth i)).symm
  · exact descend_coherent hni i hi

private theorem trunk_zero : a179016 0 = 0 := by
  unfold a179016
  have ht : top 0 = 0 := by decide
  rw [ht, depth_zero]
  rfl

private theorem trunk_depth (i : ℕ) : depth (a179016 i) = i := by
  unfold a179016
  rw [depth_iterate]
  have h := index_le_top_depth i
  omega

private theorem trunk_step (i : ℕ) : step (a179016 (i + 1)) = a179016 i := by
  have h := index_le_top_depth (i + 1)
  rw [trunk_at (i + 1) (i + 1) h, trunk_at (i + 1) i (by omega),
    show depth (top (i + 1)) - i = depth (top (i + 1)) - (i + 1) + 1 by omega,
    Function.iterate_succ_apply']

private theorem trunk_strict : StrictMono a179016 := by
  apply strictMono_nat_of_lt_succ
  intro i
  have hd := trunk_depth (i + 1)
  have hp : a179016 (i + 1) ≠ 0 := by
    intro hz
    rw [hz, depth_zero] at hd
    omega
  have hh := depth_pos_step hp
  have hs := trunk_step i
  have hb : ones (a179016 (i + 1)) ≠ 0 := by
    intro hz
    have he : step (a179016 (i + 1)) = a179016 (i + 1) := by simp [step, hz]
    rw [he] at hh
    omega
  unfold step at hs
  omega

private theorem trunk_at_top (m : ℕ) : a179016 (depth (top m)) = top m := by
  rw [trunk_at m _ le_rfl, Nat.sub_self]
  rfl

-- The coherent Mersenne descents give the unique infinite path from zero.
private theorem row_contents (m : ℕ) :
    row (m + 1) =
      List.ofFn (fun j : Fin (a213709 m) => a179016 (depth (top (m + 1)) - j.val)) := by
  rw [row]
  congr 1
  funext j
  have hj := j.isLt
  change (step^[j.val]) (top (m + 1)) = a179016 (depth (top (m + 1)) - j.val)
  rw [trunk_at (m + 1) _ (Nat.sub_le ..)]
  unfold a213709 at hj
  rw [show depth (top (m + 1)) - (depth (top (m + 1)) - j.val) = j.val by omega]

private theorem row_end (m : ℕ) : (row (m + 1)).getLast? = some (endpoint m) := by
  have hlen := (block_descent m).1
  unfold row
  rw [List.getLast?_eq_getElem?, List.length_ofFn, List.getElem?_ofFn, dif_pos (by omega)]
  exact congrArg some (block_descent m).2.1

private theorem appears_at_or_before (n i : ℕ) (hi : i ≤ depth (top n)) :
    ∃ m : ℕ, a179016 i ∈ row m := by
  induction n with
  | zero =>
    have ht : top 0 = 0 := by decide
    rw [ht, depth_zero] at hi
    have hz : i = 0 := by omega
    exact ⟨0, by simp [hz, trunk_zero, row]⟩
  | succ n ih =>
    by_cases hn : i ≤ depth (top n)
    · exact ih hn
    · refine ⟨n + 1, ?_⟩
      rw [row_contents, List.mem_ofFn]
      have hlt : depth (top (n + 1)) - i < a213709 n := by unfold a213709; omega
      refine ⟨⟨_, hlt⟩, ?_⟩
      dsimp
      rw [show depth (top (n + 1)) - (depth (top (n + 1)) - i) = i by omega]

private theorem trunk_no_two (i : ℕ) : a179016 i ≠ 2 := by
  have h1 : top 1 = 1 := by decide
  have h2 : top 2 = 3 := by decide
  have hs1 : step 1 = 0 := by decide
  have hs3 : step 3 = 1 := by decide
  have hd1 : depth 1 = 1 := by rw [depth_pos_step (by decide : 1 ≠ 0), hs1, depth_zero]
  have hd3 : depth 3 = 2 := by rw [depth_pos_step (by decide : 3 ≠ 0), hs3, hd1]
  have ht1 := trunk_at_top 1
  have ht2 := trunk_at_top 2
  rw [h1, hd1] at ht1
  rw [h2, hd3] at ht2
  rcases le_or_gt i 1 with hi | hi
  · have := trunk_strict.monotone hi
    omega
  · have := trunk_strict.monotone (show 2 ≤ i by omega)
    omega

end OMA.A218616Proof

open OMA.A218616Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a218616.main := by
  refine ⟨rfl, fun m => ⟨row_contents m, row_end m⟩, fun i => ?_⟩
  exact ⟨appears_at_or_before i i (index_le_top_depth i), trunk_no_two i⟩
