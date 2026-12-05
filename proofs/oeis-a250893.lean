import OMAStatements.S_oeis_a250893

namespace OMA.S_oeis_a250893

abbrev S := Fin 4 → Fin 3

instance : DecidableRel BlockOK := fun _ _ => by unfold BlockOK; infer_instance
instance {L} : DecidablePred (@Good L) := fun _ => by unfold Good; infer_instance

def V : ℕ → S → ℕ
  | 0, _ => 1
  | n + 1, s => ∑ t, if BlockOK s t then V n t else 0

theorem card_start (n : ℕ) (s : S) :
    Fintype.card {x : Fin (n + 1) → S // Good x ∧ x 0 = s} = V n s := by
  induction n generalizing s with
  | zero =>
    simp only [V]
    rw [Fintype.card_eq_one_iff]
    exact ⟨⟨fun _ => s, fun i j h => by omega, rfl⟩,
      fun ⟨x, _, h0⟩ => Subtype.ext <| funext fun i => by simpa [show i = 0 from Fin.ext (by omega)] using h0⟩
  | succ n ih =>
    have e : {x : Fin (n + 2) → S // Good x ∧ x 0 = s} ≃
        {y : Fin (n + 1) → S // Good y ∧ BlockOK s (y 0)} :=
      { toFun := fun ⟨x, hx, h0⟩ => ⟨Fin.tail x,
          fun i j h => hx i.succ j.succ (by simp [h]),
          h0 ▸ hx 0 (Fin.succ 0) rfl⟩
        invFun := fun ⟨y, hy, h0⟩ => ⟨Fin.cons s y, fun i j h => (by
          cases i using Fin.cases with
          | zero =>
            obtain rfl : j = Fin.succ 0 := Fin.ext (by simpa using h)
            exact h0
          | succ i =>
            cases j using Fin.cases with
            | zero => simp at h
            | succ j => exact hy i j (by simpa using h)), rfl⟩
        left_inv := fun ⟨x, _, h0⟩ => Subtype.ext <| funext <| Fin.cases h0.symm fun _ => rfl
        right_inv := fun ⟨_, _, _⟩ => Subtype.ext <| funext fun _ => rfl }
    simp only [V]
    rw [Fintype.card_congr e, Fintype.card_subtype, Finset.card_filter]
    have h1 : ∀ t, (if BlockOK s t then V n t else 0) =
        ∑ y : Fin (n + 1) → S, if y 0 = t then (if Good y ∧ BlockOK s (y 0) then 1 else 0) else 0 := by
      intro t
      rw [← ih t, Fintype.card_subtype, Finset.card_filter]
      split_ifs with ht
      · exact Finset.sum_congr rfl fun y _ => by by_cases h : y 0 = t <;> simp [h, ht]
      · symm; exact Finset.sum_eq_zero fun y _ => by by_cases h : y 0 = t <;> simp [h, ht]
    simp_rw [h1]
    rw [Finset.sum_comm]
    simp

theorem a_eq (n : ℕ) : a n = ∑ s, V n s := by
  rw [a, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter]
  simp_rw [← card_start n, Fintype.card_subtype, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : Good x <;> simp [h]

theorem V_rec (n : ℕ) (s : S) :
    V (n + 10) s + 60 * V (n + 8) s + 255 * V (n + 6) s + 116 * V (n + 4) s =
    12 * V (n + 9) s + 162 * V (n + 7) s + 234 * V (n + 5) s + 24 * V (n + 3) s := by
  induction n generalizing s with
  | zero => revert s; decide +kernel
  | succ n ih =>
    have hV : ∀ k, V (n + 1 + k) s = ∑ t, if BlockOK s t then V (n + k) t else 0 :=
      fun k => by rw [Nat.succ_add]; rfl
    simp only [hV, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun t _ => by split_ifs <;> linarith [ih t]

theorem a_rec (k : ℕ) :
    (a (k + 10) : ℤ) = 12 * a (k + 9) - 60 * a (k + 8) + 162 * a (k + 7) -
      255 * a (k + 6) + 234 * a (k + 5) - 116 * a (k + 4) + 24 * a (k + 3) := by
  have h : a (k + 10) + 60 * a (k + 8) + 255 * a (k + 6) + 116 * a (k + 4) =
      12 * a (k + 9) + 162 * a (k + 7) + 234 * a (k + 5) + 24 * a (k + 3) := by
    simp only [a_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => V_rec k s
  omega

theorem vals : a 1 = 403 ∧ a 2 = 1325 ∧ a 3 = 4388 ∧ a 4 = 14196 ∧ a 5 = 44525 ∧
    a 6 = 136509 ∧ a 7 = 412006 ∧ a 8 = 1231112 ∧ a 9 = 3657629 := by
  simp only [a_eq]; decide +kernel

theorem closed (n : ℕ) (hn : 3 ≤ n) :
    (a n : ℚ) = (-8 * (179 + 223 * (2 : ℚ) ^ n - 25 * (3 : ℚ) ^ (3 + n)) +
      (1104 - 845 * (2 : ℚ) ^ n) * (n : ℚ) + (32 + 375 * (2 : ℚ) ^ n) * (n : ℚ) ^ 2) / 32 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n ≤ 9
    · have ⟨_, _, v3, v4, v5, v6, v7, v8, v9⟩ := vals
      interval_cases n <;> norm_num [v3, v4, v5, v6, v7, v8, v9]
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      have hr := congrArg (Int.cast (R := ℚ)) (a_rec k)
      push_cast at hr
      rw [hr, ih (k + 3) (by omega) (by omega), ih (k + 4) (by omega) (by omega),
        ih (k + 5) (by omega) (by omega), ih (k + 6) (by omega) (by omega),
        ih (k + 7) (by omega) (by omega), ih (k + 8) (by omega) (by omega),
        ih (k + 9) (by omega) (by omega)]
      push_cast; ring

open PowerSeries in
theorem gf : mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) = G := by
  unfold G
  rw [eq_mul_inv_iff_mul_eq (by simp)]
  have hD : (1 - X : PowerSeries ℚ) ^ 3 * (1 - 2 * X) ^ 3 * (1 - 3 * X) =
      1 - C 12 * X ^ 1 + C 60 * X ^ 2 - C 162 * X ^ 3 + C 255 * X ^ 4 -
      C 234 * X ^ 5 + C 116 * X ^ 6 - C 24 * X ^ 7 := by
    simp only [map_ofNat]; ring
  have hN : (X : PowerSeries ℚ) * (403 - 3511 * X + 12668 * X ^ 2 - 24246 * X ^ 3 +
      25568 * X ^ 4 - 13314 * X ^ 5 + 1284 * X ^ 6 + 1746 * X ^ 7 - 594 * X ^ 8) =
      C 403 * X ^ 1 - C 3511 * X ^ 2 + C 12668 * X ^ 3 - C 24246 * X ^ 4 + C 25568 * X ^ 5 -
      C 13314 * X ^ 6 + C 1284 * X ^ 7 + C 1746 * X ^ 8 - C 594 * X ^ 9 := by
    simp only [map_ofNat]; ring
  rw [hD, hN]
  ext n
  simp only [mul_sub, mul_add, mul_one, mul_left_comm _ (C _),
    map_sub, map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk]
  have ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩ := vals
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals try (norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9]; done)
  have hr := congrArg (Int.cast (R := ℚ)) (a_rec k)
  push_cast at hr
  simp
  linarith

end OMA.S_oeis_a250893

theorem OMA.solution : type_of% @OMA.S_oeis_a250893.main :=
  ⟨fun n hn => by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
    simpa [Nat.add_sub_assoc] using OMA.S_oeis_a250893.a_rec k,
   OMA.S_oeis_a250893.gf, OMA.S_oeis_a250893.closed⟩
