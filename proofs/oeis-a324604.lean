import OMAStatements.S_oeis_a324604

-- Problem: oeis-a324604 (statement written in this run, statements/oeis-a324604.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a324604

namespace TorusCount

abbrev Point := ℕ × ℕ

def good (n : ℕ) (seen : List Point) (p : Point) : List Bool → Bool
  | [] => decide (p = (0, 0))
  | b :: w => if p ∈ seen then false else good n (p :: seen) (step n 2 p b) w

def total (n : ℕ) : ℕ → List Point → Point → ℕ
  | 0, _, p => if p = (0, 0) then 1 else 0
  | m + 1, seen, p => (if p = (0, 0) then 1 else 0) +
      if p ∈ seen then 0 else
        total n m (p :: seen) (step n 2 p true) +
        total n m (p :: seen) (step n 2 p false)

def upto (m : ℕ) : List (List Bool) := (List.range (m + 1)).flatMap words

lemma upto_zero : upto 0 = [[]] := rfl

lemma upto_succ (m : ℕ) : upto (m + 1) =
    [] :: (upto m).flatMap (fun w => [true :: w, false :: w]) := by
  simp only [upto, List.range_succ_eq_map, List.flatMap_cons, words,
    List.flatMap_map, List.singleton_append, List.flatMap_assoc,
    List.flatMap_nil, List.append_nil]

lemma count_branches (ws : List (List Bool)) (f : List Bool → Bool) :
    (ws.flatMap (fun w => [true :: w, false :: w])).countP f =
      ws.countP (fun w => f (true :: w)) + ws.countP (fun w => f (false :: w)) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.flatMap_cons, List.countP_append, List.countP_cons, List.countP_nil, ih]
    omega

lemma total_count (n m : ℕ) (seen : List Point) (p : Point) :
    total n m seen p = (upto m).countP (good n seen p) := by
  induction m generalizing seen p with
  | zero => simp [total, upto_zero, good]
  | succ m ih =>
    rw [upto_succ, List.countP_cons, count_branches]
    by_cases hp : p ∈ seen
    · simp [total, good, hp]
    · by_cases hz : p = (0, 0)
      · subst p
        simp [total, hp, good, ih, Nat.add_comm]
      · simp [total, hp, good, ih, hz, Nat.add_comm]

lemma scan_ne_nil (n : ℕ) (p : Point) (w : List Bool) :
    w.scanl (step n 2) p ≠ [] := by
  cases w <;> simp

lemma good_spec (n : ℕ) (seen : List Point) (p : Point) (w : List Bool) :
    good n seen p w = true ↔
      (w.scanl (step n 2) p).getLast? = some (0, 0) ∧
      (w.scanl (step n 2) p).dropLast.Nodup ∧
      ∀ q ∈ (w.scanl (step n 2) p).dropLast, q ∉ seen := by
  induction w generalizing seen p with
  | nil => simp [good]
  | cons b w ih =>
    simp only [good, List.scanl_cons]
    rw [List.dropLast_cons_of_ne_nil (scan_ne_nil n _ w)]
    rw [List.getLast?_cons_of_ne_nil (scan_ne_nil n _ w)]
    by_cases hp : p ∈ seen
    · simp [hp]
    · rw [if_neg hp, ih]
      simp only [List.nodup_cons]
      constructor
      · rintro ⟨hL, hN, hD⟩
        refine ⟨hL, ⟨?_, hN⟩, ?_⟩
        · intro h; exact hD p h (by simp)
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hp
          · intro h; exact hD q hq (List.mem_cons_of_mem p h)
      · rintro ⟨hL, ⟨hpn, hN⟩, hD⟩
        refine ⟨hL, hN, ?_⟩
        intro q hq h
        rcases List.mem_cons.mp h with he | hs
        · subst q; exact hpn hq
        · exact hD q (List.mem_cons_of_mem p hq) hs

lemma good_start (n : ℕ) (w : List Bool) :
    good n [] (0, 0) w = true ↔ w = [] ∨ IsLoop n 2 w := by
  rw [good_spec]
  simp only [List.not_mem_nil]
  by_cases hw : w = []
  · subst w; simp
  · simp [hw, IsLoop, path]

lemma total_origin (n m : ℕ) (seen : List Point) (h : (0, 0) ∈ seen) :
    total n m seen (0, 0) = 1 := by
  cases m <;> simp [total, h]

lemma total_visited (n m : ℕ) (seen : List Point) (p : Point)
    (hp : p ∈ seen) (hz : p ≠ (0, 0)) : total n m seen p = 0 := by
  cases m <;> simp [total, hp, hz]

def Covers (n : ℕ) (seen : List Point) : Prop :=
  ∀ x < n, (x, 0) ∈ seen ∨ (x, 1) ∈ seen

lemma covers_cons {n : ℕ} {seen : List Point} (h : Covers n seen) (p : Point) :
    Covers n (p :: seen) := by
  intro x hx
  rcases h x hx with h | h
  · exact Or.inl (List.mem_cons_of_mem _ h)
  · exact Or.inr (List.mem_cons_of_mem _ h)

lemma total_blocked (n m : ℕ) (seen : List Point) (x : ℕ)
    (hn : 0 < n) (hx : x < n) (hc : Covers n seen)
    (ho : (0, 1) ∈ seen) : total n m seen (x, 1) = 0 := by
  induction m generalizing seen x with
  | zero => simp [total]
  | succ m ih =>
    by_cases hp : (x, 1) ∈ seen
    · simp [total, hp]
    · have hz : x ≠ 0 := by intro h; subst x; exact hp ho
      have h0 : (x, 0) ∈ seen := (hc x hx).resolve_right hp
      have hR : step n 2 (x, 1) true = ((x + 1) % n, 1) := by simp [step]
      have hU : step n 2 (x, 1) false = (x, 0) := by simp [step]
      simp only [total, hp, if_false, hR, hU]
      rw [ih _ _ (Nat.mod_lt _ hn) (covers_cons hc _) (by simp [ho])]
      rw [total_visited n m _ (x, 0) (by simp [h0]) (by simp [hz])]
      simp

lemma total_wrap (n m : ℕ) (seen : List Point) (y : ℕ)
    (hn : 0 < n) (hy : y < 2) (hc : Covers n seen)
    (ho : (0, 0) ∈ seen) (hm : (0, 1) ∉ seen → 1 ≤ m) :
    total n m seen (0, y) =
      if y = 0 then 1 else if (0, 1) ∈ seen then 0 else 1 := by
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl
  · simp [total_origin n m seen ho]
  · by_cases hv : (0, 1) ∈ seen
    · simp [total_visited n m seen (0, 1) hv (by decide), hv]
    · obtain ⟨t, rfl⟩ : ∃ t, m = t + 1 := by
        refine ⟨m - 1, ?_⟩
        have := hm hv
        omega
      have hR : step n 2 (0, 1) true = (1 % n, 1) := by simp [step]
      have hU : step n 2 (0, 1) false = (0, 0) := by simp [step]
      simp only [total, hv, if_false, hR, hU]
      rw [total_blocked n t _ (1 % n) hn (Nat.mod_lt _ hn)
        (covers_cons hc _) (by simp)]
      rw [total_origin n t _ (by simp [ho])]
      simp

def Past (x : ℕ) (seen : List Point) : Prop :=
  (∀ p ∈ seen, p.1 < x) ∧
  ∀ j < x, (j, 0) ∈ seen ∨ (j, 1) ∈ seen

lemma past_not_mem {x y : ℕ} {seen : List Point} (h : Past x seen) :
    (x, y) ∉ seen := by
  intro hp
  have := h.1 (x, y) hp
  omega

lemma past_succ {x y : ℕ} {seen : List Point} (h : Past x seen) (hy : y < 2) :
    Past (x + 1) ((x, y) :: seen) := by
  constructor
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · simp
    · have := h.1 p hp; omega
  · intro j hj
    by_cases he : j = x
    · subst j
      rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> simp
    · rcases h.2 j (by omega) with h0 | h1
      · exact Or.inl (by simp [h0])
      · exact Or.inr (by simp [h1])

lemma past_cons {x : ℕ} {seen : List Point} (h : Past x seen) (p : Point)
    (hp : p.1 < x) : Past x (p :: seen) := by
  constructor
  · intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hp
    · exact h.1 q hq
  · intro j hj
    rcases h.2 j hj with h0 | h1
    · exact Or.inl (by simp [h0])
    · exact Or.inr (by simp [h1])

lemma step_up (n x y : ℕ) (hy : y < 2) :
    step n 2 (x, y) false = (x, 1 - y) := by
  rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;> simp [step]

lemma total_fresh (n m : ℕ) (seen : List Point) (p : Point)
    (hp : p ∉ seen) (hz : p ≠ (0, 0)) :
    total n (m + 1) seen p =
      total n m (p :: seen) (step n 2 p true) +
      total n m (p :: seen) (step n 2 p false) := by
  simp only [total, hp, hz, if_false, zero_add]

lemma total_column_expand (n m x y : ℕ) (seen : List Point)
    (hx : 0 < x) (hy : y < 2) (hp : Past x seen) :
    total n (m + 2) seen (x, y) =
      total n (m + 1) ((x, y) :: seen) ((x + 1) % n, y) +
      total n m ((x, 1 - y) :: (x, y) :: seen) ((x + 1) % n, 1 - y) := by
  have hf : 1 - y < 2 := by omega
  have hne : 1 - y ≠ y := by omega
  have hz : (x, y) ≠ (0, 0) := by simp [Nat.ne_of_gt hx]
  have hzf : (x, 1 - y) ≠ (0, 0) := by simp [Nat.ne_of_gt hx]
  have hfresh : (x, 1 - y) ∉ (x, y) :: seen := by
    simp [hne, past_not_mem hp]
  rw [show m + 2 = (m + 1) + 1 by omega,
    total_fresh n (m + 1) seen (x, y) (past_not_mem hp) hz]
  have hR : step n 2 (x, y) true = ((x + 1) % n, y) := by simp [step]
  rw [hR, step_up n x y hy]
  rw [total_fresh n m _ (x, 1 - y) hfresh hzf]
  have hRf : step n 2 (x, 1 - y) true = ((x + 1) % n, 1 - y) := by simp [step]
  rw [hRf, step_up n x (1 - y) hf]
  have hback : 1 - (1 - y) = y := by omega
  rw [hback, total_visited n m _ (x, y) (by simp) hz]
  simp

lemma total_column (d : ℕ) : ∀ (n x m y : ℕ) (seen : List Point),
    n = x + d + 1 → 0 < x → y < 2 → Past x seen →
    (0, 0) ∈ seen →
    2 * d + 2 + (if (0, 1) ∈ seen then 0 else 1) ≤ m →
    total n m seen (x, y) =
      if (0, 1) ∈ seen then 2 ^ d else 2 ^ (d + 1) := by
  induction d with
  | zero =>
    intro n x m y seen hn hx hy hp ho hm
    have hnpos : 0 < n := by omega
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := by exact ⟨m - 2, by omega⟩
    rw [total_column_expand n t x y seen hx hy hp]
    have hnx : x + 1 = n := by omega
    rw [hnx, Nat.mod_self]
    have hc1 : Covers n ((x, y) :: seen) := by
      simpa only [Covers, hnx] using (past_succ hp hy).2
    have hp2 : Past (x + 1) ((x, 1 - y) :: (x, y) :: seen) :=
      past_cons (past_succ hp hy) _ (by simp)
    have hc2 : Covers n ((x, 1 - y) :: (x, y) :: seen) := by
      simpa only [Covers, hnx] using hp2.2
    have he1 : (0, 1) ∈ ((x, y) :: seen) ↔ (0, 1) ∈ seen := by
      simp [(Nat.ne_of_gt hx).symm]
    have he2 : (0, 1) ∈ ((x, 1 - y) :: (x, y) :: seen) ↔ (0, 1) ∈ seen := by
      simp [(Nat.ne_of_gt hx).symm]
    rw [total_wrap n (t + 1) _ y hnpos hy hc1 (by simp [ho]) (by omega)]
    rw [total_wrap n t _ (1 - y) hnpos (by omega) hc2 (by simp [ho])
      (by intro h; rw [he2] at h; simp only [h, if_false] at hm; omega)]
    simp only [he1, he2]
    rcases (show y = 0 ∨ y = 1 by omega) with rfl | rfl <;>
      by_cases hv : (0, 1) ∈ seen <;> simp [hv]
  | succ d ih =>
    intro n x m y seen hn hx hy hp ho hm
    obtain ⟨t, rfl⟩ : ∃ t, m = t + 2 := by exact ⟨m - 2, by omega⟩
    rw [total_column_expand n t x y seen hx hy hp]
    have hxn : x + 1 < n := by omega
    rw [Nat.mod_eq_of_lt hxn]
    have he1 : (0, 1) ∈ ((x, y) :: seen) ↔ (0, 1) ∈ seen := by
      simp [(Nat.ne_of_gt hx).symm]
    have he2 : (0, 1) ∈ ((x, 1 - y) :: (x, y) :: seen) ↔ (0, 1) ∈ seen := by
      simp [(Nat.ne_of_gt hx).symm]
    rw [ih n (x + 1) (t + 1) y _ (by omega) (by omega) hy
      (past_succ hp hy) (by simp [ho]) (by simp only [he1]; omega)]
    rw [ih n (x + 1) t (1 - y) _ (by omega) (by omega) (by omega)
      (past_cons (past_succ hp hy) _ (by simp)) (by simp [ho])
      (by simp only [he2]; omega)]
    simp only [he1, he2]
    by_cases hv : (0, 1) ∈ seen <;> simp [hv, pow_succ] <;> omega

lemma loop_count (n m : ℕ) :
    total n m [] (0, 0) = (upto m).countP (fun w => decide (IsLoop n 2 w)) + 1 := by
  rw [total_count]
  cases m with
  | zero => simp [upto_zero, good, IsLoop]
  | succ m =>
    rw [upto_succ, List.countP_cons, List.countP_cons, count_branches, count_branches]
    have ht : (fun w => good n [] (0, 0) (true :: w)) =
        (fun w => decide (IsLoop n 2 (true :: w))) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp [good_start]
    have hf : (fun w => good n [] (0, 0) (false :: w)) =
        (fun w => decide (IsLoop n 2 (false :: w))) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp [good_start]
    rw [ht, hf]
    simp [good, IsLoop]

lemma total_start (d : ℕ) : total (d + 2) (2 * (d + 2)) [] (0, 0) =
    2 ^ (d + 1) + 2 ^ d + 2 := by
  have hmod : 1 % (d + 2) = 1 := Nat.mod_eq_of_lt (by omega)
  have he : total (d + 2) (2 * (d + 2)) [] (0, 0) =
      1 + (total (d + 2) (2 * d + 3) [(0, 0)] (1, 0) +
        total (d + 2) (2 * d + 3) [(0, 0)] (0, 1)) := by
    rw [show 2 * (d + 2) = (2 * d + 3) + 1 by omega, total]
    simp [step, hmod]
  rw [he]
  have hp : Past 1 [(0, 0)] := by
    constructor
    · simp
    · intro j hj
      have : j = 0 := by omega
      subst j; simp
  rw [total_column d (d + 2) 1 (2 * d + 3) 0 [(0, 0)] (by omega) (by omega)
    (by omega) hp (by simp) (by simp)]
  have hU : total (d + 2) (2 * d + 3) [(0, 0)] (0, 1) =
      total (d + 2) (2 * d + 2) [(0, 1), (0, 0)] (1, 1) + 1 := by
    rw [show 2 * d + 3 = (2 * d + 2) + 1 by omega,
      total_fresh (d + 2) (2 * d + 2) [(0, 0)] (0, 1) (by decide) (by decide)]
    have hr : step (d + 2) 2 (0, 1) true = (1, 1) := by simp [step, hmod]
    have hu : step (d + 2) 2 (0, 1) false = (0, 0) := by simp [step]
    rw [hr, hu, total_origin (d + 2) (2 * d + 2) _ (by simp)]
  rw [hU]
  have hp2 : Past 1 [(0, 1), (0, 0)] := past_cons hp (0, 1) (by simp)
  rw [total_column d (d + 2) 1 (2 * d + 2) 1 [(0, 1), (0, 0)]
    (by omega) (by omega) (by omega) hp2 (by simp) (by simp)]
  simp
  omega

theorem result : ∀ n : ℕ, 2 ≤ n → T n 2 = a181565 (n - 2) := by
  intro n hn
  obtain ⟨d, rfl⟩ : ∃ d, n = d + 2 := by exact ⟨n - 2, by omega⟩
  have hc := loop_count (d + 2) (2 * (d + 2))
  rw [total_start] at hc
  have hT : T (d + 2) 2 = (upto (2 * (d + 2))).countP
      (fun w => decide (IsLoop (d + 2) 2 w)) := by
    simp only [T, upto, Nat.mul_comm]
  rw [← hT] at hc
  simp only [a181565, Nat.add_sub_cancel, pow_succ] at hc ⊢
  omega

end TorusCount


theorem OMA.solution : type_of% @OMA.S_oeis_a324604.main := by
  exact TorusCount.result
