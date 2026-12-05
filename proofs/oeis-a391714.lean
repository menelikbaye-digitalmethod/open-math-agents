import OMAStatements.S_oeis_a391714

/-!
For the rational enumeration of Adler, Keane, and Smorodinsky
(J. Number Theory 13 (1981), 95–105), let $D(M)$ be the number of digits through
denominator $M$. The Euclidean recurrence gives
$D(M) = (6\log 2/\pi^2) M^2\log M + O(M^2)$.
Multiplying continuants across rational blocks gives
$\log a(D(M)) = \tfrac12 M^2\log M + O(M^2)$.
Monotonicity then gives the limit between consecutive block endpoints.
-/

open Filter Finset Topology
open scoped BigOperators

namespace OMA
namespace A391714

open S_oeis_a391714

private def row (m : ℕ) : List ℕ :=
  (List.range' 1 (m - 1)).flatMap fun k => cfList k m

private def digits (M : ℕ) : List ℕ :=
  (List.range (M + 1)).flatMap row

private def count (M : ℕ) : ℕ := (digits M).length

private theorem digits_succ (M : ℕ) : digits (M + 1) = digits M ++ row (M + 1) := by
  simp [digits, List.range_succ (n := M + 1), List.flatMap_append]

private theorem prefix_eq (N : ℕ) : prefixList N = digits (N + 1) := rfl

private theorem cfList_zero (m : ℕ) : cfList 0 m = [] := by rw [cfList, dif_pos rfl]

private theorem cfList_cons {k m : ℕ} (hk : k ≠ 0) :
    cfList k m = (m / k) :: cfList (m % k) k := by
  rw [cfList, dif_neg hk]

private theorem cfList_pos {k m : ℕ} (h : k ≤ m) :
    ∀ d ∈ cfList k m, 0 < d := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simp [cfList]
    rw [cfList_cons hk]
    intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · exact Nat.div_pos h (Nat.pos_of_ne_zero hk)
    · have hlt := Nat.mod_lt m (Nat.pos_of_ne_zero hk)
      exact ih _ hlt hlt.le d hd

private theorem digits_pos {M d : ℕ} (hd : d ∈ digits M) : 0 < d := by
  obtain ⟨m, _, hm⟩ := List.mem_flatMap.mp hd
  obtain ⟨k, hk, hkd⟩ := List.mem_flatMap.mp hm
  simp only [List.mem_range'] at hk
  exact cfList_pos (by omega) d hkd

private theorem row_nonempty {m : ℕ} (hm : 2 ≤ m) : 0 < (row m).length := by
  have hh : m ∈ row m := by
    refine List.mem_flatMap.mpr ⟨1, ?_, ?_⟩
    · simp [List.mem_range']
      omega
    · rw [cfList_cons (by decide : (1 : ℕ) ≠ 0)]
      simp
  exact List.length_pos_of_mem hh

private theorem count_succ (M : ℕ) :
    count (M + 1) = count M + (row (M + 1)).length := by
  simp [count, digits_succ]

private theorem count_monotone : Monotone count :=
  monotone_nat_of_le_succ fun M => by rw [count_succ]; omega

private theorem count_lower (M : ℕ) : M - 1 ≤ count M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [count_succ]
    cases M with
    | zero => simp
    | succ M =>
      have := row_nonempty (m := M + 1 + 1) (by omega)
      omega

private theorem digits_prefix {M K : ℕ} (h : M ≤ K) : ∃ t, digits K = digits M ++ t := by
  induction K, h using Nat.le_induction with
  | base => exact ⟨[], by simp⟩
  | succ K _ ih =>
    obtain ⟨t, ht⟩ := ih
    exact ⟨t ++ row (K + 1), by rw [digits_succ, ht, List.append_assoc]⟩

private theorem digits_getD {M K i : ℕ} (hM : i < count M) (hK : i < count K) :
    (digits M).getD i 0 = (digits K).getD i 0 := by
  rcases le_total M K with h | h
  · obtain ⟨t, ht⟩ := digits_prefix h
    rw [ht, List.getD_append _ _ _ _ hM]
  · obtain ⟨t, ht⟩ := digits_prefix h
    rw [ht, List.getD_append _ _ _ _ hK]

private theorem digit_eq_c {M i : ℕ} (hi : i < count M) :
    (digits M).getD i 0 = c (i + 1) := by
  rw [c, prefix_eq, Nat.add_sub_cancel]
  exact digits_getD hi (by have := count_lower (i + 1 + 1); omega)

private theorem c_pos (n : ℕ) : 0 < c (n + 1) := by
  have h : n < count (n + 2) := by have := count_lower (n + 2); omega
  rw [← digit_eq_c h, List.getD_eq_getElem _ _ (by exact h)]
  exact digits_pos (List.getElem_mem _)

private def step (d : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  (d * p.1 + p.2, p.1)

private def continuant (l : List ℕ) : ℕ × ℕ :=
  l.foldr step (1, 0)

private theorem continuant_eval (l : List ℕ) (p : ℕ × ℕ) :
    (l.foldl (fun p d => step d p) p).1 =
      p.1 * (continuant l).1 + p.2 * (continuant l).2 := by
  induction l generalizing p with
  | nil => simp [continuant]
  | cons d l ih =>
    rw [List.foldl_cons, ih]
    simp only [continuant, List.foldr_cons, step]
    ring

private theorem continuant_order (l : List ℕ) (h : ∀ d ∈ l, 0 < d) :
    0 < (continuant l).1 ∧ (continuant l).2 ≤ (continuant l).1 := by
  induction l with
  | nil => decide
  | cons d l ih =>
    obtain ⟨hp, hle⟩ := ih fun e he => h e (List.mem_cons_of_mem _ he)
    have hd := h d (by simp)
    have hm : (continuant l).1 ≤ d * (continuant l).1 := by
      exact Nat.le_mul_of_pos_left _ hd
    simp only [continuant, List.foldr_cons, step] at *
    omega

private theorem cfList_result (k m : ℕ) (hm : 0 < m) :
    (m, k) = ((m.gcd k) * (continuant (cfList k m)).1,
              (m.gcd k) * (continuant (cfList k m)).2) := by
  induction k using Nat.strong_induction_on generalizing m with
  | h k ih =>
    by_cases hk : k = 0
    · subst k
      simp [cfList, continuant]
    have hk' : 0 < k := Nat.pos_of_ne_zero hk
    have H := ih (m % k) (Nat.mod_lt _ hk') k hk'
    have h₁ := congrArg Prod.fst H
    have h₂ := congrArg Prod.snd H
    dsimp only at h₁ h₂
    have hg : m.gcd k = k.gcd (m % k) := by
      rw [Nat.gcd_comm m k, Nat.gcd_rec, Nat.gcd_comm (m % k) k]
    rw [cfList_cons hk, continuant, List.foldr_cons, step, hg, Prod.mk.injEq]
    constructor
    · calc m = k * (m / k) + m % k := (Nat.div_add_mod _ _).symm
        _ = (k.gcd (m % k) * (continuant (cfList (m % k) k)).1) * (m / k) +
              k.gcd (m % k) * (continuant (cfList (m % k) k)).2 :=
          congrArg₂ (· + ·) (congrArg (· * (m / k)) h₁) h₂
        _ = _ := by simp only [continuant]; ring
    · exact h₁

private theorem cfList_continuant (k m : ℕ) (hm : 0 < m) :
    (continuant (cfList k m)).1 = m / (m.gcd k) := by
  have h := congrArg Prod.fst (cfList_result k m hm)
  simp only at h
  calc
    _ = (m.gcd k * (continuant (cfList k m)).1) / m.gcd k :=
      (Nat.mul_div_cancel_left _ (Nat.gcd_pos_of_pos_left _ hm)).symm
    _ = _ := congrArg (· / m.gcd k) h.symm

private theorem step_order {d : ℕ} (hd : 0 < d) {p : ℕ × ℕ} (_hp : p.2 ≤ p.1) :
    p.1 ≤ (step d p).1 ∧ (step d p).2 ≤ (step d p).1 := by
  have := Nat.le_mul_of_pos_left p.1 hd
  exact ⟨by simp only [step]; omega, by simp only [step]; omega⟩

private theorem hp_succ (n : ℕ) : hp (n + 1) = step (c (n + 1)) (hp n) := rfl

private theorem hp_order (n : ℕ) : (hp (n + 1)).2 ≤ (hp (n + 1)).1 := by
  induction n with
  | zero => simp [hp]
  | succ n ih => exact (step_order (c_pos (n + 1)) ih).2

private theorem a_monotone : Monotone a := by
  apply monotone_nat_of_le_succ
  intro n
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact (step_order (c_pos (n + 1)) (hp_order n)).1

private theorem a_pos {n : ℕ} (hn : 0 < n) : 0 < a n :=
  lt_of_lt_of_le (by simp [a, hp] : 0 < a 1) (a_monotone hn)

private theorem fold_digits_take (M n : ℕ) (hn : n ≤ count M) :
    ((digits M).take n).foldl (fun p d => step d p) (0, 1) = hp n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < (digits M).length := hn
    rw [List.take_succ_eq_append_getElem hlt, List.foldl_append, ih (by omega), hp_succ]
    rw [← digit_eq_c hlt, List.getD_eq_getElem _ _ hlt]
    rfl

private theorem fold_digits (M : ℕ) :
    (digits M).foldl (fun p d => step d p) (0, 1) = hp (count M) := by
  simpa [count, List.take_length] using fold_digits_take M (count M) le_rfl

private def foldWord (l : List ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  l.foldl (fun p d => step d p) p

private theorem foldWord_order (l : List ℕ) (p : ℕ × ℕ)
    (hp : 0 < p.1 ∧ p.2 ≤ p.1) (hl : ∀ d ∈ l, 0 < d) :
    0 < (foldWord l p).1 ∧ (foldWord l p).2 ≤ (foldWord l p).1 := by
  induction l generalizing p with
  | nil => exact hp
  | cons d l ih =>
    have H := step_order (hl d (by simp)) hp.2
    exact ih _ ⟨hp.1.trans_le H.1, H.2⟩ (fun e he => hl e (List.mem_cons_of_mem _ he))

private noncomputable def logDen (m k : ℕ) : ℝ :=
  Real.log (↑(m / (m.gcd k)) : ℝ)

private theorem block_log {m k : ℕ} (hm : 0 < m) (hkm : k ≤ m)
    (p : ℕ × ℕ) (hp : 0 < p.1 ∧ p.2 ≤ p.1) :
    let A := Real.log (↑p.1 : ℝ) + logDen m k
    A ≤ Real.log (↑(foldWord (cfList k m) p).1 : ℝ) ∧
      Real.log (↑(foldWord (cfList k m) p).1 : ℝ) ≤ A + Real.log 2 := by
  dsimp only
  let q := continuant (cfList k m)
  have hq := continuant_order (cfList k m) (cfList_pos hkm)
  have hpos : 0 < p.1 * q.1 := Nat.mul_pos hp.1 hq.1
  have heval : (foldWord (cfList k m) p).1 = p.1 * q.1 + p.2 * q.2 :=
    continuant_eval _ _
  have hle : p.2 * q.2 ≤ p.1 * q.1 := Nat.mul_le_mul hp.2 hq.2
  have lo : p.1 * q.1 ≤ (foldWord (cfList k m) p).1 := by omega
  have hi : (foldWord (cfList k m) p).1 ≤ p.1 * q.1 * 2 := by omega
  have lo' := Real.log_le_log (by exact_mod_cast hpos) (show
    (↑(p.1 * q.1) : ℝ) ≤ (↑(foldWord (cfList k m) p).1 : ℝ) by exact_mod_cast lo)
  have hi' := Real.log_le_log (by exact_mod_cast hpos.trans_le lo) (show
    (↑(foldWord (cfList k m) p).1 : ℝ) ≤ (↑(p.1 * q.1 * 2) : ℝ) by exact_mod_cast hi)
  have hp0 : (↑p.1 : ℝ) ≠ 0 := by exact_mod_cast hp.1.ne'
  have hq0 : (↑q.1 : ℝ) ≠ 0 := by exact_mod_cast hq.1.ne'
  push_cast at lo' hi'
  rw [Real.log_mul hp0 hq0] at lo'
  rw [Real.log_mul (mul_ne_zero hp0 hq0) (by norm_num), Real.log_mul hp0 hq0] at hi'
  have hden : Real.log (↑q.1 : ℝ) = logDen m k := by
    simp [q, logDen, cfList_continuant _ _ hm]
  simpa only [hden] using And.intro lo' hi'

private theorem blocks_log {m : ℕ} (ks : List ℕ) (hks : ∀ k ∈ ks, k ≤ m) (hm : 0 < m)
    (p : ℕ × ℕ) (hp : 0 < p.1 ∧ p.2 ≤ p.1) :
    let A := Real.log (↑p.1 : ℝ) + (ks.map (logDen m)).sum
    let B := Real.log (↑(foldWord (ks.flatMap fun k => cfList k m) p).1 : ℝ)
    A ≤ B ∧ B ≤ A + (ks.length : ℝ) * Real.log 2 := by
  induction ks generalizing p with
  | nil => simp [foldWord]
  | cons k ks ih =>
    have hk := hks k (by simp)
    have hks' : ∀ j ∈ ks, j ≤ m := fun j hj => hks j (List.mem_cons_of_mem _ hj)
    have h₁ := block_log hm hk p hp
    have h₂ := ih hks' _ (foldWord_order _ p hp (cfList_pos hk))
    dsimp only at h₁ h₂
    dsimp only
    simp only [List.flatMap_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul]
    rw [show ∀ l l' : List ℕ, foldWord (l ++ l') p = foldWord l' (foldWord l p) from
      fun l l' => List.foldl_append]
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem list_sum_finset {T : Type*} [AddCommMonoid T] {l : List ℕ}
    (hl : l.Nodup) (f : ℕ → T) :
    (l.map f).sum = ∑ n ∈ l.toFinset, f n := by
  induction l with
  | nil => simp
  | cons n l ih =>
    have hn := List.nodup_cons.mp hl
    have hn' : n ∉ l.toFinset := by simpa using hn.1
    simp [Finset.sum_insert hn', ih hn.2]

private theorem range'_toFinset (m : ℕ) : (List.range' 1 (m - 1)).toFinset = Ico 1 m := by
  ext k
  simp only [List.mem_toFinset, List.mem_range'_1, mem_Ico]
  omega

private noncomputable def rowLog (m : ℕ) : ℝ := ∑ k ∈ Ico 1 m, logDen m k

private noncomputable def totalLog (M : ℕ) : ℝ := ∑ m ∈ range (M + 1), rowLog m

private theorem row_log {M : ℕ} (hM : 2 ≤ M) :
    Real.log (↑(a (count M)) : ℝ) + rowLog (M + 1) ≤
      Real.log (↑(a (count (M + 1))) : ℝ) ∧
    Real.log (↑(a (count (M + 1))) : ℝ) ≤
      Real.log (↑(a (count M)) : ℝ) + rowLog (M + 1) + (M : ℝ) * Real.log 2 := by
  have hc : 0 < count M := by have := count_lower M; omega
  obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hc.ne'
  have horder : (hp (count M)).2 ≤ (hp (count M)).1 := hj ▸ hp_order j
  have H := blocks_log (List.range' 1 (M + 1 - 1))
    (by intro k hk; simp only [List.mem_range'] at hk; omega)
    (by omega : 0 < M + 1) (hp (count M)) ⟨a_pos hc, horder⟩
  dsimp only at H
  rw [list_sum_finset (l := List.range' 1 (M + 1 - 1)) (List.nodup_range'), range'_toFinset, List.length_range',
    Nat.add_sub_cancel] at H
  have hfold : foldWord (row (M + 1)) (hp (count M)) = hp (count (M + 1)) := by
    rw [← fold_digits M, ← fold_digits (M + 1), digits_succ]
    exact List.foldl_append.symm
  change _ ≤ Real.log (↑(foldWord (row (M + 1)) (hp (count M))).1 : ℝ) ∧
    Real.log (↑(foldWord (row (M + 1)) (hp (count M))).1 : ℝ) ≤ _ at H
  rw [hfold] at H
  exact H

private theorem total_log_bounds {M : ℕ} (hM : 2 ≤ M) :
    totalLog M - Real.log 2 ≤ Real.log (↑(a (count M)) : ℝ) ∧
    Real.log (↑(a (count M)) : ℝ) ≤ totalLog M + (M : ℝ)^2 * Real.log 2 := by
  induction M, hM using Nat.le_induction with
  | base =>
    have heq : a (count 2) = 1 := by
      have hc : count 2 = 1 := by
        have hcf : cfList 1 2 = [2] := by
          rw [cfList_cons (by decide : (1 : ℕ) ≠ 0)]
          have hzero : cfList 0 1 = [] := by rw [cfList, dif_pos rfl]
          exact congrArg (2 :: ·) hzero
        have h01 : digits 1 = [] := by rfl
        have h2 : row 2 = [2] := by
          change cfList 1 2 ++ [] = [2]
          simp [hcf]
        rw [count, digits_succ 1, h01, h2]
        rfl
      rw [hc]
      simp [a, hp]
    have heq' : totalLog 2 = Real.log 2 := by
      norm_num [totalLog, rowLog, sum_range_succ, logDen]
    rw [heq, heq']
    simp only [Nat.cast_one, Real.log_one, sub_self, le_refl, true_and]
    positivity
  | succ M hM ih =>
    have H := row_log hM
    rw [totalLog, sum_range_succ, ← totalLog]
    have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have hsq : (M : ℝ)^2 + (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ)^2 := by
      push_cast
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hsq hlog
    constructor <;> linarith [ih.1, ih.2, H.1, H.2]

private def triangle (M : ℕ) : Finset (ℕ × ℕ) :=
  ((range (M + 1)) ×ˢ (range (M + 1))).filter fun p => 0 < p.2 ∧ p.2 < p.1

private theorem mem_triangle {M : ℕ} {p : ℕ × ℕ} :
    p ∈ triangle M ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ M := by
  simp only [triangle, mem_filter, mem_product, mem_range]
  omega

private theorem sum_triangle {T : Type*} [AddCommMonoid T] (M : ℕ) (f : ℕ × ℕ → T) :
    ∑ p ∈ triangle M, f p = ∑ m ∈ range (M + 1), ∑ k ∈ Ico 1 m, f (m, k) := by
  rw [triangle, sum_filter, sum_product]
  apply sum_congr rfl
  intro m hm
  rw [← sum_filter]
  congr 1
  ext k
  simp only [mem_filter, mem_range, mem_Ico] at *
  omega

private theorem row_length (m : ℕ) :
    (row m).length = ∑ k ∈ Ico 1 m, (cfList k m).length := by
  rw [row, List.length_flatMap, list_sum_finset List.nodup_range', range'_toFinset]

private theorem count_eq_sum (M : ℕ) :
    count M = ∑ p ∈ triangle M, (cfList p.2 p.1).length := by
  rw [sum_triangle, count, digits, List.length_flatMap, list_sum_finset List.nodup_range,
    List.toFinset_range]
  exact sum_congr rfl fun m _ => row_length m

private def lattice (M : ℕ) (p : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  (triangle M).filter fun z => p.1 * z.1 + p.2 * z.2 ≤ M

private theorem mem_lattice {M : ℕ} {p z : ℕ × ℕ} (hp : 0 < p.1) :
    z ∈ lattice M p ↔ 0 < z.2 ∧ z.2 < z.1 ∧ p.1 * z.1 + p.2 * z.2 ≤ M := by
  rw [lattice, mem_filter, mem_triangle]
  have := Nat.le_mul_of_pos_left z.1 hp
  omega

private def score (M : ℕ) (p : ℕ × ℕ) : ℕ :=
  ∑ z ∈ lattice M p, (cfList z.2 z.1).length

private theorem score_eq_zero {M : ℕ} {p : ℕ × ℕ} (h : M < p.1) : score M p = 0 := by
  apply sum_eq_zero
  intro z hz
  obtain ⟨hv, hvu, hle⟩ := (mem_lattice (by omega)).mp hz
  have := Nat.le_mul_of_pos_right p.1 (by omega : 0 < z.1)
  omega

/-- Extracting the next quotient $d$ sends the coefficient pair $(q,r)$ to
$(dq+r,q)$ and the Euclidean state $(u,v)$ to $(v,u\bmod v)$. -/
private theorem score_split (M : ℕ) (p : ℕ × ℕ) (hp : 0 < p.1) :
    score M p = (lattice M p).card + ∑ d ∈ Icc 1 M, score M (step d p) := by
  unfold score
  have hfirst : ∑ z ∈ lattice M p, (cfList z.2 z.1).length =
      (lattice M p).card +
        ∑ z ∈ (lattice M p).filter (fun z => 0 < z.1 % z.2),
          (cfList (z.1 % z.2) z.2).length := by
    rw [sum_filter]
    trans ∑ z ∈ lattice M p, (1 + if 0 < z.1 % z.2 then
      (cfList (z.1 % z.2) z.2).length else 0)
    · apply sum_congr rfl
      intro z hz
      have hv := ((mem_lattice hp).mp hz).1
      rw [cfList_cons hv.ne', List.length_cons, Nat.add_comm]
      split
      · rfl
      · rw [show z.1 % z.2 = 0 by omega, cfList_zero]
        rfl
    · simp [sum_add_distrib]
  rw [hfirst, sum_sigma']
  congr 1
  let forward (z : ℕ × ℕ) : Sigma (fun _ : ℕ => ℕ × ℕ) :=
    ⟨z.1 / z.2, (z.2, z.1 % z.2)⟩
  let backward (w : Sigma (fun _ : ℕ => ℕ × ℕ)) : ℕ × ℕ :=
    (w.snd.1 * w.fst + w.snd.2, w.snd.1)
  refine sum_bij' (fun z _ => forward z) (fun w _ => backward w) ?_ ?_ ?_ ?_ ?_
  · intro z hz
    obtain ⟨hz, hmod⟩ := mem_filter.mp hz
    obtain ⟨hv, hvu, hle⟩ := (mem_lattice hp).mp hz
    have hd : 0 < z.1 / z.2 := Nat.div_pos hvu.le hv
    have hdu := Nat.div_le_self z.1 z.2
    have hu := Nat.le_mul_of_pos_left z.1 hp
    have hp' : 0 < (step (z.1 / z.2) p).1 := by
      exact Nat.add_pos_left (Nat.mul_pos hd hp) _
    refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hd, by dsimp [forward]; omega⟩, (mem_lattice hp').mpr
      ⟨hmod, Nat.mod_lt _ hv, ?_⟩⟩
    change (z.1 / z.2 * p.1 + p.2) * z.2 + p.1 * (z.1 % z.2) ≤ M
    calc _ = p.1 * (z.2 * (z.1 / z.2) + z.1 % z.2) + p.2 * z.2 := by ring
      _ = p.1 * z.1 + p.2 * z.2 := by rw [Nat.div_add_mod]
      _ ≤ M := hle
  · intro w hw
    obtain ⟨hd, hz⟩ := mem_sigma.mp hw
    have hd' : 0 < w.fst := (mem_Icc.mp hd).1
    have hp' : 0 < (step w.fst p).1 := Nat.add_pos_left (Nat.mul_pos hd' hp) _
    obtain ⟨hv, hvu, hle⟩ := (mem_lattice hp').mp hz
    have hm := Nat.le_mul_of_pos_right w.snd.1 hd'
    refine mem_filter.mpr ⟨(mem_lattice hp).mpr ⟨by dsimp [backward]; omega, by dsimp [backward]; omega, ?_⟩, ?_⟩
    · change p.1 * (w.snd.1 * w.fst + w.snd.2) + p.2 * w.snd.1 ≤ M
      calc _ = (step w.fst p).1 * w.snd.1 + (step w.fst p).2 * w.snd.2 := by
             simp only [step]; ring
        _ ≤ M := hle
    · simpa [backward, Nat.mul_add_mod, Nat.mod_eq_of_lt hvu] using hv
  · intro z _
    simp [backward, forward, Nat.div_add_mod]
  · intro w hw
    obtain ⟨hd, hz⟩ := mem_sigma.mp hw
    have hp' : 0 < (step w.fst p).1 := Nat.add_pos_left (Nat.mul_pos (mem_Icc.mp hd).1 hp) _
    obtain ⟨hv, hvu, _⟩ := (mem_lattice hp').mp hz
    simp [backward, forward, Nat.mul_add_div (by omega : 0 < w.snd.1), Nat.div_eq_of_lt hvu,
      Nat.mod_eq_of_lt hvu]
  · intros
    rfl

private def primitive (M : ℕ) : Finset (ℕ × ℕ) :=
  (triangle M).filter fun p => p.1.Coprime p.2

private theorem mem_primitive {M : ℕ} {p : ℕ × ℕ} :
    p ∈ primitive M ↔ 0 < p.2 ∧ p.2 < p.1 ∧ p.1 ≤ M ∧ p.1.Coprime p.2 := by
  simp only [primitive, mem_filter, mem_triangle, and_assoc]

private theorem score_children (M : ℕ) (p : ℕ × ℕ) :
    ∑ d ∈ Icc 1 M, score M (step d p) =
      ∑ d ∈ (Icc 1 M).filter (fun d => (step d p).1 ≤ M), score M (step d p) := by
  rw [sum_filter]
  apply sum_congr rfl
  intro d _
  split
  · rfl
  · exact score_eq_zero (by omega)

private theorem child_coprime (d : ℕ) (p : ℕ × ℕ) :
    (step d p).1.Coprime (step d p).2 ↔ p.1.Coprime p.2 := by
  simp only [step]
  rw [add_comm, Nat.coprime_add_mul_right_left, Nat.coprime_comm]

private theorem strict_children (M : ℕ) :
    (∑ p ∈ primitive M, ∑ d ∈ Icc 1 M, score M (step d p)) =
      ∑ q ∈ (primitive M).filter (fun q => 1 < q.2), score M q := by
  simp_rw [score_children]
  rw [sum_sigma']
  refine sum_bij' (fun w _ => step w.snd w.fst)
    (fun q _ => ⟨(q.2, q.1 % q.2), q.1 / q.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    obtain ⟨hp, hd⟩ := mem_sigma.mp hw
    obtain ⟨hpos, hlt, _, hcop⟩ := mem_primitive.mp hp
    obtain ⟨hd', hM⟩ := mem_filter.mp hd
    have H := Nat.le_mul_of_pos_left w.fst.1 (mem_Icc.mp hd').1
    refine mem_filter.mpr ⟨mem_primitive.mpr ⟨?_, ?_, hM, (child_coprime _ _).mpr hcop⟩, ?_⟩
    all_goals (dsimp [step]; omega)
  · intro q hq
    obtain ⟨hq', hqr⟩ := mem_filter.mp hq
    obtain ⟨hr, hlt, hM, hcop⟩ := mem_primitive.mp hq'
    have hrec : step (q.1 / q.2) (q.2, q.1 % q.2) = q := by
      exact Prod.ext (by simpa [step, mul_comm] using Nat.div_add_mod q.1 q.2) rfl
    have hc : q.2.Coprime (q.1 % q.2) := (child_coprime _ _).mp (hrec ▸ hcop)
    have hmod : 0 < q.1 % q.2 := by
      by_contra! h
      rw [show q.1 % q.2 = 0 by omega, Nat.coprime_zero_right] at hc
      omega
    refine mem_sigma.mpr ⟨mem_primitive.mpr ⟨hmod, Nat.mod_lt _ hr, hlt.le.trans hM, hc⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos hlt.le hr, (Nat.div_le_self _ _).trans hM⟩, ?_⟩⟩
    simpa only [hrec] using hM
  · intro w hw
    obtain ⟨hp, _⟩ := mem_sigma.mp hw
    obtain ⟨hr, hlt, _, _⟩ := mem_primitive.mp hp
    have hq : 0 < w.fst.1 := by omega
    simp [step, mul_comm w.snd w.fst.1, Nat.mul_add_div hq, Nat.div_eq_of_lt hlt,
      Nat.mod_eq_of_lt hlt]
  · intro q _
    exact Prod.ext (by simpa [step, mul_comm] using Nat.div_add_mod q.1 q.2) rfl
  · intros
    rfl

private theorem sum_lattice_strict (M : ℕ) :
    (∑ q ∈ (primitive M).filter (fun q => q.2 = 1), score M q) =
      ∑ q ∈ primitive M, (lattice M q).card := by
  have H : ∑ q ∈ primitive M, score M q =
      (∑ q ∈ primitive M, (lattice M q).card) +
        ∑ q ∈ (primitive M).filter (fun q => 1 < q.2), score M q := by
    rw [← strict_children, ← sum_add_distrib]
    apply sum_congr rfl
    intro q hq
    obtain ⟨hr, hlt, _, _⟩ := mem_primitive.mp hq
    exact score_split M q (by omega)
  have heq : (primitive M).filter (fun q => ¬1 < q.2) =
      (primitive M).filter (fun q => q.2 = 1) := by
    ext q
    simp only [mem_filter]
    constructor <;> rintro ⟨hq, h⟩ <;> refine ⟨hq, ?_⟩ <;>
      have := (mem_primitive.mp hq).1 <;> omega
  have hpart := sum_filter_add_sum_filter_not (primitive M) (fun q => 1 < q.2) (score M)
  rw [heq, H] at hpart
  omega

private theorem axis_children (M r : ℕ) (hr : r ≤ 1) :
    (∑ d ∈ (Icc 1 M).filter (fun d => 1 < d + r ∧ d + r ≤ M), score M (d + r, 1)) =
      ∑ q ∈ (primitive M).filter (fun q => q.2 = 1), score M q := by
  refine sum_bij' (fun d _ => (d + r, 1)) (fun q _ => q.1 - r) ?_ ?_ ?_ ?_ ?_
  · intro d hd
    obtain ⟨_, hlt, hle⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨mem_primitive.mpr ⟨Nat.zero_lt_one, hlt, hle, Nat.coprime_one_right _⟩, rfl⟩
  · intro q hq
    obtain ⟨hq', heq⟩ := mem_filter.mp hq
    obtain ⟨_, hlt, hle, _⟩ := mem_primitive.mp hq'
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, by omega⟩
  · intros
    omega
  · intro q hq
    obtain ⟨hq', heq⟩ := mem_filter.mp hq
    have hlt := (mem_primitive.mp hq').2.1
    exact Prod.ext (by dsimp; omega) heq.symm
  · intros
    rfl

/-- The coefficient pairs $(1,0)$ and $(1,1)$ each contribute once. Every
coprime pair $q>r>0$ contributes twice. -/
private theorem count_lattice {M : ℕ} (hM : 1 ≤ M) :
    count M = (lattice M (1, 0)).card + (lattice M (1, 1)).card +
      2 * ∑ q ∈ primitive M, (lattice M q).card := by
  have H₀ := score_split M (1, 0) Nat.zero_lt_one
  have H₁ := score_split M (1, 1) Nat.zero_lt_one
  have e₀ : (lattice M (1, 0)) = triangle M := by
    ext p
    have := mem_triangle (M := M) (p := p)
    simp only [mem_lattice (p := (1, 0)) Nat.zero_lt_one, one_mul, zero_mul, add_zero]
    exact this.symm
  have e₁ : ∑ d ∈ Icc 1 M, score M (step d (1, 1)) =
      ∑ q ∈ primitive M, (lattice M q).card := by
    rw [score_children]
    rw [← sum_lattice_strict, ← axis_children M 1 le_rfl]
    apply sum_congr
    · ext d
      simp only [step, mul_one, mem_filter, mem_Icc]
      omega
    · simp [step]
  have e₂ : ∑ d ∈ Icc 1 M, score M (step d (1, 0)) =
      score M (1, 1) + ∑ q ∈ primitive M, (lattice M q).card := by
    have hpart := sum_filter_add_sum_filter_not (Icc 1 M) (fun d => 1 < d)
      (fun d => score M (step d (1, 0)))
    have heq : (Icc 1 M).filter (fun d => ¬1 < d) = {1} := by
      ext d
      simp only [mem_filter, mem_Icc, mem_singleton]
      omega
    rw [heq, sum_singleton] at hpart
    rw [← hpart, ← sum_lattice_strict, ← axis_children M 0 (by decide)]
    suffices (∑ d ∈ Icc 1 M with 1 < d, score M (step d (1, 0))) =
      ∑ d ∈ Icc 1 M with 1 < d + 0 ∧ d + 0 ≤ M, score M (d + 0, 1) by
      rw [this, show step 1 (1, 0) = (1, 1) from rfl, add_comm]
    apply sum_congr
    · ext d
      simp only [mem_filter, mem_Icc, add_zero]
      omega
    · simp [step]
  rw [e₂] at H₀
  rw [e₁] at H₁
  rw [count_eq_sum, ← e₀]
  change score M (1, 0) = _
  omega

private theorem lattice_card (M q r : ℕ) (hq : 0 < q) :
    (lattice M (q, r)).card =
      ∑ v ∈ Icc 1 (M / (q + r)), (M - (q + r) * v) / q := by
  let B := q + r
  have hB : 0 < B := by dsimp [B]; omega
  change _ = ∑ v ∈ Icc 1 (M / B), (M - B * v) / q
  trans ((Icc 1 (M / B)).sigma fun v => Icc 1 ((M - B * v) / q)).card
  · let f (z : ℕ × ℕ) : Sigma (fun _ : ℕ => ℕ) := ⟨z.2, z.1 - z.2⟩
    let g (s : Sigma (fun _ : ℕ => ℕ)) : ℕ × ℕ := (s.snd + s.fst, s.fst)
    refine card_bij' (fun z _ => f z) (fun s _ => g s) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hv, hvu, hle⟩ := (mem_lattice (p := (q, r)) hq).mp hz
      change q * z.1 + r * z.2 ≤ M at hle
      have heq : q * (z.1 - z.2) + B * z.2 = q * z.1 + r * z.2 := by
        dsimp [B]
        rw [Nat.mul_sub_left_distrib, add_mul, tsub_add_eq_add_tsub (Nat.mul_le_mul_left q hvu.le)]
        omega
      have hBv : B * z.2 ≤ M := by omega
      refine mem_sigma.mpr ⟨mem_Icc.mpr ⟨hv, (Nat.le_div_iff_mul_le hB).mpr (by rwa [mul_comm])⟩,
        mem_Icc.mpr ⟨by dsimp [f]; omega, (Nat.le_div_iff_mul_le hq).mpr ?_⟩⟩
      change (z.1 - z.2) * q ≤ M - B * z.2
      rw [mul_comm (z.1 - z.2)]
      omega
    · intro w hw
      obtain ⟨hv, hx⟩ := mem_sigma.mp hw
      obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
      obtain ⟨hx₁, hx₂⟩ := mem_Icc.mp hx
      have h₁ := (Nat.le_div_iff_mul_le hB).mp hv₂
      have h₂ := (Nat.le_div_iff_mul_le hq).mp hx₂
      refine (mem_lattice (p := (q, r)) hq).mpr ⟨hv₁, by dsimp [g]; omega, ?_⟩
      change q * (w.snd + w.fst) + r * w.fst ≤ M
      calc _ = w.snd * q + w.fst * B := by dsimp [B]; ring
        _ ≤ M := by rw [mul_comm w.fst] at h₁ ⊢; omega
    · intro z hz
      obtain ⟨_, hlt, _⟩ := (mem_lattice (p := (q, r)) hq).mp hz
      exact Prod.ext (Nat.sub_add_cancel hlt.le) rfl
    · intro w _
      simp [f, g]
  · rw [card_sigma]
    simp

private theorem cast_div_bounds (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) / d - 1 ≤ (↑(m / d) : ℝ) ∧ (↑(m / d) : ℝ) ≤ (m : ℝ) / d := by
  have H := Nat.mod_lt m hd
  have hR : (↑(m % d) : ℝ) < d := by exact_mod_cast H
  have hR₀ : (0 : ℝ) ≤ (m % d : ℕ) := by positivity
  have hD : 0 < (d : ℝ) := by positivity
  have Heq : (d : ℝ) * (↑(m / d) : ℝ) + (↑(m % d) : ℝ) = m := by
    exact_mod_cast Nat.div_add_mod m d
  constructor
  · have H' : (m : ℝ) / d ≤ (↑(m / d) : ℝ) + 1 := (div_le_iff₀ hD).mpr (by linarith)
    linarith
  · exact Nat.cast_div_le

private theorem cast_sum_Icc (K : ℕ) :
    ∑ v ∈ Icc 1 K, (v : ℝ) = (K : ℝ) * ((K : ℝ) + 1) / 2 := by
  have h : ∑ v ∈ Icc 1 K, (v : ℝ) = ∑ v ∈ range (K + 1), (v : ℝ) := by
    apply sum_subset
    · intro v hv
      have := (mem_Icc.mp hv).2
      exact mem_range.mpr (by omega)
    · intro v hv hnot
      simp only [mem_range] at hv
      simp only [mem_Icc] at hnot
      have : v = 0 := by omega
      simp [this]
  rw [h]
  have H := congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two (K + 1))
  push_cast at H
  linarith

private noncomputable def area (M : ℕ) (p : ℕ × ℕ) : ℝ :=
  (M : ℝ)^2 / (2 * (p.1 : ℝ) * ((p.1 : ℝ) + p.2))

/-- With $u=x+v$, the lattice region is $qx+(q+r)v\le M$ for positive
integers $x,v$. Its area approximates its count with error at most $2M/q$. -/
private theorem lattice_bounds (M q r : ℕ) (hq : 0 < q) :
    area M (q, r) - 2 * (M : ℝ) / q ≤ (↑(lattice M (q, r)).card : ℝ) ∧
      (↑(lattice M (q, r)).card : ℝ) ≤ area M (q, r) := by
  let B := q + r
  let K := M / B
  have hB : 0 < B := by dsimp [B]; omega
  have hqR : (0 : ℝ) < q := by positivity
  have hBR : (0 : ℝ) < B := by positivity
  have hK : 0 ≤ (K : ℝ) := by positivity
  let R : ℝ := (M : ℝ) - (B : ℝ) * (K : ℝ)
  have hBK : B * K ≤ M := Nat.mul_div_le M B
  have hBRK : (B : ℝ) * (K : ℝ) ≤ M := by exact_mod_cast hBK
  have hR : 0 ≤ R := sub_nonneg.mpr hBRK
  have hRB : R ≤ (B : ℝ) := by
    have H := (cast_div_bounds M B hB).1
    have H' : (M : ℝ) ≤ ((K : ℝ) + 1) * (B : ℝ) :=
      (div_le_iff₀ hBR).mp (by dsimp [K]; linarith)
    dsimp [R]
    linarith
  have hKq : (K : ℝ) ≤ (M : ℝ) / q := by
    apply (le_div_iff₀ hqR).mpr
    have hqB : (q : ℝ) ≤ B := by exact_mod_cast (show q ≤ B by dsimp [B]; omega)
    nlinarith [mul_le_mul_of_nonneg_left hqB hK]
  let S : ℝ := ∑ v ∈ Icc 1 K, ((M : ℝ) - (B : ℝ) * (v : ℝ)) / (q : ℝ)
  have hS : S = ((K : ℝ) * M - (B : ℝ) * ((K : ℝ) * ((K : ℝ) + 1) / 2)) / q := by
    dsimp only [S]
    rw [← sum_div, sum_sub_distrib, ← mul_sum, cast_sum_Icc, sum_const, Nat.card_Icc]
    simp
  have hsum : S - (K : ℝ) ≤ (↑(lattice M (q, r)).card : ℝ) ∧
      (↑(lattice M (q, r)).card : ℝ) ≤ S := by
    rw [lattice_card M q r hq, Nat.cast_sum]
    change S - (K : ℝ) ≤ ∑ v ∈ Icc 1 K, (↑((M - B * v) / q) : ℝ) ∧ _
    have hterm (v : ℕ) (hv : v ∈ Icc 1 K) :
        ((M : ℝ) - (B : ℝ) * (v : ℝ)) / (q : ℝ) - 1 ≤ (↑((M - B * v) / q) : ℝ) ∧
        (↑((M - B * v) / q) : ℝ) ≤ ((M : ℝ) - (B : ℝ) * (v : ℝ)) / (q : ℝ) := by
      have hvM := (Nat.mul_le_mul_left B (mem_Icc.mp hv).2).trans hBK
      simpa only [Nat.cast_sub hvM, Nat.cast_mul] using cast_div_bounds (M - B * v) q hq
    constructor
    · have h := sum_le_sum fun v hv => (hterm v hv).1
      rwa [sum_sub_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one] at h
    · exact sum_le_sum fun v hv => (hterm v hv).2
  have hdiff : area M (q, r) - S = (R^2 / (B : ℝ) + (B : ℝ) * (K : ℝ)) / (2 * q) := by
    rw [hS]
    have hBeq : (B : ℝ) = (q : ℝ) + r := by simp [B]
    unfold area
    dsimp only [Prod.fst, Prod.snd]
    rw [← hBeq]
    dsimp only [R]
    field_simp
    ring
  have hlo : 0 ≤ area M (q, r) - S := by rw [hdiff]; positivity
  have hhi : area M (q, r) - S ≤ (M : ℝ) / (2 * q) := by
    rw [hdiff]
    apply div_le_div_of_nonneg_right _ (by positivity)
    have H : R^2 / (B : ℝ) ≤ R := (div_le_iff₀ hBR).mpr (by nlinarith [mul_le_mul_of_nonneg_left hRB hR])
    dsimp [R] at H
    linarith
  have hhalf : (M : ℝ) / (2 * q) ≤ (M : ℝ) / q := by
    apply div_le_div_of_nonneg_left (by positivity) hqR
    linarith
  rw [mul_div_assoc]
  constructor
  · linarith [hsum.1, hKq, hhi.trans hhalf]
  · linarith [hsum.2]

private noncomputable def weight (p : ℕ × ℕ) : ℝ :=
  1 / ((p.1 : ℝ) * ((p.1 : ℝ) + p.2))

private noncomputable def allWeight (M : ℕ) : ℝ :=
  ∑ p ∈ triangle M, weight p

private noncomputable def primWeight (M : ℕ) : ℝ :=
  ∑ p ∈ primitive M, weight p

private theorem sum_const_div_q (M : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ p ∈ triangle M, x / (p.1 : ℝ) ≤ (M + 1 : ℝ) * x := by
  rw [sum_triangle]
  calc
    _ = ∑ m ∈ range (M + 1), (↑(m - 1) : ℝ) * (x / (m : ℝ)) := by
      apply sum_congr rfl
      intro m _
      simp [Nat.card_Ico]
    _ ≤ ∑ m ∈ range (M + 1), x := by
      apply sum_le_sum
      intro m _
      by_cases hm : m = 0
      · simp [hm, hx]
      have hR : 0 < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hm
      have hcast : (↑(m - 1) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 1
      calc _ ≤ (m : ℝ) * (x / (m : ℝ)) :=
              mul_le_mul_of_nonneg_right hcast (div_nonneg hx hR.le)
        _ = x := by field_simp
    _ = _ := by simp

private theorem count_bounds {M : ℕ} (hM : 1 ≤ M) :
    (M : ℝ)^2 * primWeight M - 8 * (M : ℝ)^2 ≤ (count M : ℝ) ∧
      (count M : ℝ) ≤ (M : ℝ)^2 * primWeight M + 2 * (M : ℝ)^2 := by
  have H := congrArg (fun n : ℕ => (n : ℝ)) (count_lattice hM)
  push_cast at H
  have hh (r : ℕ) : (↑(lattice M (1, r)).card : ℝ) ≤ (M : ℝ)^2 := by
    refine (lattice_bounds M 1 r Nat.zero_lt_one).2.trans ?_
    unfold area
    push_cast
    apply div_le_self (by positivity)
    have : 0 ≤ (r : ℝ) := by positivity
    linarith
  have hp (p : ℕ × ℕ) (hp : p ∈ primitive M) :
      area M p - 2 * (M : ℝ) / p.1 ≤ (↑(lattice M p).card : ℝ) ∧
      (↑(lattice M p).card : ℝ) ≤ area M p := by
    have := (mem_primitive.mp hp).2.1
    exact lattice_bounds M p.1 p.2 (by omega)
  have heq : 2 * (∑ p ∈ primitive M, area M p) = (M : ℝ)^2 * primWeight M := by
    rw [primWeight, mul_sum, mul_sum]
    apply sum_congr rfl
    intro p _
    unfold area weight
    field_simp
  have herr : ∑ p ∈ primitive M, 2 * (M : ℝ) / p.1 ≤ 4 * (M : ℝ)^2 := by
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)).trans ?_
    refine (sum_const_div_q M (2 * (M : ℝ)) (by positivity)).trans ?_
    have hMR : (1 : ℝ) ≤ M := by exact_mod_cast hM
    nlinarith
  have hlo := sum_le_sum fun p hp' => (hp p hp').1
  rw [sum_sub_distrib] at hlo
  have hhi := sum_le_sum fun p hp' => (hp p hp').2
  have hn₀ : 0 ≤ (↑(lattice M (1, 0)).card : ℝ) := by positivity
  have hn₁ : 0 ≤ (↑(lattice M (1, 1)).card : ℝ) := by positivity
  constructor <;> linarith [hh 0, hh 1]

private theorem scale_triangle {T : Type*} [AddCommMonoid T] (M d : ℕ) (hd : 0 < d)
    (f : ℕ × ℕ → T) :
    ∑ p ∈ (triangle M).filter (fun p => p.1.gcd p.2 = d), f p =
      ∑ p ∈ primitive (M / d), f (d * p.1, d * p.2) := by
  refine sum_bij' (fun p _ => (p.1 / d, p.2 / d)) (fun p _ => (d * p.1, d * p.2)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hp', hgd⟩ := mem_filter.mp hp
    obtain ⟨hk, hkm, hm⟩ := mem_triangle.mp hp'
    have h₁ : d ∣ p.1 := hgd ▸ Nat.gcd_dvd_left p.1 p.2
    have h₂ : d ∣ p.2 := hgd ▸ Nat.gcd_dvd_right p.1 p.2
    have h₁' : d * (p.1 / d) = p.1 := by rw [mul_comm, Nat.div_mul_cancel h₁]
    have h₂' : d * (p.2 / d) = p.2 := by rw [mul_comm, Nat.div_mul_cancel h₂]
    have hh := Nat.gcd_mul_left d (p.1 / d) (p.2 / d)
    rw [h₁', h₂', hgd] at hh
    have hc : (p.1 / d).Coprime (p.2 / d) := by
      exact Nat.eq_of_mul_eq_mul_left hd (by simpa using hh.symm)
    refine mem_primitive.mpr ⟨?_, ?_, Nat.div_le_div_right hm, hc⟩
    · change 0 < p.2 / d
      exact Nat.div_pos (Nat.le_of_dvd hk h₂) hd
    · change p.2 / d < p.1 / d
      by_contra! h
      have H := Nat.mul_le_mul_left d h
      omega
  · intro p hp
    obtain ⟨hk, hkm, hm, hc⟩ := mem_primitive.mp hp
    refine mem_filter.mpr ⟨mem_triangle.mpr ⟨Nat.mul_pos hd hk, Nat.mul_lt_mul_of_pos_left hkm hd, ?_⟩, ?_⟩
    · simpa only [mul_comm d p.1] using (Nat.le_div_iff_mul_le hd).mp hm
    · change (d * p.1).gcd (d * p.2) = d
      rw [Nat.gcd_mul_left, hc.gcd_eq_one, mul_one]
  · intro p hp
    have h := (mem_filter.mp hp).2
    exact Prod.ext (by dsimp; rw [mul_comm, Nat.div_mul_cancel (h ▸ Nat.gcd_dvd_left p.1 p.2)])
      (by dsimp; rw [mul_comm, Nat.div_mul_cancel (h ▸ Nat.gcd_dvd_right p.1 p.2)])
  · intro p _
    exact Prod.ext (Nat.mul_div_cancel_left _ hd) (Nat.mul_div_cancel_left _ hd)
  · intro p hp
    have h := (mem_filter.mp hp).2
    congr 1
    exact (Prod.ext (by dsimp; rw [mul_comm, Nat.div_mul_cancel (h ▸ Nat.gcd_dvd_left p.1 p.2)])
      (by dsimp; rw [mul_comm, Nat.div_mul_cancel (h ▸ Nat.gcd_dvd_right p.1 p.2)] ) :
        (d * (p.1 / d), d * (p.2 / d)) = p).symm

private theorem gcd_split {T : Type*} [AddCommMonoid T] (M : ℕ) (f : ℕ × ℕ → T) :
    ∑ p ∈ triangle M, f p = ∑ d ∈ Icc 1 M, ∑ p ∈ primitive (M / d), f (d * p.1, d * p.2) := by
  have hmap (p : ℕ × ℕ) (hp : p ∈ triangle M) : p.1.gcd p.2 ∈ Icc 1 M := by
    obtain ⟨hk, hkm, hm⟩ := mem_triangle.mp hp
    exact mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_right _ hk,
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left p.1 p.2)).trans hm⟩
  rw [← sum_fiberwise_of_maps_to hmap f]
  apply sum_congr rfl
  intro d hd
  exact scale_triangle M d (mem_Icc.mp hd).1 f

/-- Grouping by the gcd expresses the total weight as a sum of dilated
primitive weights. -/
private theorem allWeight_split (M : ℕ) :
    allWeight M = ∑ d ∈ Icc 1 M, (1 / (d : ℝ)^2) * primWeight (M / d) := by
  rw [allWeight, gcd_split]
  apply sum_congr rfl
  intro d _
  rw [primWeight, mul_sum]
  apply sum_congr rfl
  intro p _
  simp only [weight, Nat.cast_mul]
  rw [← mul_add, show (d : ℝ) * (p.1 : ℝ) * ((d : ℝ) * ((p.1 : ℝ) + p.2)) =
    (d : ℝ)^2 * ((p.1 : ℝ) * ((p.1 : ℝ) + p.2)) by ring, one_div_mul_one_div]

private theorem log_step {x : ℝ} (hx : 0 < x) :
    (x + 1)⁻¹ ≤ Real.log (x + 1) - Real.log x ∧
      Real.log (x + 1) - Real.log x ≤ x⁻¹ := by
  have hx' : 0 < x + 1 := by positivity
  have h₁ := Real.log_le_sub_one_of_pos (div_pos hx' hx)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hx hx')
  rw [Real.log_div hx'.ne' hx.ne'] at h₁
  rw [Real.log_div hx.ne' hx'.ne'] at h₂
  have e₁ : (x + 1) / x - 1 = x⁻¹ := by field_simp; ring
  have e₂ : x / (x + 1) - 1 = -(x + 1)⁻¹ := by field_simp; ring
  rw [e₁] at h₁
  rw [e₂] at h₂
  exact ⟨by linarith, h₁⟩

private theorem sum_recip_line {x : ℝ} (hx : 0 < x) (q : ℕ) :
    Real.log (x + q) - Real.log x ≤ ∑ j ∈ range q, (x + (j : ℝ))⁻¹ ∧
    (∑ j ∈ range q, (x + (j : ℝ))⁻¹) ≤
      Real.log (x + q) - Real.log x + x⁻¹ - (x + q)⁻¹ := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [sum_range_succ, Nat.cast_succ, ← add_assoc]
    have H := log_step (x := x + q) (by positivity)
    constructor <;> linarith [ih.1, ih.2, H.1, H.2]

private theorem sum_range_eq_Icc {T : Type*} [AddCommMonoid T] (f : ℕ → T)
    (M : ℕ) (h0 : f 0 = 0) : ∑ d ∈ range (M + 1), f d = ∑ d ∈ Icc 1 M, f d := by
  symm
  apply sum_subset
  · intro d hd
    exact mem_range.mpr (by have := (mem_Icc.mp hd).2; omega)
  · intro d hd hn
    simp only [mem_range] at hd
    simp only [mem_Icc] at hn
    rw [show d = 0 by omega, h0]

private theorem row_weight_bounds (m : ℕ) :
    Real.log (2 : ℝ) / (m : ℝ) - 1 / (m : ℝ)^2 ≤ ∑ k ∈ Ico 1 m, weight (m, k) ∧
    (∑ k ∈ Ico 1 m, weight (m, k)) ≤ Real.log (2 : ℝ) / (m : ℝ) := by
  cases m with
  | zero => simp
  | succ m =>
    have hm : 0 < ((m + 1 : ℕ) : ℝ) := by positivity
    let x := ((m + 1 : ℕ) : ℝ)
    have hlog : Real.log (x + x) - Real.log x = Real.log 2 := by
      rw [show x + x = 2 * x by ring, Real.log_mul two_ne_zero hm.ne']
      ring
    have H := sum_recip_line hm (m + 1)
    change Real.log (x + x) - Real.log x ≤ _ ∧ _ ≤
      Real.log (x + x) - Real.log x + x⁻¹ - (x + x)⁻¹ at H
    rw [hlog] at H
    have hsum : ∑ j ∈ range (m + 1), (x + (j : ℝ))⁻¹ =
        x⁻¹ + ∑ j ∈ Ico 1 (m + 1), (x + (j : ℝ))⁻¹ := by
      have h := sum_erase_add (range (m + 1)) (fun j => (x + (j : ℝ))⁻¹)
        (mem_range.mpr (Nat.zero_lt_succ m))
      have hfin : (range (m + 1)).erase 0 = Ico 1 (m + 1) := by
        ext j
        simp only [mem_erase, mem_range, mem_Ico]
        omega
      rw [hfin] at h
      simpa [add_comm] using h.symm
    rw [hsum] at H
    have hfactor : ∑ k ∈ Ico 1 (m + 1), weight (m + 1, k) =
        (∑ j ∈ Ico 1 (m + 1), (x + (j : ℝ))⁻¹) / x := by
      rw [sum_div]
      apply sum_congr rfl
      intro k _
      simp [weight, x, div_eq_mul_inv, mul_comm]
    rw [hfactor]
    change Real.log 2 / x - 1 / x^2 ≤ _ ∧ _ ≤ Real.log 2 / x
    have hpos : 0 ≤ (x + x)⁻¹ := by positivity
    have hd : (Real.log 2 - x⁻¹) / x = Real.log 2 / x - 1 / x^2 := by
      simp only [sub_div, pow_two, inv_eq_one_div, div_div]
    constructor
    · rw [← hd]
      exact div_le_div_of_nonneg_right (by linarith [H.1]) hm.le
    · exact div_le_div_of_nonneg_right (by linarith [H.2]) hm.le

private noncomputable def zeta : ℝ := Real.pi ^ 2 / 6

private noncomputable def recipSq (d : ℕ) : ℝ := 1 / (d : ℝ)^2

private theorem sum_recipSq : HasSum recipSq zeta := hasSum_zeta_two

private theorem zeta_pos : 0 < zeta := by unfold zeta; positivity

private theorem zeta_lt_two : zeta < 2 := by
  have hp := Real.pi_lt_d2
  have hprod := mul_pos (sub_pos.mpr hp) (by positivity : 0 < (3.15 : ℝ) + Real.pi)
  unfold zeta
  nlinarith

private theorem allWeight_bound (M : ℕ) :
    |allWeight M - Real.log 2 * Real.log (M : ℝ)| ≤ Real.log 2 + zeta := by
  rw [allWeight, sum_triangle]
  have hl := sum_le_sum (s := range (M + 1)) fun m _ => (row_weight_bounds m).1
  have hu := sum_le_sum (s := range (M + 1)) fun m _ => (row_weight_bounds m).2
  rw [sum_sub_distrib] at hl
  have hZ : (∑ m ∈ range (M + 1), 1 / (m : ℝ)^2) ≤ zeta := by
    rw [← sum_recipSq.tsum_eq]
    exact sum_recipSq.summable.sum_le_tsum _ (fun _ _ => by positivity)
  have hH : (∑ m ∈ range (M + 1), Real.log 2 / (m : ℝ)) =
      Real.log 2 * (harmonic M : ℝ) := by
    simp_rw [div_eq_mul_inv]
    rw [← mul_sum, sum_range_eq_Icc _ M (by simp)]
    simp [harmonic_eq_sum_Icc]
  rw [hH] at hl hu
  have hL : Real.log (M : ℝ) ≤ (harmonic M : ℝ) := by
    have hl := log_add_one_le_harmonic M
    cases M with
    | zero => simp
    | succ M =>
      apply le_trans _ hl
      apply Real.log_le_log (by positivity)
      push_cast
      linarith
  have hU := harmonic_le_one_add_log M
  have h₂ : 0 ≤ Real.log (2 : ℝ) := by positivity
  have hHlo := mul_le_mul_of_nonneg_left hL h₂
  have hHhi := mul_le_mul_of_nonneg_left hU h₂
  rw [abs_le]
  constructor <;> linarith [zeta_pos]

private noncomputable def logWeight (d : ℕ) : ℝ :=
  recipSq d * Real.log (2 * (d : ℝ))

private theorem logWeight_nonneg (d : ℕ) : 0 ≤ logWeight d := by
  by_cases h : d = 0
  · simp [h, logWeight, recipSq]
  have hd : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
  exact mul_nonneg (by unfold recipSq; positivity) (Real.log_nonneg (by linarith))

private theorem logWeight_summable : Summable logWeight := by
  have H : Summable (fun d : ℕ => 4 * (d : ℝ)^ (-(3 / 2 : ℝ))) :=
    (Real.summable_nat_rpow.mpr (by norm_num)).mul_left 4
  apply H.of_nonneg_of_le logWeight_nonneg
  intro d
  by_cases hd : d = 0
  · subst d
    simp [logWeight, recipSq]
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hd
  have hdpos : 0 < (d : ℝ) := by linarith
  have hr : 1 ≤ (d : ℝ)^(1 / 2 : ℝ) := Real.one_le_rpow hd1 (by norm_num)
  have hlo := Real.log_natCast_le_rpow_div d (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : Real.log (2 * (d : ℝ)) ≤ 4 * (d : ℝ)^(1 / 2 : ℝ) := by
    rw [Real.log_mul two_ne_zero hdpos.ne']
    linarith [Real.log_le_self (by norm_num : (0 : ℝ) ≤ 2)]
  calc
    logWeight d ≤ recipSq d * (4 * (d : ℝ)^(1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hlog (by unfold recipSq; positivity)
    _ = _ := by
      unfold recipSq
      rw [show (1 / (d : ℝ)^2) * (4 * (d : ℝ)^(1 / 2 : ℝ)) =
        4 * ((d : ℝ)^(1 / 2 : ℝ) / (d : ℝ)^2) by ring,
        ← Real.rpow_natCast, ← Real.rpow_sub hdpos]
      norm_num

private noncomputable def logWeightSum : ℝ := ∑' d, logWeight d

private theorem logWeightSum_nonneg : 0 ≤ logWeightSum :=
  tsum_nonneg logWeight_nonneg

private theorem log_div_gap (M d : ℕ) (hM : 1 ≤ M) (hd : 1 ≤ d) :
    0 ≤ Real.log (M : ℝ) - Real.log (↑(M / d) : ℝ) ∧
    Real.log (M : ℝ) - Real.log (↑(M / d) : ℝ) ≤ Real.log (2 * (d : ℝ)) := by
  have hd' : 0 < d := hd
  have hMR : 0 < (M : ℝ) := by exact_mod_cast hM
  by_cases h : d ≤ M
  · have hK : 0 < M / d := Nat.div_pos h hd'
    have hKR : 0 < (↑(M / d) : ℝ) := by exact_mod_cast hK
    have h₁ : M ≤ (2 * d) * (M / d) := by
      have := Nat.mod_lt M hd'
      have := Nat.div_add_mod M d
      have hdk := Nat.le_mul_of_pos_right d hK
      rw [mul_comm 2 d, Nat.mul_assoc, two_mul, Nat.mul_add]
      omega
    have h₂ : (M : ℝ) ≤ (2 * (d : ℝ)) * (↑(M / d) : ℝ) := by exact_mod_cast h₁
    have hh := Real.log_le_log hMR h₂
    rw [Real.log_mul (by positivity) hKR.ne'] at hh
    exact ⟨sub_nonneg.mpr (Real.log_le_log hKR (by exact_mod_cast Nat.div_le_self M d)), by linarith⟩
  · have heq : M / d = 0 := Nat.div_eq_of_lt (by omega)
    simp only [heq, Nat.cast_zero, Real.log_zero, sub_zero]
    refine ⟨Real.log_natCast_nonneg M, Real.log_le_log hMR ?_⟩
    exact_mod_cast (show M ≤ 2 * d by omega)

private theorem partial_log_gap {M : ℕ} (hM : 1 ≤ M) :
    |zeta * Real.log (M : ℝ) -
        ∑ d ∈ Icc 1 M, recipSq d * Real.log (↑(M / d) : ℝ)| ≤ logWeightSum := by
  let f (d : ℕ) := recipSq d * Real.log (↑(M / d) : ℝ)
  let g (d : ℕ) := recipSq d * (Real.log (M : ℝ) - Real.log (↑(M / d) : ℝ))
  have hf₀ (d : ℕ) (hd : d ∉ Icc 1 M) : f d = 0 := by
    by_cases h : d = 0
    · simp [f, h, recipSq]
    have hlt : M < d := by simp only [mem_Icc] at hd; omega
    simp [f, Nat.div_eq_of_lt hlt]
  have hg (d : ℕ) : 0 ≤ g d ∧ g d ≤ logWeight d := by
    by_cases hd : d = 0
    · simp [g, logWeight, recipSq, hd]
    have H := log_div_gap M d hM (Nat.one_le_iff_ne_zero.mpr hd)
    exact ⟨mul_nonneg (by unfold recipSq; positivity) H.1,
      mul_le_mul_of_nonneg_left H.2 (by unfold recipSq; positivity)⟩
  have hf : Summable f := summable_of_ne_finset_zero hf₀
  have hs := sum_recipSq.summable.mul_right (Real.log (M : ℝ))
  have heq : (∑' d, g d) =
      zeta * Real.log (M : ℝ) - ∑ d ∈ Icc 1 M, f d := by
    simp only [g, mul_sub]
    rw [hs.tsum_sub hf, tsum_mul_right, sum_recipSq.tsum_eq, tsum_eq_sum hf₀]
  change |zeta * Real.log (M : ℝ) - ∑ d ∈ Icc 1 M, f d| ≤ _
  rw [← heq, abs_of_nonneg (tsum_nonneg fun d => (hg d).1)]
  exact (logWeight_summable.of_nonneg_of_le (fun d => (hg d).1) (fun d => (hg d).2)).tsum_le_tsum
    (fun d => (hg d).2) logWeight_summable

private theorem sum_Icc_one {T : Type*} [AddCommMonoid T] {M : ℕ} (hM : 1 ≤ M) (f : ℕ → T) :
    ∑ d ∈ Icc 1 M, f d = f 1 + ∑ d ∈ Icc 2 M, f d := by
  have H : Icc 1 M = insert 1 (Icc 2 M) := by
    ext d
    simp only [mem_insert, mem_Icc]
    omega
  rw [H, sum_insert (by simp)]

private noncomputable def C : ℝ := Real.log 2 / zeta

private theorem C_pos : 0 < C := div_pos (Real.log_pos (by norm_num)) zeta_pos

private theorem C_mul_zeta : C * zeta = Real.log 2 :=
  div_mul_cancel₀ _ zeta_pos.ne'

/-- Dilation contributes the weight $d^{-2}$. The weights for $d$ at least two
sum to less than one. -/
private theorem primWeight_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℕ, |primWeight M - C * Real.log (M : ℝ)| ≤ K := by
  let B := Real.log 2 + zeta + C * logWeightSum
  let K := B / (2 - zeta)
  have hB : 0 ≤ B := by
    have := zeta_pos.le
    have := C_pos.le
    have := logWeightSum_nonneg
    dsimp [B]
    positivity
  have hK : 0 ≤ K := div_nonneg hB (sub_nonneg.mpr zeta_lt_two.le)
  have hKB : K * (2 - zeta) = B := div_mul_cancel₀ _ (sub_pos.mpr zeta_lt_two).ne'
  let E (M : ℕ) := primWeight M - C * Real.log (M : ℝ)
  refine ⟨K, hK, ?_⟩
  intro M
  change |E M| ≤ K
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hM : 1 ≤ M
    · have hsum : (∑ d ∈ Icc 2 M, recipSq d) ≤ zeta - 1 := by
        have h := sum_recipSq.summable.sum_le_tsum (Icc 1 M) (fun _ _ => by unfold recipSq; positivity)
        rw [sum_recipSq.tsum_eq, sum_Icc_one hM] at h
        have h₁ : recipSq 1 = 1 := by norm_num [recipSq]
        linarith
      have herr : |∑ d ∈ Icc 2 M, recipSq d * E (M / d)| ≤ K * (zeta - 1) := by
        calc
          _ ≤ ∑ d ∈ Icc 2 M, |recipSq d * E (M / d)| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Icc 2 M, K * recipSq d := by
            apply sum_le_sum
            intro d hd
            have hd' : 1 < d := (mem_Icc.mp hd).1
            have hdM : M / d < M := Nat.div_lt_self hM hd'
            have hn : 0 ≤ recipSq d := by unfold recipSq; positivity
            rw [abs_mul, abs_of_nonneg hn, mul_comm K]
            exact mul_le_mul_of_nonneg_left (ih _ hdM) hn
          _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left hsum hK
      have heq : E M =
          (allWeight M - Real.log 2 * Real.log (M : ℝ)) +
            C * (zeta * Real.log (M : ℝ) -
              ∑ d ∈ Icc 1 M, recipSq d * Real.log (↑(M / d) : ℝ)) -
            ∑ d ∈ Icc 2 M, recipSq d * E (M / d) := by
        have H : (∑ d ∈ Icc 1 M, recipSq d * E (M / d)) =
            allWeight M - C * ∑ d ∈ Icc 1 M, recipSq d * Real.log (↑(M / d) : ℝ) := by
          unfold E
          simp_rw [mul_sub]
          rw [sum_sub_distrib, allWeight_split, mul_sum]
          congr 1
          apply sum_congr rfl
          intro d _
          ring
        rw [sum_Icc_one hM, Nat.div_one, show recipSq 1 = 1 by norm_num [recipSq], one_mul] at H
        rw [show Real.log 2 * Real.log (M : ℝ) = C * (zeta * Real.log (M : ℝ)) by
          rw [← mul_assoc, C_mul_zeta]]
        linarith
      rw [heq]
      have h_abs (x y : ℝ) : |x - y| ≤ |x| + |y| := by
        simpa [sub_eq_add_neg] using abs_add_le x (-y)
      refine (h_abs _ _).trans ?_
      calc
        _ ≤ |allWeight M - Real.log 2 * Real.log (M : ℝ)| +
              C * |zeta * Real.log (M : ℝ) -
                ∑ d ∈ Icc 1 M, recipSq d * Real.log (↑(M / d) : ℝ)| + K * (zeta - 1) := by
          have H := abs_add_le (allWeight M - Real.log 2 * Real.log (M : ℝ))
            (C * (zeta * Real.log (M : ℝ) -
              ∑ d ∈ Icc 1 M, recipSq d * Real.log (↑(M / d) : ℝ)))
          rw [abs_mul, abs_of_nonneg C_pos.le] at H
          linarith
        _ ≤ B + K * (zeta - 1) := by
          dsimp [B]
          linarith [allWeight_bound M,
            mul_le_mul_of_nonneg_left (partial_log_gap hM) C_pos.le]
        _ = K := by rw [← hKB]; ring
    · have h0 : M = 0 := by omega
      subst M
      have he : primitive 0 = ∅ := by
        ext p
        simp only [mem_primitive, Finset.notMem_empty, iff_false]
        omega
      simpa [E, primWeight, he] using hK

private theorem triangle_card (M : ℕ) :
    (↑(triangle M).card : ℝ) = (M : ℝ) * ((M : ℝ) - 1) / 2 := by
  have E : (triangle M).card = ∑ m ∈ range M, m := by
    calc
      _ = ∑ p ∈ triangle M, (1 : ℕ) := by simp
      _ = ∑ m ∈ range (M + 1), ∑ k ∈ Ico 1 m, (1 : ℕ) := sum_triangle M _
      _ = ∑ m ∈ range (M + 1), (m - 1) := by simp [Nat.card_Ico]
      _ = _ := by rw [sum_range_succ']; simp
  rw [E]
  cases M with
  | zero => simp
  | succ M =>
    have H := congrArg (fun n : ℕ => (n : ℝ)) (sum_range_id_mul_two (M + 1))
    push_cast at H
    push_cast
    linarith

private theorem triangle_card_le (M : ℕ) : (triangle M).card ≤ M ^ 2 := by
  have h : (triangle M).card ≤ #((Icc 1 M) ×ˢ (Icc 1 M)) := by
    apply card_le_card
    intro p hp
    obtain ⟨hk, hkm, hm⟩ := mem_triangle.mp hp
    exact mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hm⟩, mem_Icc.mpr ⟨hk, by omega⟩⟩
  simpa [card_product, Nat.card_Icc, pow_two] using h

private theorem gcd_log_bound (M : ℕ) :
    (∑ p ∈ triangle M, Real.log (↑(p.1.gcd p.2) : ℝ)) ≤ (M : ℝ)^2 * logWeightSum := by
  rw [gcd_split]
  calc
    _ = ∑ d ∈ Icc 1 M, (↑(primitive (M / d)).card : ℝ) * Real.log (d : ℝ) := by
      apply sum_congr rfl
      intro d _
      trans ∑ p ∈ primitive (M / d), Real.log (d : ℝ)
      · apply sum_congr rfl
        intro p hp
        rw [Nat.gcd_mul_left, (mem_primitive.mp hp).2.2.2.gcd_eq_one, mul_one]
      · simp
    _ ≤ ∑ d ∈ Icc 1 M, (M : ℝ)^2 * logWeight d := by
      apply sum_le_sum
      intro d hd
      have hd' : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d from (mem_Icc.mp hd).1)
      have hcard : (↑(primitive (M / d)).card : ℝ) ≤ ((M : ℝ) / d)^2 := by
        have h₁ : (primitive (M / d)).card ≤ (M / d)^2 :=
          (card_le_card (filter_subset _ _)).trans (triangle_card_le (M / d))
        have h₂ : (↑(primitive (M / d)).card : ℝ) ≤ (↑(M / d) : ℝ)^2 := by exact_mod_cast h₁
        exact h₂.trans (pow_le_pow_left₀ (by positivity) Nat.cast_div_le 2)
      have hlog : Real.log (d : ℝ) ≤ Real.log (2 * (d : ℝ)) :=
        Real.log_le_log hd' (by linarith)
      have h₀ : 0 ≤ Real.log (d : ℝ) := Real.log_natCast_nonneg d
      calc
        _ ≤ ((M : ℝ) / d)^2 * Real.log (2 * (d : ℝ)) :=
          mul_le_mul hcard hlog h₀ (by positivity)
        _ = _ := by unfold logWeight recipSq; rw [div_pow]; ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (logWeight_summable.sum_le_tsum _ (fun d _ => logWeight_nonneg d))
        (sq_nonneg _)

private theorem logDen_sub {m k : ℕ} (hm : 0 < m) :
    logDen m k = Real.log (m : ℝ) - Real.log (↑(m.gcd k) : ℝ) := by
  have hg := Nat.gcd_pos_of_pos_left k hm
  have hle := Nat.le_of_dvd hm (Nat.gcd_dvd_left m k)
  have hq := Nat.div_pos hle hg
  have e : (↑(m / (m.gcd k)) : ℝ) * (↑(m.gcd k) : ℝ) = m := by
    exact_mod_cast Nat.div_mul_cancel (Nat.gcd_dvd_left m k)
  have h₁ : (↑(m / (m.gcd k)) : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have h₂ : (↑(m.gcd k) : ℝ) ≠ 0 := by exact_mod_cast hg.ne'
  rw [← e, Real.log_mul h₁ h₂]
  unfold logDen
  linarith

private theorem totalLog_bound {M : ℕ} (hM : 1 ≤ M) :
    |totalLog M - (1 / 2 : ℝ) * ((M : ℝ)^2 * Real.log (M : ℝ))| ≤
      (3 + logWeightSum) * (M : ℝ)^2 := by
  let L : ℝ := Real.log (M : ℝ)
  let A : ℝ := ∑ p ∈ triangle M, Real.log (p.1 : ℝ)
  let G : ℝ := ∑ p ∈ triangle M, Real.log (↑(p.1.gcd p.2) : ℝ)
  have hG₀ : 0 ≤ G := sum_nonneg fun p _ => Real.log_natCast_nonneg _
  have hG := gcd_log_bound M
  have htotal : totalLog M = A - G := by
    unfold totalLog rowLog
    rw [← sum_triangle (M := M) (f := fun p => logDen p.1 p.2)]
    unfold A G
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro p hp
    have H := (mem_triangle.mp hp).2.1
    exact logDen_sub (by omega)
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hL₀ : 0 ≤ L := Real.log_natCast_nonneg M
  have hLM : L ≤ (M : ℝ) := Real.log_le_self (by positivity)
  have hA : 0 ≤ (↑(triangle M).card : ℝ) * L - A ∧
      (↑(triangle M).card : ℝ) * L - A ≤ 2 * (M : ℝ)^2 := by
    have H : (↑(triangle M).card : ℝ) * L - A =
        ∑ p ∈ triangle M, (L - Real.log (p.1 : ℝ)) := by
      unfold A
      simp [sum_sub_distrib]
    rw [H]
    constructor
    · apply sum_nonneg
      intro p hp
      have ⟨_, hlt, hle⟩ := mem_triangle.mp hp
      exact sub_nonneg.mpr (Real.log_le_log (by exact_mod_cast (show 0 < p.1 by omega))
        (by exact_mod_cast hle))
    · calc
        _ ≤ ∑ p ∈ triangle M, (M : ℝ) / (p.1 : ℝ) := by
          apply sum_le_sum
          intro p hp
          have hlt := (mem_triangle.mp hp).2.1
          have hq : 0 < (p.1 : ℝ) := by exact_mod_cast (show 0 < p.1 by omega)
          unfold L
          rw [← Real.log_div (by positivity : (M : ℝ) ≠ 0) hq.ne']
          exact Real.log_le_self (by positivity)
        _ ≤ (M + 1 : ℝ) * M := sum_const_div_q M M (by positivity)
        _ ≤ _ := by nlinarith
  have hcard : (↑(triangle M).card : ℝ) * L =
      (1 / 2 : ℝ) * ((M : ℝ)^2 * L) - (M : ℝ) * L / 2 := by rw [triangle_card]; ring
  have hSL : 0 ≤ (M : ℝ) * L := mul_nonneg (by positivity) hL₀
  have hSL' : (M : ℝ) * L ≤ (M : ℝ)^2 := by
    rw [pow_two]
    exact mul_le_mul_of_nonneg_left hLM (by positivity)
  change |totalLog M - 1 / 2 * ((M : ℝ)^2 * L)| ≤ _
  change G ≤ (M : ℝ)^2 * logWeightSum at hG
  rw [htotal, abs_le]
  have hP : 0 ≤ (3 + logWeightSum) * (M : ℝ)^2 := by
    have := logWeightSum_nonneg
    positivity
  constructor <;> linarith [hA.1, hA.2]

private noncomputable def scale (M : ℕ) : ℝ := (M : ℝ)^2 * Real.log (M : ℝ)

private theorem limit_of_quadratic_error {f : ℕ → ℝ} {K b : ℝ}
    (H : ∀ M : ℕ, 2 ≤ M → |f M - b * scale M| ≤ K * (M : ℝ)^2) :
    Tendsto (fun M => f M / scale M) atTop (𝓝 b) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [Real.norm_eq_abs]
  refine squeeze_zero' (g := fun M : ℕ => K / Real.log (M : ℝ))
    (Eventually.of_forall fun _ => abs_nonneg _) ?_ ?_
  · filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
    have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M from hM))
    have hM' : 0 < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    have hS : 0 < scale M := by unfold scale; positivity
    have heq : f M / scale M - b = (f M - b * scale M) / scale M := by field_simp
    rw [heq, abs_div, abs_of_pos hS]
    calc
      _ ≤ (K * (M : ℝ)^2) / scale M := div_le_div_of_nonneg_right (H M hM) hS.le
      _ = K / Real.log (M : ℝ) := by unfold scale; field_simp
  · exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

private theorem count_limit :
    Tendsto (fun M => (count M : ℝ) / scale M) atTop (𝓝 C) := by
  obtain ⟨K, _, H⟩ := primWeight_bound
  apply limit_of_quadratic_error (K := 8 + K)
  intro M hM
  have h₁ := count_bounds (M := M) (by omega)
  have h₂ := (abs_le.mp (H M))
  have h₃ := mul_le_mul_of_nonneg_left h₂.1 (sq_nonneg (M : ℝ))
  have h₄ := mul_le_mul_of_nonneg_left h₂.2 (sq_nonneg (M : ℝ))
  unfold scale
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2]

private theorem numer_limit :
    Tendsto (fun M => Real.log (↑(a (count M)) : ℝ) / scale M) atTop (𝓝 (1 / 2 : ℝ)) := by
  apply limit_of_quadratic_error (K := 3 + logWeightSum + Real.log 2)
  intro M hM
  have h₁ := (abs_le.mp (totalLog_bound (M := M) (by omega)))
  have h₂ := total_log_bounds hM
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M by omega)
  have hsq : (1 : ℝ) ≤ (M : ℝ)^2 := by nlinarith
  have hlog : 0 ≤ Real.log (2 : ℝ) := by positivity
  have h₃ := mul_le_mul_of_nonneg_right hsq hlog
  unfold scale
  rw [abs_le]
  constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]

private theorem scale_shift :
    Tendsto (fun M => scale (M + 1) / scale M) atTop (𝓝 (1 : ℝ)) := by
  have hM : Tendsto (fun M : ℕ => (M : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hL : Tendsto (fun M : ℕ => Real.log (M : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hM
  have hi : Tendsto (fun M : ℕ => (1 : ℝ) + 1 / (M : ℝ)) atTop (𝓝 (1 : ℝ)) := by
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hM)
  have hl : Tendsto (fun M : ℕ =>
      (1 : ℝ) + (Real.log ((M : ℝ) + 1) - Real.log (M : ℝ)) * (1 / Real.log (M : ℝ)))
      atTop (𝓝 (1 : ℝ)) := by
    simpa only [zero_mul, add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add
        (Real.tendsto_log_nat_add_one_sub_log.mul ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hL))
  have H := (hi.pow 2).mul hl
  simp only [one_pow, mul_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with M h
  have hm : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
  have hlm : Real.log (M : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast (show 1 < M from h))).ne'
  simp only [scale, Nat.cast_add, Nat.cast_one]
  field_simp
  ring

private theorem scale_shift_limit {f : ℕ → ℝ} {b : ℝ}
    (h : Tendsto (fun M => f M / scale M) atTop (𝓝 b)) :
    Tendsto (fun M => f (M + 1) / scale M) atTop (𝓝 b) := by
  have H := (h.comp (tendsto_add_atTop_nat 1)).mul scale_shift
  simp only [Function.comp_apply, mul_one] at H
  refine H.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
  have hM' : (1 : ℝ) < ((M + 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 < M + 1 by omega)
  have hp := Real.log_pos hM'
  have hc : scale (M + 1) ≠ 0 := by unfold scale; positivity
  field_simp

private theorem cross_limit {f g : ℕ → ℝ} {b c : ℝ} (hc : c ≠ 0)
    (hf : Tendsto (fun M => f M / scale M) atTop (𝓝 b))
    (hg : Tendsto (fun M => g M / scale M) atTop (𝓝 c)) :
    Tendsto (fun M => f M / g M) atTop (𝓝 (b / c)) := by
  refine (hf.div hg hc).congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℕ)] with M hM
  have hM' : (1 : ℝ) < (M : ℝ) := by exact_mod_cast (show 1 < M from hM)
  have hp := Real.log_pos hM'
  have hn : scale M ≠ 0 := by unfold scale; positivity
  exact div_div_div_cancel_right₀ hn (f M) (g M)

private theorem exists_row (n : ℕ) : ∃ M, n ≤ count M :=
  ⟨n + 1, by have := count_lower (n + 1); omega⟩

private def lowerRow (n : ℕ) : ℕ := Nat.find (exists_row n) - 1

private theorem lowerRow_limit : Tendsto lowerRow atTop atTop := by
  apply tendsto_atTop.mpr
  intro K
  filter_upwards [eventually_ge_atTop (count K + 1)] with n hn
  have hu : n ≤ count (Nat.find (exists_row n)) := Nat.find_spec (exists_row n)
  by_contra! h
  have hk : Nat.find (exists_row n) ≤ K := by unfold lowerRow at h; omega
  have := count_monotone hk
  omega

private theorem row_bracket {n : ℕ} (h : 2 ≤ lowerRow n) :
    count (lowerRow n) ≤ n ∧ n ≤ count (lowerRow n + 1) := by
  have hpos : 0 < Nat.find (exists_row n) := by unfold lowerRow at h; omega
  have heq : lowerRow n + 1 = Nat.find (exists_row n) := by unfold lowerRow; omega
  have hlt : lowerRow n < Nat.find (exists_row n) := by omega
  have hlo : ¬ n ≤ count (lowerRow n) := Nat.find_min (exists_row n) hlt
  exact ⟨by omega, heq ▸ Nat.find_spec (exists_row n)⟩

private theorem log_numer_limit :
    Tendsto (fun n : ℕ => Real.log (↑(a n) : ℝ) / (n : ℝ)) atTop (𝓝 ((1 / 2 : ℝ) / C)) := by
  have hlo : Tendsto
      (fun M => Real.log (↑(a (count M)) : ℝ) / (count (M + 1) : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) / C)) :=
    cross_limit
      (f := fun M : ℕ => Real.log (↑(a (count M)) : ℝ))
      (g := fun M : ℕ => (count (M + 1) : ℝ))
      C_pos.ne' numer_limit (scale_shift_limit (f := fun M : ℕ => (count M : ℝ)) count_limit)
  have hhi : Tendsto
      (fun M => Real.log (↑(a (count (M + 1))) : ℝ) / (count M : ℝ))
      atTop (𝓝 ((1 / 2 : ℝ) / C)) :=
    cross_limit
      (f := fun M : ℕ => Real.log (↑(a (count (M + 1))) : ℝ))
      (g := fun M : ℕ => (count M : ℝ))
      C_pos.ne' (scale_shift_limit (f := fun M : ℕ => Real.log (↑(a (count M)) : ℝ)) numer_limit)
      count_limit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (hlo.comp lowerRow_limit) (hhi.comp lowerRow_limit) ?_ ?_
  · filter_upwards [lowerRow_limit.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
    obtain ⟨h₁, h₂⟩ := row_bracket hn
    have hc : 0 < count (lowerRow n) := by have := count_lower (lowerRow n); omega
    have hpos : 0 < n := hc.trans_le h₁
    have hp : (0 : ℝ) < n := by exact_mod_cast hpos
    have hlog := Real.log_le_log (by exact_mod_cast a_pos hc)
      (show (↑(a (count (lowerRow n))) : ℝ) ≤ a n by exact_mod_cast a_monotone h₁)
    change Real.log (↑(a (count (lowerRow n))) : ℝ) / (count (lowerRow n + 1) : ℝ) ≤
      Real.log (↑(a n) : ℝ) / (n : ℝ)
    exact (div_le_div_of_nonneg_right hlog (by positivity)).trans
      (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hp (by exact_mod_cast h₂))
  · filter_upwards [lowerRow_limit.eventually (eventually_ge_atTop (2 : ℕ))] with n hn
    obtain ⟨h₁, h₂⟩ := row_bracket hn
    have hc : 0 < count (lowerRow n) := by have := count_lower (lowerRow n); omega
    have hpos : 0 < n := hc.trans_le h₁
    have hp : (0 : ℝ) < count (lowerRow n) := by exact_mod_cast hc
    have hlog := Real.log_le_log (by exact_mod_cast a_pos hpos)
      (show (↑(a n) : ℝ) ≤ a (count (lowerRow n + 1)) by exact_mod_cast a_monotone h₂)
    change Real.log (↑(a n) : ℝ) / (n : ℝ) ≤
      Real.log (↑(a (count (lowerRow n + 1))) : ℝ) / (count (lowerRow n) : ℝ)
    exact (div_le_div_of_nonneg_right hlog (by positivity)).trans
      (div_le_div_of_nonneg_left (Real.log_natCast_nonneg _) hp (by exact_mod_cast h₁))

private theorem target_limit : type_of% @OMA.S_oeis_a391714.main := by
  have hC : (1 / 2 : ℝ) / C = Real.pi ^ 2 / (12 * Real.log 2) := by
    unfold C zeta
    field_simp [Real.pi_ne_zero, (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne']
    ring
  have h := (Real.continuous_exp.tendsto ((1 / 2 : ℝ) / C)).comp log_numer_limit
  rw [hC] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hp : 0 < (↑(a n) : ℝ) := by exact_mod_cast a_pos (show 0 < n from hn)
  simp only [Function.comp_apply, Real.rpow_def_of_pos hp, div_eq_mul_inv, one_mul]

end A391714

end OMA

theorem OMA.solution : type_of% @OMA.S_oeis_a391714.main :=
  OMA.A391714.target_limit
