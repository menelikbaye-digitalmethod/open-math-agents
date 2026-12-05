import OMAStatements.S_oeis_a395156
import Mathlib

open OMA.S_oeis_a395156

namespace Z

/-- Sums of the maximal runs of positive entries. -/
def prs (acc : ℤ) : List ℤ → List ℤ
  | [] => if 0 < acc then [acc] else []
  | x :: xs =>
      if 0 < x then prs (acc + x) xs
      else (if 0 < acc then [acc] else []) ++ prs 0 xs

/-- Add `x` to the first entry. -/
def bump (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: ys => (y + x) :: ys

theorem shift : ∀ (R : List ℤ) (acc x : ℤ), 0 < acc → 0 ≤ x →
    prs (acc + x) R = bump x (prs acc R)
  | [], acc, x, h, hx => by
    show (if 0 < acc + x then [acc + x] else []) = bump x (if 0 < acc then [acc] else [])
    rw [if_pos (by omega), if_pos h]
    rfl
  | r :: R, acc, x, h, hx => by
    show (if 0 < r then prs (acc + x + r) R
        else (if 0 < acc + x then [acc + x] else []) ++ prs 0 R) =
      bump x (if 0 < r then prs (acc + r) R
        else (if 0 < acc then [acc] else []) ++ prs 0 R)
    by_cases hr : 0 < r
    · rw [if_pos hr, if_pos hr, show acc + x + r = acc + r + x from by ring]
      exact shift R (acc + r) x (by omega) hx
    · rw [if_neg hr, if_neg hr, if_pos (by omega), if_pos h]
      rfl

theorem seg (f : ℕ → ℤ) (p r : ℕ) :
    (List.range (p + r)).map f = (List.range p).map f ++ (List.range r).map (fun t => f (p + t)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- A positive prefix is absorbed into the accumulator. -/
theorem P : ∀ (p : ℕ) (f : ℕ → ℤ) (acc : ℤ) (R : List ℤ), (∀ t, t < p → 0 < f t) →
    prs acc ((List.range p).map f ++ R) =
      prs (acc + ∑ t ∈ Finset.range p, f t) R := by
  intro p
  induction p with
  | zero => intro f acc R _; simp
  | succ p ih =>
    intro f acc R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then prs (acc + f 0) ((List.range p).map (f ∘ Nat.succ) ++ R)
      else _) = _
    rw [if_pos (h 0 (by omega)), ih (f ∘ Nat.succ) (acc + f 0) R (fun t ht => h (t + 1) (by omega)),
      Finset.sum_range_succ']
    congr 1
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring

/-- A non-positive prefix is skipped. -/
theorem Z : ∀ (p : ℕ) (f : ℕ → ℤ) (R : List ℤ), (∀ t, t < p → f t ≤ 0) →
    prs 0 ((List.range p).map f ++ R) = prs 0 R := by
  intro p
  induction p with
  | zero => intro f R _; simp
  | succ p ih =>
    intro f R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then _ else (if (0 : ℤ) < 0 then [0] else []) ++
      prs 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
    rw [if_neg (by have := h 0 (by omega); omega), if_neg (by norm_num), List.nil_append]
    exact ih (f ∘ Nat.succ) R (fun t ht => h (t + 1) (by omega))

/-- A non-empty non-positive block closes the current part. -/
theorem Zacc (p : ℕ) (f : ℕ → ℤ) (acc : ℤ) (R : List ℤ) (hacc : 0 < acc)
    (h : ∀ t, t < p + 1 → f t ≤ 0) :
    prs acc ((List.range (p + 1)).map f ++ R) = acc :: prs 0 R := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
  show (if 0 < f 0 then _ else (if 0 < acc then [acc] else []) ++
    prs 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
  rw [if_neg (by have := h 0 (by omega); omega), if_pos hacc,
    Z p (f ∘ Nat.succ) R (fun t ht => h (t + 1) (by omega))]
  rfl

theorem Zend (r : ℕ) (f : ℕ → ℤ) (acc : ℤ) (hacc : 0 < acc) (h : ∀ t, t < r → f t ≤ 0) :
    prs acc ((List.range r).map f) = [acc] := by
  cases r with
  | zero =>
    show (if 0 < acc then [acc] else []) = [acc]
    rw [if_pos hacc]
  | succ r =>
    have := Zacc r f acc [] hacc h
    rw [List.append_nil] at this
    rw [this]
    rfl

/-- Number of intervals `(b, a]` of the list containing `z`. -/
def cov : List (ℤ × ℤ) → ℤ → ℤ
  | [], _ => 0
  | q :: J, z => (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + cov J z

/-- Intervals listed with strictly decreasing end points. -/
def Val : List (ℤ × ℤ) → Prop
  | [] => True
  | [q] => q.1 < q.2
  | q :: q' :: r => q.1 < q.2 ∧ q'.2 < q.2 ∧ q'.1 < q.1 ∧ Val (q' :: r)

/-- Sums of the lengths of the clusters of intervals. -/
def clI : ℤ → ℤ → List (ℤ × ℤ) → List ℤ
  | acc, _, [] => [acc]
  | acc, bl, q :: r => if q.2 < bl then acc :: clI (q.2 - q.1) q.1 r
      else clI (acc + (q.2 - q.1)) q.1 r

theorem clIb : ∀ (r : List (ℤ × ℤ)) (acc bl x : ℤ),
    clI (acc + x) bl r = bump x (clI acc bl r)
  | [], acc, bl, x => rfl
  | q :: r, acc, bl, x => by
    show (if q.2 < bl then (acc + x) :: clI (q.2 - q.1) q.1 r
        else clI (acc + x + (q.2 - q.1)) q.1 r) =
      bump x (if q.2 < bl then acc :: clI (q.2 - q.1) q.1 r
        else clI (acc + (q.2 - q.1)) q.1 r)
    by_cases h : q.2 < bl
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, show acc + x + (q.2 - q.1) = acc + (q.2 - q.1) + x from by ring]
      exact clIb r _ _ x

theorem valle : ∀ (J : List (ℤ × ℤ)) (q0 : ℤ × ℤ), Val (q0 :: J) →
    ∀ q ∈ q0 :: J, q.2 ≤ q0.2 ∧ q.1 ≤ q0.1 ∧ q.1 < q.2
  | [], q0, h => by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    exact ⟨le_rfl, le_rfl, h⟩
  | q1 :: J, q0, h => by
    obtain ⟨h1, h2, h3, h4⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨le_rfl, le_rfl, h1⟩
    · have := valle J q1 h4 q hq
      exact ⟨by omega, by omega, this.2.2⟩

theorem cov0 (J : List (ℤ × ℤ)) (z : ℤ) (h : ∀ q ∈ J, q.2 < z) :
    cov J z = 0 := by
  induction J with
  | nil => rfl
  | cons q J ih =>
    show (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + cov J z = 0
    rw [if_neg (by have := h q List.mem_cons_self; omega),
      ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    rfl

theorem covnn (J : List (ℤ × ℤ)) (z : ℤ) : 0 ≤ cov J z := by
  induction J with
  | nil => exact le_rfl
  | cons q J ih =>
    show 0 ≤ (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + cov J z
    split_ifs <;> omega

/-- The sweep of an interval list: the coverage at `hi, hi - 1, ...`. -/
def sw (I : List (ℤ × ℤ)) (hi : ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (fun t : ℕ => cov I (hi - (t : ℤ)))

theorem one (p : ℕ) (f : ℕ → ℤ) (h : ∀ t, t < p → f t = 1) :
    ∑ t ∈ Finset.range p, f t = p := by
  rw [Finset.sum_congr rfl (fun t ht => h t (Finset.mem_range.mp ht))]
  simp

/-- The parts of a sweep are the cluster sums. -/
theorem AT : ∀ (I : List (ℤ × ℤ)) (b a : ℤ) (n : ℕ), Val ((b, a) :: I) →
    (∀ q ∈ (b, a) :: I, a - q.1 ≤ n) →
    prs 0 (sw ((b, a) :: I) a n) = clI (a - b) b I := by
  intro I
  induction I with
  | nil =>
    intro b a n hval hn
    have hba : b < a := hval
    have hn' := hn (b, a) List.mem_cons_self
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = p + r := ⟨n - p, by omega⟩
    unfold sw
    rw [seg, P p _ 0 _ (fun t ht => by
        show 0 < (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0
        rw [if_pos (by omega)]
        norm_num),
      one p _ (fun t ht => by
        show (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0 = 1
        rw [if_pos (by omega)]
        norm_num),
      Zend r _ _ (by omega) (fun t ht => by
        show (if b < a - ((p + t : ℕ) : ℤ) ∧ a - ((p + t : ℕ) : ℤ) ≤ a then (1 : ℤ) else 0) + 0 ≤ 0
        rw [if_neg (by push_cast; omega)]
        norm_num)]
    show [(0 : ℤ) + p] = [a - b]
    rw [hp]
    simp
  | cons q2 I' ih =>
    intro b a n hval hn
    obtain ⟨b2, a2⟩ := q2
    obtain ⟨hba, ha2, hb2, hvalJ⟩ := hval
    simp only at hba ha2 hb2
    have hle := valle I' (b2, a2) hvalJ
    have hb2a2 : b2 < a2 := (hle (b2, a2) List.mem_cons_self).2.2
    have hJ0 : ∀ z : ℤ, a2 < z → cov ((b2, a2) :: I') z = 0 := fun z hz =>
      cov0 _ z (fun q hq => by have := (hle q hq).1; simp only at this; omega)
    have hJ1 : ∀ z : ℤ, b2 < z → z ≤ a2 → 0 < cov ((b2, a2) :: I') z := by
      intro z h1 h2
      show 0 < (if b2 < z ∧ z ≤ a2 then (1 : ℤ) else 0) + cov I' z
      rw [if_pos ⟨h1, h2⟩]
      have := covnn I' z
      omega
    have hcons : ∀ z : ℤ, cov ((b, a) :: (b2, a2) :: I') z =
        (if b < z ∧ z ≤ a then 1 else 0) + cov ((b2, a2) :: I') z := fun z => rfl
    have hn2 := hn (b2, a2) (List.mem_cons_of_mem _ List.mem_cons_self)
    simp only at hn2
    by_cases hgap : a2 < b
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
      obtain ⟨g, hg⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ b - a2 - 1 by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((g + 1) + n'') := ⟨n - p - (g + 1), by omega⟩
      have hih := ih b2 a2 n'' hvalJ (fun q hq => by
        have := hn q (List.mem_cons_of_mem _ hq)
        push_cast at this
        omega)
      unfold sw at hih ⊢
      rw [seg, seg, P p _ 0 _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        one p _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        Zacc g _ _ _ (by omega) (fun t ht => by
          show cov ((b, a) :: (b2, a2) :: I') (a - ((p + t : ℕ) : ℤ)) ≤ 0
          rw [hcons, if_neg (by push_cast; omega), hJ0 _ (by push_cast; omega)]
          norm_num)]
      have hcg : (List.range n'').map (fun t => cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + (g + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t : ℕ => cov ((b2, a2) :: I') (a2 - (t : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      rw [hcg, hih]
      show (0 + (p : ℤ)) :: _ = (if a2 < b then (a - b) :: clI (a2 - b2) b2 I'
        else clI (a - b + (a2 - b2)) b2 I')
      rw [if_pos hgap, hp, zero_add]
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - a2 by omega)
      obtain ⟨k1, hk1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a2 - b by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((k1 + 1) + n'') := ⟨n - p - (k1 + 1), by omega⟩
      have hih := ih b2 a2 ((k1 + 1) + n'') hvalJ (fun q hq => by
        have := hn q (List.mem_cons_of_mem _ hq)
        push_cast at this ⊢
        omega)
      unfold sw at hih ⊢
      have hg1pos : ∀ t, t < k1 + 1 → 0 < cov ((b2, a2) :: I') (a2 - (t : ℤ)) :=
        fun t ht => hJ1 _ (by omega) (by omega)
      rw [seg, P (k1 + 1) _ 0 _ hg1pos] at hih
      rw [seg, seg, P p _ 0 _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        one p _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        P (k1 + 1) _ _ _ (fun t ht => by
          show 0 < cov ((b, a) :: (b2, a2) :: I') (a - ((p + t : ℕ) : ℤ))
          rw [hcons]
          have := hJ1 (a - ((p + t : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
          split_ifs <;> omega)]
      have hcg : (List.range n'').map (fun t => cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + (k1 + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t => cov ((b2, a2) :: I')
            (a2 - ((k1 + 1 + t : ℕ) : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      have hsum : ∑ t ∈ Finset.range (k1 + 1), cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + t : ℕ) : ℤ)) =
          ∑ t ∈ Finset.range (k1 + 1), cov ((b2, a2) :: I') (a2 - (t : ℤ)) + k1 := by
        have e : ∀ t ∈ Finset.range (k1 + 1), cov ((b, a) :: (b2, a2) :: I')
            (a - ((p + t : ℕ) : ℤ)) =
            cov ((b2, a2) :: I') (a2 - (t : ℤ)) + (if t < k1 then 1 else 0) := by
          intro t ht
          rw [Finset.mem_range] at ht
          rw [hcons, show a - ((p + t : ℕ) : ℤ) = a2 - (t : ℤ) from by push_cast; omega]
          by_cases h : t < k1
          · rw [if_pos (by omega), if_pos h]
            ring
          · rw [if_neg (by omega), if_neg h]
            ring
        have hind : ∑ x ∈ Finset.range (k1 + 1), (if x < k1 then (1 : ℤ) else 0) = k1 := by
          rw [Finset.sum_range_succ, if_neg (lt_irrefl k1), add_zero,
            one k1 _ (fun t ht => by rw [if_pos ht])]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, hind]
      have hpos : 0 < ∑ t ∈ Finset.range (k1 + 1),
          cov ((b2, a2) :: I') (a2 - (t : ℤ)) :=
        Finset.sum_pos (fun t ht => hg1pos t (Finset.mem_range.mp ht)) ⟨0, by simp⟩
      rw [hcg, hsum, show (0 : ℤ) + (p : ℤ) + (∑ t ∈ Finset.range (k1 + 1),
          cov ((b2, a2) :: I') (a2 - (t : ℤ)) + (k1 : ℤ)) =
          (0 + ∑ t ∈ Finset.range (k1 + 1), cov ((b2, a2) :: I') (a2 - (t : ℤ))) +
            (a - b) from by omega,
        shift _ _ _ (by omega) (by omega), hih, ← clIb]
      show _ = (if a2 < b then (a - b) :: clI (a2 - b2) b2 I'
        else clI (a - b + (a2 - b2)) b2 I')
      rw [if_neg hgap, add_comm]

theorem row (j : ℕ) :
    srsRowLen j * (srsRowLen j + 1) ≤ 2 * j ∧ 2 * j < (srsRowLen j + 1) * (srsRowLen j + 2) := by
  unfold srsRowLen
  have h1 := Nat.sqrt_le' (8 * j + 1)
  have h2 := Nat.lt_succ_sqrt' (8 * j + 1)
  generalize Nat.sqrt (8 * j + 1) = s at h1 h2
  have hs1 : 1 ≤ s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h
      simp at h2
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, r = (s - 1) / 2 := ⟨_, rfl⟩
  rw [← hr]
  have a1 : 2 * r + 1 ≤ s := by omega
  have a2 : s + 1 ≤ 2 * r + 3 := by omega
  have b1 := Nat.mul_le_mul a1 a1
  have b2 := Nat.mul_le_mul a2 a2
  simp only [Nat.succ_eq_add_one] at h2
  constructor <;> nlinarith

theorem le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := row j
  constructor
  · intro h
    have := Nat.mul_le_mul h (Nat.succ_le_succ h)
    simp only [Nat.succ_eq_add_one] at this
    linarith
  · intro h
    by_contra hc
    have hc' : srsRowLen j + 1 ≤ i := by omega
    have := Nat.mul_le_mul hc' (Nat.succ_le_succ hc')
    simp only [Nat.succ_eq_add_one] at this
    linarith

/-- Position `q` (counted from the centre) lies in one of the legs `k, k+1, ...`. -/
theorem tail (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
    q ≤ srsLegTail n k ↔ k * (k + 2 * q - 1) ≤ 2 * n := by
  unfold srsLegTail
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  have e1 : c + 1 + 2 * (p + 1) - 1 = c + 2 * p + 2 := by omega
  rw [e1]
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (c + 1)
  have hL : (c + 1) * (c + 2 * p + 2) = (c + 1) * (c + 1 + 1) + 2 * (p * (c + 1)) := by ring
  by_cases h : 1 ≤ c + 1 ∧ (c + 1) * (c + 1 + 1) ≤ 2 * n
  · rw [if_pos h, Nat.le_div_iff_mul_le (by omega : 0 < 2 * (c + 1))]
    have hP : (p + 1) * (2 * (c + 1)) = 2 * (p * (c + 1)) + 2 * (c + 1) := by ring
    rw [hP, hL]
    have h2 := h.2
    generalize (c + 1) * (c + 1 + 1) = R at ht h2 ⊢
    generalize p * (c + 1) = M
    omega
  · rw [if_neg h]
    constructor
    · intro h0
      omega
    · intro h0
      exfalso
      apply h
      refine ⟨by omega, ?_⟩
      rw [hL] at h0
      omega

theorem anti (n k : ℕ) (hk : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have h1 := (tail n (k + 1) _ (by omega) h).mp le_rfl
    apply (tail n k _ hk h).mpr
    refine le_trans ?_ h1
    exact Nat.mul_le_mul (by omega) (by omega)

theorem anti' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (anti n m (by omega)) ih

theorem eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with h0 | h0
    · omega
    · exact (h x h0).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · omega
    · exact (h y h0).mpr le_rfl

theorem T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

/-- Every part is at least `B` as soon as every positive run of the list has at least `B` entries
(`c` entries of the current run, with sum `acc`, have already been read). -/

theorem flen (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).length =
      ∑ i ∈ Finset.range r, f (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

/-- Entry `t` of a list of blocks lies in block `j + 1` when `t` is between the partial sums. -/
theorem fget (f : ℕ → ℕ) (g : ℕ → ℤ) : ∀ r j t : ℕ, j < r →
    ∑ i ∈ Finset.range j, f (i + 1) ≤ t → t < ∑ i ∈ Finset.range (j + 1), f (i + 1) →
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).getD t 0 =
      g (j + 1) := by
  intro r
  induction r with
  | zero => intro j t hj; omega
  | succ r ih =>
    intro j t hj h1 h2
    rw [List.range_succ, List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]
    have hlen := flen f g r
    by_cases hjr : j < r
    · have hmono : ∑ i ∈ Finset.range (j + 1), f (i + 1) ≤ ∑ i ∈ Finset.range r, f (i + 1) :=
        Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr (by omega))
      rw [List.getD_append _ _ _ _ (by rw [hlen]; omega)]
      exact ih j t hjr h1 h2
    · have hjr' : j = r := by omega
      subst hjr'
      rw [Finset.sum_range_succ] at h2
      rw [List.getD_append_right _ _ _ _ (by rw [hlen]; exact h1), hlen]
      exact List.getD_replicate _ (by omega)

/-- For `n = 2^s m` with `m` odd, the width of leg `j` is the number of divisors `d` of `m` with
`d ≤ j < 2^(s+1) d`. -/
theorem width (s m j : ℕ) (hm : m % 2 = 1) (hj : j ≤ 2 ^ s * m) :
    srsLegWidth (2 ^ s * m) j =
      ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
  unfold srsLegWidth
  have h : ∀ i : ℕ, (if i % 2 = 1 then a237048 (2 ^ s * m) i else -a237048 (2 ^ s * m) i) =
      (if i % 2 = 1 ∧ i ∣ 2 ^ s * m then (1 : ℤ) else 0) -
        (if i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2) then 1 else 0) := by
    intro i
    unfold a237048
    by_cases h1 : i % 2 = 1
    · have h0 : ¬ (i % 2 = 0) := by omega
      simp [h1, h0]
    · have h0 : i % 2 = 0 := by omega
      simp [h1, h0]
  rw [Finset.sum_congr rfl (fun i _ => h i), Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have hp : 0 < 2 ^ s := by positivity
  have hM : 2 ^ (s + 1) = 2 * 2 ^ s := by
    rw [pow_succ]
    ring
  have hodd : ∀ i c : ℕ, m = i * c → i % 2 = 1 := by
    intro i c hc
    by_contra ho
    have h0 : i % 2 = 0 := by omega
    rw [hc, Nat.mul_mod, h0] at hm
    simp at hm
  have c1 : (Finset.Icc 1 j).filter (fun i => i % 2 = 1 ∧ i ∣ 2 ^ s * m) =
      m.divisors.filter (fun d => d ≤ j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨_, h2⟩, h3, h4⟩
      have hc : Nat.Coprime i 2 := by
        rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      exact ⟨⟨(Nat.Coprime.pow_right s hc).dvd_of_dvd_mul_left h4, by omega⟩, h2⟩
    · rintro ⟨⟨h1, _⟩, h3⟩
      obtain ⟨c, hc⟩ := h1
      refine ⟨⟨?_, h3⟩, hodd i c hc, Dvd.dvd.mul_left ⟨c, hc⟩ (2 ^ s)⟩
      rcases Nat.eq_zero_or_pos i with h0 | h0
      · subst h0
        omega
      · exact h0
  have c2 : (Finset.Icc 1 j).filter (fun i => i % 2 = 0 ∧ i ∣ (2 ^ s * m - i / 2)) =
      (m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).image (fun d => 2 ^ (s + 1) * d) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3, h4⟩
      obtain ⟨h, rfl⟩ : ∃ h, i = 2 * h := ⟨i / 2, by omega⟩
      rw [show 2 * h / 2 = h from by omega] at h4
      obtain ⟨t, ht⟩ := h4
      have e : 2 ^ s * m = 2 * h * t + h := by omega
      have e2 : h * (2 * t + 1) = 2 ^ s * m := by
        rw [e]
        ring
      have hcop : Nat.Coprime (2 ^ s) (2 * t + 1) := by
        apply Nat.Coprime.pow_left
        rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
        omega
      obtain ⟨d, rfl⟩ : 2 ^ s ∣ h := hcop.dvd_of_dvd_mul_right ⟨m, e2⟩
      have e3 : 2 ^ s * (d * (2 * t + 1)) = 2 ^ s * m := by
        rw [← e2]
        ring
      have e4 : d * (2 * t + 1) = m := Nat.eq_of_mul_eq_mul_left hp e3
      refine ⟨d, ⟨⟨⟨2 * t + 1, e4.symm⟩, by omega⟩, ?_⟩, ?_⟩
      · rw [hM]
        have : 2 * 2 ^ s * d = 2 * (2 ^ s * d) := by ring
        omega
      · rw [hM]
        ring
    · rintro ⟨d, ⟨⟨⟨c, hc⟩, _⟩, h3⟩, rfl⟩
      have hc1 : c % 2 = 1 := hodd c d (by rw [hc]; ring)
      have hd1 : 1 ≤ d := by
        rcases Nat.eq_zero_or_pos d with h0 | h0
        · subst h0
          omega
        · exact h0
      have e : 2 ^ (s + 1) * d = 2 * (2 ^ s * d) := by
        rw [hM]
        ring
      have hpd : 1 ≤ 2 ^ s * d := Nat.mul_pos hp hd1
      refine ⟨⟨by omega, h3⟩, by omega, ?_⟩
      obtain ⟨u, hu⟩ : ∃ u, c = 2 * u + 1 := ⟨c / 2, by omega⟩
      rw [e, show 2 * (2 ^ s * d) / 2 = 2 ^ s * d from by omega]
      refine ⟨u, ?_⟩
      apply Nat.sub_eq_of_eq_add
      rw [hc, hu]
      ring
  have hinj : Function.Injective (fun d : ℕ => 2 ^ (s + 1) * d) := fun a b hab =>
    Nat.eq_of_mul_eq_mul_left (by positivity) hab
  rw [c1, c2, Finset.card_image_of_injective _ hinj]
  have hMd : ∀ d : ℕ, d ≤ 2 ^ (s + 1) * d := fun d => Nat.le_mul_of_pos_left d (by positivity)
  have hs := Finset.card_filter_add_card_filter_not (s := m.divisors.filter (fun d => d ≤ j))
    (fun d => 2 ^ (s + 1) * d ≤ j)
  rw [Finset.filter_filter, Finset.filter_filter] at hs
  have e1 : m.divisors.filter (fun d => d ≤ j ∧ 2 ^ (s + 1) * d ≤ j) =
      m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j) := by
    apply Finset.filter_congr
    intro d _
    have := hMd d
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨by omega, h⟩
  have e2 : m.divisors.filter (fun d => d ≤ j ∧ ¬ 2 ^ (s + 1) * d ≤ j) =
      m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d) := by
    apply Finset.filter_congr
    intro d _
    constructor
    · exact fun h => ⟨h.1, by omega⟩
    · exact fun h => ⟨h.1, by omega⟩
  rw [e1, e2] at hs
  have hs' : ((m.divisors.filter (fun d => d ≤ j)).card : ℤ) =
      ((m.divisors.filter (fun d => 2 ^ (s + 1) * d ≤ j)).card : ℤ) +
        ((m.divisors.filter (fun d => d ≤ j ∧ j < 2 ^ (s + 1) * d)).card : ℤ) := by
    exact_mod_cast hs.symm
  linarith

theorem T1 (n : ℕ) : srsLegTail n 1 = n := by
  apply eq
  intro q hq
  rw [tail _ _ _ le_rfl hq]
  omega

/-- The tail at a divisor `d` of the odd part. -/
theorem Td (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) d = (2 ^ (s + 1) * c + 1 - d) / 2 := by
  apply eq
  intro q hq
  rw [tail _ _ _ hd hq, show 2 * (2 ^ s * (d * c)) = d * (2 ^ (s + 1) * c) from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The tail at `2^(s+1) d`. -/
theorem TMd (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) = (c + 1 - 2 ^ (s + 1) * d) / 2 := by
  have hpos : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd
  apply eq
  intro q hq
  rw [tail _ _ _ hpos hq, show 2 * (2 ^ s * (d * c)) = 2 ^ (s + 1) * d * c from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < 2 ^ (s + 1) * d)]
  omega

theorem cum (n : ℕ) : ∀ i : ℕ,
    ∑ u ∈ Finset.range i, (srsLegTail n (u + 1) - srsLegTail n (u + 1 + 1)) + srsLegTail n (i + 1) =
      srsLegTail n 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := anti n (i + 1) (by omega)
    omega

/-- Every entry of the half list is the width of the leg containing it. -/
theorem Hget (n t : ℕ) (ht : t < n) :
    ∃ j, 1 ≤ j ∧ j ≤ srsRowLen n ∧ srsLegTail n (j + 1) < n - t ∧ n - t ≤ srsLegTail n j ∧
      (srsWidthsHalf n).getD t 0 = srsLegWidth n j := by
  have hrow := row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := T0 _ _ hrow.2
  have hex : ∃ j', srsLegTail n (j' + 1) < n - t := ⟨srsRowLen n, by omega⟩
  have hT1 := T1 n
  have hj0 : Nat.find hex ≠ 0 := by
    intro h
    have := Nat.find_spec hex
    rw [h, zero_add] at this
    omega
  obtain ⟨j, hj⟩ : ∃ j, Nat.find hex = j + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hspec := Nat.find_spec hex
  have hmin := Nat.find_min hex (show j < Nat.find hex by omega)
  have hle := Nat.find_le (h := hex) (show srsLegTail n (srsRowLen n + 1) < n - t by omega)
  rw [hj] at hspec hle
  refine ⟨j + 1, by omega, hle, hspec, by omega, ?_⟩
  have c1 := cum n j
  have c2 := cum n (j + 1)
  exact fget (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n) j t (by omega) (by omega) (by omega)

theorem Hlen (n : ℕ) : (srsWidthsHalf n).length = n := by
  have hrow := row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := T0 _ _ hrow.2
  have c := cum n (srsRowLen n)
  have hT1 := T1 n
  have := flen (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n)
  show (((List.range (srsRowLen n)).map fun idx => List.replicate
    (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1)) (srsLegWidth n (idx + 1))).flatten).length = n
  rw [this]
  omega

/-- Number of divisors of the odd part that are "active" at distance `x` from the centre. -/
def w (s m x : ℕ) : ℕ :=
  (m.divisors.filter (fun d => srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧
    x ≤ srsLegTail (2 ^ s * m) d)).card

theorem Hval (s m t : ℕ) (hm : m % 2 = 1) (ht : t < 2 ^ s * m) :
    (srsWidthsHalf (2 ^ s * m)).getD t 0 = (w s m (2 ^ s * m - t) : ℤ) := by
  obtain ⟨j, hj1, hjr, h1, h2, hv⟩ := Hget (2 ^ s * m) t ht
  have hjn : j ≤ 2 ^ s * m := by
    have h := (le (2 ^ s * m) j).mp hjr
    by_contra hc
    have := Nat.mul_le_mul (show 2 ^ s * m + 1 ≤ j by omega) (show 2 ≤ j + 1 by omega)
    omega
  rw [hv, width s m j hm hjn]
  unfold w
  have hcongr : ∀ d ∈ m.divisors, (d ≤ j ∧ j < 2 ^ (s + 1) * d) ↔
      (srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < 2 ^ s * m - t ∧
        2 ^ s * m - t ≤ srsLegTail (2 ^ s * m) d) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hMd1 : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd1
    constructor
    · rintro ⟨a1, a2⟩
      have b1 := anti' (2 ^ s * m) d hd1 j a1
      have b2 := anti' (2 ^ s * m) (j + 1) (by omega) (2 ^ (s + 1) * d) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨a1, a2⟩
      constructor
      · by_contra hc
        have := anti' (2 ^ s * m) (j + 1) (by omega) d (by omega)
        omega
      · by_contra hc
        have := anti' (2 ^ s * m) (2 ^ (s + 1) * d) hMd1 j (by omega)
        omega
  rw [Finset.filter_congr hcongr]

theorem tget (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

theorem wle (s m x : ℕ) (h : 0 < w s m x) : x ≤ 2 ^ s * m := by
  unfold w at h
  rw [Finset.card_pos] at h
  obtain ⟨d, hd⟩ := h
  rw [Finset.mem_filter] at hd
  have := anti' (2 ^ s * m) 1 le_rfl d (Nat.pos_of_mem_divisors hd.1)
  rw [T1] at this
  omega

/-- Every entry of the full list, in terms of its distance from the centre. -/
theorem Fval (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      (w s m (if t < 2 ^ s * m then 2 ^ s * m - t else t + 2 - 2 ^ s * m) : ℤ) := by
  have hlen := Hlen (2 ^ s * m)
  show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).getD t 0 = _
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht, List.getD_append _ _ _ _ (by rw [hlen]; exact ht)]
    exact Hval s m t hm ht
  · rw [if_neg ht, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, tget]
    by_cases h2 : t - 2 ^ s * m + 1 < 2 ^ s * m
    · rw [List.getD_reverse _ (by rw [hlen]; exact h2), hlen,
        Hval s m _ hm (by omega)]
      rw [show 2 ^ s * m - (2 ^ s * m - 1 - (t - 2 ^ s * m + 1)) = t + 2 - 2 ^ s * m from by omega]
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse, hlen]; omega)]
      have hz : w s m (t + 2 - 2 ^ s * m) = 0 := by
        by_contra hne
        have := wle s m _ (Nat.pos_of_ne_zero hne)
        omega
      rw [hz]
      rfl

theorem sdmem (n d : ℕ) (hn : 1 ≤ n) : d ∈ sortedDivisors n ↔ 1 ≤ d ∧ d ∣ n := by
  unfold sortedDivisors
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.2), h⟩

theorem sdpw (n : ℕ) : (sortedDivisors n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem sdnd (n : ℕ) : (sortedDivisors n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem sdhead (n : ℕ) (hn : 1 ≤ n) : ∃ tl, sortedDivisors n = 1 :: tl := by
  have h1 : 1 ∈ sortedDivisors n := (sdmem n 1 hn).mpr ⟨le_rfl, one_dvd n⟩
  have hpw := sdpw n
  have hmem := fun x => sdmem n x hn
  generalize sortedDivisors n = D at h1 hpw hmem
  cases D with
  | nil => simp at h1
  | cons x tl =>
    have hx1 := ((hmem x).mp List.mem_cons_self).1
    rcases List.mem_cons.mp h1 with h | h
    · exact ⟨tl, by rw [← h]⟩
    · have := (List.pairwise_cons.mp hpw).1 1 h
      omega

theorem sdfin (n : ℕ) (hn : 1 ≤ n) : (sortedDivisors n).toFinset = n.divisors := by
  ext d
  rw [List.mem_toFinset, sdmem n d hn, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · exact fun h => ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), h.1⟩

theorem covmap (iv : ℕ → ℤ × ℤ) (z : ℤ) : ∀ ds : List ℕ, ds.Nodup →
    cov (ds.map iv) z =
      ((ds.toFinset.filter (fun d => (iv d).1 < z ∧ z ≤ (iv d).2)).card : ℤ)
  | [], _ => by simp [cov]
  | d :: ds, h => by
    rw [List.nodup_cons] at h
    show (if (iv d).1 < z ∧ z ≤ (iv d).2 then 1 else 0) + cov (ds.map iv) z = _
    rw [covmap iv z ds h.2, List.toFinset_cons, Finset.filter_insert]
    by_cases hc : (iv d).1 < z ∧ z ≤ (iv d).2
    · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (fun hm =>
        h.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1))]
      push_cast
      ring
    · rw [if_neg hc, if_neg hc]
      ring

/-- Right end of the interval of the divisor `d` (signed distance from the centre). -/
def Az (s m d : ℕ) : ℤ := (((2 ^ (s + 1) * (m / d) : ℕ) : ℤ) + 1 - (d : ℤ)) / 2

/-- Left end (exclusive) of the interval of the divisor `d`. -/
def Bz (s m d : ℕ) : ℤ := (((m / d : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2

theorem par (d c : ℕ) (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2] at h ⊢

theorem ev (s x : ℕ) : (2 ^ (s + 1) * x) % 2 = 0 := by
  rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ s), Nat.mul_assoc]
  omega

/-- Arithmetic of the intervals of two divisors `d < d'` of the odd number `m`. -/
theorem J (s d c d' c' : ℕ) (hm : (d * c) % 2 = 1) (he : d * c = d' * c') (h : d < d')
    (hd1 : 1 ≤ d) :
    Az s (d * c) d' < Az s (d * c) d ∧
      Bz s (d * c) d' < Bz s (d * c) d ∧
      (Az s (d * c) d' < Bz s (d * c) d ↔ 2 ^ (s + 1) * d < d') := by
  have hp := par d c hm
  have hp' := par d' c' (by rw [← he]; exact hm)
  have hc'1 : 1 ≤ c' := by
    rcases Nat.eq_zero_or_pos c' with h0 | h0
    · rw [h0] at hp'
      omega
    · exact h0
  have hcc : c' < c := by
    by_contra hc
    have h1 : d * c ≤ d * c' := Nat.mul_le_mul_left d (by omega)
    have h2 : d * c' < d' * c' := Nat.mul_lt_mul_of_pos_right h hc'1
    omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have e2 : (d * c) / d' = c' := by rw [he]; exact Nat.mul_div_cancel_left c' (by omega)
  have m1 : 2 ^ (s + 1) * (c' + 1) ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_left _ hcc
  have m2 : 2 ^ (s + 1) * (d + 1) ≤ 2 ^ (s + 1) * d' := Nat.mul_le_mul_left _ h
  rw [Nat.mul_add, Nat.mul_one] at m1 m2
  have v1 := ev s c
  have v2 := ev s c'
  have v3 := ev s d
  have v4 := ev s d'
  unfold Az Bz
  rw [e1, e2]
  refine ⟨by omega, by omega, ?_⟩
  constructor
  · intro hlt
    by_contra hge
    have h3 : c * d ≤ c' * (2 ^ (s + 1) * d) := by
      calc c * d = d' * c' := by rw [← he]; ring
        _ ≤ (2 ^ (s + 1) * d) * c' := Nat.mul_le_mul_right c' (by omega)
        _ = c' * (2 ^ (s + 1) * d) := by ring
    have h4 : c ≤ 2 ^ (s + 1) * c' := by
      apply Nat.le_of_mul_le_mul_right (c := d) _ hd1
      calc c * d ≤ c' * (2 ^ (s + 1) * d) := h3
        _ = 2 ^ (s + 1) * c' * d := by ring
    omega
  · intro hlt
    have h3 : 2 ^ (s + 1) * c' * d < c * d := by
      calc 2 ^ (s + 1) * c' * d = c' * (2 ^ (s + 1) * d) := by ring
        _ < c' * d' := Nat.mul_lt_mul_of_pos_left hlt hc'1
        _ = c * d := by rw [Nat.mul_comm c d, he]; ring
    have h4 : 2 ^ (s + 1) * c' < c := Nat.lt_of_mul_lt_mul_right h3
    omega

theorem Jpos (s d c : ℕ) (hm : (d * c) % 2 = 1) (hd1 : 1 ≤ d) :
    Bz s (d * c) d < Az s (d * c) d ∧
      2 * (Az s (d * c) d - Bz s (d * c) d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((d * c / d : ℕ) : ℤ)) := by
  have hp := par d c hm
  have hc1 : 1 ≤ c := by omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have m1 : 2 * c ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_right c hM
  have m2 : 2 * d ≤ 2 ^ (s + 1) * d := Nat.mul_le_mul_right d hM
  have v1 := ev s c
  have v3 := ev s d
  unfold Az Bz
  rw [e1]
  constructor
  · omega
  · have hA : (((2 ^ (s + 1) * c : ℕ) : ℤ) + 1 - (d : ℤ)) / 2 * 2 = ((2 ^ (s + 1) * c : ℕ) : ℤ) + 1 - d := by
      omega
    have hB : (((c : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2 * 2 = (c : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ) := by
      omega
    push_cast at hA hB ⊢
    linear_combination hA - hB

/-- The interval of the divisor `d` of the odd part. -/
def ivJ (s m d : ℕ) : ℤ × ℤ := (Bz s m d, Az s m d)

theorem dir (s d c x : ℕ) (hd1 : 1 ≤ d) (hx : 1 ≤ x) (z : ℤ) (hz : z = x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (Bz s (d * c) d < z ∧ z ≤ Az s (d * c) d) := by
  rw [TMd s d c hd1, Td s d c hd1]
  unfold Az Bz
  rw [Nat.mul_div_cancel_left c hd1]
  omega

theorem mir (s d c x : ℕ) (hm : (d * c) % 2 = 1) (hx : 1 ≤ x) (z : ℤ) (hz : z = 2 - x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (Bz s (d * c) c < z ∧ z ≤ Az s (d * c) c) := by
  have hp := par d c hm
  have hd1 : 1 ≤ d := by omega
  have hc1 : 1 ≤ c := by omega
  have v1 := ev s c
  have v3 := ev s d
  rw [TMd s d c hd1, Td s d c hd1]
  unfold Az Bz
  rw [Nat.mul_div_cancel d hc1]
  omega

/-- Every entry of the full list is the coverage of the intervals at its signed position. -/
theorem F1 (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      cov ((sortedDivisors m).map (ivJ s m)) (((2 ^ s * m : ℕ) : ℤ) - t) := by
  have hm1 : 1 ≤ m := by omega
  rw [Fval s m t hm, covmap _ _ _ (sdnd m),
    sdfin m hm1]
  unfold w
  congr 1
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht]
    congr 1
    apply Finset.filter_congr
    intro d hd
    obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    exact dir s d c _ hd1 (by omega) _ (by push_cast [Nat.cast_sub ht.le]; ring)
  · rw [if_neg ht]
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
      obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd.1).1
      have hp := par d c hm
      beta_reduce
      rw [Nat.mul_div_cancel_left c (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro_left d rfl, by omega⟩,
        (mir s d c _ hm (by omega) _ (by omega)).mp hd.2⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      obtain ⟨f, hf⟩ := (Nat.mem_divisors.mp he.1).1
      rw [Nat.mul_comm] at hf
      subst hf
      have hp := par f e hm
      beta_reduce
      rw [Nat.mul_div_cancel f (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro e rfl, by omega⟩,
        (mir s f e _ hm (by omega) _ (by omega)).mpr he.2⟩
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)

theorem full (s m : ℕ) (hm : m % 2 = 1) :
    srsWidthsFull (2 ^ s * m) = sw ((sortedDivisors m).map (ivJ s m))
      ((2 ^ s * m : ℕ) : ℤ) (2 * (2 ^ s * m) - 1) := by
  have hlen := Hlen (2 ^ s * m)
  have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
  apply List.ext_getElem
  · show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).length = _
    unfold sw
    rw [List.length_append, List.length_tail, List.length_reverse, hlen, List.length_map,
      List.length_range]
    omega
  · intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, F1 s m i hm]
    simp only [sw, List.getElem_map, List.getElem_range]

/-- Cluster sums of a list of naturals scanned with a gap relation. -/
def scan (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ℤ → ℕ → List ℕ → List ℤ
  | acc, _, [] => [acc]
  | acc, last, y :: ys => if R last y then acc :: scan R g (g y) y ys
      else scan R g (acc + g y) y ys

theorem cls (iv : ℕ → ℤ × ℤ) (R : ℕ → ℕ → Bool) (P : ℕ → Prop)
    (H : ∀ x y, P x → P y → x < y → ((iv y).2 < (iv x).1 ↔ R x y = true)) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ), (last :: ys).Pairwise (· < ·) →
      (∀ x ∈ last :: ys, P x) →
      clI acc (iv last).1 (ys.map iv) =
        scan R (fun y => (iv y).2 - (iv y).1) acc last ys := by
  intro ys
  induction ys with
  | nil => intro acc last _ _; rfl
  | cons y ys ih =>
    intro acc last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hiff := H last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly
    show (if (iv y).2 < (iv last).1 then acc :: clI ((iv y).2 - (iv y).1) (iv y).1 (ys.map iv)
        else clI (acc + ((iv y).2 - (iv y).1)) (iv y).1 (ys.map iv)) =
      (if R last y then acc :: scan R (fun y => (iv y).2 - (iv y).1) ((iv y).2 - (iv y).1) y ys
        else scan R (fun y => (iv y).2 - (iv y).1) (acc + ((iv y).2 - (iv y).1)) y ys)
    by_cases hr : R last y = true
    · rw [if_pos (hiff.mpr hr), if_pos hr, ih _ _ hpw' hP']
    · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr, ih _ _ hpw' hP']

theorem vmap (iv : ℕ → ℤ × ℤ) (P : ℕ → Prop)
    (Hm : ∀ x y, P x → P y → x < y → (iv y).2 < (iv x).2 ∧ (iv y).1 < (iv x).1)
    (Hp : ∀ x, P x → (iv x).1 < (iv x).2) :
    ∀ (ys : List ℕ) (last : ℕ), (last :: ys).Pairwise (· < ·) → (∀ x ∈ last :: ys, P x) →
      Val ((last :: ys).map iv) := by
  intro ys
  induction ys with
  | nil =>
    intro last _ hP
    exact Hp last (hP last List.mem_cons_self)
  | cons y ys ih =>
    intro last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hm := Hm last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly
    exact ⟨Hp last (hP last List.mem_cons_self), hm.1, hm.2,
      ih y (List.pairwise_cons.mp hpw).2 hP'⟩

theorem Jm (s m d d' : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd' : d' ∣ m) (h : d < d')
    (hd1 : 1 ≤ d) :
    Az s m d' < Az s m d ∧
      Bz s m d' < Bz s m d ∧
      (Az s m d' < Bz s m d ↔ 2 ^ (s + 1) * d < d') := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨c', hc'⟩ := hd'
  exact J s d c d' c' hm hc' h hd1

theorem Jposm (s m d : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd1 : 1 ≤ d) :
    Bz s m d < Az s m d ∧
      2 * (Az s m d - Bz s m d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((m / d : ℕ) : ℤ)) := by
  obtain ⟨c, rfl⟩ := hd
  exact Jpos s d c hm hd1

/-- The parts of `SRS(2^s m)`: cluster sums over the sorted divisors of the odd part. -/
theorem parts (s m : ℕ) (hm : m % 2 = 1) (ds : List ℕ) (hD : sortedDivisors m = 1 :: ds) :
    prs 0 (srsWidthsFull (2 ^ s * m)) = scan (fun x y => decide (2 ^ (s + 1) * x < y))
      (fun d => Az s m d - Bz s m d)
      (Az s m 1 - Bz s m 1) 1 ds := by
  have hm1 : 1 ≤ m := by omega
  have hpw := sdpw m
  have hmem : ∀ x ∈ (1 :: ds), 1 ≤ x ∧ x ∣ m := fun x hx => by
    rw [← hD] at hx
    exact (sdmem m x hm1).mp hx
  rw [hD] at hpw
  have hA1 : Az s m 1 = ((2 ^ s * m : ℕ) : ℤ) := by
    unfold Az
    have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
      rw [pow_succ]
      ring
    rw [Nat.div_one, e]
    omega
  have hval := vmap (ivJ s m) (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := Jm s m x y hm hx.2 hy.2 hxy hx.1
      exact ⟨this.1, this.2.1⟩)
    (fun x hx => (Jposm s m x hm hx.2 hx.1).1) ds 1 hpw hmem
  have hcl := cls (ivJ s m) (fun x y => decide (2 ^ (s + 1) * x < y))
    (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := (Jm s m x y hm hx.2 hy.2 hxy hx.1).2.2
      rw [decide_eq_true_eq]
      exact this) ds (Az s m 1 - Bz s m 1) 1 hpw hmem
  show prs 0 (srsWidthsFull (2 ^ s * m)) = _
  rw [full s m hm, hD, List.map_cons, ← hA1]
  have hat := AT (ds.map (ivJ s m)) (Bz s m 1)
    (Az s m 1) (2 * (2 ^ s * m) - 1) hval (fun q hq => by
      have hq' : q ∈ (1 :: ds).map (ivJ s m) := hq
      rw [List.mem_map] at hq'
      obtain ⟨d, hd, rfl⟩ := hq'
      have hdm := hmem d hd
      have hle : 2 ^ (s + 1) * d ≤ 2 ^ (s + 1) * m :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hdm.2)
      have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
        rw [pow_succ]
        ring
      rw [hA1]
      show ((2 ^ s * m : ℕ) : ℤ) - Bz s m d ≤ _
      unfold Bz
      have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
      have hc1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm.2) hdm.1
      omega)
  exact hat.trans hcl

/-- The interval `(-B e, -e]` attached to `e`. -/
def ivT (B e : ℕ) : ℤ × ℤ := (-((B * e : ℕ) : ℤ), -(e : ℤ))

/-- Sweeping the intervals `(-B e, -e]` of an increasing list gives its `B`-dense cluster sums. -/
theorem TS (B : ℕ) (hB : 2 ≤ B) (x : ℕ) (ys : List ℕ) (n : ℕ)
    (hpw : (x :: ys).Pairwise (· < ·)) (h1 : ∀ e ∈ x :: ys, 1 ≤ e)
    (hn : ∀ e ∈ x :: ys, ((B * e : ℕ) : ℤ) - x ≤ n) :
    prs 0 (sw ((x :: ys).map (ivT B)) (-(x : ℤ)) n) =
      scan (fun a b => decide (B * a < b)) (fun e => ((B * e : ℕ) : ℤ) - e)
        (((B * x : ℕ) : ℤ) - x) x ys := by
  have hval := vmap (ivT B) (fun e => 1 ≤ e)
    (fun a b ha hb hab => by
      have := Nat.mul_lt_mul_of_pos_left hab (by omega : 0 < B)
      show -(b : ℤ) < -(a : ℤ) ∧ -((B * b : ℕ) : ℤ) < -((B * a : ℕ) : ℤ)
      omega)
    (fun a ha => by
      have := Nat.mul_le_mul_right a hB
      show -((B * a : ℕ) : ℤ) < -(a : ℤ)
      omega) ys x hpw h1
  have hcl := cls (ivT B) (fun a b => decide (B * a < b)) (fun e => 1 ≤ e)
    (fun a b ha hb hab => by
      rw [decide_eq_true_eq]
      show -(b : ℤ) < -((B * a : ℕ) : ℤ) ↔ B * a < b
      omega) ys (((B * x : ℕ) : ℤ) - x) x hpw h1
  have hat := AT (ys.map (ivT B)) (-((B * x : ℕ) : ℤ)) (-(x : ℤ)) n hval
    (fun q hq => by
      have hq' : q ∈ (x :: ys).map (ivT B) := hq
      rw [List.mem_map] at hq'
      obtain ⟨e, he, rfl⟩ := hq'
      have := hn e he
      show -(x : ℤ) - -((B * e : ℕ) : ℤ) ≤ n
      omega)
  have hw : (fun y => (ivT B y).2 - (ivT B y).1) =
      (fun e : ℕ => ((B * e : ℕ) : ℤ) - e) := by
    funext y
    show -(y : ℤ) - -((B * y : ℕ) : ℤ) = ((B * y : ℕ) : ℤ) - y
    ring
  rw [hw] at hcl
  rw [← hcl]
  refine Eq.trans hat ?_
  show clI (-(x : ℤ) - -((B * x : ℕ) : ℤ)) _ _ = _
  rw [show -(x : ℤ) - -((B * x : ℕ) : ℤ) = ((B * x : ℕ) : ℤ) - x from by ring]
  rfl

theorem dvs (s m : ℕ) (hm : m % 2 = 1) :
    (2 ^ (s + 1) * m).divisors = (2 ^ s * m).divisors ∪
      m.divisors.image (fun d => 2 ^ (s + 1) * d) := by
  have hm0 : m ≠ 0 := by omega
  ext e
  simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨he, _⟩
    obtain ⟨y, z, hy, hz, rfl⟩ := (Nat.dvd_mul).mp he
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hy
    by_cases h : i ≤ s
    · left
      exact ⟨Nat.mul_dvd_mul (pow_dvd_pow 2 h) hz, Nat.mul_ne_zero (by positivity) hm0⟩
    · right
      have hi' : i = s + 1 := by omega
      subst hi'
      exact ⟨z, ⟨hz, hm0⟩, rfl⟩
  · rintro (⟨h, _⟩ | ⟨d, ⟨hd, _⟩, rfl⟩)
    · exact ⟨dvd_trans h (Nat.mul_dvd_mul_right (pow_dvd_pow 2 (Nat.le_succ s)) m),
        Nat.mul_ne_zero (by positivity) hm0⟩
    · exact ⟨Nat.mul_dvd_mul_left _ hd, Nat.mul_ne_zero (by positivity) hm0⟩

/-- Divisors `e` of `2^s m` with `e ≤ j < 2e` correspond to divisors `d` of `m` with
`d ≤ j < 2^(s+1) d` (stated for the intervals `(-B e, -e]`). -/
theorem CNT (m : ℕ) (hm : m % 2 = 1) (z : ℤ) : ∀ s : ℕ,
    ((2 ^ s * m).divisors.filter (fun e => (ivT 2 e).1 < z ∧
      z ≤ (ivT 2 e).2)).card =
    (m.divisors.filter (fun d => (ivT (2 ^ (s + 1)) d).1 < z ∧
      z ≤ (ivT (2 ^ (s + 1)) d).2)).card := by
  intro s
  induction s with
  | zero => rw [pow_zero, one_mul, zero_add, pow_one]
  | succ s ih =>
    have hdisj : Disjoint (2 ^ s * m).divisors (m.divisors.image (fun d => 2 ^ (s + 1) * d)) := by
      rw [Finset.disjoint_left]
      intro e he he'
      rw [Finset.mem_image] at he'
      obtain ⟨d, _, rfl⟩ := he'
      have h1 := (Nat.mem_divisors.mp he).1
      rw [pow_succ, Nat.mul_assoc] at h1
      have h2 : 2 * d ∣ m := Nat.dvd_of_mul_dvd_mul_left (by positivity) h1
      have h3 : 2 ∣ m := dvd_trans (Dvd.intro d rfl) h2
      omega
    have hinj : Function.Injective (fun d : ℕ => 2 ^ (s + 1) * d) := fun a b hab =>
      Nat.eq_of_mul_eq_mul_left (by positivity) hab
    rw [dvs s m hm, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    have hdj : Disjoint
        (m.divisors.filter (fun d => (ivT (2 ^ (s + 1)) d).1 < z ∧
          z ≤ (ivT (2 ^ (s + 1)) d).2))
        (m.divisors.filter (fun d => (ivT 2 (2 ^ (s + 1) * d)).1 < z ∧
          z ≤ (ivT 2 (2 ^ (s + 1) * d)).2)) := by
      rw [Finset.disjoint_filter]
      intro d _ h1 h2
      have a1 : z ≤ -((2 ^ (s + 1) * d : ℕ) : ℤ) := h2.2
      have a2 : -((2 ^ (s + 1) * d : ℕ) : ℤ) < z := h1.1
      omega
    rw [← Finset.card_union_of_disjoint hdj, ← Finset.filter_or]
    congr 1
    apply Finset.filter_congr
    intro d _
    have e : 2 ^ (s + 1 + 1) * d = 2 * (2 ^ (s + 1) * d) := by
      rw [pow_succ]
      ring
    show (-((2 ^ (s + 1) * d : ℕ) : ℤ) < z ∧ z ≤ -(d : ℤ) ∨
      -((2 * (2 ^ (s + 1) * d) : ℕ) : ℤ) < z ∧ z ≤ -((2 ^ (s + 1) * d : ℕ) : ℤ)) ↔
      (-((2 ^ (s + 1 + 1) * d : ℕ) : ℤ) < z ∧ z ≤ -(d : ℤ))
    rw [e]
    have : d ≤ 2 ^ (s + 1) * d := Nat.le_mul_of_pos_left d (by positivity)
    omega

/-- The 2-dense sublist sums of all divisors are the `2^(s+1)`-dense cluster sums of the odd
divisors, each multiplied by `2^(s+1) - 1`. -/
theorem T2 (s m : ℕ) (hm : m % 2 = 1) (es ds : List ℕ)
    (hK : sortedDivisors (2 ^ s * m) = 1 :: es) (hD : sortedDivisors m = 1 :: ds) :
    scan (fun a b => decide (2 * a < b)) (fun e => ((2 * e : ℕ) : ℤ) - e)
      (((2 * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 es =
    scan (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 ds := by
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) hm1
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e2 : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
    rw [pow_succ]
    ring
  have hpwK := sdpw (2 ^ s * m)
  have hpwD := sdpw m
  have hmK : ∀ e ∈ (1 :: es), 1 ≤ e ∧ e ∣ 2 ^ s * m := fun e he => by
    rw [← hK] at he
    exact (sdmem _ e hk1).mp he
  have hmD : ∀ e ∈ (1 :: ds), 1 ≤ e ∧ e ∣ m := fun e he => by
    rw [← hD] at he
    exact (sdmem _ e hm1).mp he
  rw [hK] at hpwK
  rw [hD] at hpwD
  have t1 := TS 2 le_rfl 1 es (2 * (2 ^ s * m) - 1) hpwK (fun e he => (hmK e he).1)
    (fun e he => by
      have := Nat.le_of_dvd (by omega) (hmK e he).2
      omega)
  have t2 := TS (2 ^ (s + 1)) hM 1 ds (2 * (2 ^ s * m) - 1) hpwD
    (fun e he => (hmD e he).1)
    (fun e he => by
      have := Nat.mul_le_mul_left (2 ^ (s + 1)) (Nat.le_of_dvd (by omega) (hmD e he).2)
      omega)
  rw [← t1, ← t2]
  congr 1
  unfold sw
  apply List.map_congr_left
  intro t _
  rw [← hK, ← hD, covmap _ _ _ (sdnd _),
    covmap _ _ _ (sdnd _), sdfin _ hk1, sdfin _ hm1,
    CNT m hm _ s]

theorem slg (R : ℕ → ℕ → Bool) (g g' : ℕ → ℤ) : ∀ (ys : List ℕ) (acc acc' : ℤ) (last : ℕ),
    (scan R g acc last ys).length = (scan R g' acc' last ys).length
  | [], _, _, _ => rfl
  | y :: ys, acc, acc', last => by
    show (if R last y then acc :: scan R g (g y) y ys
        else scan R g (acc + g y) y ys).length =
      (if R last y then acc' :: scan R g' (g' y) y ys
        else scan R g' (acc' + g' y) y ys).length
    by_cases h : R last y = true
    · rw [if_pos h, if_pos h, List.length_cons, List.length_cons,
        slg R g g' ys (g y) (g' y) y]
    · rw [if_neg h, if_neg h]
      exact slg R g g' ys _ _ y

theorem cdg (g : ℕ → ℤ) : ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ),
    1 + countDenseGaps (last :: ys) =
      (scan (fun a b => decide (2 * a < b)) g acc last ys).length
  | [], _, _ => rfl
  | y :: ys, acc, last => by
    show 1 + ((if 2 * last < y then 1 else 0) + countDenseGaps (y :: ys)) =
      (if decide (2 * last < y) = true then
        acc :: scan (fun a b => decide (2 * a < b)) g (g y) y ys
        else scan (fun a b => decide (2 * a < b)) g (acc + g y) y ys).length
    by_cases h : 2 * last < y
    · rw [if_pos h, if_pos (decide_eq_true h), List.length_cons,
        ← cdg g ys (g y) y]
      omega
    · rw [if_neg h, if_neg (by simpa using h), ← cdg g ys (acc + g y) y]
      omega

theorem cpr : ∀ (L : List ℤ) (acc : ℤ) (inRun : Bool), 0 ≤ acc →
    (inRun = true ↔ 0 < acc) →
    (prs acc L).length = countPosRunsAux inRun L + (if 0 < acc then 1 else 0)
  | [], acc, inRun, _, _ => by
    show (if 0 < acc then [acc] else []).length = 0 + (if 0 < acc then 1 else 0)
    by_cases h : 0 < acc
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h]
      rfl
  | x :: xs, acc, inRun, h0, hr => by
    show (if 0 < x then prs (acc + x) xs
        else (if 0 < acc then [acc] else []) ++ prs 0 xs).length =
      (if 0 < x then (if inRun then 0 else 1) + countPosRunsAux true xs
        else countPosRunsAux false xs) + (if 0 < acc then 1 else 0)
    by_cases hx : 0 < x
    · rw [if_pos hx, if_pos hx, cpr xs (acc + x) true (by omega)
        ⟨fun _ => by omega, fun _ => rfl⟩, if_pos (by omega : 0 < acc + x)]
      by_cases ha : 0 < acc
      · rw [if_pos ha, hr.mpr ha]
        simp <;> omega
      · have : inRun = false := by
          cases inRun
          · rfl
          · exact absurd (hr.mp rfl) ha
        rw [if_neg ha, this]
        simp <;> omega
    · rw [if_neg hx, if_neg hx, List.length_append,
        cpr xs 0 false (le_refl _) ⟨fun h => by simp at h, fun h => by omega⟩]
      by_cases ha : 0 < acc
      · rw [if_pos ha, if_pos ha]
        simp <;> omega
      · rw [if_neg ha, if_neg ha]
        simp

theorem npnd (j : ℕ) (hj : 1 ≤ j) : srsNumParts j = numTwoDenseSublists j := by
  obtain ⟨s, m, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show j ≠ 0 by omega)
  have hm : m % 2 = 1 := Nat.odd_iff.mp hodd
  have hm1 : 1 ≤ m := by omega
  obtain ⟨ds, hD⟩ := sdhead m hm1
  obtain ⟨es, hK⟩ := sdhead (2 ^ s * m) hj
  have hNP : srsNumParts (2 ^ s * m) = (scan (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 ds).length := by
    have h1 := cpr (srsWidthsFull (2 ^ s * m)) 0 false (le_refl _)
      ⟨fun h => by simp at h, fun h => by omega⟩
    rw [if_neg (lt_irrefl _), Nat.add_zero, parts s m hm ds hD] at h1
    unfold srsNumParts
    rw [← h1]
    exact slg _ _ _ ds _ _ 1
  have hND : numTwoDenseSublists (2 ^ s * m) = (scan (fun a b => decide (2 ^ (s + 1) * a < b))
      (fun d => ((2 ^ (s + 1) * d : ℕ) : ℤ) - d) (((2 ^ (s + 1) * 1 : ℕ) : ℤ) - (1 : ℕ)) 1 ds).length := by
    unfold numTwoDenseSublists
    rw [if_neg (by omega), hK, cdg (fun e => ((2 * e : ℕ) : ℤ) - e)
      es (((2 * 1 : ℕ) : ℤ) - (1 : ℕ)) 1, T2 s m hm es ds hK hD]
  rw [hNP, hND]

theorem t1 (n j : ℕ) (hj : 1 ≤ j) : 1 ≤ srsLegTail n j ↔ j * (j + 1) ≤ 2 * n := by
  rw [tail n j 1 hj le_rfl, show j + 2 * 1 - 1 = j + 1 from by omega]

theorem t2 (n j : ℕ) (hj : 1 ≤ j) : 2 ≤ srsLegTail n j ↔ j * (j + 3) ≤ 2 * n := by
  rw [tail n j 2 hj (by norm_num), show j + 2 * 2 - 1 = j + 3 from by omega]

theorem chain (d' A : ℕ) (hle : d' ≤ 2 * A) :
    ∀ s : ℕ, A + 1 ≤ 2 ^ s * d' → ∃ i, i ≤ s ∧ A + 1 ≤ 2 ^ i * d' ∧ 2 ^ i * d' ≤ 2 * A := by
  intro s
  induction s with
  | zero =>
    intro h
    exact ⟨0, le_rfl, h, by simpa using hle⟩
  | succ s ih =>
    intro h
    by_cases h' : A + 1 ≤ 2 ^ s * d'
    · obtain ⟨i, hi, h3, h4⟩ := ih h'
      exact ⟨i, by omega, h3, h4⟩
    · refine ⟨s + 1, le_rfl, h, ?_⟩
      have e : 2 ^ (s + 1) * d' = 2 * (2 ^ s * d') := by
        rw [pow_succ]
        ring
      omega

/-- Width 0 at the centre and positive width next to it: `k = D (2 D + 1)` with no divisor strictly
between `D` and `2 D + 1`. -/
theorem fwd (s m : ℕ) (hm : m % 2 = 1) (h1 : w s m 1 = 0)
    (h2 : 0 < w s m 2) :
    ∃ D, 1 ≤ D ∧ 2 ^ s * m = D * (2 * D + 1) ∧ ∀ e, e ∣ 2 ^ s * m → ¬ (D < e ∧ e < 2 * D + 1) := by
  unfold w at h1 h2
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
  rw [Finset.card_pos] at h2
  obtain ⟨d, hd⟩ := h2
  rw [Finset.mem_filter] at hd
  obtain ⟨hdm, hd1, hd2⟩ := hd
  have hdpos : 1 ≤ d := Nat.pos_of_mem_divisors hdm
  obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hdm).1
  have hp := par d c hm
  have hT := TMd s d c hdpos
  have hev := ev s d
  have hn1 := h1 hdm
  have hc : c = 2 ^ (s + 1) * d + 1 := by
    have h3 : ¬ srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < 1 := fun h => hn1 ⟨h, by omega⟩
    rw [hT] at h3 hd1
    omega
  have hMD : 2 ^ (s + 1) * d = 2 * (2 ^ s * d) := by
    rw [pow_succ]
    ring
  have hKD : 2 ^ s * (d * c) = 2 ^ s * d * (2 * (2 ^ s * d) + 1) := by
    rw [hc, hMD]
    ring
  refine ⟨2 ^ s * d, Nat.mul_pos (by positivity) hdpos, hKD, ?_⟩
  rintro e he ⟨hlo, hhi⟩
  have he0 : e ≠ 0 := by omega
  obtain ⟨i, d', hodd', rfl⟩ := Nat.exists_eq_two_pow_mul_odd he0
  have hd'1 : 1 ≤ d' := by
    have := Nat.odd_iff.mp hodd'
    omega
  have hd'm : d' ∣ d * c := by
    have hcop : Nat.Coprime d' (2 ^ s) := Nat.Coprime.pow_right s (Nat.coprime_two_right.mpr hodd')
    exact hcop.dvd_of_dvd_mul_left (Dvd.dvd.trans (Dvd.intro_left _ rfl) he)
  have hi : i ≤ s := by
    have h2i : 2 ^ i ∣ 2 ^ s * (d * c) := Dvd.dvd.trans (Dvd.intro _ rfl) he
    have hcop : Nat.Coprime (2 ^ i) (d * c) :=
      Nat.Coprime.pow_left i (Nat.coprime_two_left.mpr (Nat.odd_iff.mpr hm))
    exact (Nat.pow_dvd_pow_iff_le_right (by norm_num)).mp (hcop.dvd_of_dvd_mul_right h2i)
  have hs : 2 ^ s = 2 ^ (s - i) * 2 ^ i := by
    rw [← pow_add, Nat.sub_add_cancel hi]
  have hE : 2 ^ (s + 1) * d' = 2 * 2 ^ (s - i) * (2 ^ i * d') := by
    rw [pow_succ, hs]
    ring
  have hP : 1 ≤ 2 ^ (s - i) := Nat.one_le_pow _ _ (by norm_num)
  have hdE : d' ≤ 2 ^ i * d' := Nat.le_mul_of_pos_left d' (by positivity)
  have hM0 : 1 ≤ 2 ^ (s + 1) * d' := Nat.mul_pos (by positivity) hd'1
  apply h1 (Nat.mem_divisors.mpr ⟨hd'm, by omega⟩)
  constructor
  · by_contra hcon
    have h := (t1 (2 ^ s * (d * c)) (2 ^ (s + 1) * d') hM0).mp (by omega)
    rw [hKD, hE] at h
    generalize 2 ^ s * d = D at *
    generalize 2 ^ i * d' = E at *
    generalize 2 ^ (s - i) = P at *
    have a1 : 2 * D + 2 ≤ 2 * P * E := by nlinarith
    have a2 := Nat.mul_le_mul a1 (Nat.succ_le_succ a1)
    simp only [Nat.succ_eq_add_one] at a2
    nlinarith
  · apply (t1 _ d' hd'1).mpr
    rw [hKD]
    generalize 2 ^ s * d = D at *
    generalize 2 ^ i * d' = E at *
    have a1 : d' ≤ 2 * D := by omega
    have a2 := Nat.mul_le_mul a1 (Nat.succ_le_succ a1)
    simp only [Nat.succ_eq_add_one] at a2
    nlinarith

theorem bwd (s m a : ℕ) (hm : m % 2 = 1) (ha : 1 ≤ a) (hK : 2 ^ s * m = a * (2 * a + 1))
    (hno : ∀ e, e ∣ 2 ^ s * m → ¬ (a < e ∧ e < 2 * a + 1)) :
    w s m 1 = 0 ∧ 0 < w s m 2 := by
  have h2s : 2 ^ s ∣ a := by
    have hcop : Nat.Coprime (2 ^ s) (2 * a + 1) :=
      Nat.Coprime.pow_left s (Nat.coprime_two_left.mpr (by rw [Nat.odd_iff]; omega))
    exact hcop.dvd_of_dvd_mul_right (Dvd.intro m hK)
  obtain ⟨d, rfl⟩ := h2s
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with h0 | h0
    · subst h0
      omega
    · exact h0
  have hmc : m = d * (2 * (2 ^ s * d) + 1) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0 < 2 ^ s by positivity)
    rw [hK]
    ring
  subst hmc
  have hMD : ∀ x : ℕ, 2 ^ (s + 1) * x = 2 * (2 ^ s * x) := fun x => by
    rw [pow_succ]
    ring
  constructor
  · unfold w
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro d' hd' ⟨hA, hB⟩
    have hd'm := (Nat.mem_divisors.mp hd').1
    have hd'1 : 1 ≤ d' := Nat.pos_of_mem_divisors hd'
    have hM0 : 1 ≤ 2 ^ (s + 1) * d' := Nat.mul_pos (by positivity) hd'1
    have hB' := (t1 _ d' hd'1).mp hB
    have hA' : ¬ ((2 ^ (s + 1) * d') * (2 ^ (s + 1) * d' + 1) ≤
        2 * (2 ^ s * (d * (2 * (2 ^ s * d) + 1)))) := fun h => by
      have := (t1 (2 ^ s * (d * (2 * (2 ^ s * d) + 1))) (2 ^ (s + 1) * d') hM0).mpr h
      omega
    rw [hK] at hB' hA'
    rw [hMD d'] at hA'
    have hle : d' ≤ 2 * (2 ^ s * d) := by
      by_contra hc
      generalize 2 ^ s * d = A at *
      have a1 : 2 * A + 1 ≤ d' := by omega
      have a2 := Nat.mul_le_mul a1 (Nat.succ_le_succ a1)
      simp only [Nat.succ_eq_add_one] at a2
      nlinarith
    have hge : 2 ^ s * d + 1 ≤ 2 ^ s * d' := by
      by_contra hc
      apply hA'
      generalize 2 ^ s * d = A at *
      generalize 2 ^ s * d' = B at *
      have a1 : 2 * B ≤ 2 * A := by omega
      have a2 := Nat.mul_le_mul a1 (Nat.succ_le_succ a1)
      simp only [Nat.succ_eq_add_one] at a2
      nlinarith
    obtain ⟨i, hi, h3, h4⟩ := chain d' (2 ^ s * d) hle s hge
    exact hno (2 ^ i * d') (Nat.mul_dvd_mul (pow_dvd_pow 2 hi) hd'm) ⟨by omega, by omega⟩
  · unfold w
    rw [Finset.card_pos]
    refine ⟨d, ?_⟩
    rw [Finset.mem_filter]
    refine ⟨Nat.mem_divisors.mpr ⟨Dvd.intro _ rfl, by positivity⟩, ?_, ?_⟩
    · rw [TMd s d _ hd1, hMD d]
      omega
    · apply (t2 _ d hd1).mpr
      have hA : d ≤ 2 ^ s * d := Nat.le_mul_of_pos_left d (by positivity)
      generalize 2 ^ s * d = A at *
      have a2 := Nat.mul_le_mul hA hA
      nlinarith
def MC (j : ℕ) : Prop :=
  2 ≤ j ∧ (srsWidthsHalf j).getD (j - 1) 0 = 0 ∧ 0 < (srsWidthsHalf j).getD (j - 2) 0

theorem gl (d : ℕ) : ∀ l : List ℕ, l.Pairwise (· < ·) → l ≠ [] →
    l.getLastD d ∈ l ∧ ∀ x ∈ l, x ≤ l.getLastD d
  | [], _, h => absurd rfl h
  | [a], _, _ => by simp
  | a :: b :: r, hp, _ => by
    rw [List.getLastD_cons]
    obtain ⟨h1, h2⟩ := gl a (b :: r) hp.of_cons (by simp)
    refine ⟨List.mem_cons_of_mem _ h1, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_of_lt (List.rel_of_pairwise_cons hp h1)
    · exact h2 x hx

theorem lo (k : ℕ) (hk : 1 ≤ k) :
    a033676 k ∣ k ∧ a033676 k * a033676 k ≤ k ∧ ∀ e, e ∣ k → e * e ≤ k → e ≤ a033676 k := by
  have h1 : 1 ∈ (sortedDivisors k).filter fun d => d * d ≤ k :=
    List.mem_filter.mpr ⟨(sdmem k 1 hk).mpr ⟨le_rfl, one_dvd _⟩, by simp; omega⟩
  obtain ⟨hm, hle⟩ := gl 0 _ ((sdpw k).filter _) (List.ne_nil_of_mem h1)
  unfold a033676
  rw [List.mem_filter, sdmem k _ hk] at hm
  refine ⟨hm.1.2, by simpa using hm.2, fun e he h2 => hle e ?_⟩
  rw [List.mem_filter, sdmem k _ hk]
  exact ⟨⟨Nat.pos_of_dvd_of_pos he (by omega), he⟩, by simpa using h2⟩

theorem hi (k : ℕ) (hk : 1 ≤ k) :
    a033677 k ∣ k ∧ k ≤ a033677 k * a033677 k ∧ ∀ e, e ∣ k → k ≤ e * e → a033677 k ≤ e := by
  obtain ⟨⟨B, hB⟩, h2, h3⟩ := lo k hk
  have hA : 1 ≤ a033676 k := h3 1 (one_dvd _) (by omega)
  have hb : a033677 k = B := Nat.div_eq_of_eq_mul_left (by omega) (by linarith)
  rw [hb]
  generalize a033676 k = A at *
  refine ⟨⟨A, by linarith⟩, by nlinarith, fun e ⟨f, hf⟩ he2 => ?_⟩
  have hfe : f ≤ e := by nlinarith
  have := h3 f ⟨e, by linarith⟩ (by nlinarith)
  nlinarith

theorem bri (j : ℕ) (hj : 1 ≤ j) : srsPartsMeetCenter j ↔ MC j := by
  have e : ∀ i, i < j → (srsWidthsFull j)[i]? = some ((srsWidthsHalf j).getD i 0) := fun i hi => by
    show (srsWidthsHalf j ++ (srsWidthsHalf j).reverse.tail)[i]? = _
    rw [List.getElem?_append_left (by rw [Hlen]; omega), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [Hlen]; omega), Option.getD_some]
  unfold srsPartsMeetCenter MC
  rw [e _ (by omega), e _ (by omega)]
  simp


/-- Two parts meet at the centre exactly when the two middle divisors are `a` and `2 a + 1`. -/
theorem meet (k : ℕ) (hk : 1 ≤ k) :
    MC k ↔ 2 * a033676 k = a033677 k - 1 := by
  obtain ⟨s, m, hodd, rfl⟩ := Nat.exists_eq_two_pow_mul_odd (show k ≠ 0 by omega)
  have hm : m % 2 = 1 := Nat.odd_iff.mp hodd
  obtain ⟨la, la2, la3⟩ := lo _ hk
  obtain ⟨hb, hb2, hb3⟩ := hi _ hk
  have hc1 : (srsWidthsHalf (2 ^ s * m)).getD (2 ^ s * m - 1) 0 = (w s m 1 : ℤ) := by
    have := Hval s m (2 ^ s * m - 1) hm (by omega)
    rwa [show 2 ^ s * m - (2 ^ s * m - 1) = 1 from by omega] at this
  have hc2 : 2 ≤ 2 ^ s * m →
      (srsWidthsHalf (2 ^ s * m)).getD (2 ^ s * m - 2) 0 = (w s m 2 : ℤ) := by
    intro h2
    have := Hval s m (2 ^ s * m - 2) hm (by omega)
    rwa [show 2 ^ s * m - (2 ^ s * m - 2) = 2 from by omega] at this
  unfold MC
  generalize a033676 (2 ^ s * m) = a at *
  generalize a033677 (2 ^ s * m) = b at *
  constructor
  · rintro ⟨h2, h3, h4⟩
    rw [hc1] at h3
    rw [hc2 h2] at h4
    obtain ⟨D, hD1, hKD, hno⟩ := fwd s m hm (by exact_mod_cast h3) (by exact_mod_cast h4)
    have hDdvd : D ∣ 2 ^ s * m := ⟨2 * D + 1, hKD⟩
    have hEdvd : (2 * D + 1) ∣ 2 ^ s * m := ⟨D, by rw [hKD]; ring⟩
    have e1 : a = D := by
      apply le_antisymm
      · by_contra hcon
        have h5 : 2 * D + 1 ≤ a := by
          by_contra h6
          exact hno _ la ⟨by omega, by omega⟩
        have := Nat.mul_le_mul h5 h5
        nlinarith
      · exact la3 D hDdvd (by rw [hKD]; nlinarith)
    have e2 : b = 2 * D + 1 := by
      apply le_antisymm
      · exact hb3 (2 * D + 1) hEdvd (by rw [hKD]; nlinarith)
      · by_contra hcon
        have h5 : b ≤ D := by
          by_contra h6
          exact hno _ hb ⟨by omega, by omega⟩
        have := Nat.mul_le_mul h5 h5
        nlinarith
    rw [e1, e2]
    omega
  · intro hcond
    have ha1 : 1 ≤ a := la3 1 (one_dvd _) (by omega)
    have hb1 : 1 ≤ b := Nat.pos_of_dvd_of_pos hb (by omega)
    have hbe : b = 2 * a + 1 := by omega
    obtain ⟨e, he⟩ := la
    obtain ⟨f, hf⟩ := hb
    have hae : a ≤ e := by
      by_contra h
      have := Nat.mul_lt_mul_of_pos_left (show e < a by omega) (show 0 < a by omega)
      omega
    have hbe2 : b ≤ e := hb3 e ⟨a, by rw [he]; ring⟩ (by rw [he]; exact Nat.mul_le_mul_right e hae)
    have hfb : f ≤ b := by
      by_contra h
      have := Nat.mul_lt_mul_of_pos_left (show b < f by omega) (show 0 < b by omega)
      omega
    have hfa : f ≤ a := la3 f ⟨b, by rw [hf]; ring⟩ (by rw [hf]; exact Nat.mul_le_mul_right f hfb)
    have hab : 2 ^ s * m = a * b := by
      apply le_antisymm
      · rw [hf, Nat.mul_comm a b]
        exact Nat.mul_le_mul_left b hfa
      · rw [he]
        exact Nat.mul_le_mul_left a hbe2
    have hno : ∀ e', e' ∣ 2 ^ s * m → ¬ (a < e' ∧ e' < 2 * a + 1) := by
      rintro e' he' ⟨h1, h2⟩
      by_cases hsq : e' * e' ≤ 2 ^ s * m
      · have := la3 e' he' hsq
        omega
      · have := hb3 e' he' (by omega)
        omega
    obtain ⟨w1, w2⟩ := bwd s m a hm ha1 (by rw [hab, hbe]) hno
    have hK2 : 2 ≤ 2 ^ s * m := by
      rw [hab, hbe]
      nlinarith
    refine ⟨hK2, ?_, ?_⟩
    · rw [hc1, w1]
      rfl
    · rw [hc2 hK2]
      exact_mod_cast w2

end Z

theorem OMA.solution : type_of% @OMA.S_oeis_a395156.main := fun k _ j hj => by
  rw [Z.npnd j hj, Z.bri j hj, Z.meet j hj]
