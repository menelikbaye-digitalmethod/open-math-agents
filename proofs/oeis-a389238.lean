import OMAStatements.S_oeis_a389238
import Mathlib

open OMA.S_oeis_a389238

/-- Sorted list of positive divisors of `n`. -/
def OMA.a389238_sD (n : ℕ) : List ℕ :=
  (List.range (n + 1)).filter fun d => 1 ≤ d ∧ d ∣ n

/-- Sums of the maximal runs of positive entries. -/
def OMA.a389238_prs (acc : ℤ) : List ℤ → List ℤ
  | [] => if 0 < acc then [acc] else []
  | x :: xs =>
      if 0 < x then OMA.a389238_prs (acc + x) xs
      else (if 0 < acc then [acc] else []) ++ OMA.a389238_prs 0 xs

/-- Add `x` to the first entry. -/
def OMA.a389238_bump (x : ℤ) : List ℤ → List ℤ
  | [] => []
  | y :: ys => (y + x) :: ys

theorem OMA.a389238_shift : ∀ (R : List ℤ) (acc x : ℤ), 0 < acc → 0 ≤ x →
    OMA.a389238_prs (acc + x) R = OMA.a389238_bump x (OMA.a389238_prs acc R)
  | [], acc, x, h, hx => by
    show (if 0 < acc + x then [acc + x] else []) = OMA.a389238_bump x (if 0 < acc then [acc] else [])
    rw [if_pos (by omega), if_pos h]
    rfl
  | r :: R, acc, x, h, hx => by
    show (if 0 < r then OMA.a389238_prs (acc + x + r) R
        else (if 0 < acc + x then [acc + x] else []) ++ OMA.a389238_prs 0 R) =
      OMA.a389238_bump x (if 0 < r then OMA.a389238_prs (acc + r) R
        else (if 0 < acc then [acc] else []) ++ OMA.a389238_prs 0 R)
    by_cases hr : 0 < r
    · rw [if_pos hr, if_pos hr, show acc + x + r = acc + r + x from by ring]
      exact OMA.a389238_shift R (acc + r) x (by omega) hx
    · rw [if_neg hr, if_neg hr, if_pos (by omega), if_pos h]
      rfl

theorem OMA.a389238_seg (f : ℕ → ℤ) (p r : ℕ) :
    (List.range (p + r)).map f = (List.range p).map f ++ (List.range r).map (fun t => f (p + t)) := by
  rw [List.range_add, List.map_append, List.map_map]
  rfl

/-- A positive prefix is absorbed into the accumulator. -/
theorem OMA.a389238_P : ∀ (p : ℕ) (f : ℕ → ℤ) (acc : ℤ) (R : List ℤ), (∀ t, t < p → 0 < f t) →
    OMA.a389238_prs acc ((List.range p).map f ++ R) =
      OMA.a389238_prs (acc + ∑ t ∈ Finset.range p, f t) R := by
  intro p
  induction p with
  | zero => intro f acc R _; simp
  | succ p ih =>
    intro f acc R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then OMA.a389238_prs (acc + f 0) ((List.range p).map (f ∘ Nat.succ) ++ R)
      else _) = _
    rw [if_pos (h 0 (by omega)), ih (f ∘ Nat.succ) (acc + f 0) R (fun t ht => h (t + 1) (by omega)),
      Finset.sum_range_succ']
    congr 1
    simp only [Function.comp, Nat.succ_eq_add_one]
    ring

/-- A non-positive prefix is skipped. -/
theorem OMA.a389238_Z : ∀ (p : ℕ) (f : ℕ → ℤ) (R : List ℤ), (∀ t, t < p → f t ≤ 0) →
    OMA.a389238_prs 0 ((List.range p).map f ++ R) = OMA.a389238_prs 0 R := by
  intro p
  induction p with
  | zero => intro f R _; simp
  | succ p ih =>
    intro f R h
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    show (if 0 < f 0 then _ else (if (0 : ℤ) < 0 then [0] else []) ++
      OMA.a389238_prs 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
    rw [if_neg (by have := h 0 (by omega); omega), if_neg (by norm_num), List.nil_append]
    exact ih (f ∘ Nat.succ) R (fun t ht => h (t + 1) (by omega))

/-- A non-empty non-positive block closes the current part. -/
theorem OMA.a389238_Zacc (p : ℕ) (f : ℕ → ℤ) (acc : ℤ) (R : List ℤ) (hacc : 0 < acc)
    (h : ∀ t, t < p + 1 → f t ≤ 0) :
    OMA.a389238_prs acc ((List.range (p + 1)).map f ++ R) = acc :: OMA.a389238_prs 0 R := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
  show (if 0 < f 0 then _ else (if 0 < acc then [acc] else []) ++
    OMA.a389238_prs 0 ((List.range p).map (f ∘ Nat.succ) ++ R)) = _
  rw [if_neg (by have := h 0 (by omega); omega), if_pos hacc,
    OMA.a389238_Z p (f ∘ Nat.succ) R (fun t ht => h (t + 1) (by omega))]
  rfl

theorem OMA.a389238_Zend (r : ℕ) (f : ℕ → ℤ) (acc : ℤ) (hacc : 0 < acc) (h : ∀ t, t < r → f t ≤ 0) :
    OMA.a389238_prs acc ((List.range r).map f) = [acc] := by
  cases r with
  | zero =>
    show (if 0 < acc then [acc] else []) = [acc]
    rw [if_pos hacc]
  | succ r =>
    have := OMA.a389238_Zacc r f acc [] hacc h
    rw [List.append_nil] at this
    rw [this]
    rfl

/-- Number of intervals `(b, a]` of the list containing `z`. -/
def OMA.a389238_cov : List (ℤ × ℤ) → ℤ → ℤ
  | [], _ => 0
  | q :: J, z => (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a389238_cov J z

/-- Intervals listed with strictly decreasing end points. -/
def OMA.a389238_Val : List (ℤ × ℤ) → Prop
  | [] => True
  | [q] => q.1 < q.2
  | q :: q' :: r => q.1 < q.2 ∧ q'.2 < q.2 ∧ q'.1 < q.1 ∧ OMA.a389238_Val (q' :: r)

/-- Sums of the lengths of the clusters of intervals. -/
def OMA.a389238_clI : ℤ → ℤ → List (ℤ × ℤ) → List ℤ
  | acc, _, [] => [acc]
  | acc, bl, q :: r => if q.2 < bl then acc :: OMA.a389238_clI (q.2 - q.1) q.1 r
      else OMA.a389238_clI (acc + (q.2 - q.1)) q.1 r

theorem OMA.a389238_clIb : ∀ (r : List (ℤ × ℤ)) (acc bl x : ℤ),
    OMA.a389238_clI (acc + x) bl r = OMA.a389238_bump x (OMA.a389238_clI acc bl r)
  | [], acc, bl, x => rfl
  | q :: r, acc, bl, x => by
    show (if q.2 < bl then (acc + x) :: OMA.a389238_clI (q.2 - q.1) q.1 r
        else OMA.a389238_clI (acc + x + (q.2 - q.1)) q.1 r) =
      OMA.a389238_bump x (if q.2 < bl then acc :: OMA.a389238_clI (q.2 - q.1) q.1 r
        else OMA.a389238_clI (acc + (q.2 - q.1)) q.1 r)
    by_cases h : q.2 < bl
    · rw [if_pos h, if_pos h]
      rfl
    · rw [if_neg h, if_neg h, show acc + x + (q.2 - q.1) = acc + (q.2 - q.1) + x from by ring]
      exact OMA.a389238_clIb r _ _ x

theorem OMA.a389238_valle : ∀ (J : List (ℤ × ℤ)) (q0 : ℤ × ℤ), OMA.a389238_Val (q0 :: J) →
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
    · have := OMA.a389238_valle J q1 h4 q hq
      exact ⟨by omega, by omega, this.2.2⟩

theorem OMA.a389238_cov0 (J : List (ℤ × ℤ)) (z : ℤ) (h : ∀ q ∈ J, q.2 < z) :
    OMA.a389238_cov J z = 0 := by
  induction J with
  | nil => rfl
  | cons q J ih =>
    show (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a389238_cov J z = 0
    rw [if_neg (by have := h q List.mem_cons_self; omega),
      ih (fun q' hq' => h q' (List.mem_cons_of_mem _ hq'))]
    rfl

theorem OMA.a389238_covnn (J : List (ℤ × ℤ)) (z : ℤ) : 0 ≤ OMA.a389238_cov J z := by
  induction J with
  | nil => exact le_rfl
  | cons q J ih =>
    show 0 ≤ (if q.1 < z ∧ z ≤ q.2 then 1 else 0) + OMA.a389238_cov J z
    split_ifs <;> omega

/-- The sweep of an interval list: the coverage at `hi, hi - 1, ...`. -/
def OMA.a389238_sw (I : List (ℤ × ℤ)) (hi : ℤ) (n : ℕ) : List ℤ :=
  (List.range n).map (fun t : ℕ => OMA.a389238_cov I (hi - (t : ℤ)))

theorem OMA.a389238_one (p : ℕ) (f : ℕ → ℤ) (h : ∀ t, t < p → f t = 1) :
    ∑ t ∈ Finset.range p, f t = p := by
  rw [Finset.sum_congr rfl (fun t ht => h t (Finset.mem_range.mp ht))]
  simp

/-- The parts of a sweep are the cluster sums. -/
theorem OMA.a389238_AT : ∀ (I : List (ℤ × ℤ)) (b a : ℤ) (n : ℕ), OMA.a389238_Val ((b, a) :: I) →
    (∀ q ∈ (b, a) :: I, a - q.1 ≤ n) →
    OMA.a389238_prs 0 (OMA.a389238_sw ((b, a) :: I) a n) = OMA.a389238_clI (a - b) b I := by
  intro I
  induction I with
  | nil =>
    intro b a n hval hn
    have hba : b < a := hval
    have hn' := hn (b, a) List.mem_cons_self
    obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - b by omega)
    obtain ⟨r, rfl⟩ : ∃ r, n = p + r := ⟨n - p, by omega⟩
    unfold OMA.a389238_sw
    rw [OMA.a389238_seg, OMA.a389238_P p _ 0 _ (fun t ht => by
        show 0 < (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0
        rw [if_pos (by omega)]
        norm_num),
      OMA.a389238_one p _ (fun t ht => by
        show (if b < a - (t : ℤ) ∧ a - (t : ℤ) ≤ a then (1 : ℤ) else 0) + 0 = 1
        rw [if_pos (by omega)]
        norm_num),
      OMA.a389238_Zend r _ _ (by omega) (fun t ht => by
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
    have hle := OMA.a389238_valle I' (b2, a2) hvalJ
    have hb2a2 : b2 < a2 := (hle (b2, a2) List.mem_cons_self).2.2
    have hJ0 : ∀ z : ℤ, a2 < z → OMA.a389238_cov ((b2, a2) :: I') z = 0 := fun z hz =>
      OMA.a389238_cov0 _ z (fun q hq => by have := (hle q hq).1; simp only at this; omega)
    have hJ1 : ∀ z : ℤ, b2 < z → z ≤ a2 → 0 < OMA.a389238_cov ((b2, a2) :: I') z := by
      intro z h1 h2
      show 0 < (if b2 < z ∧ z ≤ a2 then (1 : ℤ) else 0) + OMA.a389238_cov I' z
      rw [if_pos ⟨h1, h2⟩]
      have := OMA.a389238_covnn I' z
      omega
    have hcons : ∀ z : ℤ, OMA.a389238_cov ((b, a) :: (b2, a2) :: I') z =
        (if b < z ∧ z ≤ a then 1 else 0) + OMA.a389238_cov ((b2, a2) :: I') z := fun z => rfl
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
      unfold OMA.a389238_sw at hih ⊢
      rw [OMA.a389238_seg, OMA.a389238_seg, OMA.a389238_P p _ 0 _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a389238_one p _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a389238_Zacc g _ _ _ (by omega) (fun t ht => by
          show OMA.a389238_cov ((b, a) :: (b2, a2) :: I') (a - ((p + t : ℕ) : ℤ)) ≤ 0
          rw [hcons, if_neg (by push_cast; omega), hJ0 _ (by push_cast; omega)]
          norm_num)]
      have hcg : (List.range n'').map (fun t => OMA.a389238_cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + (g + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t : ℕ => OMA.a389238_cov ((b2, a2) :: I') (a2 - (t : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      rw [hcg, hih]
      show (0 + (p : ℤ)) :: _ = (if a2 < b then (a - b) :: OMA.a389238_clI (a2 - b2) b2 I'
        else OMA.a389238_clI (a - b + (a2 - b2)) b2 I')
      rw [if_pos hgap, hp, zero_add]
    · obtain ⟨p, hp⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a - a2 by omega)
      obtain ⟨k1, hk1⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ a2 - b by omega)
      obtain ⟨n'', rfl⟩ : ∃ n'', n = p + ((k1 + 1) + n'') := ⟨n - p - (k1 + 1), by omega⟩
      have hih := ih b2 a2 ((k1 + 1) + n'') hvalJ (fun q hq => by
        have := hn q (List.mem_cons_of_mem _ hq)
        push_cast at this ⊢
        omega)
      unfold OMA.a389238_sw at hih ⊢
      have hg1pos : ∀ t, t < k1 + 1 → 0 < OMA.a389238_cov ((b2, a2) :: I') (a2 - (t : ℤ)) :=
        fun t ht => hJ1 _ (by omega) (by omega)
      rw [OMA.a389238_seg, OMA.a389238_P (k1 + 1) _ 0 _ hg1pos] at hih
      rw [OMA.a389238_seg, OMA.a389238_seg, OMA.a389238_P p _ 0 _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a389238_one p _ (fun t ht => by
          rw [hcons, if_pos (by omega), hJ0 _ (by omega)]
          norm_num),
        OMA.a389238_P (k1 + 1) _ _ _ (fun t ht => by
          show 0 < OMA.a389238_cov ((b, a) :: (b2, a2) :: I') (a - ((p + t : ℕ) : ℤ))
          rw [hcons]
          have := hJ1 (a - ((p + t : ℕ) : ℤ)) (by push_cast; omega) (by push_cast; omega)
          split_ifs <;> omega)]
      have hcg : (List.range n'').map (fun t => OMA.a389238_cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + (k1 + 1 + t) : ℕ) : ℤ))) =
          (List.range n'').map (fun t => OMA.a389238_cov ((b2, a2) :: I')
            (a2 - ((k1 + 1 + t : ℕ) : ℤ))) := by
        apply List.map_congr_left
        intro t _
        rw [hcons, if_neg (by push_cast; omega), zero_add]
        congr 1
        push_cast
        omega
      have hsum : ∑ t ∈ Finset.range (k1 + 1), OMA.a389238_cov ((b, a) :: (b2, a2) :: I')
          (a - ((p + t : ℕ) : ℤ)) =
          ∑ t ∈ Finset.range (k1 + 1), OMA.a389238_cov ((b2, a2) :: I') (a2 - (t : ℤ)) + k1 := by
        have e : ∀ t ∈ Finset.range (k1 + 1), OMA.a389238_cov ((b, a) :: (b2, a2) :: I')
            (a - ((p + t : ℕ) : ℤ)) =
            OMA.a389238_cov ((b2, a2) :: I') (a2 - (t : ℤ)) + (if t < k1 then 1 else 0) := by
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
            OMA.a389238_one k1 _ (fun t ht => by rw [if_pos ht])]
        rw [Finset.sum_congr rfl e, Finset.sum_add_distrib, hind]
      have hpos : 0 < ∑ t ∈ Finset.range (k1 + 1),
          OMA.a389238_cov ((b2, a2) :: I') (a2 - (t : ℤ)) :=
        Finset.sum_pos (fun t ht => hg1pos t (Finset.mem_range.mp ht)) ⟨0, by simp⟩
      rw [hcg, hsum, show (0 : ℤ) + (p : ℤ) + (∑ t ∈ Finset.range (k1 + 1),
          OMA.a389238_cov ((b2, a2) :: I') (a2 - (t : ℤ)) + (k1 : ℤ)) =
          (0 + ∑ t ∈ Finset.range (k1 + 1), OMA.a389238_cov ((b2, a2) :: I') (a2 - (t : ℤ))) +
            (a - b) from by omega,
        OMA.a389238_shift _ _ _ (by omega) (by omega), hih, ← OMA.a389238_clIb]
      show _ = (if a2 < b then (a - b) :: OMA.a389238_clI (a2 - b2) b2 I'
        else OMA.a389238_clI (a - b + (a2 - b2)) b2 I')
      rw [if_neg hgap, add_comm]

theorem OMA.a389238_row (j : ℕ) :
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

theorem OMA.a389238_le (j i : ℕ) : i ≤ srsRowLen j ↔ i * (i + 1) ≤ 2 * j := by
  obtain ⟨h1, h2⟩ := OMA.a389238_row j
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
theorem OMA.a389238_tail (n k q : ℕ) (hk : 1 ≤ k) (hq : 1 ≤ q) :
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

theorem OMA.a389238_anti (n k : ℕ) (hk : 1 ≤ k) : srsLegTail n (k + 1) ≤ srsLegTail n k := by
  rcases Nat.eq_zero_or_pos (srsLegTail n (k + 1)) with h | h
  · omega
  · have h1 := (OMA.a389238_tail n (k + 1) _ (by omega) h).mp le_rfl
    apply (OMA.a389238_tail n k _ hk h).mpr
    refine le_trans ?_ h1
    exact Nat.mul_le_mul (by omega) (by omega)

theorem OMA.a389238_anti' (n lo : ℕ) (hlo : 1 ≤ lo) (m : ℕ) (h : lo ≤ m) :
    srsLegTail n m ≤ srsLegTail n lo := by
  induction m, h using Nat.le_induction with
  | base => exact le_rfl
  | succ m hm ih => exact le_trans (OMA.a389238_anti n m (by omega)) ih

theorem OMA.a389238_eq (x y : ℕ) (h : ∀ q, 1 ≤ q → (q ≤ x ↔ q ≤ y)) : x = y := by
  apply Nat.le_antisymm
  · rcases Nat.eq_zero_or_pos x with h0 | h0
    · omega
    · exact (h x h0).mp le_rfl
  · rcases Nat.eq_zero_or_pos y with h0 | h0
    · omega
    · exact (h y h0).mpr le_rfl

theorem OMA.a389238_T0 (n k : ℕ) (h : 2 * n < k * (k + 1)) : srsLegTail n k = 0 := by
  unfold srsLegTail
  rw [if_neg (by omega)]

/-- Every part is at least `B` as soon as every positive run of the list has at least `B` entries
(`c` entries of the current run, with sum `acc`, have already been read). -/

theorem OMA.a389238_flen (f : ℕ → ℕ) (g : ℕ → ℤ) (r : ℕ) :
    (((List.range r).map fun idx => List.replicate (f (idx + 1)) (g (idx + 1))).flatten).length =
      ∑ i ∈ Finset.range r, f (i + 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.flatten_append, List.length_append, ih,
      Finset.sum_range_succ]
    simp

/-- Entry `t` of a list of blocks lies in block `j + 1` when `t` is between the partial sums. -/
theorem OMA.a389238_fget (f : ℕ → ℕ) (g : ℕ → ℤ) : ∀ r j t : ℕ, j < r →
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
    have hlen := OMA.a389238_flen f g r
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
theorem OMA.a389238_width (s m j : ℕ) (hm : m % 2 = 1) (hj : j ≤ 2 ^ s * m) :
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

theorem OMA.a389238_T1 (n : ℕ) : srsLegTail n 1 = n := by
  apply OMA.a389238_eq
  intro q hq
  rw [OMA.a389238_tail _ _ _ le_rfl hq]
  omega

/-- The tail at a divisor `d` of the odd part. -/
theorem OMA.a389238_Td (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) d = (2 ^ (s + 1) * c + 1 - d) / 2 := by
  apply OMA.a389238_eq
  intro q hq
  rw [OMA.a389238_tail _ _ _ hd hq, show 2 * (2 ^ s * (d * c)) = d * (2 ^ (s + 1) * c) from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < d)]
  omega

/-- The tail at `2^(s+1) d`. -/
theorem OMA.a389238_TMd (s d c : ℕ) (hd : 1 ≤ d) :
    srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) = (c + 1 - 2 ^ (s + 1) * d) / 2 := by
  have hpos : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd
  apply OMA.a389238_eq
  intro q hq
  rw [OMA.a389238_tail _ _ _ hpos hq, show 2 * (2 ^ s * (d * c)) = 2 ^ (s + 1) * d * c from by
    rw [pow_succ]; ring, Nat.mul_le_mul_left_iff (by omega : 0 < 2 ^ (s + 1) * d)]
  omega

theorem OMA.a389238_cum (n : ℕ) : ∀ i : ℕ,
    ∑ u ∈ Finset.range i, (srsLegTail n (u + 1) - srsLegTail n (u + 1 + 1)) + srsLegTail n (i + 1) =
      srsLegTail n 1 := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Finset.sum_range_succ]
    have := OMA.a389238_anti n (i + 1) (by omega)
    omega

/-- Every entry of the half list is the width of the leg containing it. -/
theorem OMA.a389238_Hget (n t : ℕ) (ht : t < n) :
    ∃ j, 1 ≤ j ∧ j ≤ srsRowLen n ∧ srsLegTail n (j + 1) < n - t ∧ n - t ≤ srsLegTail n j ∧
      (srsWidthsHalf n).getD t 0 = srsLegWidth n j := by
  have hrow := OMA.a389238_row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := OMA.a389238_T0 _ _ hrow.2
  have hex : ∃ j', srsLegTail n (j' + 1) < n - t := ⟨srsRowLen n, by omega⟩
  have hT1 := OMA.a389238_T1 n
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
  have c1 := OMA.a389238_cum n j
  have c2 := OMA.a389238_cum n (j + 1)
  exact OMA.a389238_fget (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n) j t (by omega) (by omega) (by omega)

theorem OMA.a389238_Hlen (n : ℕ) : (srsWidthsHalf n).length = n := by
  have hrow := OMA.a389238_row n
  have h0 : srsLegTail n (srsRowLen n + 1) = 0 := OMA.a389238_T0 _ _ hrow.2
  have c := OMA.a389238_cum n (srsRowLen n)
  have hT1 := OMA.a389238_T1 n
  have := OMA.a389238_flen (fun j => srsLegTail n j - srsLegTail n (j + 1))
    (fun j => srsLegWidth n j) (srsRowLen n)
  show (((List.range (srsRowLen n)).map fun idx => List.replicate
    (srsLegTail n (idx + 1) - srsLegTail n (idx + 1 + 1)) (srsLegWidth n (idx + 1))).flatten).length = n
  rw [this]
  omega

/-- Number of divisors of the odd part that are "active" at distance `x` from the centre. -/
def OMA.a389238_w (s m x : ℕ) : ℕ :=
  (m.divisors.filter (fun d => srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < x ∧
    x ≤ srsLegTail (2 ^ s * m) d)).card

theorem OMA.a389238_Hval (s m t : ℕ) (hm : m % 2 = 1) (ht : t < 2 ^ s * m) :
    (srsWidthsHalf (2 ^ s * m)).getD t 0 = (OMA.a389238_w s m (2 ^ s * m - t) : ℤ) := by
  obtain ⟨j, hj1, hjr, h1, h2, hv⟩ := OMA.a389238_Hget (2 ^ s * m) t ht
  have hjn : j ≤ 2 ^ s * m := by
    have h := (OMA.a389238_le (2 ^ s * m) j).mp hjr
    by_contra hc
    have := Nat.mul_le_mul (show 2 ^ s * m + 1 ≤ j by omega) (show 2 ≤ j + 1 by omega)
    omega
  rw [hv, OMA.a389238_width s m j hm hjn]
  unfold OMA.a389238_w
  have hcongr : ∀ d ∈ m.divisors, (d ≤ j ∧ j < 2 ^ (s + 1) * d) ↔
      (srsLegTail (2 ^ s * m) (2 ^ (s + 1) * d) < 2 ^ s * m - t ∧
        2 ^ s * m - t ≤ srsLegTail (2 ^ s * m) d) := by
    intro d hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hMd1 : 1 ≤ 2 ^ (s + 1) * d := Nat.mul_pos (by positivity) hd1
    constructor
    · rintro ⟨a1, a2⟩
      have b1 := OMA.a389238_anti' (2 ^ s * m) d hd1 j a1
      have b2 := OMA.a389238_anti' (2 ^ s * m) (j + 1) (by omega) (2 ^ (s + 1) * d) (by omega)
      exact ⟨by omega, by omega⟩
    · rintro ⟨a1, a2⟩
      constructor
      · by_contra hc
        have := OMA.a389238_anti' (2 ^ s * m) (j + 1) (by omega) d (by omega)
        omega
      · by_contra hc
        have := OMA.a389238_anti' (2 ^ s * m) (2 ^ (s + 1) * d) hMd1 j (by omega)
        omega
  rw [Finset.filter_congr hcongr]

theorem OMA.a389238_tget (l : List ℤ) (i : ℕ) : l.tail.getD i 0 = l.getD (i + 1) 0 := by
  cases l <;> simp

theorem OMA.a389238_wle (s m x : ℕ) (h : 0 < OMA.a389238_w s m x) : x ≤ 2 ^ s * m := by
  unfold OMA.a389238_w at h
  rw [Finset.card_pos] at h
  obtain ⟨d, hd⟩ := h
  rw [Finset.mem_filter] at hd
  have := OMA.a389238_anti' (2 ^ s * m) 1 le_rfl d (Nat.pos_of_mem_divisors hd.1)
  rw [OMA.a389238_T1] at this
  omega

/-- Every entry of the full list, in terms of its distance from the centre. -/
theorem OMA.a389238_Fval (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      (OMA.a389238_w s m (if t < 2 ^ s * m then 2 ^ s * m - t else t + 2 - 2 ^ s * m) : ℤ) := by
  have hlen := OMA.a389238_Hlen (2 ^ s * m)
  show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).getD t 0 = _
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht, List.getD_append _ _ _ _ (by rw [hlen]; exact ht)]
    exact OMA.a389238_Hval s m t hm ht
  · rw [if_neg ht, List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, OMA.a389238_tget]
    by_cases h2 : t - 2 ^ s * m + 1 < 2 ^ s * m
    · rw [List.getD_reverse _ (by rw [hlen]; exact h2), hlen,
        OMA.a389238_Hval s m _ hm (by omega)]
      rw [show 2 ^ s * m - (2 ^ s * m - 1 - (t - 2 ^ s * m + 1)) = t + 2 - 2 ^ s * m from by omega]
    · rw [List.getD_eq_default _ _ (by rw [List.length_reverse, hlen]; omega)]
      have hz : OMA.a389238_w s m (t + 2 - 2 ^ s * m) = 0 := by
        by_contra hne
        have := OMA.a389238_wle s m _ (Nat.pos_of_ne_zero hne)
        omega
      rw [hz]
      rfl

theorem OMA.a389238_sdmem (n d : ℕ) (hn : 1 ≤ n) : d ∈ OMA.a389238_sD n ↔ 1 ≤ d ∧ d ∣ n := by
  unfold OMA.a389238_sD
  rw [List.mem_filter, List.mem_range]
  simp only [decide_eq_true_eq]
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (by omega) h.2), h⟩

theorem OMA.a389238_sdpw (n : ℕ) : (OMA.a389238_sD n).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem OMA.a389238_sdnd (n : ℕ) : (OMA.a389238_sD n).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem OMA.a389238_sdfin (n : ℕ) (hn : 1 ≤ n) : (OMA.a389238_sD n).toFinset = n.divisors := by
  ext d
  rw [List.mem_toFinset, OMA.a389238_sdmem n d hn, Nat.mem_divisors]
  constructor
  · exact fun h => ⟨h.2, by omega⟩
  · exact fun h => ⟨Nat.pos_of_dvd_of_pos h.1 (by omega), h.1⟩

theorem OMA.a389238_covmap (iv : ℕ → ℤ × ℤ) (z : ℤ) : ∀ ds : List ℕ, ds.Nodup →
    OMA.a389238_cov (ds.map iv) z =
      ((ds.toFinset.filter (fun d => (iv d).1 < z ∧ z ≤ (iv d).2)).card : ℤ)
  | [], _ => by simp [OMA.a389238_cov]
  | d :: ds, h => by
    rw [List.nodup_cons] at h
    show (if (iv d).1 < z ∧ z ≤ (iv d).2 then 1 else 0) + OMA.a389238_cov (ds.map iv) z = _
    rw [OMA.a389238_covmap iv z ds h.2, List.toFinset_cons, Finset.filter_insert]
    by_cases hc : (iv d).1 < z ∧ z ≤ (iv d).2
    · rw [if_pos hc, if_pos hc, Finset.card_insert_of_notMem (fun hm =>
        h.1 (List.mem_toFinset.mp (Finset.mem_filter.mp hm).1))]
      push_cast
      ring
    · rw [if_neg hc, if_neg hc]
      ring

/-- Right end of the interval of the divisor `d` (signed distance from the centre). -/
def OMA.a389238_Az (s m d : ℕ) : ℤ := (((2 ^ (s + 1) * (m / d) : ℕ) : ℤ) + 1 - (d : ℤ)) / 2

/-- Left end (exclusive) of the interval of the divisor `d`. -/
def OMA.a389238_Bz (s m d : ℕ) : ℤ := (((m / d : ℕ) : ℤ) + 1 - ((2 ^ (s + 1) * d : ℕ) : ℤ)) / 2

theorem OMA.a389238_par (d c : ℕ) (h : (d * c) % 2 = 1) : d % 2 = 1 ∧ c % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one d with h1 | h1 <;>
    rcases Nat.mod_two_eq_zero_or_one c with h2 | h2 <;>
    simp [Nat.mul_mod, h1, h2] at h ⊢

theorem OMA.a389238_ev (s x : ℕ) : (2 ^ (s + 1) * x) % 2 = 0 := by
  rw [pow_succ, Nat.mul_assoc, Nat.mul_comm (2 ^ s), Nat.mul_assoc]
  omega

/-- Arithmetic of the intervals of two divisors `d < d'` of the odd number `m`. -/
theorem OMA.a389238_J (s d c d' c' : ℕ) (hm : (d * c) % 2 = 1) (he : d * c = d' * c') (h : d < d')
    (hd1 : 1 ≤ d) :
    OMA.a389238_Az s (d * c) d' < OMA.a389238_Az s (d * c) d ∧
      OMA.a389238_Bz s (d * c) d' < OMA.a389238_Bz s (d * c) d ∧
      (OMA.a389238_Az s (d * c) d' < OMA.a389238_Bz s (d * c) d ↔ 2 ^ (s + 1) * d < d') := by
  have hp := OMA.a389238_par d c hm
  have hp' := OMA.a389238_par d' c' (by rw [← he]; exact hm)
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
  have v1 := OMA.a389238_ev s c
  have v2 := OMA.a389238_ev s c'
  have v3 := OMA.a389238_ev s d
  have v4 := OMA.a389238_ev s d'
  unfold OMA.a389238_Az OMA.a389238_Bz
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

theorem OMA.a389238_Jpos (s d c : ℕ) (hm : (d * c) % 2 = 1) (hd1 : 1 ≤ d) :
    OMA.a389238_Bz s (d * c) d < OMA.a389238_Az s (d * c) d ∧
      2 * (OMA.a389238_Az s (d * c) d - OMA.a389238_Bz s (d * c) d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((d * c / d : ℕ) : ℤ)) := by
  have hp := OMA.a389238_par d c hm
  have hc1 : 1 ≤ c := by omega
  have hM : 2 ≤ 2 ^ (s + 1) := by
    rw [pow_succ]
    have : 1 ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
    omega
  have e1 : (d * c) / d = c := Nat.mul_div_cancel_left c hd1
  have m1 : 2 * c ≤ 2 ^ (s + 1) * c := Nat.mul_le_mul_right c hM
  have m2 : 2 * d ≤ 2 ^ (s + 1) * d := Nat.mul_le_mul_right d hM
  have v1 := OMA.a389238_ev s c
  have v3 := OMA.a389238_ev s d
  unfold OMA.a389238_Az OMA.a389238_Bz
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
def OMA.a389238_ivJ (s m d : ℕ) : ℤ × ℤ := (OMA.a389238_Bz s m d, OMA.a389238_Az s m d)

theorem OMA.a389238_dir (s d c x : ℕ) (hd1 : 1 ≤ d) (hx : 1 ≤ x) (z : ℤ) (hz : z = x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (OMA.a389238_Bz s (d * c) d < z ∧ z ≤ OMA.a389238_Az s (d * c) d) := by
  rw [OMA.a389238_TMd s d c hd1, OMA.a389238_Td s d c hd1]
  unfold OMA.a389238_Az OMA.a389238_Bz
  rw [Nat.mul_div_cancel_left c hd1]
  omega

theorem OMA.a389238_mir (s d c x : ℕ) (hm : (d * c) % 2 = 1) (hx : 1 ≤ x) (z : ℤ) (hz : z = 2 - x) :
    (srsLegTail (2 ^ s * (d * c)) (2 ^ (s + 1) * d) < x ∧ x ≤ srsLegTail (2 ^ s * (d * c)) d) ↔
      (OMA.a389238_Bz s (d * c) c < z ∧ z ≤ OMA.a389238_Az s (d * c) c) := by
  have hp := OMA.a389238_par d c hm
  have hd1 : 1 ≤ d := by omega
  have hc1 : 1 ≤ c := by omega
  have v1 := OMA.a389238_ev s c
  have v3 := OMA.a389238_ev s d
  rw [OMA.a389238_TMd s d c hd1, OMA.a389238_Td s d c hd1]
  unfold OMA.a389238_Az OMA.a389238_Bz
  rw [Nat.mul_div_cancel d hc1]
  omega

/-- Every entry of the full list is the coverage of the intervals at its signed position. -/
theorem OMA.a389238_F1 (s m t : ℕ) (hm : m % 2 = 1) :
    (srsWidthsFull (2 ^ s * m)).getD t 0 =
      OMA.a389238_cov ((OMA.a389238_sD m).map (OMA.a389238_ivJ s m)) (((2 ^ s * m : ℕ) : ℤ) - t) := by
  have hm1 : 1 ≤ m := by omega
  rw [OMA.a389238_Fval s m t hm, OMA.a389238_covmap _ _ _ (OMA.a389238_sdnd m),
    OMA.a389238_sdfin m hm1]
  unfold OMA.a389238_w
  congr 1
  by_cases ht : t < 2 ^ s * m
  · rw [if_pos ht]
    congr 1
    apply Finset.filter_congr
    intro d hd
    obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd).1
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    exact OMA.a389238_dir s d c _ hd1 (by omega) _ (by push_cast [Nat.cast_sub ht.le]; ring)
  · rw [if_neg ht]
    apply Finset.card_nbij' (fun d => m / d) (fun d => m / d)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd ⊢
      obtain ⟨c, rfl⟩ := (Nat.mem_divisors.mp hd.1).1
      have hp := OMA.a389238_par d c hm
      beta_reduce
      rw [Nat.mul_div_cancel_left c (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro_left d rfl, by omega⟩,
        (OMA.a389238_mir s d c _ hm (by omega) _ (by omega)).mp hd.2⟩
    · intro e he
      rw [Finset.mem_coe, Finset.mem_filter] at he ⊢
      obtain ⟨f, hf⟩ := (Nat.mem_divisors.mp he.1).1
      rw [Nat.mul_comm] at hf
      subst hf
      have hp := OMA.a389238_par f e hm
      beta_reduce
      rw [Nat.mul_div_cancel f (by omega)]
      exact ⟨Nat.mem_divisors.mpr ⟨Dvd.intro e rfl, by omega⟩,
        (OMA.a389238_mir s f e _ hm (by omega) _ (by omega)).mpr he.2⟩
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)
    · intro d hd
      rw [Finset.mem_coe, Finset.mem_filter] at hd
      exact Nat.div_div_self (Nat.mem_divisors.mp hd.1).1 (by omega)

theorem OMA.a389238_full (s m : ℕ) (hm : m % 2 = 1) :
    srsWidthsFull (2 ^ s * m) = OMA.a389238_sw ((OMA.a389238_sD m).map (OMA.a389238_ivJ s m))
      ((2 ^ s * m : ℕ) : ℤ) (2 * (2 ^ s * m) - 1) := by
  have hlen := OMA.a389238_Hlen (2 ^ s * m)
  have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
  apply List.ext_getElem
  · show (srsWidthsHalf (2 ^ s * m) ++ (srsWidthsHalf (2 ^ s * m)).reverse.tail).length = _
    unfold OMA.a389238_sw
    rw [List.length_append, List.length_tail, List.length_reverse, hlen, List.length_map,
      List.length_range]
    omega
  · intro i h1 h2
    rw [← List.getD_eq_getElem _ 0 h1, OMA.a389238_F1 s m i hm]
    simp only [OMA.a389238_sw, List.getElem_map, List.getElem_range]

/-- Cluster sums of a list of naturals scanned with a gap relation. -/
def OMA.a389238_scan (R : ℕ → ℕ → Bool) (g : ℕ → ℤ) : ℤ → ℕ → List ℕ → List ℤ
  | acc, _, [] => [acc]
  | acc, last, y :: ys => if R last y then acc :: OMA.a389238_scan R g (g y) y ys
      else OMA.a389238_scan R g (acc + g y) y ys

theorem OMA.a389238_cls (iv : ℕ → ℤ × ℤ) (R : ℕ → ℕ → Bool) (P : ℕ → Prop)
    (H : ∀ x y, P x → P y → x < y → ((iv y).2 < (iv x).1 ↔ R x y = true)) :
    ∀ (ys : List ℕ) (acc : ℤ) (last : ℕ), (last :: ys).Pairwise (· < ·) →
      (∀ x ∈ last :: ys, P x) →
      OMA.a389238_clI acc (iv last).1 (ys.map iv) =
        OMA.a389238_scan R (fun y => (iv y).2 - (iv y).1) acc last ys := by
  intro ys
  induction ys with
  | nil => intro acc last _ _; rfl
  | cons y ys ih =>
    intro acc last hpw hP
    have hly : last < y := (List.pairwise_cons.mp hpw).1 y List.mem_cons_self
    have hpw' := (List.pairwise_cons.mp hpw).2
    have hP' : ∀ x ∈ y :: ys, P x := fun x hx => hP x (List.mem_cons_of_mem _ hx)
    have hiff := H last y (hP last List.mem_cons_self) (hP' y List.mem_cons_self) hly
    show (if (iv y).2 < (iv last).1 then acc :: OMA.a389238_clI ((iv y).2 - (iv y).1) (iv y).1 (ys.map iv)
        else OMA.a389238_clI (acc + ((iv y).2 - (iv y).1)) (iv y).1 (ys.map iv)) =
      (if R last y then acc :: OMA.a389238_scan R (fun y => (iv y).2 - (iv y).1) ((iv y).2 - (iv y).1) y ys
        else OMA.a389238_scan R (fun y => (iv y).2 - (iv y).1) (acc + ((iv y).2 - (iv y).1)) y ys)
    by_cases hr : R last y = true
    · rw [if_pos (hiff.mpr hr), if_pos hr, ih _ _ hpw' hP']
    · rw [if_neg (fun h => hr (hiff.mp h)), if_neg hr, ih _ _ hpw' hP']

theorem OMA.a389238_vmap (iv : ℕ → ℤ × ℤ) (P : ℕ → Prop)
    (Hm : ∀ x y, P x → P y → x < y → (iv y).2 < (iv x).2 ∧ (iv y).1 < (iv x).1)
    (Hp : ∀ x, P x → (iv x).1 < (iv x).2) :
    ∀ (ys : List ℕ) (last : ℕ), (last :: ys).Pairwise (· < ·) → (∀ x ∈ last :: ys, P x) →
      OMA.a389238_Val ((last :: ys).map iv) := by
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

theorem OMA.a389238_Jm (s m d d' : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd' : d' ∣ m) (h : d < d')
    (hd1 : 1 ≤ d) :
    OMA.a389238_Az s m d' < OMA.a389238_Az s m d ∧
      OMA.a389238_Bz s m d' < OMA.a389238_Bz s m d ∧
      (OMA.a389238_Az s m d' < OMA.a389238_Bz s m d ↔ 2 ^ (s + 1) * d < d') := by
  obtain ⟨c, rfl⟩ := hd
  obtain ⟨c', hc'⟩ := hd'
  exact OMA.a389238_J s d c d' c' hm hc' h hd1

theorem OMA.a389238_Jposm (s m d : ℕ) (hm : m % 2 = 1) (hd : d ∣ m) (hd1 : 1 ≤ d) :
    OMA.a389238_Bz s m d < OMA.a389238_Az s m d ∧
      2 * (OMA.a389238_Az s m d - OMA.a389238_Bz s m d) =
        ((2 : ℤ) ^ (s + 1) - 1) * ((d : ℤ) + ((m / d : ℕ) : ℤ)) := by
  obtain ⟨c, rfl⟩ := hd
  exact OMA.a389238_Jpos s d c hm hd1

/-- The parts of `SRS(2^s m)`: cluster sums over the sorted divisors of the odd part. -/
theorem OMA.a389238_parts (s m : ℕ) (hm : m % 2 = 1) (ds : List ℕ) (hD : OMA.a389238_sD m = 1 :: ds) :
    OMA.a389238_prs 0 (srsWidthsFull (2 ^ s * m)) = OMA.a389238_scan (fun x y => decide (2 ^ (s + 1) * x < y))
      (fun d => OMA.a389238_Az s m d - OMA.a389238_Bz s m d)
      (OMA.a389238_Az s m 1 - OMA.a389238_Bz s m 1) 1 ds := by
  have hm1 : 1 ≤ m := by omega
  have hpw := OMA.a389238_sdpw m
  have hmem : ∀ x ∈ (1 :: ds), 1 ≤ x ∧ x ∣ m := fun x hx => by
    rw [← hD] at hx
    exact (OMA.a389238_sdmem m x hm1).mp hx
  rw [hD] at hpw
  have hA1 : OMA.a389238_Az s m 1 = ((2 ^ s * m : ℕ) : ℤ) := by
    unfold OMA.a389238_Az
    have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
      rw [pow_succ]
      ring
    rw [Nat.div_one, e]
    omega
  have hval := OMA.a389238_vmap (OMA.a389238_ivJ s m) (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := OMA.a389238_Jm s m x y hm hx.2 hy.2 hxy hx.1
      exact ⟨this.1, this.2.1⟩)
    (fun x hx => (OMA.a389238_Jposm s m x hm hx.2 hx.1).1) ds 1 hpw hmem
  have hcl := OMA.a389238_cls (OMA.a389238_ivJ s m) (fun x y => decide (2 ^ (s + 1) * x < y))
    (fun x => 1 ≤ x ∧ x ∣ m)
    (fun x y hx hy hxy => by
      have := (OMA.a389238_Jm s m x y hm hx.2 hy.2 hxy hx.1).2.2
      rw [decide_eq_true_eq]
      exact this) ds (OMA.a389238_Az s m 1 - OMA.a389238_Bz s m 1) 1 hpw hmem
  show OMA.a389238_prs 0 (srsWidthsFull (2 ^ s * m)) = _
  rw [OMA.a389238_full s m hm, hD, List.map_cons, ← hA1]
  have hat := OMA.a389238_AT (ds.map (OMA.a389238_ivJ s m)) (OMA.a389238_Bz s m 1)
    (OMA.a389238_Az s m 1) (2 * (2 ^ s * m) - 1) hval (fun q hq => by
      have hq' : q ∈ (1 :: ds).map (OMA.a389238_ivJ s m) := hq
      rw [List.mem_map] at hq'
      obtain ⟨d, hd, rfl⟩ := hq'
      have hdm := hmem d hd
      have hle : 2 ^ (s + 1) * d ≤ 2 ^ (s + 1) * m :=
        Nat.mul_le_mul_left _ (Nat.le_of_dvd (by omega) hdm.2)
      have e : 2 ^ (s + 1) * m = 2 * (2 ^ s * m) := by
        rw [pow_succ]
        ring
      rw [hA1]
      show ((2 ^ s * m : ℕ) : ℤ) - OMA.a389238_Bz s m d ≤ _
      unfold OMA.a389238_Bz
      have hk : 1 ≤ 2 ^ s * m := Nat.mul_pos (by positivity) (by omega)
      have hc1 : 1 ≤ m / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdm.2) hdm.1
      omega)
  exact hat.trans hcl


theorem OMA.a389238_pe : ∀ (l : List ℤ) (acc : ℤ), posRunSumsAux acc l = OMA.a389238_prs acc l
  | [], _ => rfl
  | x :: xs, acc => by
    show (if 0 < x then posRunSumsAux (acc + x) xs
        else (if 0 < acc then [acc] else []) ++ posRunSumsAux 0 xs) =
      (if 0 < x then OMA.a389238_prs (acc + x) xs
        else (if 0 < acc then [acc] else []) ++ OMA.a389238_prs 0 xs)
    rw [OMA.a389238_pe xs, OMA.a389238_pe xs]

/-- The divisors of the counterexample `265727 = 7^2 * 11 * 17 * 29`. -/
theorem OMA.a389238_dv (d : ℕ) (h : d ∣ 265727) :
    d ∈ [1, 7, 11, 17, 29, 49, 77, 119, 187, 203, 319, 493, 539, 833, 1309, 1421, 2233, 3451,
      5423, 9163, 15631, 24157, 37961, 265727] := by
  have h' : d ∣ 7 ^ 2 * (11 * (17 * 29)) := h
  obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp h'
  obtain ⟨c, e, hc, he, rfl⟩ := Nat.dvd_mul.mp hb
  obtain ⟨f, g, hf, hg, rfl⟩ := Nat.dvd_mul.mp he
  obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow (by norm_num : Nat.Prime 7)).mp ha
  rcases (Nat.dvd_prime (by norm_num : Nat.Prime 11)).mp hc with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 17)).mp hf with rfl | rfl <;>
    rcases (Nat.dvd_prime (by norm_num : Nat.Prime 29)).mp hg with rfl | rfl <;>
    interval_cases i <;> decide

theorem OMA.a389238_sd : OMA.a389238_sD 265727 =
    [1, 7, 11, 17, 29, 49, 77, 119, 187, 203, 319, 493, 539, 833, 1309, 1421, 2233, 3451,
      5423, 9163, 15631, 24157, 37961, 265727] := by
  have hb : ∀ d ∈ [1, 7, 11, 17, 29, 49, 77, 119, 187, 203, 319, 493, 539, 833, 1309, 1421, 2233,
      3451, 5423, 9163, 15631, 24157, 37961, 265727], 1 ≤ d ∧ d ∣ 265727 := by decide
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·)) (OMA.a389238_sdpw _) (by decide)
  intro d
  rw [OMA.a389238_sdmem _ d (by norm_num)]
  exact ⟨fun h => OMA.a389238_dv d h.2, hb d⟩

theorem OMA.a389238_pl : srsPartsList 265727 = [132864, 103632, 132864] := by
  have h : OMA.a389238_prs 0 (srsWidthsFull 265727) = _ :=
    OMA.a389238_parts 0 265727 (by norm_num) _ OMA.a389238_sd
  show posRunSumsAux 0 (srsWidthsFull 265727) = _
  rw [OMA.a389238_pe, h]
  decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a389238.main) := by
  intro h
  have hp := OMA.a389238_pl
  obtain ⟨-, p, q, hp1, -, hpq, hq2, hk⟩ := h 265727 (by norm_num) ⟨132863, by norm_num⟩
    (by rw [hp]; rfl) (by rw [hp]; decide)
  have hd := OMA.a389238_dv p ⟨q, hk⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | exact absurd hp1 (by norm_num)
