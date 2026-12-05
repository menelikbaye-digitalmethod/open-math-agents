import OMAStatements.S_oeis_a223278

namespace OMA.S_oeis_a223278

open PowerSeries Finset










/-- Rows valid and consecutive rows compatible. -/
def Valid {n : ℕ} (f : Fin n → Fin 20 × Fin 20 × Fin 20 × Fin 20) : Prop :=
  (∀ i, hrow (f i)) ∧ ∀ i j : Fin n, j.val = i.val + 1 → ok (f i) (f j)

instance {n : ℕ} : DecidablePred (@Valid n) := fun f => by unfold Valid; infer_instance

/-- W(n, r): valid arrays with n + 1 rows whose first row is r. -/
def W (n : ℕ) (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) : ℕ :=
  ((univ : Finset (Fin (n + 1) → Fin 20 × Fin 20 × Fin 20 × Fin 20)).filter (fun f => Valid f ∧ f 0 = r)).card

lemma valid_cons {n : ℕ} (x : Fin 20 × Fin 20 × Fin 20 × Fin 20) (g : Fin (n + 1) → Fin 20 × Fin 20 × Fin 20 × Fin 20) :
    Valid (Fin.cons x g : Fin (n + 2) → Fin 20 × Fin 20 × Fin 20 × Fin 20) ↔
      hrow x ∧ ok x (g 0) ∧ Valid g := by
  constructor
  · rintro ⟨hr, h⟩
    refine ⟨by simpa using hr 0, ?_, fun i => by simpa using hr i.succ, ?_⟩
    · have := h 0 1 (by simp)
      simpa using this
    · intro i j hij
      have := h i.succ j.succ (by simp [hij])
      simpa using this
  · rintro ⟨hx, h0, hg, hgo⟩
    refine ⟨?_, ?_⟩
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hx
      | succ i => simpa using hg i
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          have hj : j = 0 := by ext; simp at hij; omega
          subst hj
          simpa using h0
      | succ i =>
        induction j using Fin.cases with
        | zero => simp at hij
        | succ j =>
          simp only [Fin.cons_succ]
          exact hgo i j (by simp at hij; omega)

lemma a_succ (n : ℕ) : a (n + 1) = ∑ r : Fin 20 × Fin 20 × Fin 20 × Fin 20, if r.1 = 0 then W n r else 0 := by
  unfold a W
  rw [Finset.card_eq_sum_card_fiberwise (f := fun f => f 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs with hr
  · congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, h4⟩
      exact ⟨⟨h1, h2⟩, h4⟩
    · rintro ⟨⟨h1, h2⟩, h4⟩
      refine ⟨⟨h1, h2, fun i hi => ?_⟩, h4⟩
      have : i = 0 := Fin.ext hi
      rw [this, h4, hr]
  · rw [Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨_, _, h3⟩, h4⟩
    exact hr (h4 ▸ h3 0 rfl)

lemma W_zero (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) : W 0 r = if hrow r then 1 else 0 := by
  unfold W
  split_ifs with hr
  · rw [Finset.card_eq_one]
    refine ⟨fun _ => r, ?_⟩
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨_, hf⟩
      funext i
      rw [Fin.fin_one_eq_zero i, hf]
    · rintro rfl
      refine ⟨⟨fun _ => hr, ?_⟩, rfl⟩
      intro i j hij
      have := j.isLt
      omega
  · rw [Finset.card_eq_zero]
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨h1, _⟩, h0⟩
    exact hr (h0 ▸ h1 0)

/-- Prepending the row r to an array with n + 1 rows. -/
def consEmb (n : ℕ) (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) :
    (Fin (n + 1) → Fin 20 × Fin 20 × Fin 20 × Fin 20) ↪ (Fin (n + 2) → Fin 20 × Fin 20 × Fin 20 × Fin 20) where
  toFun g := Fin.cons r g
  inj' g g' h := by
    funext i
    have := congrFun h i.succ
    simpa using this

lemma consEmb_apply (n : ℕ) (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) (g : Fin (n + 1) → Fin 20 × Fin 20 × Fin 20 × Fin 20) :
    consEmb n r g = Fin.cons r g := rfl

lemma W_succ (n : ℕ) (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) :
    W (n + 1) r = ∑ s : Fin 20 × Fin 20 × Fin 20 × Fin 20, if hrow r ∧ ok r s then W n s else 0 := by
  have e : ((univ : Finset (Fin (n + 2) → Fin 20 × Fin 20 × Fin 20 × Fin 20)).filter
      (fun f => Valid f ∧ f 0 = r)) =
      (((univ : Finset (Fin (n + 1) → Fin 20 × Fin 20 × Fin 20 × Fin 20)).filter
        (fun g => (hrow r ∧ ok r (g 0)) ∧ Valid g)).map (consEmb n r)) := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, consEmb_apply]
    constructor
    · rintro ⟨hv, h0⟩
      refine ⟨Fin.tail f, ?_, ?_⟩
      · have hf : f = Fin.cons r (Fin.tail f) := by
          rw [← h0]; exact (Fin.cons_self_tail f).symm
        rw [hf, valid_cons] at hv
        exact ⟨⟨hv.1, hv.2.1⟩, hv.2.2⟩
      · rw [← h0]; exact Fin.cons_self_tail f
    · rintro ⟨g, ⟨⟨h1, h2⟩, hg⟩, rfl⟩
      exact ⟨(valid_cons r g).2 ⟨h1, h2, hg⟩, by simp⟩
  unfold W
  rw [e, Finset.card_map]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g => g 0) (t := univ) (by simp)]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  split_ifs with hrs
  · congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨_, hg⟩, h0⟩
      exact ⟨hg, h0⟩
    · rintro ⟨hg, h0⟩
      exact ⟨⟨⟨hrs.1, h0 ▸ hrs.2⟩, hg⟩, h0⟩
  · rw [Finset.card_eq_zero]
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
    rintro ⟨⟨⟨h1, h2⟩, _⟩, h0⟩
    exact hrs ⟨h1, h0 ▸ h2⟩

/-- The adjacency as one bit mask: y is adjacent to x when bit 20 x + y of `MASK` is set. -/
def MASK : ℕ := 847302299628059881512209833736598988471232463773564974877329715162886529365716318232546312462895219986638180485889523750

/-- Fast adjacency. -/
def adjB (x y : Fin 20) : Bool := Nat.testBit MASK (20 * x.val + y.val)

set_option maxHeartbeats 4000000 in
lemma adj_iff : ∀ x y : Fin 20, adj x y ↔ adjB x y = true := by
  decide +kernel

/-- Fast row test. -/
def hrowB (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) : Bool := adjB r.1 r.2.1 && (adjB r.2.1 r.2.2.1 && (adjB r.2.2.1 r.2.2.2))

/-- Fast compatibility test. -/
def okB (r s : Fin 20 × Fin 20 × Fin 20 × Fin 20) : Bool :=
  adjB r.1 s.2.1 && (adjB r.2.1 s.2.2.1 && (adjB r.2.2.1 s.2.2.2 && (adjB r.2.1 s.1 && (adjB r.2.2.1 s.2.1 && (adjB r.2.2.2 s.2.2.1)))))

lemma hrow_iff (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) : hrow r ↔ hrowB r = true := by
  simp only [hrow, hrowB, adj_iff, Bool.and_eq_true]

lemma ok_iff (r s : Fin 20 × Fin 20 × Fin 20 × Fin 20) : ok r s ↔ okB r s = true := by
  simp only [ok, okB, adj_iff, Bool.and_eq_true]

lemma W_invalid (n : ℕ) (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) (h : hrowB r = false) : W n r = 0 := by
  unfold W
  rw [Finset.card_eq_zero]
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  rintro ⟨⟨h1, _⟩, h0⟩
  have h2 := (hrow_iff r).1 (h0 ▸ h1 0)
  rw [h] at h2
  exact Bool.false_ne_true h2

lemma W_zeroB (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) : W 0 r = if hrowB r = true then 1 else 0 := by
  rw [W_zero]
  by_cases hr : hrowB r = true
  · rw [if_pos hr, if_pos ((hrow_iff r).2 hr)]
  · rw [if_neg hr, if_neg (fun h => hr ((hrow_iff r).1 h))]

/-- The labels adjacent to c. -/
def N (c : Fin 20) : Finset (Fin 20) := univ.filter (fun y => adjB c y = true)

lemma sum_N (c : Fin 20) (F : Fin 20 → ℕ) :
    ∑ y ∈ N c, F y = ∑ y : Fin 20, if adjB c y = true then F y else 0 :=
  Finset.sum_filter _ _

lemma ite_and (b1 b2 : Bool) (X : ℕ) :
    (if b1 = true then (if b2 = true then X else 0) else 0) = if (b1 && b2) = true then X else 0 := by
  cases b1 <;> cases b2 <;> rfl

/-- The sum of g over the valid rows allowed below r, enumerated entry by entry: each entry runs
over the neighbors of the entry before it (the first over the neighbors of an entry of r), and
the other conditions on it are tested. -/
def succSum (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) (g : Fin 20 × Fin 20 × Fin 20 × Fin 20 → ℕ) : ℕ :=
  ∑ x ∈ N r.2.1, ∑ y ∈ N x, (if (adjB r.1 y && (adjB r.2.2.1 y)) = true then ∑ z ∈ N y, (if (adjB r.2.1 z && (adjB r.2.2.2 z)) = true then ∑ u ∈ N z, (if adjB r.2.2.1 u = true then g (x, y, z, u) else 0) else 0) else 0)

lemma cond_split (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) (x y z u : Fin 20) :
    (okB r (x, y, z, u) && hrowB (x, y, z, u)) = (adjB r.2.1 x && ((adjB x y && (adjB r.1 y && (adjB r.2.2.1 y))) && ((adjB y z && (adjB r.2.1 z && (adjB r.2.2.2 z))) && ((adjB z u && (adjB r.2.2.1 u)))))) := by
  simp only [okB, hrowB]
  generalize adjB r.1 y = b0
  generalize adjB r.2.1 z = b1
  generalize adjB r.2.2.1 u = b2
  generalize adjB r.2.1 x = b3
  generalize adjB r.2.2.1 y = b4
  generalize adjB r.2.2.2 z = b5
  generalize adjB x y = b6
  generalize adjB y z = b7
  generalize adjB z u = b8
  revert b0 b1 b2 b3 b4 b5 b6 b7 b8
  decide

lemma succ_eq (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) (hr : hrowB r = true) (g : Fin 20 × Fin 20 × Fin 20 × Fin 20 → ℕ)
    (hg : ∀ s, hrowB s = false → g s = 0) :
    (∑ s : Fin 20 × Fin 20 × Fin 20 × Fin 20, if hrow r ∧ ok r s then g s else 0) = succSum r g := by
  have e1 : ∀ s : Fin 20 × Fin 20 × Fin 20 × Fin 20, (if hrow r ∧ ok r s then g s else 0) =
      if (okB r s && hrowB s) = true then g s else 0 := by
    intro s
    by_cases hs : hrowB s = true
    · simp [hrow_iff, ok_iff, hr, hs]
    · have h0 : g s = 0 := hg s (by simpa using hs)
      simp [h0]
  rw [Finset.sum_congr rfl (fun s _ => e1 s)]
  simp only [Fintype.sum_prod_type]
  unfold succSum
  simp only [sum_N, ite_and]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h0 : adjB r.2.1 x = true
  · rw [if_pos h0]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    by_cases h1 : (adjB x y && (adjB r.1 y && (adjB r.2.2.1 y))) = true
    · rw [if_pos h1]
      refine Finset.sum_congr rfl (fun z _ => ?_)
      by_cases h2 : (adjB y z && (adjB r.2.1 z && (adjB r.2.2.2 z))) = true
      · rw [if_pos h2]
        refine Finset.sum_congr rfl (fun u _ => ?_)
        by_cases h3 : (adjB z u && (adjB r.2.2.1 u)) = true
        · rw [if_pos h3]
          simp [cond_split, h0, h1, h2, h3]
        · rw [if_neg h3]
          simp [cond_split, h0, h1, h2, h3]
      · rw [if_neg h2]
        refine Finset.sum_eq_zero (fun u _ => ?_)
        simp [cond_split, h0, h1, h2]
    · rw [if_neg h1]
      refine Finset.sum_eq_zero (fun z _ => Finset.sum_eq_zero (fun u _ => ?_))
      simp [cond_split, h0, h1]
  · rw [if_neg h0]
    refine Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero (fun z _ => Finset.sum_eq_zero (fun u _ => ?_)))
    simp [cond_split, h0]

/-- The number of rows allowed below a row: 0 for an invalid row, otherwise 9, plus 6 for each j with x(i,j) = x(i,j+2). -/
def dtab (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) : ℕ :=
  if hrowB r = true then 9 + (if r.1 = r.2.2.1 then 6 else 0) + (if r.2.1 = r.2.2.2 then 6 else 0) else 0

set_option maxHeartbeats 4000000 in
lemma one_check : ∀ x y : Fin 20, adjB x y = true → ∀ z : Fin 20, adjB y z = true → ∀ u : Fin 20, adjB z u = true →
    succSum (x, y, z, u) (fun s => if hrowB s = true then 1 else 0) = dtab (x, y, z, u) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma base_check : ∀ x y : Fin 20, adjB x y = true → ∀ z : Fin 20, adjB y z = true → ∀ u : Fin 20, adjB z u = true →
    succSum (x, y, z, u) dtab + 36 = 17 * dtab (x, y, z, u) := by
  decide +kernel

lemma W_zero_fun : W 0 = fun s => if hrowB s = true then 1 else 0 := funext W_zeroB

lemma W_one (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) : W 1 r = dtab r := by
  by_cases hr : hrowB r = true
  · rw [W_succ, succ_eq r hr (W 0) (W_invalid 0), W_zero_fun]
    obtain ⟨x, y, z, u⟩ := r
    have h := hr
    simp only [hrowB, Bool.and_eq_true] at h
    exact one_check x y h.1 z h.2.1 u h.2.2
  · have hf : hrowB r = false := by simpa using hr
    rw [W_invalid 1 r hf]
    simp [dtab, hf]

lemma W_one_fun : W 1 = dtab := funext W_one

lemma W_rec (n : ℕ) (r : Fin 20 × Fin 20 × Fin 20 × Fin 20) :
    W (n + 2) r + 36 * W n r = 17 * W (n + 1) r := by
  induction n generalizing r with
  | zero =>
    by_cases hr : hrowB r = true
    · rw [show 0 + 2 = 1 + 1 from rfl, W_succ 1 r, succ_eq r hr (W 1) (W_invalid 1),
        show 0 + 1 = 1 from rfl, W_one_fun, W_zeroB, if_pos hr]
      obtain ⟨x, y, z, u⟩ := r
      have h := hr
      simp only [hrowB, Bool.and_eq_true] at h
      simpa using base_check x y h.1 z h.2.1 u h.2.2
    · have hf : hrowB r = false := by simpa using hr
      rw [W_invalid _ r hf, W_invalid _ r hf, W_invalid _ r hf]
  | succ n ih =>
    rw [W_succ (n + 2), W_succ (n + 1), W_succ n]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun s _ => ?_)
    split_ifs
    · exact ih s
    · simp

lemma a_rec (n : ℕ) : a (n + 3) + 36 * a (n + 1) = 17 * a (n + 2) := by
  rw [a_succ, a_succ, a_succ, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  split_ifs
  · exact W_rec n r
  · simp

lemma a_succ0 (n : ℕ) : a (n + 1) = ∑ t : Fin 20 × Fin 20 × Fin 20, W n (0, t) := by
  rw [a_succ, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin 20)]
  · simp
  · intro b _ hb
    exact Finset.sum_eq_zero (fun t _ => by simp [hb])
  · intro h
    exact absurd (Finset.mem_univ _) h

set_option maxHeartbeats 4000000 in
lemma a_one : a 1 = 27 := by
  rw [a_succ0]
  simp only [W_zeroB]
  decide +kernel

set_option maxHeartbeats 4000000 in
lemma a_two : a 2 = 351 := by
  rw [a_succ0]
  simp only [W_one]
  decide +kernel

/-- Barker's g.f.: Sum_{n >= 1} a(n) x^n = 27x(1 - 4x)/(1 - 17x + 36x^2). -/
theorem gf : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    (1 - 17 * X + 36 * X ^ 2) = 27 * X * (1 - 4 * X) := by
  set A := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) with hA
  have e1 : A * (1 - 17 * X + 36 * X ^ 2) = A - A * X ^ 1 * C 17 + A * X ^ 2 * C 36 := by
    rw [show (17 : ℚ⟦X⟧) = C 17 from (map_ofNat C 17).symm,
      show (36 : ℚ⟦X⟧) = C 36 from (map_ofNat C 36).symm]
    ring
  have e2 : (27 : ℚ⟦X⟧) * X * (1 - 4 * X) = X ^ 1 * C 27 - X ^ 2 * C 108 := by
    rw [show (27 : ℚ⟦X⟧) = C 27 from (map_ofNat C 27).symm,
      show (4 : ℚ⟦X⟧) = C 4 from (map_ofNat C 4).symm,
      show (108 : ℚ) = 27 * 4 by norm_num, map_mul]
    ring
  rw [e1, e2]
  ext n
  simp only [map_sub, map_add, coeff_mul_C, coeff_mul_X_pow', coeff_X_pow, hA, coeff_mk]
  rcases n with _ | _ | _ | n
  · simp
  · simp [a_one]
  · simp [a_one, a_two] <;> norm_num
  · have h := a_rec n
    have hq : ((a (n + 3) : ℕ) : ℚ) + 36 * a (n + 1) = 17 * a (n + 2) := by exact_mod_cast h
    simp only [show ¬ (n + 3 = 0) by omega, show ¬ (n + 3 - 1 = 0) by omega, if_false,
      show 1 ≤ n + 3 by omega, show 2 ≤ n + 3 by omega, if_true, show ¬ (n + 3 = 1) by omega,
      show ¬ (n + 3 = 2) by omega, show n + 3 - 1 = n + 2 by omega,
      show n + 3 - 2 = n + 1 by omega, show ¬ (n + 2 = 0) by omega,
      show ¬ (n + 1 = 0) by omega]
    linear_combination hq

/-- The bracket of Barker's closed form. -/
noncomputable def Gf (n : ℕ) : ℝ := (17 - Real.sqrt 145) ^ n * (-1 + Real.sqrt 145) + (1 + Real.sqrt 145) * (17 + Real.sqrt 145) ^ n

lemma Gf_rec (n : ℕ) : Gf (n + 2) = 34 * Gf (n + 1) - 144 * Gf n := by
  have s2 : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
  unfold Gf
  have h1 : (17 - Real.sqrt 145) ^ 2 = 34 * (17 - Real.sqrt 145) - 144 := by
    linear_combination 1 * s2
  have h2 : (17 + Real.sqrt 145) ^ 2 = 34 * (17 + Real.sqrt 145) - 144 := by
    linear_combination 1 * s2
  rw [show (17 - Real.sqrt 145) ^ (n + 2) = (17 - Real.sqrt 145) ^ n * (17 - Real.sqrt 145) ^ 2 by ring,
    show (17 + Real.sqrt 145) ^ (n + 2) = (17 + Real.sqrt 145) ^ n * (17 + Real.sqrt 145) ^ 2 by ring]
  rw [h1, h2]
  ring

lemma Gf_zero : Gf 0 = 2 * Real.sqrt 145 := by
  have s2 : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
  unfold Gf
  linear_combination (0) * s2

lemma Gf_one : Gf 1 = 36 * Real.sqrt 145 := by
  have s2 : Real.sqrt 145 ^ 2 = 145 := Real.sq_sqrt (by norm_num)
  unfold Gf
  linear_combination (0) * s2

lemma Gf_two : Gf 2 = 936 * Real.sqrt 145 := by
  rw [show Gf 2 = Gf (0 + 2) from rfl, Gf_rec, show Gf (0 + 1) = Gf 1 from rfl, Gf_one, Gf_zero]
  ring

/-- Barker's closed form, for n >= 1. -/
theorem closed_form : ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      (3 * 2 ^ (-1 - (n : ℤ)) *
        ((17 - Real.sqrt 145) ^ n * (-1 + Real.sqrt 145) +
          (1 + Real.sqrt 145) * (17 + Real.sqrt 145) ^ n)) / Real.sqrt 145 := by
  have key : ∀ k, (a (k + 1) : ℝ) * 2 ^ (k + 2) * Real.sqrt 145 = 3 * Gf (k + 1) ∧
      (a (k + 2) : ℝ) * 2 ^ (k + 3) * Real.sqrt 145 = 3 * Gf (k + 2) := by
    intro k
    induction k with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [a_one, Gf_one]; push_cast; ring
      · rw [a_two, Gf_two]; push_cast; ring
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hr : ((a (k + 3) : ℕ) : ℝ) + 36 * a (k + 1) = 17 * a (k + 2) := by
        exact_mod_cast a_rec k
      have hg := Gf_rec (k + 1)
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hg
      show (a (k + 3) : ℝ) * 2 ^ (k + 4) * Real.sqrt 145 = 3 * Gf (k + 3)
      linear_combination (2 ^ (k + 4) * Real.sqrt 145) * hr + 34 * ih.2 - 144 * ih.1 - 3 * hg
  intro n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hk := (key k).1
  have hz : (2 : ℝ) ^ (-1 - ((k + 1 : ℕ) : ℤ)) = 1 / 2 ^ (k + 2) := by
    rw [show -1 - ((k + 1 : ℕ) : ℤ) = -((k + 2 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  have ha : (a (k + 1) : ℝ) = 3 * Gf (k + 1) / (2 ^ (k + 2) * Real.sqrt 145) := by
    rw [eq_div_iff (by positivity)]
    linear_combination hk
  show (a (k + 1) : ℝ) = (3 * 2 ^ (-1 - ((k + 1 : ℕ) : ℤ)) * Gf (k + 1)) / Real.sqrt 145
  rw [ha, hz]
  ring

/-- Both of Barker's conjectures. -/
theorem conjecture :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
    (1 - 17 * X + 36 * X ^ 2) =
      27 * X * (1 - 4 * X) ∧
    ∀ n : ℕ, 1 ≤ n → (a n : ℝ) =
      (3 * 2 ^ (-1 - (n : ℤ)) *
        ((17 - Real.sqrt 145) ^ n * (-1 + Real.sqrt 145) +
          (1 + Real.sqrt 145) * (17 + Real.sqrt 145) ^ n)) / Real.sqrt 145 :=
  ⟨gf, closed_form⟩



end OMA.S_oeis_a223278

theorem OMA.solution : type_of% @OMA.S_oeis_a223278.main :=
  OMA.S_oeis_a223278.conjecture
