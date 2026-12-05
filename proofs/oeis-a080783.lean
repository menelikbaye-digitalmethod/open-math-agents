import OMAStatements.S_oeis_a080783

namespace A080783D
open OMA.S_oeis_a080783

theorem history_succ (n : ℕ) : history (n + 1) = a (n + 1) :: history n := by
  cases h : history n with
  | nil => simp [history, h, a]
  | cons x l => simp [history, h, a]

theorem history_length (n : ℕ) : (history n).length = n := by
  induction n with
  | zero => simp [history]
  | succ n ih => rw [history_succ]; simp [ih]

theorem mem_history (n : ℕ) (x : ℤ) :
    x ∈ history n ↔ ∃ i, 1 ≤ i ∧ i ≤ n ∧ a i = x := by
  induction n with
  | zero => simp [history]
  | succ n ih =>
    rw [history_succ, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, h1, h2, h3⟩)
      · exact ⟨n + 1, by omega, le_refl _, h.symm⟩
      · exact ⟨i, h1, by omega, h3⟩
    · rintro ⟨i, h1, h2, h3⟩
      rcases Nat.lt_or_ge i (n + 1) with h | h
      · exact Or.inr ⟨i, h1, by omega, h3⟩
      · left; have : i = n + 1 := by omega
        subst this; exact h3.symm

theorem a_one : a 1 = 1 := by simp [a, history]

/-- the bit w(n): n occurs among a(1), ..., a(n-1). -/
def wb (n : ℕ) : Bool := decide (((n : ℕ) : ℤ) ∈ history (n - 1))

theorem wb_iff (n : ℕ) : wb n = true ↔ ∃ i, 1 ≤ i ∧ i < n ∧ a i = (n : ℤ) := by
  unfold wb
  rw [decide_eq_true_iff, mem_history]
  constructor
  · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, h1, by omega, h3⟩
  · rintro ⟨i, h1, h2, h3⟩; exact ⟨i, h1, by omega, h3⟩

theorem a_succ (m : ℕ) (hm : 1 ≤ m) :
    a (m + 1) = if wb (m + 1) = true then a m - 1 else a m + 5 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  have hh : history (k + 1) = a (k + 1) :: history k := history_succ k
  have e : a (k + 1 + 1) = (history (k + 1 + 1)).headD 0 := rfl
  rw [e]
  conv_lhs => rw [history]
  rw [hh]
  simp only [List.headD_cons]
  unfold wb
  simp only [Nat.add_sub_cancel, hh]
  split_ifs <;> simp_all

theorem a_succ_cases (m : ℕ) (hm : 1 ≤ m) : a (m + 1) = a m - 1 ∨ a (m + 1) = a m + 5 := by
  rw [a_succ m hm]; split_ifs <;> simp

theorem a_pos_bound (n : ℕ) (hn : 1 ≤ n) : a n ≤ 5 * n - 4 := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [a_one]
    · have := ih h; rcases a_succ_cases m h with e | e <;> rw [e] <;> push_cast <;> omega

/-- crossing lemma: the walk can only go down by steps of 1. -/
theorem crossing (v : ℤ) : ∀ d i : ℕ, 1 ≤ i → v ≤ a i → a (i + d) < v →
    ∃ m, i ≤ m ∧ m < i + d ∧ a m = v := by
  intro d
  induction d with
  | zero => intro i _ h1 h2; simp at h2; omega
  | succ d ih =>
    intro i hi h1 h2
    by_cases h : a (i + d) < v
    · obtain ⟨m, hm1, hm2, hm3⟩ := ih i hi h1 h
      exact ⟨m, hm1, by omega, hm3⟩
    · refine ⟨i + d, by omega, by omega, ?_⟩
      have := a_succ_cases (i + d) (by omega)
      rw [show i + (d + 1) = i + d + 1 by ring] at h2
      rcases this with e | e <;> rw [e] at h2 <;> omega

end A080783D

namespace A080783D
open OMA.S_oeis_a080783 Filter Topology

/-- number of n in [2, m) with w(n) = 1 -/
def Hc (m : ℕ) : ℕ := ((Finset.Ico 2 m).filter (fun n => wb n = true)).card

theorem Hc_succ (m : ℕ) (hm : 2 ≤ m) :
    Hc (m + 1) = Hc m + (if wb m = true then 1 else 0) := by
  unfold Hc
  rw [Nat.Ico_succ_right_eq_insert_Ico (by omega : 2 ≤ m), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · rfl

theorem a_formula (n : ℕ) (hn : 1 ≤ n) : a n = 5 * n - 4 - 6 * (Hc (n + 1) : ℤ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [a_one, Hc]
    · have := ih h
      rw [Hc_succ (m + 1) (by omega), a_succ m h]
      split_ifs <;> push_cast <;> omega

theorem bound_of_equiv
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ)))
    (k : ℕ) (hk : 0 < k) : ∃ N0, ∀ n ≥ N0, (k : ℤ) * |a n - 3 * n| ≤ n := by
  have hc : (0 : ℝ) < 1 / (3 * k) := by positivity
  have := h.isLittleO.def hc
  rw [eventually_atTop] at this
  obtain ⟨N0, hN⟩ := this
  refine ⟨N0, fun n hn => ?_⟩
  have h1 := hN n hn
  simp only [Pi.sub_apply, Real.norm_eq_abs] at h1
  have h3 : |(3 : ℝ) * n| = 3 * n := abs_of_nonneg (by positivity)
  rw [h3] at h1
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have h4 : (k : ℝ) * |(a n : ℝ) - 3 * n| ≤ n := by
    have := mul_le_mul_of_nonneg_left h1 hkr.le
    calc (k : ℝ) * |(a n : ℝ) - 3 * n| ≤ k * (1 / (3 * k) * (3 * n)) := this
      _ = n := by field_simp
  have : ((k * |a n - 3 * n| : ℤ) : ℝ) ≤ ((n : ℤ) : ℝ) := by push_cast; exact h4
  exact_mod_cast this

/-- eventually a(n) ≥ 2n and ≤ 4n -/
theorem lin_bounds
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ))) :
    ∃ N1, 1 ≤ N1 ∧ ∀ n : ℕ, N1 ≤ n → 2 * (n : ℤ) ≤ a n ∧ a n ≤ 4 * n := by
  obtain ⟨N0, hN⟩ := bound_of_equiv h 1 one_pos
  refine ⟨N0 + 1, by omega, fun n hn => ?_⟩
  have := hN n (by omega)
  simp only [Nat.cast_one, one_mul] at this
  constructor <;> [have := neg_abs_le (a n - 3 * n); have := le_abs_self (a n - 3 * n)] <;> omega

end A080783D

namespace A080783D
open OMA.S_oeis_a080783 Filter Topology

/-- f N = o(N), stated with integer constants -/
def Small (f : ℕ → ℕ) : Prop := ∀ k : ℕ, 0 < k → ∃ N0, ∀ N, N0 ≤ N → k * f N ≤ N

theorem small_of_bound {f g : ℕ → ℕ} (hg : Small g) (A B C D : ℕ) (hB1 : 1 ≤ B)
    (hb : ∃ N0, ∀ N, N0 ≤ N → f N ≤ A * g (B * N + C) + D) : Small f := by
  intro k hk
  obtain ⟨N0, hN0⟩ := hb
  obtain ⟨Ng, hNg⟩ := hg (2 * k * A * (B + 1) + 1) (by omega)
  refine ⟨N0 + Ng + C + 2 * k * D + 1, fun N hN => ?_⟩
  have h1 := hN0 N (by omega)
  have hBN : N ≤ B * N := Nat.le_mul_of_pos_left N hB1
  have h2 := hNg (B * N + C) (by omega)
  have h3 : B * N + C ≤ (B + 1) * N := by nlinarith
  have h4 : 2 * k * A * g (B * N + C) * (B + 1) ≤ N * (B + 1) := by nlinarith
  have h5 : 2 * k * A * g (B * N + C) ≤ N := Nat.le_of_mul_le_mul_right h4 (by omega)
  have h6 : k * f N ≤ k * (A * g (B * N + C) + D) := Nat.mul_le_mul_left k h1
  nlinarith

theorem small_add {f g : ℕ → ℕ} (hf : Small f) (hg : Small g) : Small (fun N => f N + g N) := by
  intro k hk
  obtain ⟨N1, h1⟩ := hf (2 * k) (by omega)
  obtain ⟨N2, h2⟩ := hg (2 * k) (by omega)
  refine ⟨N1 + N2, fun N hN => ?_⟩
  have := h1 N (by omega); have := h2 N (by omega)
  simp only; nlinarith

section
open Classical

/-- index i is bad when its value also occurs at another index -/
def bad (i : ℕ) : Prop := 1 ≤ i ∧ ∃ j, 1 ≤ j ∧ j ≠ i ∧ a j = a i

noncomputable def badC (N : ℕ) : ℕ := ((Finset.range N).filter bad).card

theorem nonunique_card (S : Finset ℕ) (f : ℕ → ℤ) :
    (S.filter (fun i => ∃ j ∈ S, j ≠ i ∧ f j = f i)).card ≤ 2 * (S.card - (S.image f).card) := by
  set T := S.filter (fun i => ∃ j ∈ S, j ≠ i ∧ f j = f i) with hT
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hU : S.image f = (S \ T).image f ∪ T.image f := by
    rw [← Finset.image_union, Finset.sdiff_union_of_subset hTS]
  have hD : Disjoint ((S \ T).image f) (T.image f) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv1
    obtain ⟨j, hj, hji⟩ := Finset.mem_image.mp hv2
    rw [Finset.mem_sdiff] at hi
    apply hi.2
    rw [hT, Finset.mem_filter]
    refine ⟨hi.1, j, hTS hj, ?_, hji⟩
    rintro rfl; exact hi.2 hj
  have hI : ((S \ T).image f).card = (S \ T).card := by
    apply Finset.card_image_of_injOn
    intro i hi j hj hij
    by_contra hne
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe] at hi hj
    apply hi.2
    rw [hT, Finset.mem_filter]
    exact ⟨hi.1, j, hj.1, fun h => hne h.symm, hij.symm⟩
  have hF : 2 * (T.image f).card ≤ T.card := by
    rw [Finset.card_eq_sum_card_image f T, Finset.card_eq_sum_ones (T.image f), Finset.mul_sum]
    apply Finset.sum_le_sum
    intro v hv
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
    have hi' := hi
    rw [hT, Finset.mem_filter] at hi'
    obtain ⟨j, hj, hne, hfj⟩ := hi'.2
    have hjT : j ∈ T := by
      rw [hT, Finset.mem_filter]
      exact ⟨hj, i, hi'.1, fun h => hne h.symm, hfj.symm⟩
    have : 1 < (T.filter (fun x => f x = f i)).card := by
      rw [Finset.one_lt_card]
      exact ⟨i, by simp [hi], j, by simp [hjT, hfj], fun h => hne h.symm⟩
    omega
  have hc1 : (S.image f).card = (S \ T).card + (T.image f).card := by
    rw [hU, Finset.card_union_of_disjoint hD, hI]
  have hc2 : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card hTS
  omega

/-- D(M): M minus the number of distinct values among a(1..M) -/
noncomputable def Dc (M : ℕ) : ℕ := M - ((Finset.Ico 1 (M + 1)).image a).card

theorem badC_le (N1 : ℕ) (hN1 : ∀ n : ℕ, N1 ≤ n → 2 * (n : ℤ) ≤ a n) (N : ℕ) (hN : N1 ≤ 5 * N) :
    badC N ≤ 2 * Dc (5 * N) := by
  have key := nonunique_card (Finset.Ico 1 (5 * N + 1)) a
  have hcard : (Finset.Ico 1 (5 * N + 1)).card = 5 * N := by simp
  rw [hcard] at key
  unfold Dc badC
  refine le_trans (Finset.card_le_card ?_) key
  intro i hi
  rw [Finset.mem_filter, Finset.mem_range] at hi
  obtain ⟨hi1, j, hj1, hji, hja⟩ := hi.2
  have hai := a_pos_bound i hi1
  have hj : j ≤ 5 * N := by
    by_contra hc
    have := hN1 j (by omega)
    push_cast at *; omega
  rw [Finset.mem_filter]
  refine ⟨by simp; omega, j, by simp; omega, hji, hja⟩

theorem Dc_small
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ))) :
    Small Dc := by
  intro k hk
  obtain ⟨N0, hN0⟩ := bound_of_equiv h k hk
  refine ⟨N0 + 6 * k + 1, fun M hM => ?_⟩
  set X := (3 * k - 1) * M / k with hX
  have hX1 : k * X ≤ (3 * k - 1) * M := Nat.mul_div_le _ _
  have hX2 : (3 * k - 1) * M < k * (X + 1) := by
    have := Nat.lt_mul_div_succ ((3 * k - 1) * M) hk
    rw [← hX] at this; linarith
  have hXM : M ≤ X := by
    by_contra hc
    have : k * (X + 1) ≤ k * M := Nat.mul_le_mul_left k (by omega)
    have : k * M ≤ (3 * k - 1) * M := Nat.mul_le_mul_right M (by omega)
    omega
  -- the values n in [2, X] with w(n)=1 are among a(1..M)
  have hsub : ((Finset.Ico 2 (X + 1)).filter (fun n => wb n = true)).image (fun n : ℕ => (n : ℤ))
      ⊆ (Finset.Ico 1 (M + 1)).image a := by
    intro v hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    rw [Finset.mem_filter, Finset.mem_Ico] at hn
    obtain ⟨i, hi1, hi2, hia⟩ := (wb_iff n).mp hn.2
    rw [Finset.mem_image]
    refine ⟨i, ?_, hia⟩
    rw [Finset.mem_Ico]
    refine ⟨hi1, ?_⟩
    by_contra hc
    have hb := hN0 i (by omega)
    have := neg_abs_le (a i - 3 * i)
    have h3 : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1 := by push_cast [show 1 ≤ 3 * k by omega]; ring
    have hX1' : (k : ℤ) * X ≤ (3 * k - 1) * M := by rw [← h3]; exact_mod_cast hX1
    have hiM : (M : ℤ) + 1 ≤ i := by omega
    have hnX : (n : ℤ) ≤ X := by omega
    nlinarith
  have hcardH : Hc (X + 1) ≤ ((Finset.Ico 1 (M + 1)).image a).card := by
    unfold Hc
    rw [← Finset.card_image_of_injective (f := fun n : ℕ => (n : ℤ)) _ Nat.cast_injective]
    exact Finset.card_le_card hsub
  have hform := a_formula X (by omega)
  have hb := hN0 X (by omega)
  have := le_abs_self (a X - 3 * X)
  have h3 : ((3 * k - 1 : ℕ) : ℤ) = 3 * (k : ℤ) - 1 := by push_cast [show 1 ≤ 3 * k by omega]; ring
  have hX2' : (3 * (k : ℤ) - 1) * M < k * (X + 1) := by rw [← h3]; exact_mod_cast hX2
  have hk' : (1 : ℤ) ≤ k := by exact_mod_cast hk
  -- 6 k Hc ≥ (2k-1) X - 4k
  have hA : (2 * (k : ℤ) - 1) * X - 4 * k ≤ 6 * k * Hc (X + 1) := by nlinarith
  have hB : (2 * (k : ℤ) - 1) * ((3 * k - 1) * M) ≤ (2 * k - 1) * (k * (X + 1)) :=
    mul_le_mul_of_nonneg_left hX2'.le (by linarith)
  have hC : (k : ℤ) * (6 * k * M - 5 * M - 6 * k) ≤ k * (6 * k * Hc (X + 1)) := by nlinarith
  have hE : (6 * k * M - 5 * M - 6 * k : ℤ) ≤ 6 * k * Hc (X + 1) :=
    le_of_mul_le_mul_left hC (by linarith)
  unfold Dc
  have hI : (Hc (X + 1) : ℤ) ≤ ((Finset.Ico 1 (M + 1)).image a).card := by exact_mod_cast hcardH
  have hle : ((Finset.Ico 1 (M + 1)).image a).card ≤ M := by
    refine le_trans Finset.card_image_le (by simp)
  zify [hle]
  nlinarith

theorem badC_small
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ))) :
    Small badC := by
  obtain ⟨N1, _, hN1⟩ := lin_bounds h
  exact small_of_bound (Dc_small h) 2 5 0 0 (by norm_num)
    ⟨N1, fun N hN => by simpa using badC_le N1 (fun n hn => (hN1 n hn).1) N (by omega)⟩

end

end A080783D

namespace A080783D
open OMA.S_oeis_a080783 Filter Topology

/-- the word P occurs in w starting at index s -/
def Matches (P : List Bool) (s : ℕ) : Prop := ∀ t, t < P.length → wb (s + t) = P.getD t false

/-- relative values: a(s+t) = a(s) + dsum P t along an occurrence of P at s -/
def dsum (P : List Bool) : ℕ → ℤ
  | 0 => 0
  | t + 1 => dsum P t + (if P.getD (t + 1) false = true then -1 else 5)

theorem vals {P : List Bool} {s : ℕ} (hm : Matches P s) (hs : 1 ≤ s) :
    ∀ t, t < P.length → a (s + t) = a s + dsum P t := by
  intro t
  induction t with
  | zero => intro _; simp [dsum]
  | succ t ih =>
    intro ht
    have h1 := ih (by omega)
    have h2 := hm (t + 1) ht
    rw [show s + (t + 1) = s + t + 1 by ring, a_succ (s + t) (by omega)]
    rw [show s + t + 1 = s + (t + 1) by ring, h2]
    simp only [dsum]
    split_ifs <;> rw [h1] <;> ring

def visitedB (P : List Bool) (u : ℤ) : Bool := (List.range P.length).any (fun t => dsum P t == u)

def gapB (P : List Bool) (u : ℤ) : Bool :=
  (List.range P.length).any fun t1 => (List.range P.length).any fun t2 =>
    decide (t1 < t2) && decide (t2 + 1 < P.length) && (P.getD t1 false == false) &&
    (P.getD (t2 + 1) false == false) && decide (dsum P t1 < u) && decide (u < dsum P t2) &&
    (List.range P.length).all (fun t => !(decide (t1 ≤ t) && decide (t ≤ t2)) || (dsum P t != u))

def checkB (P Q : List Bool) (off : ℤ) : Bool :=
  decide (0 < P.length) && decide (-(P.length : ℤ) ≤ off) && decide (off ≤ 5 * P.length) &&
  (List.range Q.length).all (fun i => if Q.getD i false = true then visitedB P (off + i)
    else gapB P (off + i))

theorem step_jump {n : ℕ} (hn : 2 ≤ n) (hw : wb n = false) : a n = a (n - 1) + 5 := by
  have := a_succ (n - 1) (by omega)
  rw [show n - 1 + 1 = n by omega] at this
  rw [this]; simp [hw]

theorem transfer {P Q : List Bool} {off : ℤ} (hc : checkB P Q off = true)
    (N1 : ℕ) (hN1 : ∀ n : ℕ, N1 ≤ n → 2 * (n : ℤ) ≤ a n)
    (s : ℕ) (hs : N1 + 2 * P.length + 2 ≤ s) (hm : Matches P s)
    (hclean : ∀ t, t < P.length → ¬ bad (s + t)) :
    Matches Q (a s + off).toNat := by
  simp only [checkB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
  obtain ⟨⟨⟨_, hoff1⟩, hoff2⟩, hQ⟩ := hc
  have has := hN1 s (by omega)
  have hval := vals hm (by omega)
  intro i hi
  have hpos : 0 ≤ a s + off := by push_cast at *; omega
  have hn : (((a s + off).toNat + i : ℕ) : ℤ) = a s + (off + i) := by
    push_cast; rw [Int.toNat_of_nonneg hpos]; ring
  set n := (a s + off).toNat + i with hndef
  have hQi := hQ i hi
  by_cases hq : Q.getD i false = true
  · rw [if_pos hq] at hQi
    rw [hq]
    simp only [visitedB, List.any_eq_true, List.mem_range, beq_iff_eq] at hQi
    obtain ⟨t, ht, hdt⟩ := hQi
    rw [wb_iff]
    refine ⟨s + t, by omega, ?_, ?_⟩
    · have : ((s + t : ℕ) : ℤ) < n := by rw [hn]; push_cast at *; omega
      exact_mod_cast this
    · rw [hval t ht, hn, hdt]
  · rw [if_neg hq] at hQi
    have hq' : Q.getD i false = false := by simpa using hq
    rw [hq']
    simp only [gapB, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq,
      beq_iff_eq, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq,
      Bool.and_eq_false_imp] at hQi
    obtain ⟨t1, ht1, t2, ht2, ⟨⟨⟨⟨⟨⟨h12, h2L⟩, hP1⟩, hP2⟩, hd1⟩, hd2⟩, hall⟩⟩ := hQi
    by_contra hw
    have hw' : wb n = true := by simpa using hw
    obtain ⟨j, hj1, hjn, hja⟩ := (wb_iff n).mp hw'
    rw [hn] at hja
    rcases Nat.lt_or_ge j (s + t1) with hj | hj
    · -- before the jump to h = a(s+t1)
      have hjump := step_jump (n := s + t1) (by omega) (by rw [hm t1 ht1]; exact hP1)
      have hh := hval t1 ht1
      obtain ⟨m, hm1, hm2, hm3⟩ := crossing (a (s + t1)) (s + t1 - 1 - j) j hj1
        (by rw [hja, hh]; omega) (by rw [show j + (s + t1 - 1 - j) = s + t1 - 1 by omega]; omega)
      exact hclean t1 ht1 ⟨by omega, m, by omega, by omega, hm3⟩
    · rcases Nat.lt_or_ge (s + t2) j with hj' | hj'
      · -- after the descent to l = a(s+t2)
        have hjump := step_jump (n := s + (t2 + 1)) (by omega) (by rw [hm (t2 + 1) h2L]; exact hP2)
        rw [show s + (t2 + 1) - 1 = s + t2 by omega] at hjump
        have hl := hval t2 (by omega)
        obtain ⟨m, hm1, hm2, hm3⟩ := crossing (a (s + t2)) (j - (s + (t2 + 1))) (s + (t2 + 1))
          (by omega) (by rw [hjump]; omega)
          (by rw [show s + (t2 + 1) + (j - (s + (t2 + 1))) = j by omega, hja, hl]; omega)
        exact hclean t2 (by omega) ⟨by omega, m, by omega, by omega, hm3⟩
      · -- inside the window
        have ht := hall (j - s) (by omega)
        have hv := hval (j - s) (by omega)
        rw [show s + (j - s) = j by omega, hja] at hv
        rcases ht with h | h
        · have := h (by omega); simp at this; omega
        · apply h; linarith

section
open Classical

noncomputable def occ (P : List Bool) (N : ℕ) : ℕ := ((Finset.range N).filter (Matches P)).card

theorem occ_transfer {P Q : List Bool} {off : ℤ} (hc : checkB P Q off = true)
    (N1 : ℕ) (hN1 : ∀ n : ℕ, N1 ≤ n → 2 * (n : ℤ) ≤ a n) (N : ℕ) :
    occ P N ≤ P.length * badC (N + P.length) + occ Q (5 * N + 5 * P.length) +
      (N1 + 2 * P.length + 2) := by
  set L := P.length with hL
  set S0 := N1 + 2 * L + 2 with hS0
  set U := (Finset.range N).filter (fun s => ∃ t, t < L ∧ bad (s + t))
  set G := (Finset.range N).filter (fun s => S0 ≤ s ∧ Matches P s ∧ ∀ t, t < L → ¬ bad (s + t))
  have hsub : (Finset.range N).filter (Matches P) ⊆ Finset.range S0 ∪ U ∪ G := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    simp only [Finset.mem_union, Finset.mem_range, U, G, Finset.mem_filter]
    by_cases h1 : s < S0
    · left; left; exact h1
    · by_cases h2 : ∃ t, t < L ∧ bad (s + t)
      · left; right; exact ⟨hs.1, h2⟩
      · right; push Not at h2; exact ⟨hs.1, by omega, hs.2, fun t ht => h2 t ht⟩
  have hU : U.card ≤ L * badC (N + L) := by
    have : U ⊆ (Finset.range L).biUnion (fun t => (Finset.range N).filter (fun s => bad (s + t))) := by
      intro s hs
      simp only [U, Finset.mem_filter, Finset.mem_range] at hs
      obtain ⟨t, ht, hb⟩ := hs.2
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
      exact ⟨t, ht, hs.1, hb⟩
    refine le_trans (Finset.card_le_card this) (le_trans Finset.card_biUnion_le ?_)
    have : ∀ t ∈ Finset.range L, ((Finset.range N).filter (fun s => bad (s + t))).card ≤ badC (N + L) := by
      intro t ht
      rw [Finset.mem_range] at ht
      unfold badC
      apply Finset.card_le_card_of_injOn (fun s => s + t)
      · intro s hs
        simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs ⊢
        exact ⟨by omega, hs.2⟩
      · intro x _ y _ h; simpa using h
    calc _ ≤ ∑ t ∈ Finset.range L, badC (N + L) := Finset.sum_le_sum this
      _ = L * badC (N + L) := by simp
  have hG : G.card ≤ occ Q (5 * N + 5 * L) := by
    unfold occ
    have hc' := hc
    simp only [checkB, Bool.and_eq_true, decide_eq_true_eq] at hc'
    apply Finset.card_le_card_of_injOn (fun s => (a s + off).toNat)
    · intro s hs
      simp only [G, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hs ⊢
      obtain ⟨hsN, hS0, hms, hcl⟩ := hs
      refine ⟨?_, transfer hc N1 hN1 s hS0 hms hcl⟩
      have h1 := a_pos_bound s (by omega)
      have h2 := hN1 s (by omega)
      have : a s + off < 5 * N + 5 * L := by push_cast at *; omega
      omega
    · intro x hx y hy hxy
      simp only [G, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hx hy hxy
      have h1 := hN1 x (by omega)
      have h2 := hN1 y (by omega)
      have hc'' := hc'.1.1.2
      have hL0 := hc'.1.1.1
      have e1 : ((a x + off).toNat : ℤ) = a x + off := Int.toNat_of_nonneg (by omega)
      have e2 : ((a y + off).toNat : ℤ) = a y + off := Int.toNat_of_nonneg (by omega)
      have heq : a x = a y := by
        have := congrArg (fun z : ℕ => (z : ℤ)) hxy
        omega
      by_contra hne
      exact hx.2.2.2 0 (by omega) ⟨by omega, y, by omega, fun h => hne h.symm, by simpa using heq.symm⟩
  calc occ P N ≤ (Finset.range S0 ∪ U ∪ G).card := Finset.card_le_card hsub
    _ ≤ (Finset.range S0 ∪ U).card + G.card := Finset.card_union_le _ _
    _ ≤ S0 + U.card + G.card := by
        have := Finset.card_union_le (Finset.range S0) U; simp at this; omega
    _ ≤ _ := by omega

theorem small_transfer {P Q : List Bool} {off : ℤ} (hc : checkB P Q off = true)
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ)))
    (hQ : Small (occ Q)) : Small (occ P) := by
  obtain ⟨N1, _, hN1⟩ := lin_bounds h
  have hb := badC_small h
  have h1 : Small (fun N => occ Q (5 * N + 5 * P.length)) :=
    small_of_bound hQ 1 5 (5 * P.length) 0 (by norm_num) ⟨0, fun N _ => by simp⟩
  have h2 : Small (fun N => P.length * badC (N + P.length)) :=
    small_of_bound hb P.length 1 P.length 0 (by norm_num) ⟨0, fun N _ => by simp⟩
  exact small_of_bound (small_add h2 h1) 1 1 0 (N1 + 2 * P.length + 2) (by norm_num)
    ⟨0, fun N _ => by
      have := occ_transfer hc N1 (fun n hn => (hN1 n hn).1) N
      simp only [one_mul, add_zero]; omega⟩

theorem small_rep (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ))) :
    Small (occ [false, true, false, true, true, true, true, false]) := by
  refine small_of_bound (badC_small h) 1 1 0 1 (by norm_num) ⟨0, fun N _ => ?_⟩
  simp only [one_mul, add_zero]
  unfold occ badC
  have : (Finset.range N).filter (Matches [false, true, false, true, true, true, true, false]) ⊆
      insert 0 ((Finset.range N).filter bad) := by
    intro s hs
    rw [Finset.mem_filter, Finset.mem_range] at hs
    rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    rcases Nat.eq_zero_or_pos s with h0 | h0
    · left; exact h0
    · right
      refine ⟨hs.1, h0, s + 6, by omega, by omega, ?_⟩
      have := vals hs.2 h0 6 (by simp)
      rw [this]; simp [dsum]
  exact le_trans (Finset.card_le_card this) (Finset.card_insert_le _ _)

end

end A080783D

namespace A080783D

theorem row1 : checkB [false, false, false] [false, false, false, false] 1 = true := by decide
theorem row2 : checkB [false, false, false, false] [false, false, true, false, false] 3 = true := by
  decide
theorem row3 : checkB [false, false, true, false, false]
    [false, false, false, true, true, false, false] 1 = true := by decide
theorem row4 : checkB [false, false, false, true, true, false, false]
    [false, true, false, false, true, true, true, false, false] 4 = true := by decide
theorem row5 : checkB [false, true, false, false, true, true, true, false, false]
    [false, true, false, true, true, true, true, false] 3 = true := by decide

end A080783D

namespace A080783D
open OMA.S_oeis_a080783 Filter Topology

def bn (b : Bool) : ℕ := if b = true then 1 else 0

def f5 (b0 b1 b2 b3 b4 : Bool) : ℕ :=
  if b0 = false ∧ b1 = false ∧ b2 = true ∧ b3 = false ∧ b4 = false then 1 else 0

def f3 (b0 b1 b2 : Bool) : ℕ := if b0 = false ∧ b1 = false ∧ b2 = false then 1 else 0

def ne1 (b0 b1 b2 : Bool) : ℕ := if bn b0 + bn b1 + bn b2 = 1 then 0 else 1

theorem window7 : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
    1 ≤ f5 b0 b1 b2 b3 b4 + f5 b1 b2 b3 b4 b5 + f5 b2 b3 b4 b5 b6 +
      (ne1 b0 b1 b2 + ne1 b1 b2 b3 + ne1 b2 b3 b4 + ne1 b3 b4 b5 + ne1 b4 b5 b6) := by decide

theorem triple : ∀ b0 b1 b2 : Bool, ne1 b0 b1 b2 + 1 ≤ bn b0 + bn b1 + bn b2 + 2 * f3 b0 b1 b2 := by
  decide

/-- functions of the position j -/
def F5 (j : ℕ) : ℕ := f5 (wb j) (wb (j + 1)) (wb (j + 2)) (wb (j + 3)) (wb (j + 4))
def F3 (j : ℕ) : ℕ := f3 (wb j) (wb (j + 1)) (wb (j + 2))
def NE (j : ℕ) : ℕ := ne1 (wb j) (wb (j + 1)) (wb (j + 2))
def X (j : ℕ) : ℕ := bn (wb j)

theorem shift_le (g : ℕ → ℕ) (i N M : ℕ) (hM : N + i ≤ M) :
    ∑ j ∈ Finset.Ico 2 N, g (j + i) ≤ ∑ j ∈ Finset.Ico 2 M, g j := by
  rw [Finset.sum_Ico_add' g 2 N i]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro x hx; simp only [Finset.mem_Ico] at hx ⊢; omega
  · intros; exact Nat.zero_le _

section
open Classical

theorem sum_F5_le (M : ℕ) :
    ∑ j ∈ Finset.Ico 2 M, F5 j ≤ occ [false, false, true, false, false] M := by
  unfold occ
  rw [Finset.card_filter]
  calc ∑ j ∈ Finset.Ico 2 M, F5 j
      ≤ ∑ j ∈ Finset.Ico 2 M, (if Matches [false, false, true, false, false] j then 1 else 0) := by
        apply Finset.sum_le_sum
        intro j _
        unfold F5 f5
        split_ifs with h1 h2
        · exact le_refl _
        · exfalso; apply h2
          intro t ht
          simp only [List.length_cons, List.length_nil] at ht
          interval_cases t <;> simp [h1]
        · exact Nat.zero_le _
        · exact le_refl _
    _ ≤ ∑ j ∈ Finset.range M, (if Matches [false, false, true, false, false] j then 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => by simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)
          (fun _ _ _ => Nat.zero_le _)

theorem sum_F3_le (M : ℕ) :
    ∑ j ∈ Finset.Ico 2 M, F3 j ≤ occ [false, false, false] M := by
  unfold occ
  rw [Finset.card_filter]
  calc ∑ j ∈ Finset.Ico 2 M, F3 j
      ≤ ∑ j ∈ Finset.Ico 2 M, (if Matches [false, false, false] j then 1 else 0) := by
        apply Finset.sum_le_sum
        intro j _
        unfold F3 f3
        split_ifs with h1 h2
        · exact le_refl _
        · exfalso; apply h2
          intro t ht
          simp only [List.length_cons, List.length_nil] at ht
          interval_cases t <;> simp [h1]
        · exact Nat.zero_le _
        · exact le_refl _
    _ ≤ ∑ j ∈ Finset.range M, (if Matches [false, false, false] j then 1 else 0) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => by simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega)
          (fun _ _ _ => Nat.zero_le _)

theorem sum_X (M : ℕ) : ∑ j ∈ Finset.Ico 2 M, X j = Hc M := by
  unfold Hc X bn
  rw [Finset.card_filter]

theorem final
    (h : Asymptotics.IsEquivalent atTop (fun n : ℕ => (a n : ℝ)) (fun n : ℕ => 3 * (n : ℝ)))
    (s3 : Small (occ [false, false, false])) (s5 : Small (occ [false, false, true, false, false])) :
    False := by
  obtain ⟨K0, hK0⟩ := bound_of_equiv h 100 (by norm_num)
  obtain ⟨A3, hA3⟩ := s3 1000 (by norm_num)
  obtain ⟨A5, hA5⟩ := s5 1000 (by norm_num)
  set N := K0 + A3 + A5 + 100
  set M := N + 4
  -- (1) summing the 7-window inequality
  have h1 : N - 2 ≤ 3 * occ [false, false, true, false, false] M +
      5 * ∑ j ∈ Finset.Ico 2 M, NE j := by
    have hw : ∑ j ∈ Finset.Ico 2 N, 1 ≤ ∑ j ∈ Finset.Ico 2 N,
        (F5 j + F5 (j + 1) + F5 (j + 2) +
          (NE j + NE (j + 1) + NE (j + 2) + NE (j + 3) + NE (j + 4))) := by
      apply Finset.sum_le_sum
      intro j _
      have := window7 (wb j) (wb (j + 1)) (wb (j + 2)) (wb (j + 3)) (wb (j + 4)) (wb (j + 5))
        (wb (j + 6))
      simpa [F5, NE, add_assoc] using this
    simp only [Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one, Finset.sum_add_distrib] at hw
    have e0 := shift_le F5 0 N M (by omega)
    have e1 := shift_le F5 1 N M (by omega)
    have e2 := shift_le F5 2 N M (by omega)
    have g0 := shift_le NE 0 N M (by omega)
    have g1 := shift_le NE 1 N M (by omega)
    have g2 := shift_le NE 2 N M (by omega)
    have g3 := shift_le NE 3 N M (by omega)
    have g4 := shift_le NE 4 N M (by omega)
    simp only [add_zero] at e0 g0
    have := sum_F5_le M
    omega
  -- (2) summing the triple inequality
  have h2 : ∑ j ∈ Finset.Ico 2 M, NE j + (M - 2) ≤ 3 * Hc (M + 2) + 2 * occ [false, false, false] M := by
    have hw : ∑ j ∈ Finset.Ico 2 M, (NE j + 1) ≤
        ∑ j ∈ Finset.Ico 2 M, (X j + X (j + 1) + X (j + 2) + 2 * F3 j) := by
      apply Finset.sum_le_sum
      intro j _
      exact triple (wb j) (wb (j + 1)) (wb (j + 2))
    simp only [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico, smul_eq_mul, mul_one,
      ← Finset.mul_sum] at hw
    have e0 := shift_le X 0 M (M + 2) (by omega)
    have e1 := shift_le X 1 M (M + 2) (by omega)
    have e2 := shift_le X 2 M (M + 2) (by omega)
    simp only [add_zero] at e0
    rw [sum_X (M + 2)] at e0 e1 e2
    have := sum_F3_le M
    omega
  have h3 := a_formula (M + 1) (by omega)
  rw [show M + 1 + 1 = M + 2 by ring] at h3
  have h4 := hK0 (M + 1) (by omega)
  have h4' := neg_abs_le (a (M + 1) - 3 * ((M + 1 : ℕ) : ℤ))
  have h5 := hA5 M (by omega)
  have h6 := hA3 M (by omega)
  push_cast at *
  omega

end

end A080783D

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a080783.main) := by
  intro h
  have s5 := A080783D.small_rep h
  have s4 := A080783D.small_transfer A080783D.row5 h s5
  have s3 := A080783D.small_transfer A080783D.row4 h s4
  have s2 := A080783D.small_transfer A080783D.row3 h s3
  have s1 := A080783D.small_transfer A080783D.row2 h s2
  have s0 := A080783D.small_transfer A080783D.row1 h s1
  exact A080783D.final h s0 s2
