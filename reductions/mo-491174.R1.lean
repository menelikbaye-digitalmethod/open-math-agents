import OMAStatements.S_mo_491174

/-!
Berend and Kolesnik, *Regularity of patterns in the factorization of n!*,
Journal of Number Theory 124 (2007), 181–192, prove the joint distribution
theorem used in H1. In the complementary case H2 counts equal pairs of
residues in translated windows using only products of bounded length.
-/

namespace OMA.R_mo_491174_R1

open Filter Finset
open scoped Topology

/-- Joint equidistribution of the factorial valuations at a finite set of
primes, in the common-modulus case of the Berend–Kolesnik theorem. -/
def H1 : Prop :=
  ∀ q : ℕ, 1 < q → ∀ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) →
    ∀ v : s → ZMod q,
      Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun j =>
        (fun p : s => (j.factorial.factorization p : ZMod q)) = v)).card : ℝ) / N)
        atTop (𝓝 (1 / (q : ℝ) ^ s.card))

/-- For infinitely many active primes, a bound on the frequency of
zero-valued products between two endpoints of a short window. The diagonal
is included, with empty product 1. The width H is fixed before N tends to infinity. -/
def H2 : Prop :=
  ∀ q : ℕ, 1 < q → ∀ g : ℕ → ZMod q,
    (∀ a b : ℕ, 0 < a → 0 < b → g (a * b) = g a + g b) →
    (∃ m : ℕ, 0 < m ∧ g m = 1) →
    {p : ℕ | p.Prime ∧ g p ≠ 0}.Infinite →
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ))
        ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + ε)

theorem additive_one {f : ℕ → ℤ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) : f 1 = 0 := by
  have h := ha 1 1 (by decide) (by decide)
  simp only [one_mul] at h
  omega

theorem factorial_value {f : ℕ → ℤ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b) (j : ℕ) :
    ∑ i ∈ Icc 1 j, f i = f j.factorial := by
  induction j with
  | zero => simp [additive_one ha]
  | succ j ih =>
    have hset : Icc 1 (j + 1) = insert (j + 1) (Icc 1 j) := by
      ext i
      simp only [mem_Icc, mem_insert]
      omega
    rw [hset, sum_insert (by simp), ih, Nat.factorial_succ,
      ha _ _ (Nat.succ_pos _) (Nat.factorial_pos _)]

theorem finite_prime_support (h₁ : H1) {q : ℕ} (hq : 1 < q) {f : ℕ → ℤ}
    (ha : ∀ a b : ℕ, 0 < a → 0 < b → f (a * b) = f a + f b)
    (hf : ∀ z : ℤ, ∃ m : ℕ, 0 < m ∧ f m = z)
    (hs : {p : ℕ | p.Prime ∧ (f p : ZMod q) ≠ 0}.Finite) (r : ZMod q) :
    Tendsto (fun N : ℕ =>
      (((Icc 1 N).filter (fun j => (f j.factorial : ZMod q) = r)).card : ℝ) / N)
      atTop (𝓝 (1 / (q : ℝ))) := by
  classical
  let : NeZero q := ⟨by omega⟩
  let s := hs.toFinset
  let V (m : ℕ) (p : s) : ZMod q := (m.factorization p : ℕ)
  let L : (s → ZMod q) →+ ZMod q := {
    toFun := fun x => ∑ p : s, (f p : ZMod q) * x p
    map_zero' := by simp
    map_add' := by intro x y; simp [mul_add, sum_add_distrib] }
  have hV (m : ℕ) (hm : 0 < m) : L (V m) = (f m : ZMod q) := by
    induction m using induction_on_primes with
    | zero => omega
    | one => simp [L, V, additive_one ha]
    | prime_mul p a hp ih =>
      have ha' : 0 < a := Nat.pos_of_mul_pos_left hm
      have vadd : V (p * a) = V p + V a := by
        funext x
        simp [V, Nat.factorization_mul hp.ne_zero ha'.ne']
      have hprime : L (V p) = (f p : ZMod q) := by
        by_cases hps : p ∈ s
        · let t : s := ⟨p, hps⟩
          change (∑ x : s, (f x : ZMod q) * (p.factorization x : ℕ)) = (f p : ZMod q)
          rw [Finset.sum_eq_single t]
          · simp [t, hp.factorization_self]
          · intro x _ hxt
            have hne : p ≠ (x : ℕ) := fun e => hxt (Subtype.ext e.symm)
            simp [hp.factorization, hne]
          · simp
        · have hzero : (f p : ZMod q) = 0 := by
            by_contra h
            exact hps (hs.mem_toFinset.mpr ⟨hp, h⟩)
          rw [hzero]
          apply Finset.sum_eq_zero
          intro x _
          have hne : p ≠ (x : ℕ) := fun e => hps (e ▸ x.property)
          simp [V, hp.factorization, hne]
      rw [vadd, map_add, ih ha', hprime, ha _ _ hp.pos ha', Int.cast_add]
  have hL : Function.Surjective L := by
    intro y
    obtain ⟨m, hm, he⟩ := hf (y.val : ℤ)
    exact ⟨V m, by rw [hV _ hm, he]; simp⟩
  let fiber (y : ZMod q) := univ.filter (fun v : s → ZMod q => L v = y)
  have hcard (y : ZMod q) : (fiber y).card = (fiber r).card :=
    AddMonoidHom.card_fiber_eq_of_mem_range L (hL y) (hL r)
  have htotal : q ^ s.card = q * (fiber r).card := by
    have e := Finset.sum_card_fiberwise_eq_card_filter
      (univ : Finset (s → ZMod q)) (univ : Finset (ZMod q)) L
    change ∑ y, (fiber y).card = _ at e
    simp only [hcard] at e
    simpa [Fintype.card_fun, ZMod.card, Nat.mul_comm] using e.symm
  let freq (v : s → ZMod q) (N : ℕ) :=
    (((Icc 1 N).filter (fun j => V j.factorial = v)).card : ℝ) / N
  have hv (N : ℕ) :
      (((Icc 1 N).filter (fun j => (f j.factorial : ZMod q) = r)).card : ℝ) / N =
        ∑ v ∈ fiber r, freq v N := by
    unfold freq
    rw [← Finset.sum_div]
    congr 1
    norm_cast
    rw [sum_card_fiberwise_eq_card_filter]
    simp [fiber, hV _ (Nat.factorial_pos _)]
  have hlim := tendsto_finsetSum (fiber r) (fun v _ => h₁ q hq s
    (fun p hp => (hs.mem_toFinset.mp hp).1) v)
  rw [show (fun N : ℕ =>
    (((Icc 1 N).filter (fun j => (f j.factorial : ZMod q) = r)).card : ℝ)/N) = _ from funext hv]
  convert hlim using 2
  have hq' : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have ht : (q : ℝ) ^ s.card = (q : ℝ) * (fiber r).card := by exact_mod_cast htotal
  simp only [sum_const, nsmul_eq_mul]
  field_simp
  linarith

theorem shift_bound (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (a N : ℕ) :
    |(∑ k ∈ range N, v (a + k)) - ∑ k ∈ range N, v k| ≤ a := by
  have bounds (b : ℕ) :
      0 ≤ ∑ i ∈ range a, v (b + i) ∧ (∑ i ∈ range a, v (b + i)) ≤ a := by
    constructor
    · exact sum_nonneg fun i _ => (hv _).1
    · calc
        _ ≤ ∑ _i ∈ range a, (1 : ℝ) := sum_le_sum fun i _ => (hv _).2
        _ = _ := by simp
  have hzero := bounds 0
  simp only [Nat.zero_add] at hzero
  have hN := bounds N
  have h : (∑ i ∈ range N, v i) + ∑ i ∈ range a, v (N + i) =
      (∑ i ∈ range a, v i) + ∑ i ∈ range N, v (a + i) := by
    rw [← sum_range_add, ← sum_range_add, Nat.add_comm N a]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Comparing the global count with its H translates costs at most H². -/
theorem window_boundary (v : ℕ → ℝ) (hv : ∀ j, 0 ≤ v j ∧ v j ≤ 1) (N H : ℕ) :
    |(∑ t ∈ range N, ∑ a ∈ range H, v (t + a)) - H * ∑ t ∈ range N, v t| ≤ (H : ℝ)^2 := by
  let D := fun a => (∑ t ∈ range N, v (a + t)) - ∑ t ∈ range N, v t
  have heq : (∑ t ∈ range N, ∑ a ∈ range H, v (t + a)) - H * ∑ t ∈ range N, v t =
      ∑ a ∈ range H, D a := by
    simp only [D, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    rw [Finset.sum_comm]
    simp [Nat.add_comm]
  rw [heq]
  calc
    _ ≤ ∑ a ∈ range H, |D a| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _a ∈ range H, (H : ℝ) := by
      apply sum_le_sum
      intro a ha
      exact (shift_bound v hv a N).trans (by exact_mod_cast (mem_range.mp ha).le)
    _ = _ := by simp [pow_two]

/-- The excess collision count is the sum of the squared deviations of the
residue counts from H/q. It controls each individual deviation. -/
theorem window_variance {q : ℕ} [NeZero q] (v : ℕ → ZMod q) (r : ZMod q) (H : ℕ) :
    ((∑ a ∈ range H, if v a = r then (1 : ℝ) else 0) - (H : ℝ)/q)^2 ≤
      (∑ a ∈ range H, ∑ b ∈ range H, if v a = v b then (1 : ℝ) else 0) - (H : ℝ)^2/q := by
  classical
  let mark (s x : ZMod q) : ℝ := if x = s then 1 else 0
  let count (s : ZMod q) := ∑ a ∈ range H, mark s (v a)
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have hsum : ∑ s, count s = H := by
    unfold count
    rw [sum_comm]
    simp [mark]
  have hpairs : ∑ s, count s ^ 2 = ∑ a ∈ range H, ∑ b ∈ range H, mark (v b) (v a) := by
    have hdouble (s : ZMod q) : count s ^ 2 =
        ∑ a ∈ range H, ∑ b ∈ range H, mark s (v a) * mark s (v b) := by
      simp only [count, pow_two, sum_mul, mul_sum]
      exact sum_comm
    have hpair (x y : ZMod q) : ∑ s, mark s x * mark s y = mark y x := by simp [mark]
    simp_rw [hdouble]
    rw [sum_comm]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    exact sum_congr rfl fun b _ => hpair _ _
  calc
    _ ≤ ∑ s, (count s - (H : ℝ)/q)^2 :=
      single_le_sum (fun s _ => sq_nonneg _) (mem_univ r)
    _ = _ := by
      simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, hsum, hpairs]
      simp [ZMod.card, mark]
      field_simp
      ring

/-- A finite-alphabet form of the sliding-window second-moment criterion. -/
theorem density_of_short_collisions {q : ℕ} [NeZero q] (u : ℕ → ZMod q)
    (hColl : ∀ δ : ℝ, 0 < δ → ∃ H : ℕ, 0 < H ∧ ∀ᶠ N : ℕ in atTop,
      (∑ t ∈ range N, ∑ a ∈ range H, ∑ b ∈ range H,
        if u (t + a + 1) = u (t + b + 1) then (1 : ℝ) else 0) ≤
        (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + δ)) (r : ZMod q) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun j => u j = r)).card : ℝ)/N)
      atTop (𝓝 (1 / (q : ℝ))) := by
  let v (j : ℕ) : ℝ := if u (j + 1) = r then 1 else 0
  have hv (j : ℕ) : 0 ≤ v j ∧ v j ≤ 1 := by dsimp [v]; split <;> norm_num
  have hcount (N : ℕ) : ∑ j ∈ range N, v j = (((Icc 1 N).filter (fun j => u j = r)).card : ℝ) := by
    have h := sum_Ico_add' (fun j => if u j = r then (1 : ℝ) else 0) 0 N 1
    rw [Nat.zero_add, Finset.Ico_add_one_right_eq_Icc] at h
    change (∑ j ∈ range N, if u (j + 1) = r then (1 : ℝ) else 0) = _
    rw [range_eq_Ico, h]
    exact Finset.sum_boole _ _
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let d := ε / 2
  have hd : 0 < d := half_pos hε
  obtain ⟨H, hH, hCollH⟩ := hColl (d^2) (sq_pos_of_pos hd)
  obtain ⟨M, hM⟩ := hCollH.exists_forall_of_atTop
  obtain ⟨K, hK⟩ := exists_nat_gt ((H : ℝ)/d)
  refine ⟨max (max M K) 1, fun N hN => ?_⟩
  have hMN : M ≤ N := by omega
  have hKN : K ≤ N := by omega
  have hN' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hH' : 0 < (H : ℝ) := by exact_mod_cast hH
  have hsmall : (H : ℝ) < (N : ℝ) * d :=
    (div_lt_iff₀ hd).mp (hK.trans_le (by exact_mod_cast hKN))
  let B (t : ℕ) := ∑ a ∈ range H, v (t + a)
  let C (t : ℕ) := ∑ a ∈ range H, ∑ b ∈ range H,
    if u (t + a + 1) = u (t + b + 1) then (1 : ℝ) else 0
  let S := ∑ t ∈ range N, B t
  have hvar (t : ℕ) : (B t - (H : ℝ)/q)^2 ≤ C t - (H : ℝ)^2/q :=
    window_variance (fun a => u (t + a + 1)) r H
  have hsq : (S - (N : ℝ) * ((H : ℝ)/q))^2 ≤ ((N : ℝ) * H * d)^2 := by
    calc
      _ ≤ (N : ℝ) * ∑ t ∈ range N, (B t - (H : ℝ)/q)^2 := by
        simpa [S, sum_sub_distrib] using
          (sq_sum_le_card_mul_sum_sq (s := range N) (f := fun t => B t - (H : ℝ)/q))
      _ ≤ (N : ℝ) * ∑ t ∈ range N, (C t - (H : ℝ)^2/q) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => hvar t) hN'.le
      _ = (N : ℝ) * ((∑ t ∈ range N, C t) - N * ((H : ℝ)^2/q)) := by simp [sum_sub_distrib]
      _ ≤ (N : ℝ) * ((N : ℝ) * H ^ 2 * (1 / (q : ℝ) + d^2) - N * ((H : ℝ)^2/q)) :=
        mul_le_mul_of_nonneg_left (sub_le_sub_right (hM _ hMN) _) hN'.le
      _ = _ := by ring
  have hcenter := abs_le_of_sq_le_sq hsq (by positivity)
  let A := ∑ j ∈ range N, v j
  have hboundary : |(H : ℝ) * A - S| ≤ (H : ℝ)^2 := by
    rw [abs_sub_comm]
    exact window_boundary v hv N H
  have htotal : |(H : ℝ) * A - (N : ℝ) * ((H : ℝ)/q)| ≤
      (H : ℝ)^2 + (N : ℝ) * H * d := by
    calc
      _ = |((H : ℝ) * A - S) + (S - (N : ℝ) * ((H : ℝ)/q))| := by congr 1; ring
      _ ≤ _ := (abs_add_le _ _).trans (add_le_add hboundary hcenter)
  have hfactor : (H : ℝ) * A - (N : ℝ) * ((H : ℝ)/q) =
      (N : ℝ) * H * (A/N - 1/(q : ℝ)) := by field_simp
  rw [hfactor, abs_mul, abs_of_pos (mul_pos hN' hH')] at htotal
  have hcut : (H : ℝ)^2 < (N : ℝ) * H * d := by
    nlinarith only [mul_lt_mul_of_pos_left hsmall hH']
  rw [Real.dist_eq, ← hcount]
  apply (mul_lt_mul_iff_right₀ (mul_pos hN' hH')).mp
  calc
    _ ≤ _ := htotal
    _ < (N : ℝ) * H * d + (N : ℝ) * H * d := by linarith only [hcut]
    _ = _ := by dsimp [d]; ring

/-- There are H diagonal pairs, and each positive length h occurs in
2(H-h) ordered pairs. -/
theorem window_lengths (w : ℕ → ℝ) (H : ℕ) :
    (∑ a ∈ range H, ∑ b ∈ range H, w (max a b - min a b)) =
      H * w 0 + 2 * ∑ j ∈ range H, ((H : ℝ) - (j + 1)) * w (j + 1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    have hedge : (∑ i ∈ range H, w (H - i)) = ∑ i ∈ range H, w (i + 1) := by
      rw [← sum_range_reflect (fun i => w (i + 1)) H]
      apply sum_congr rfl
      intro i hi
      congr 1
      have := mem_range.mp hi
      omega
    have hrow : (∑ i ∈ range H, w (max H i - min H i)) = ∑ i ∈ range H, w (i + 1) := by
      rw [← hedge]
      apply sum_congr rfl
      intro i hi
      have hi' := (mem_range.mp hi).le
      rw [max_eq_left hi', min_eq_right hi']
    have hcol : (∑ i ∈ range H, w (max i H - min i H)) = ∑ i ∈ range H, w (i + 1) := by
      simpa only [max_comm H, min_comm H] using hrow
    have hweights : (∑ j ∈ range H, ((H : ℝ) + 1 - (j + 1)) * w (j + 1)) =
        (∑ j ∈ range H, ((H : ℝ) - (j + 1)) * w (j + 1)) + ∑ j ∈ range H, w (j + 1) := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    simp only [sum_range_succ, sum_add_distrib, max_self, min_self, Nat.sub_self,
      Nat.cast_succ, sub_self, zero_mul, add_zero]
    rw [ih, hrow, hcol, hweights]
    ring

/-- Moving all starting points of a given length to [1,N] changes their
weighted total by at most H³, independently of g and N. -/
theorem collision_comparison {q : ℕ} (g : ℕ → ZMod q) (hg : g 1 = 0) (N H : ℕ) :
    (∑ t ∈ range N, ∑ a ∈ range H, ∑ b ∈ range H,
      if g ((t + min a b + 2).ascFactorial (max a b - min a b)) = 0 then (1 : ℝ) else 0) ≤
      (N : ℝ) * H + 2 * (∑ j ∈ range H, ((H : ℝ) - (j + 1)) *
        (((range N).filter (fun t => g ((t + 1).ascFactorial (j + 1)) = 0)).card : ℝ)) + H^3 := by
  let v (d t : ℕ) : ℝ := if g ((t + 1).ascFactorial d) = 0 then 1 else 0
  let w (d : ℕ) := ∑ t ∈ range N, v d t
  have hzero : w 0 = N := by simp [w, v, hg]
  have hcount (d : ℕ) : w d =
      (((range N).filter (fun t => g ((t + 1).ascFactorial d) = 0)).card : ℝ) :=
    sum_boole _ _
  have hv (d t : ℕ) : 0 ≤ v d t ∧ v d t ≤ 1 := by dsimp [v]; split <;> norm_num
  have hshift (a b : ℕ) (ha : a ∈ range H) :
      (∑ t ∈ range N, v (max a b - min a b) (min a b + 1 + t)) ≤
        w (max a b - min a b) + H := by
    have e := (abs_le.mp (shift_bound (v (max a b - min a b)) (hv _) (min a b + 1) N)).2
    have hm : min a b + 1 ≤ H := (Nat.succ_le_succ (min_le_left a b)).trans (mem_range.mp ha)
    change _ - w _ ≤ _ at e
    have hm' : ((min a b + 1 : ℕ) : ℝ) ≤ H := by exact_mod_cast hm
    linarith
  have hbase (t a b : ℕ) : t + min a b + 2 = (min a b + 1 + t) + 1 := by omega
  simp only [hbase]
  change (∑ t ∈ range N, ∑ a ∈ range H, ∑ b ∈ range H,
    v (max a b - min a b) (min a b + 1 + t)) ≤ _
  calc
    _ = ∑ a ∈ range H, ∑ b ∈ range H, ∑ t ∈ range N,
          v (max a b - min a b) (min a b + 1 + t) := by
      rw [sum_comm]
      exact sum_congr rfl fun a _ => sum_comm
    _ ≤ ∑ a ∈ range H, ∑ b ∈ range H, (w (max a b - min a b) + H) :=
      sum_le_sum fun a ha => sum_le_sum fun b _ => hshift a b ha
    _ = _ := by
      simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
      rw [window_lengths w H, hzero]
      simp only [hcount]
      ring

theorem factorial_collision_iff {q : ℕ} (g : ℕ → ZMod q)
    (hg : ∀ i j : ℕ, 0 < i → 0 < j → g (i * j) = g i + g j) (t a b : ℕ) :
    g (t + a + 1).factorial = g (t + b + 1).factorial ↔
      g ((t + min a b + 2).ascFactorial (max a b - min a b)) = 0 := by
  have heq {x y : ℕ} (h : x ≤ y) : g (t + x + 1).factorial = g (t + y + 1).factorial ↔
      g ((t + x + 2).ascFactorial (y - x)) = 0 := by
    have he : t + x + 1 + (y - x) = t + y + 1 := by omega
    have hprod := Nat.factorial_mul_ascFactorial (t + x + 1) (y - x)
    rw [he] at hprod
    rw [← hprod, hg _ _ (Nat.factorial_pos _) (Nat.ascFactorial_pos _ _)]
    simp
  rcases le_total a b with hab | hba
  · simpa only [min_eq_left hab, max_eq_right hab] using heq hab
  · simpa only [min_eq_right hba, max_eq_left hba] using eq_comm.trans (heq hba)

theorem main : H1 → H2 → type_of% @OMA.S_mo_491174.main := by
  intro h₁ h₂ f ha hf q hq r
  simp_rw [factorial_value ha]
  let : NeZero q := ⟨by omega⟩
  let g := fun j => (f j : ZMod q)
  by_cases hs : {p : ℕ | p.Prime ∧ g p ≠ 0}.Finite
  · exact finite_prime_support h₁ hq ha hf hs r
  · have hg (i j : ℕ) (hi : 0 < i) (hj : 0 < j) : g (i * j) = g i + g j := by
      simp [g, ha i j hi hj]
    obtain ⟨m, hm, hm'⟩ := hf 1
    have hgen : ∃ m : ℕ, 0 < m ∧ g m = 1 := ⟨m, hm, by simp [g, hm']⟩
    have hg1 : g 1 = 0 := by simp [g, additive_one ha]
    apply density_of_short_collisions (fun j => g j.factorial) _ r
    intro δ hδ
    obtain ⟨H, hH, hB⟩ := h₂ q hq g hg hgen hs (δ / 2) (half_pos hδ)
    obtain ⟨K, hK⟩ := exists_nat_gt ((H : ℝ) / (δ / 2))
    refine ⟨H, hH, ?_⟩
    filter_upwards [hB, eventually_ge_atTop K] with N hB hKN
    have hsmall : (H : ℝ) ≤ (N : ℝ) * (δ / 2) :=
      (div_lt_iff₀ (half_pos hδ)).mp (hK.trans_le (by exact_mod_cast hKN)) |>.le
    simp only [factorial_collision_iff g hg]
    calc
      _ ≤ _ := collision_comparison g hg1 N H
      _ ≤ (N : ℝ) * H ^ 2 * (1 / (q : ℝ) + δ / 2) + H ^ 3 := add_le_add_left hB _
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hsmall (sq_nonneg (H : ℝ))]

end OMA.R_mo_491174_R1
