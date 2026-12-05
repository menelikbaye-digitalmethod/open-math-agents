import FormalConjectures.ErdosProblems.«295»

/-! Two-denominator divisor obstruction for nearly consecutive Egyptian fractions. -/

namespace OMA.R_Erdos295_erdos_295_R1

/- Start with the first crossing of 1 by a shifted harmonic sum, then use
finite numerator descent for the remaining rational, including the zero case.
Original formalization by @eitanteperman (#343); previous shortening by
@jacklarmer. SPDX-License-Identifier: Apache-2.0. -/

open Finset Filter

private theorem egypt (a : ℕ) : ∀ b K : ℕ, 0 < K → a * K < b →
    ∃ S : Finset ℕ, (∀ s ∈ S, K < s) ∧ ∑ s ∈ S, (1 / s : ℚ) = a / b := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    intro b K hK hab
    by_cases ha : a = 0
    · exact ⟨∅, by simp [ha]⟩
    have hmod := Nat.div_add_mod (b + a - 1) a
    have hrem := Nat.mod_lt (b + a - 1) (by omega : 0 < a)
    have hab' := Nat.le_mul_of_pos_right a hK
    set d := (b + a - 1) / a
    have hKd : K < d := by
      by_contra! h
      have := Nat.mul_le_mul_left a h
      omega
    obtain ⟨S, hS, hs⟩ := ih (a * d - b) (by omega) (b * d) d (by omega)
      (Nat.mul_lt_mul_of_pos_right (by omega) (by omega))
    refine ⟨insert d S, ?_, ?_⟩
    · simp only [mem_insert, forall_eq_or_imp]; exact ⟨hKd, fun s h => hKd.trans (hS s h)⟩
    · rw [sum_insert fun h => lt_irrefl d (hS d h), hs, Nat.cast_sub (by omega)]
      have hb : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
      have hd : (d : ℚ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
      push_cast
      field_simp; ring

private theorem egypt_unit (N : ℕ) (hN : 2 ≤ N) :
    ∃ S : Finset ℕ, (∀ n ∈ S, N ≤ n) ∧ ∑ n ∈ S, (1 / n : ℚ) = 1 := by
  classical
  let p (m : ℕ) : ℚ := ∑ i ∈ range m, 1 / ((i + N : ℕ) : ℚ)
  have ht : Tendsto (fun m => ∑ i ∈ range m, (1 / ((i + N : ℕ) : ℝ))) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => by positivity)).1
      (fun h => Real.not_summable_one_div_natCast ((summable_nat_add_iff N).1 h))
  obtain ⟨m, hm⟩ := (tendsto_atTop.1 (ht.comp (tendsto_add_atTop_nat 1)) 1).exists
  have h : ∃ k, 1 ≤ p (k + 1) := ⟨m, by
    apply (Rat.cast_le (K := ℝ)).1
    simpa [p, Function.comp_def, Rat.cast_sum] using hm⟩
  have hs := Nat.find_spec h
  set k := Nat.find h
  have hk : p k < 1 := by
    by_cases h0 : k = 0
    · simp [p, h0]
    have hmin := Nat.find_min h (show k - 1 < k by omega)
    change ¬ 1 ≤ p (k - 1 + 1) at hmin
    rwa [show k - 1 + 1 = k by omega, not_le] at hmin
  have hstep : p (k + 1) = p k + 1 / ((k + N : ℕ) : ℚ) := sum_range_succ _ _
  let r := 1 - p k
  have hnum : 0 < r.num := Rat.num_pos.2 (sub_pos.2 hk)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le hnum.le
  have hr : r = (a : ℚ) / r.den := by simpa [r, ha] using (Rat.num_div_den r).symm
  have hb : (0 : ℚ) < r.den := by exact_mod_cast r.den_pos
  have hle : a * (k + N) ≤ r.den := by
    have hh : r ≤ 1 / ((k + N : ℕ) : ℚ) := by dsimp [r]; linarith
    rw [hr, div_le_div_iff₀ hb (by positivity), one_mul] at hh
    exact_mod_cast hh
  obtain ⟨S, hS, hsum⟩ := egypt a r.den (k + N - 1) (by omega) (by
    have := r.den_pos
    rw [Nat.mul_sub_one]
    omega)
  refine ⟨Ico N (k + N) ∪ S, ?_, ?_⟩
  · intro n hn
    rcases mem_union.1 hn with hn | hn
    · exact (mem_Ico.1 hn).1
    · have := hS n hn; omega
  · rw [sum_union (disjoint_left.2 fun n hn hn' => by
      have := (mem_Ico.1 hn).2; have := hS n hn'; omega), hsum, ← hr, sum_Ico_eq_sum_range]
    simp [p, r, add_comm]

private theorem has_rep : type_of% @Erdos295.exists_k := by
  intro N
  obtain ⟨S, hS, hsum⟩ := egypt_unit (max N 2) (le_max_right _ _)
  let e := S.orderIsoOfFin rfl
  refine ⟨S.card, fun i => e i, fun i => (le_max_left _ _).trans (hS _ (e i).2), e.strictMono, ?_⟩
  have hreal : ∑ s ∈ S, (1 / s : ℝ) = 1 := by simpa using congrArg (Rat.cast : ℚ → ℝ) hsum
  refine Eq.trans ?_ hreal
  rw [← sum_coe_sort S]
  exact Fintype.sum_equiv e.toEquiv _ _ fun _ => rfl

private lemma spacing {k : ℕ} {a : Fin k → ℕ} (ha : StrictMono a)
    (i j : Fin k) (hij : i ≤ j) : a i + (j.val - i.val) ≤ a j := by
  have advance (d : ℕ) (h : i.val + d < k) : a i + d ≤ a ⟨i.val + d, h⟩ := by
    induction d with
    | zero => simp
    | succ d ih =>
      have hd : i.val + d < k := by omega
      have hstep := ha (show (⟨i.val + d, hd⟩ : Fin k) < ⟨i.val + (d+1), h⟩ from by
        change i.val + d < i.val + (d+1)
        omega)
      exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hd) hstep)
  have he : i.val + (j.val - i.val) = j.val := by
    have := Fin.le_iff_val_le_val.mp hij
    omega
  simpa only [he] using advance (j.val-i.val) (by simpa only [he] using j.isLt)

private lemma base_lower {N k : ℕ} {a : Fin k → ℕ} (ha : StrictMono a)
    (hN : ∀ i, N ≤ a i) (j : Fin k) : N + j.val ≤ a j := by
  have hj := j.isLt
  let z : Fin k := ⟨0, by omega⟩
  have h := spacing ha z j (show z.val ≤ j.val from Nat.zero_le _)
  have hz := hN z
  change a z + (j.val - 0) ≤ a j at h
  omega

/-- Among the indices whose denominators exceed B, every denominator has moved
at least the full number of such indices away from its baseline N+i. -/
lemma displacement {N k B : ℕ} {a : Fin k → ℕ} (ha : StrictMono a)
    (hB : B + 1 = N + k) (j : Fin k) (hj : B < a j) :
    N + j.val + (Finset.univ.filter fun i => B < a i).card ≤ a j := by
  classical
  let s := Finset.univ.filter fun i => B < a i
  have hjs : j ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
  let q := s.min' ⟨j,hjs⟩
  have hq : q ∈ s := s.min'_mem _
  have hqB : B < a q := (Finset.mem_filter.mp hq).2
  have hqj : q ≤ j := s.min'_le j hjs
  have hs : s = Finset.Ici q := by
    ext i
    constructor
    · exact fun hi => Finset.mem_Ici.mpr (s.min'_le i hi)
    · intro hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hqB (ha.monotone (Finset.mem_Ici.mp hi))⟩
  have hcard : s.card = k - q.val := by rw [hs, Fin.card_Ici]
  have hgap := spacing ha q j hqj
  have hval := Fin.le_iff_val_le_val.mp hqj
  change N + j.val + s.card ≤ a j
  omega

/-- Quantitative loss from moving t denominators past the block endpoint. -/
theorem exchange_bound {N k B : ℕ} {a : Fin k → ℕ} (hN : 0 < N)
    (ha : StrictMono a) (hbase : ∀ i, N ≤ a i) (hB : B+1=N+k) :
    let t := (Finset.univ.filter fun i => B < a i).card
    (t : ℝ)^2 / ((B : ℝ) * (B+t)) ≤
      (∑ i : Fin k, 1 / ((N+i.val : ℕ) : ℝ)) - ∑ i, 1 / (a i : ℝ) := by
  classical
  let s := Finset.univ.filter fun i => B < a i
  let t := s.card
  change (t : ℝ)^2 / ((B : ℝ) * (B+t)) ≤ _
  let loss (i : Fin k) := 1 / ((N+i.val : ℕ) : ℝ) - 1 / (a i : ℝ)
  have hnon (i) : 0 ≤ loss i := by
    apply sub_nonneg.mpr
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast base_lower ha hbase i
  have hpoint (i) (hi : i ∈ s) : (t : ℝ) / ((B : ℝ)*(B+t)) ≤ loss i := by
    let x : ℝ := ((N+i.val : ℕ) : ℝ)
    have hx : 0 < x := by dsimp [x]; positivity
    have hix : N + i.val ≤ B := by omega
    have hxB : x ≤ B := by dsimp [x]; exact_mod_cast hix
    have ht : 0 ≤ (t : ℝ) := by positivity
    have hxt : 0 < x + t := by positivity
    have hden : 0 < x * (x+t) := mul_pos hx hxt
    have hdenle : x*(x+t) ≤ (B : ℝ)*(B+t) := by
      exact mul_le_mul hxB (add_le_add hxB le_rfl) (by positivity) (le_trans hx.le hxB)
    have hshift : x + t ≤ a i := by
      dsimp [x]
      exact_mod_cast displacement ha hB i (Finset.mem_filter.mp hi).2
    calc
      (t : ℝ) / ((B : ℝ)*(B+t)) ≤ t / (x*(x+t)) :=
        div_le_div_of_nonneg_left ht hden hdenle
      _ = 1/x - 1/(x+t) := by field_simp; ring
      _ ≤ loss i := sub_le_sub_left (one_div_le_one_div_of_le hxt hshift) _
  calc
    (t : ℝ)^2 / ((B : ℝ)*(B+t)) = ∑ _i ∈ s, (t : ℝ) / ((B : ℝ)*(B+t)) := by
      simp [t, pow_two, mul_div_assoc]
    _ ≤ ∑ i ∈ s, loss i := Finset.sum_le_sum hpoint
    _ ≤ ∑ i : Fin k, loss i := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (fun i _ _ => hnon i)
    _ = _ := by simp only [loss, Finset.sum_sub_distrib]


open Filter Finset

private lemma last_pair {r : ℚ} {y z : ℕ} (hy : 0 < y) (hyz : y < z)
    (hr : r = 1/(y : ℚ) + 1/(z : ℚ)) :
    ∃ d : ℕ, 0 < d ∧ d < r.den ∧ d ∣ r.den^2 ∧ r.den+d = r.num.natAbs*y := by
  let u := r.num.natAbs
  let v := r.den
  have hz : 0 < z := by omega
  have hrpos : 0 < r := by rw [hr]; positivity
  have hnum := Rat.num_pos.mpr hrpos
  have he : (↑u : ℤ) = r.num := Int.natAbs_of_nonneg hnum.le
  have hv : 0 < v := r.den_pos
  have hu : 0 < u := by dsimp [u]; omega
  have hf : (u : ℚ)/v = 1/(y : ℚ)+1/(z : ℚ) := by
    calc
      (u : ℚ)/v = ((r.num : ℤ) : ℚ)/r.den := by
        dsimp only [v]; rw [← he, Int.cast_natCast]
      _ = r := r.num_div_den
      _ = _ := hr
  have hn : u*y*z = v*(y+z) := by
    have hh : (u : ℚ)*y*z = (v : ℚ)*(y+z) := by
      field_simp [Nat.ne_of_gt hy, Nat.ne_of_gt hz, Nat.ne_of_gt hv] at hf
      linear_combination hf
    exact_mod_cast hh
  have hdpos : v < u*y := by nlinarith [Nat.mul_pos hv hy]
  have hfpos : v < u*z := by nlinarith [Nat.mul_lt_mul_of_pos_left hyz hu]
  let d := u*y-v
  let f := u*z-v
  have hd : v+d = u*y := by dsimp [d]; omega
  have hff : v+f = u*z := by dsimp [f]; omega
  have heq : d*f = v^2 := by
    have hmul := congrArg (fun n : ℕ => u*n) hn
    have hprod := congrArg₂ (· * ·) hd hff
    nlinarith [hmul,hprod,congrArg (fun n : ℕ => v*n) hd,congrArg (fun n : ℕ => v*n) hff]
  have hdf : d<f := by have := Nat.mul_lt_mul_of_pos_left hyz hu; omega
  have hdlt : d<v := by
    by_contra! h
    have hc : v*v < d*f := Nat.mul_lt_mul_of_le_of_lt h (lt_of_le_of_lt h hdf) (lt_of_lt_of_le hv h)
    nlinarith
  exact ⟨d, by dsimp [d]; omega, hdlt, ⟨f, heq.symm⟩, hd⟩

/-- A short consecutive block has uniformly bounded scaled excess harmonic mass. -/
def H1 : Prop :=
  ∀ C : ℝ, ∃ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ k : ℕ,
    (k : ℝ) ≤ (Real.exp 1 - 1) * N + C →
    (N : ℝ) * ((∑ i : Fin k, 1 / ((N+i.val : ℕ) : ℝ)) - 1) ≤ A

/-- Integer divisor obstruction for the last two denominators. Only prefixes
with sufficiently few entries outside their initial block need be considered.
All conditions on a fixed prefix can be tested using rational arithmetic. -/
def H2 : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in atTop, ∀ (m : ℕ) (a : Fin m → ℕ),
    StrictMono a → (∀ i, N ≤ a i) →
    (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A →
    let B := N+m-1
    let t := (Finset.univ.filter fun i => B < a i).card
    N*t^2 ≤ A*(B*(B+t)) →
    let r : ℚ := 1 - ∑ i, 1 / (a i : ℚ)
    let u := r.num.natAbs
    let v := r.den
    0 < r → ∀ d : ℕ, 0 < d → d < v → d ∣ v^2 → u ∣ v+d →
      u*N ≤ v+d → (∀ i, u*a i < v+d) → False

theorem main : H1 → H2 → type_of% @Erdos295.erdos_295 := by
  intro harmonic obstruct
  apply Filter.tendsto_atTop.2
  intro C
  obtain ⟨A,hA⟩ := harmonic C
  filter_upwards [hA, obstruct A, Filter.eventually_ge_atTop (3 : ℕ)] with N hA hobs hN
  by_contra! hsmall
  have hex : ∃ a : Fin (Erdos295.k N) → ℕ,
      (∀ i, N ≤ a i) ∧ StrictMono a ∧ ∑ i, 1/(a i : ℝ) = 1 :=
    Nat.sInf_mem (has_rep N)
  have short : (Erdos295.k N : ℝ) ≤ (Real.exp 1-1) * N + C := by linarith
  obtain ⟨a, lower, mono, hsum⟩ := hex
  have scaled := hA _ short
  generalize hk : Erdos295.k N = k at a lower mono hsum scaled short
  clear hk
  have hk2 : 2 ≤ k := by
    by_contra! h
    interval_cases k
    · simp at hsum
    · have h0 := lower (0 : Fin 1)
      simp at hsum
      have hh : (1 : ℝ) / a 0 < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast (show 1 < a 0 by omega))
      linarith
  obtain ⟨m, hm⟩ : ∃ m, k = m+2 := ⟨k-2, by omega⟩
  subst k
  let pre (i : Fin m) : ℕ := a i.castSucc.castSucc
  let y := a (Fin.last m).castSucc
  let z := a (Fin.last (m+1))
  have hyN : N ≤ y := lower _
  have hy : 0 < y := by omega
  have hyz : y < z := mono (Fin.castSucc_lt_last _)
  have hpre (i : Fin m) : pre i < y := mono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last _))
  have hmPre : StrictMono pre := fun i j hij =>
    mono (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hij))
  have hlowPre (i : Fin m) : N ≤ pre i := lower _
  have split : (∑ i, 1/(pre i : ℝ)) + 1/(y : ℝ) + 1/(z : ℝ) = 1 := by
    simpa only [Fin.sum_univ_castSucc, pre, y, z] using hsum
  let B := N+m-1
  let t := (Finset.univ.filter fun i => B < pre i).card
  have hB : B+1=N+m := by dsimp [B]; omega
  have hBpos : 0 < B := by omega
  have ex := exchange_bound (by omega : 0<N) hmPre hlowPre hB
  change (t : ℝ)^2 / ((B : ℝ)*(B+t)) ≤ _ at ex
  have hrec (i : Fin (m+2)) :
      1 / (a i : ℝ) ≤ 1 / ((N+i.val : ℕ) : ℝ) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast base_lower mono lower i)
  have tail1 := hrec (Fin.last m).castSucc
  have tail2 := hrec (Fin.last (m+1))
  change 1/(y : ℝ) ≤ _ at tail1
  change 1/(z : ℝ) ≤ _ at tail2
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at scaled
  have gap : (N : ℝ)*((∑ i : Fin m, 1/((N+i.val : ℕ) : ℝ)) - ∑ i, 1/(pre i : ℝ)) ≤ A := by
    simp only [Fin.val_castSucc, Fin.val_last] at scaled tail1 tail2
    have d1 := mul_le_mul_of_nonneg_left tail1 (show 0 ≤ (N : ℝ) by positivity)
    have d2 := mul_le_mul_of_nonneg_left tail2 (show 0 ≤ (N : ℝ) by positivity)
    linarith [congrArg (fun x : ℝ => (N : ℝ)*x) split]
  have bounded : N*t^2 ≤ A*(B*(B+t)) := by
    have hd : (0 : ℝ) < B*((B : ℝ)+t) := by positivity
    have h := (div_le_iff₀ hd).mp ex
    have u := mul_le_mul_of_nonneg_left h (show 0 ≤ (N : ℝ) by positivity)
    have v := mul_le_mul_of_nonneg_right gap hd.le
    exact_mod_cast (show (N : ℝ)*t^2 ≤ A*(B*((B : ℝ)+t)) by linarith)
  have scaledQ : (N : ℚ) * ((∑ i : Fin (m+2), 1 / ((N+i.val : ℕ) : ℚ)) - 1) ≤ A := by
    apply (Rat.cast_le (K := ℝ)).mp
    push_cast
    simpa only [Nat.cast_add] using hA _ short
  let r : ℚ := 1-∑ i, 1/(pre i : ℚ)
  have hr : r = 1/(y : ℚ) + 1/(z : ℚ) := by
    have hq : (∑ i, 1/(pre i : ℚ)) + 1/(y : ℚ) + 1/(z : ℚ) = 1 := by
      apply (Rat.cast_inj (α := ℝ)).mp
      push_cast
      exact split
    dsimp [r]; linarith
  obtain ⟨d,hd,dlt,hdiv,heq⟩ := last_pair hy hyz hr
  have hrpos : 0 < r := by
    rw [hr]
    have hz : 0 < z := by omega
    positivity
  have hu : 0 < r.num.natAbs := by have := Rat.num_pos.mpr hrpos; omega
  apply hobs m pre hmPre hlowPre scaledQ bounded hrpos d hd dlt hdiv
  · rw [heq]; exact dvd_mul_right _ _
  · rw [heq]; exact Nat.mul_le_mul_left _ hyN
  · intro i
    rw [heq]; exact Nat.mul_lt_mul_of_pos_left (hpre i) hu

end OMA.R_Erdos295_erdos_295_R1
