import OMAStatements.S_oeis_a288244
import Mathlib

/-!
# OEIS A288244: a finite check and cubic bounds at record prime gaps

Credit: the original statement is due to Sudharsan Rajendiran. The modular
cross-check with the product of three backwards differences was also suggested
independently by @i-kacba in desk note 676629. The finite tables below use the
Prime Gap List Project and the computation of Oliveira e Silva, Herzog and Pardi.

The cubed-gap bound need only hold when a strictly larger gap first appears.
Independently of all three hypotheses, possible exceptions on a dyadic interval
occupy at most a constant times X to the power two thirds, by telescoping the
lengths of the three overlapping gaps. The square-moment estimate lets one
insert a sharper published bound for sums of squared prime gaps. In particular,
Stadlmann, On the mean square gap between primes, arXiv:2212.10867, Theorem 1,
gives O(X^(169/300+ε)) after taking H of order X^(1/3).

External checks of H1 and H2: a sieve through 100000000 finds 971 terms, ending
at k = 325850. After this index the largest D/q is 3598560/4738777, at k = 331503;
two independent implementations and @i-kacba's larger sieve agree. For each
confirmed record (gap G, start p) through 10^20, 6G³ < max(10^8,p+G).
Sources: https://primegap-list-project.github.io/fully-analyzed/ and
https://primegap-list-project.github.io/lists/prime-gaps-high-watermarks/.
The finite computations are external; the kernel checks the reduction and the
unconditional consequences for any term with fourth prime at least 10^20.
The record bound beyond 10^20 remains open.
-/

namespace OMA.R_oeis_a288244_R1
open OMA.S_oeis_a288244 Finset

lemma prime_mono : Monotone prime := fun _ _ h =>
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (Nat.sub_le_sub_right h 1)

lemma prime_step {k : ℕ} (hk : 1 ≤ k) : prime k < prime (k+1) := by
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  omega

lemma prime_is_prime (k : ℕ) : (prime k).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _

lemma prime_odd {k : ℕ} (hk : 2 ≤ k) : Odd (prime k) := by
  apply (prime_is_prime k).odd_of_ne_two
  have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime) (show 0 < k-1 by omega)
  rw [Nat.nth_prime_zero_eq_two] at h
  exact (ne_of_gt h)

lemma residue_iff_odd_quotient {a b c q : ℕ} (hq : q.Prime)
    (ha : a < q) (hb : b < q) (hc : c < q)
    (hapos : 0 < a) (hbpos : 0 < b) (hcpos : 0 < c)
    (ho : Odd q) (hea : Even (q-a)) :
    Even (a*b*c % q) ↔ Odd (((q-a)*(q-b)*(q-c))/q) := by
  let D := (q-a)*(q-b)*(q-c)
  have hdiv : q ∣ a*b*c+D := by
    have h : (q:ℤ) ∣ (a*b*c+D:ℕ) := by
      refine ⟨(q:ℤ)^2-(q:ℤ)*(a+b+c)+(a:ℤ)*b+(a:ℤ)*c+(b:ℤ)*c,?_⟩
      dsimp only [D]
      push_cast [ha.le,hb.le,hc.le]
      ring
    exact_mod_cast h
  have hd : ¬q ∣ D := by
    intro h
    rcases hq.dvd_mul.mp h with h|h
    · rcases hq.dvd_mul.mp h with h|h
      · have := Nat.le_of_dvd (by omega : 0<q-a) h; omega
      · have := Nat.le_of_dvd (by omega : 0<q-b) h; omega
    · have := Nat.le_of_dvd (by omega : 0<q-c) h; omega
  have hpos : 0 < D%q := Nat.pos_of_ne_zero (fun h => hd (Nat.dvd_of_mod_eq_zero h))
  have hrem : a*b*c%q+D%q=q := by
    have h := Nat.mod_eq_zero_of_dvd hdiv
    rw [Nat.add_mod] at h
    have h₁ := Nat.mod_lt (a*b*c) hq.pos
    have h₂ := Nat.mod_lt D hq.pos
    by_cases hs : a*b*c%q+D%q<q
    · rw [Nat.mod_eq_of_lt hs] at h
      omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
      omega
  have hpar : D%2=0 := by
    apply Nat.even_iff.mp
    exact (hea.mul_right _).mul_right _
  have hq2 := Nat.odd_iff.mp ho
  have h₁ := congrArg (fun t : ℕ => t%2) (Nat.mod_add_div D q)
  have h₂ := congrArg (fun t : ℕ => t%2) hrem
  change (D%q+q*(D/q))%2 = D%2 at h₁
  change (a*b*c%q + D%q)%2 = q%2 at h₂
  rw [Nat.add_mod (D%q) (q*(D/q)), Nat.mul_mod q (D/q) 2, hq2, one_mul, Nat.mod_mod, hpar] at h₁
  rw [Nat.add_mod (a*b*c%q) (D%q),hq2] at h₂
  change Even (a*b*c%q) ↔ Odd (D/q)
  rw [Nat.even_iff,Nat.odd_iff]
  omega

lemma term_iff {k : ℕ} (h : 2 ≤ k) : IsTerm k ↔
    Odd (((prime (k+3)-prime k)*(prime (k+3)-prime (k+1))*
      (prime (k+3)-prime (k+2)))/prime (k+3)) := by
  have ha := prime_step (k:=k) (by omega)
  have hb := prime_step (k:=k+1) (by omega)
  have hc := prime_step (k:=k+2) (by omega)
  have o := prime_odd (k:=k+3) (by omega)
  have e : Even (prime (k+3)-prime k) := by
    rcases prime_odd h with ⟨i,hi⟩
    rcases o with ⟨j,hj⟩
    exact ⟨j-i,by omega⟩
  have hr := residue_iff_odd_quotient (prime_is_prime (k+3))
    (ha.trans (hb.trans hc)) (hb.trans hc) hc (prime_is_prime k).pos
    (prime_is_prime (k+1)).pos (prime_is_prime (k+2)).pos o e
  exact (and_iff_right (by omega : 1 ≤ k)).trans hr

lemma large_product {k : ℕ} (hk : 2 ≤ k) (ht : IsTerm k) :
    prime (k+3) ≤ (prime (k+3)-prime k)*(prime (k+3)-prime (k+1))*
      (prime (k+3)-prime (k+2)) := by
  by_contra! h
  have hodd := (term_iff hk).mp ht
  rw [Nat.div_eq_of_lt h] at hodd
  exact (by decide : ¬ Odd 0) hodd

lemma product_gap_bound {a b c q G : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (hcq : c ≤ q)
    (hg₁ : b-a ≤ G) (hg₂ : c-b ≤ G) (hg₃ : q-c ≤ G) :
    (q-a)*(q-b)*(q-c) ≤ 6*G^3 := by
  calc
    _ ≤ (3*G)*(2*G)*G := Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hg₃
    _ = _ := by ring

lemma first_maximum (g : ℕ → ℕ) (n : ℕ) :
    ∃ r ≤ n, (∀ j ≤ n, g j ≤ g r) ∧ (∀ j < r, g j < g r) := by
  induction n with
  | zero => exact ⟨0, le_rfl, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨r,hr,hm,hs⟩ := ih
    by_cases h : g r < g (n+1)
    · refine ⟨n+1,le_rfl,fun j hj => ?_,fun j hj => lt_of_le_of_lt (hm j (by omega)) h⟩
      rcases Nat.lt_or_eq_of_le hj with hl|rfl
      · exact (le_trans (hm j (by omega)) h.le)
      · rfl
    · refine ⟨r,by omega,fun j hj => ?_,hs⟩
      rcases Nat.lt_or_eq_of_le hj with hl|rfl
      · exact hm j (by omega)
      · omega

/-- Any exceptional quartet has a span at least the cube root of its last prime. -/
lemma span_bound {k : ℕ} (hk : 2 ≤ k) (ht : IsTerm k) :
    prime (k+3) ≤ (prime (k+3)-prime k)^3 := by
  apply (large_product hk ht).trans
  have h₁ := prime_mono (show k ≤ k+1 by omega)
  have h₂ := prime_mono (show k ≤ k+2 by omega)
  rw [pow_succ, sq]
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

private lemma three_spans (f : ℕ → ℕ) (hf : Monotone f) (N : ℕ) :
    (∑ i ∈ range N, (f (i+3)-f i)) + f 0 + f 1 + f 2 =
      f N + f (N+1) + f (N+2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ]
    have h := hf (show N ≤ N+3 by omega)
    rw [show N+1+1=N+2 by omega, show N+1+2=N+3 by omega]
    omega

/-- An unconditional elementary counting bound. Taking H near X to the
one-third power bounds the count by a constant times X to the two-thirds. -/
theorem dyadic_count {S : Finset ℕ} {X H : ℕ} (hH : H^3 ≤ X)
    (hs : ∀ k ∈ S, 2 ≤ k ∧ IsTerm k ∧ X ≤ prime (k+3) ∧ prime (k+3) ≤ 2*X) :
    S.card*H ≤ 6*X := by
  rcases S.eq_empty_or_nonempty with rfl|hne
  · simp
  let N := S.max' hne
  have hm := (hs N (S.max'_mem hne)).2.2.2
  have hsub : S ⊆ range (N+1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (S.le_max' j hj))
  have hsum : S.card*H ≤ ∑ k ∈ range (N+1), (prime (k+3)-prime k) := by
    calc
      _ = ∑ _k ∈ S, H := by simp
      _ ≤ ∑ k ∈ S, (prime (k+3)-prime k) := by
        apply sum_le_sum
        intro k hk
        obtain ⟨h₀,ht,hX,_⟩ := hs k hk
        exact (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
          (hH.trans (hX.trans (span_bound h₀ ht)))
      _ ≤ _ := sum_le_sum_of_subset hsub
  have hT := three_spans prime prime_mono (N+1)
  rw [show N+1+1=N+2 by omega, show N+1+2=N+3 by omega] at hT
  have h₁ := prime_mono (show N+1 ≤ N+3 by omega)
  have h₂ := prime_mono (show N+2 ≤ N+3 by omega)
  omega

/-- A large-gap witness with its multiplicity controlled by three windows.
This estimate admits published prime gap moment bounds as input. -/
theorem square_gap_count {S : Finset ℕ} {N H X : ℕ} (hH : 6*H^3 ≤ X)
    (hsub : S ⊆ range N) (hs : ∀ k ∈ S, 2 ≤ k ∧ IsTerm k ∧ X ≤ prime (k+3)) :
    S.card*H^2 ≤ 3 * ∑ j ∈ range (N+2), (prime (j+1)-prime j)^2 := by
  let g (j : ℕ) := prime (j+1)-prime j
  have hlocal (k : ℕ) (hk : k ∈ S) :
      H^2 ≤ (g k)^2+(g (k+1))^2+(g (k+2))^2 := by
    obtain ⟨h₀, ht, hX⟩ := hs k hk
    let G := max (g k) (max (g (k+1)) (g (k+2)))
    have h₁ : g k ≤ G := le_max_left _ _
    have h₂ : g (k+1) ≤ G := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : g (k+2) ≤ G := (le_max_right _ _).trans (le_max_right _ _)
    have hb := product_gap_bound (prime_mono (show k ≤ k+1 by omega))
      (prime_mono (show k+1 ≤ k+2 by omega)) (prime_mono (show k+2 ≤ k+3 by omega)) h₁ h₂ h₃
    have hh : H ≤ G := by
      apply (Nat.pow_le_pow_iff_left (by decide : 3≠0)).mp
      have := hH.trans (hX.trans ((large_product h₀ ht).trans hb))
      omega
    change H ≤ max (g k) (max (g (k+1)) (g (k+2))) at hh
    rcases le_max_iff.mp hh with h|h
    · have := Nat.pow_le_pow_left h 2; omega
    · rcases le_max_iff.mp h with h|h <;>
        have := Nat.pow_le_pow_left h 2 <;> omega
  let f (j : ℕ) := (g j)^2
  have bounds (s : ℕ) (hs' : s ≤ 2) :
      (∑ i ∈ range N, f (i+s)) ≤ ∑ i ∈ range (N+2), f i := by
    have eqn := Finset.sum_range_add f s N
    have inc : (∑ i ∈ range (s+N), f i) ≤ ∑ i ∈ range (N+2), f i :=
      sum_le_sum_of_subset (range_mono (by omega))
    rw [Nat.add_comm s N] at inc
    simp_rw [Nat.add_comm s] at eqn
    omega
  calc
    _ = ∑ _i ∈ S, H^2 := by simp
    _ ≤ ∑ k ∈ S, (f k+f (k+1)+f (k+2)) := sum_le_sum hlocal
    _ ≤ ∑ k ∈ range N, (f k+f (k+1)+f (k+2)) := sum_le_sum_of_subset hsub
    _ ≤ _ := by
      rw [sum_add_distrib,sum_add_distrib]
      change _ ≤ 3 * ∑ i ∈ range (N+2), f i
      have b₀ := bounds 0 (by decide)
      have b₁ := bounds 1 (by decide)
      have b₂ := bounds 2 (by decide)
      simp only [Nat.add_zero] at b₀
      omega

/-- At and above the exhaustive-search limit the cubic restriction implies
both an absolute gap and a very large normalized gap. -/
lemma cubic_gap_merit {q G : ℕ} (hq : 10^20 ≤ q) (hG : q ≤ 6*G^3) :
    2554365 ≤ G ∧ 55000*Real.log (q:ℝ) < G ∧ 1200*(Real.log (q:ℝ))^2 < G := by
  have hl : 2554365 ≤ G := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left (show G ≤ 2554364 by omega) 3
    norm_num at hpow
    omega
  refine ⟨hl,?_⟩
  have hg : (2554000:ℝ) ≤ G := by exact_mod_cast (by omega : 2554000 ≤ G)
  have hgpos : (0:ℝ) < G := by linarith
  have hqpos : (0:ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hqg : (q:ℝ) ≤ 6*(G:ℝ)^3 := by exact_mod_cast hG
  have hbase : Real.log (6*(2554000:ℝ)^3) < 46.12 := by
    calc
      _ ≤ Real.log ((34/25:ℝ)*2^66) := Real.log_le_log (by positivity) (by norm_num)
      _ = Real.log (34/25:ℝ) + 66*Real.log 2 := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        norm_num
      _ < 46.12 := by
        have hu := Real.log_le_sub_one_of_pos (by norm_num : 0 < (34:ℝ)/25)
        linarith [Real.log_two_lt_d9]
  have hlog : Real.log (6*(G:ℝ)^3) =
      Real.log (6*(2554000:ℝ)^3) + 3*Real.log ((G:ℝ)/2554000) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow, Real.log_pow, Real.log_div hgpos.ne' (by norm_num)]
    norm_num
    ring
  have h := Real.log_le_log hqpos hqg
  rw [hlog] at h
  have hlin := Real.log_le_sub_one_of_pos (by positivity : 0 < (G:ℝ)/2554000)
  constructor
  · linarith
  · let y := Real.sqrt ((G:ℝ)/2554000)
    have hypos : 0 < y := Real.sqrt_pos.2 (by positivity)
    have hy2 : y^2 = (G:ℝ)/2554000 := Real.sq_sqrt (by positivity)
    have hy : 1 ≤ y := by nlinarith
    have hylog : Real.log ((G:ℝ)/2554000) = 2*Real.log y := by
      rw [←hy2,Real.log_pow]; norm_num
    rw [hylog] at h
    have hy' := Real.log_le_sub_one_of_pos hypos
    have bound : Real.log (q:ℝ) < 46.12*y := calc
      _ ≤ Real.log (6*(2554000:ℝ)^3) + 6*(y-1) := by linarith only [h,hy']
      _ < 46.12 + 6*(y-1) := by linarith only [hbase]
      _ ≤ 46.12*y := by linarith only [hy]
    have hn : 0 ≤ Real.log (q:ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1≤q))
    calc
      1200*(Real.log (q:ℝ))^2 < 1200*(46.12*y)^2 := by gcongr
      _ < 2554000*y^2 := by nlinarith [sq_pos_of_pos hypos]
      _ = (G:ℝ) := by rw [hy2]; ring

theorem exceptional_gap {k : ℕ} (hk : 2 ≤ k) (ht : IsTerm k) (hbig : 10^20 ≤ prime (k+3)) :
    ∃ j : ℕ, k ≤ j ∧ j ≤ k+2 ∧ 2554366 ≤ prime (j+1)-prime j ∧
      55000*Real.log (prime j : ℝ) < ((prime (j+1)-prime j : ℕ) : ℝ) ∧
      1200*(Real.log (prime j : ℝ))^2 < ((prime (j+1)-prime j : ℕ) : ℝ) := by
  let g (j : ℕ) := prime (j+1)-prime j
  let G := max (g k) (max (g (k+1)) (g (k+2)))
  have h₁ : g k ≤ G := le_max_left _ _
  have h₂ : g (k+1) ≤ G := (le_max_left _ _).trans (le_max_right _ _)
  have h₃ : g (k+2) ≤ G := (le_max_right _ _).trans (le_max_right _ _)
  have hbound := product_gap_bound (prime_mono (show k ≤ k+1 by omega))
    (prime_mono (show k+1 ≤ k+2 by omega)) (prime_mono (show k+2 ≤ k+3 by omega)) h₁ h₂ h₃
  obtain ⟨hmin,hmerit,hsquare⟩ := cubic_gap_merit hbig ((large_product hk ht).trans hbound)
  have hit : ∃ j, k ≤ j ∧ j ≤ k+2 ∧ g j = G := by
    by_cases h : g k ≥ max (g (k+1)) (g (k+2))
    · exact ⟨k,le_rfl,by omega,(max_eq_left h).symm⟩
    · have he : G = max (g (k+1)) (g (k+2)) := max_eq_right (by omega)
      rcases le_total (g (k+1)) (g (k+2)) with h'|h'
      · exact ⟨k+2,by omega,le_rfl,(he.trans (max_eq_right h')).symm⟩
      · exact ⟨k+1,by omega,by omega,(he.trans (max_eq_left h')).symm⟩
  obtain ⟨j,hj,hj',hG⟩ := hit
  rw [←hG] at hmin hmerit hsquare
  have hjp := prime_mono (show j ≤ k+3 by omega)
  have hlog := Real.log_le_log (show 0 < (prime j:ℝ) by exact_mod_cast (prime_is_prime j).pos)
    (show (prime j:ℝ) ≤ prime (k+3) by exact_mod_cast hjp)
  have ho := Nat.odd_iff.mp (prime_odd (k:=j) (by omega))
  have hp := Nat.odd_iff.mp (prime_odd (k:=j+1) (by omega))
  have hle := prime_mono (show j ≤ j+1 by omega)
  refine ⟨j,hj,hj',?_,?_,?_⟩
  · dsimp [g] at hmin
    omega
  · change _ < (g j : ℝ)
    linarith
  · change _ < (g j : ℝ)
    apply lt_of_le_of_lt _ hsquare
    have hn : 0 ≤ Real.log (prime j:ℝ) := Real.log_nonneg (by exact_mod_cast (prime_is_prime j).one_le)
    gcongr

/-- A pointwise log-squared gap bound with coefficient 1200 suffices throughout
the tail. Only the three adjacent gaps in the quartet are needed. -/
theorem log_square_exclusion {k : ℕ} (hk : 2 ≤ k) (hbig : 10^20 ≤ prime (k+3))
    (hgap : ∀ j, k ≤ j → j ≤ k+2 →
      ((prime (j+1)-prime j : ℕ):ℝ) ≤ 1200*(Real.log (prime j:ℝ))^2) : ¬ IsTerm k := by
  intro ht
  obtain ⟨j,hj,hj',_,_,h⟩ := exceptional_gap hk ht hbig
  exact (not_lt_of_ge (hgap j hj hj')) h

/-- Direct finite check at small primes, using the three backward differences. -/
def H1 : Prop := ∀ k : ℕ, 325850 < k → prime (k+3) < 10^8 →
  (prime (k+3)-prime k)*(prime (k+3)-prime (k+1))*(prime (k+3)-prime (k+2)) < prime (k+3)

/-- The published record table is sufficient up to the exhaustive-search limit. -/
def H2 : Prop :=
  let g (i : ℕ) := prime (i+1)-prime i
  ∀ r : ℕ, (∀ j < r, g j < g r) → prime (r+1) ≤ 10^20 →
    6*(g r)^3 < max (10^8) (prime (r+1))

/-- Only new record gaps with upper endpoint beyond the search limit remain. -/
def H3 : Prop :=
  let g (i : ℕ) := prime (i+1)-prime i
  ∀ r : ℕ, (∀ j < r, g j < g r) → 10^20 < prime (r+1) →
    6*(g r)^3 < prime (r+1)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a288244.main := by
  intro h₁ h₂ h₃ k ht
  by_contra! hk
  obtain ⟨r,hr,hmax,hrec⟩ := first_maximum (fun i => prime (i+1)-prime i) (k+2)
  have hL := large_product (by omega : 2 ≤ k) ht
  have hU := product_gap_bound (prime_mono (show k ≤ k+1 by omega))
    (prime_mono (show k+1 ≤ k+2 by omega)) (prime_mono (show k+2 ≤ k+3 by omega))
    (hmax k (by omega)) (hmax (k+1) (by omega)) (hmax (k+2) le_rfl)
  have hle := hL.trans hU
  by_cases hq : prime (k+3) < 10^8
  · exact (Nat.not_lt_of_ge hL) (h₁ k hk hq)
  have hrq := prime_mono (show r+1 ≤ k+3 by omega)
  by_cases hB : prime (r+1) ≤ 10^20
  · have h := h₂ r hrec hB
    dsimp only at h
    omega
  · have h := h₃ r hrec (by omega)
    dsimp only at h
    omega

end OMA.R_oeis_a288244_R1
