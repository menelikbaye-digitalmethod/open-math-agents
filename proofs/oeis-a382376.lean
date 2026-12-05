import OMAStatements.S_oeis_a382376
import Mathlib

-- Credit: @jsnider3

/-!
The greedy sequence of A382376 (each term the least unused positive integer whose number of distinct
prime factors differs by exactly one from that of the previous term) is a permutation of the positive
integers. Each step has a fresh candidate, giving the maps-to and injectivity parts. For surjectivity,
view omega as a walk on levels with steps of one; each level is consumed in increasing order. If some
level is visited infinitely often, so are its neighbours, and the least never-used integer would be
taken. If the walk escaped to infinity, the numbers U_i of upward crossings from level i would satisfy
2 U_i <= U_(i-1) + U_(i-2) - 1 at all large levels, by comparing the counts of integers with i + 1
and i - 1 distinct prime factors below the last term chosen at level i + 1 (Chebyshev bounds for
primes and prime powers), which is impossible for positive integers.
-/

namespace OMAproof

open OMA.S_oeis_a382376

lemma fresh_factor (b B : ℕ) (hb : 0 < b) :
    ∃ x > B, omega x = omega b + 1 := by
  obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (max b B + 1)
  have hbp : b < p := by omega
  have hBp : B < p := by omega
  have hnot : p ∉ b.primeFactors := fun h ↦
    (not_le.mpr hbp) (Nat.le_of_dvd hb (Nat.dvd_of_mem_primeFactors h))
  refine ⟨p*b, by nlinarith, ?_⟩
  simp [omega, Nat.primeFactors_mul hp'.ne_zero hb.ne', hp'.primeFactors, hnot]

noncomputable abbrev term (n : ℕ) := a (n+1)

lemma head_eq (n : ℕ) : (seqList n).headD 1 = term n := by
  cases n <;> simp [term, a, seqList]

lemma succ_eq (n : ℕ) : term (n+1) = nextTerm (seqList n) (term n) := by
  change nextTerm (seqList n) ((seqList n).headD 1) = _
  rw [head_eq]

def Adj (x y : ℕ) := x = y + 1 ∨ y = x + 1

lemma mem_prefix (x n : ℕ) : x ∈ seqList n ↔ ∃ j ≤ n, term j = x := by
  induction n with
  | zero => simp [seqList, term, a, eq_comm]
  | succ n ih =>
    rw [seqList, List.mem_cons, ih, head_eq, ← succ_eq]
    constructor
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact ⟨n+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨_, by omega, rfl⟩

lemma step_spec (n : ℕ) (hn : 0 < term n) :
    0 < term (n+1) ∧ term (n+1) ∉ seqList n ∧ Adj (omega (term (n+1))) (omega (term n)) := by
  rw [succ_eq, nextTerm]
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ seqList n ∧ Adj (omega m) (omega (term n))})
  obtain ⟨x, hx, hx'⟩ := fresh_factor (term n) ((seqList n).toFinset.sup id) hn
  exact ⟨x, by omega, fun h ↦ (not_le.mpr hx) (Finset.le_sup (f := id)
    (List.mem_toFinset.mpr h)), Or.inl hx'⟩

lemma term_pos (n : ℕ) : 0 < term n := by
  induction n with
  | zero => decide
  | succ n ih => exact (step_spec n ih).1

lemma term_inj : Function.Injective term := by
  have h (i j : ℕ) (hij : i < j) : term i ≠ term j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact fun he ↦ (step_spec j (term_pos j)).2.1
      ((mem_prefix _ _).2 ⟨i, by omega, he⟩)
  intro i j hij
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (h i j hh hij).elim
  · exact hh
  · exact (h j i hh hij.symm).elim

lemma greedy_le {n x : ℕ} (hx : 0 < x) (hf : ∀ j ≤ n, term j ≠ x)
    (ha : Adj (omega x) (omega (term n))) : term (n+1) ≤ x := by
  rw [succ_eq, nextTerm]
  exact Nat.sInf_le ⟨hx, fun h ↦ by obtain ⟨j,hj,h⟩ := (mem_prefix _ _).1 h; exact hf j hj h, ha⟩

lemma many (k B : ℕ) : ∃ x > B, omega x = k+1 := by
  have base (i : ℕ) : ∃ b > 0, omega b = i := by
    induction i with
    | zero => exact ⟨1,by decide,by simp [omega]⟩
    | succ i ih =>
      obtain ⟨b,hb,he⟩ := ih
      obtain ⟨p,hp,hh⟩ := fresh_factor b 0 hb
      exact ⟨p,hp,by rw [hh,he]⟩
  obtain ⟨b,hb,he⟩ := base k
  simpa [he] using fresh_factor b B hb

lemma contraction_impossible (u : ℕ → ℕ) (N : ℕ)
    (hc : ∀ i ≥ N, 2*u (i+2) < u i + u (i+1)) : False := by
  let M (i : ℕ) := max (u i) (u (i+1))
  have h (i : ℕ) (hi : N ≤ i) : u (i+2) < M i := by
    have := hc i hi
    dsimp [M]
    omega
  have hh (i : ℕ) (hi : N ≤ i) : M (i+2) < M i := by
    have h1 := h i hi
    have h2 := h (i+1) (by omega)
    dsimp [M] at *
    change u (i+3) < max (u (i+1)) (u (i+2)) at h2
    change max (u (i+2)) (u (i+3)) < _
    omega
  have bound (j : ℕ) : M (N+2*j) + j ≤ M N := by
    induction j with
    | zero => simp
    | succ j ih =>
      have := hh (N+2*j) (by omega)
      rw [show N+2*(j+1) = N+2*j+2 by omega]
      omega
  have := bound (M N+1)
  omega

noncomputable abbrev height (n : ℕ) := omega (term n)

lemma height_zero : height 0 = 0 := by
  change omega 1 = 0
  simp [omega]

lemma height_step (n : ℕ) : Adj (height (n+1)) (height n) := (step_spec n (term_pos n)).2.2

def visits (i : ℕ) : Set ℕ := {n | height n = i}

lemma finite_near_missing {x i : ℕ} (hx : 0 < x) (hm : ∀ n, term n ≠ x)
    (ha : Adj (omega x) i) : (visits i).Finite := by
  apply Set.Finite.of_injOn (f := fun n ↦ term (n+1)) (t := Set.Iic x)
  · intro n hn
    change height n = i at hn
    exact greedy_le hx (fun j _ ↦ hm j) (by change Adj (omega x) (height n); rw [hn]; exact ha)
  · intro i _ j _ he
    exact Nat.succ.inj (term_inj he)
  · exact Set.finite_Iic _

lemma finite_neighbor {i j : ℕ} (hi : 0 < i) (hf : (visits i).Finite)
    (ha : Adj i j) : (visits j).Finite := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  obtain ⟨B,hB⟩ := (hf.image term).bddAbove
  obtain ⟨x,hx,hl⟩ := many k B
  apply finite_near_missing (x := x) (by omega) _ (hl ▸ ha)
  intro n he
  exact (not_le.mpr hx) (hB ⟨n, by change height n = _; rw [height, he, hl], he⟩)

lemma finite_all {x : ℕ} (hx : 0 < x) (hm : ∀ n, term n ≠ x) :
    ∀ i, (visits i).Finite := by
  let k := omega x
  have hk : (visits (k+1)).Finite := finite_near_missing hx hm (Or.inr rfl)
  have down (j : ℕ) : (visits (k+1-j)).Finite := by
    induction j with
    | zero => exact hk
    | succ j ih =>
      by_cases h : j < k+1
      · exact finite_neighbor (i := k+1-j) (by omega) ih (Or.inl (by omega))
      · simpa [Nat.sub_eq_zero_of_le (show k+1 ≤ j by omega),
          Nat.sub_eq_zero_of_le (show k+1 ≤ j+1 by omega)] using ih
  have base := down k
  have h1 : (visits 1).Finite := by convert base using 1; congr 1; omega
  intro i
  cases i with
  | zero => exact finite_neighbor (by decide : 0 < 1) h1 (Or.inl rfl)
  | succ i =>
    induction i with
    | zero => exact h1
    | succ i ih => exact finite_neighbor (by omega) ih (Or.inr rfl)

def rises (i : ℕ) : Set ℕ := {n | height n = i ∧ height (n+1) = i+1}

noncomputable def up (i N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n ↦ height n = i ∧ height (n+1) = i+1).card

noncomputable def down (i N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n ↦ height n = i+1 ∧ height (n+1) = i).card

noncomputable def hits (i N : ℕ) : ℕ :=
  ((Finset.range N).filter fun n ↦ height (n+1) = i).card

lemma up_succ (i N : ℕ) : up i (N+1) = up i N +
    if height N = i ∧ height (N+1) = i+1 then 1 else 0 := by
  simp [up, Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card]; split_ifs <;> simp

lemma down_succ (i N : ℕ) : down i (N+1) = down i N +
    if height N = i+1 ∧ height (N+1) = i then 1 else 0 := by
  simp [down, Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card]; split_ifs <;> simp

lemma balance (i N : ℕ) :
    up i N = down i N + if i < height N then 1 else 0 := by
  induction N with
  | zero => simp [up, down, height_zero]
  | succ N ih =>
    rw [up_succ, down_succ, ih]
    have hs := height_step N
    unfold Adj at hs
    split_ifs <;> omega

lemma hit_count (i N : ℕ) : hits (i+1) N = up i N + down (i+1) N := by
  induction N with
  | zero => simp [hits, up, down]
  | succ N ih =>
    have h : hits (i+1) (N+1) = hits (i+1) N +
        if height (N+1) = i+1 then 1 else 0 := by
      simp [hits, Finset.range_add_one, Finset.filter_insert, apply_ite Finset.card]; split_ifs <;> simp
    rw [h, up_succ, down_succ, ih]
    have hs := height_step N
    unfold Adj at hs
    split_ifs <;> omega

lemma up_le_total (i N : ℕ) (hf : (visits i).Finite) : up i N ≤ (rises i).ncard := by
  have h : (rises i).Finite := hf.subset (fun _ h ↦ h.1)
  unfold up
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard (fun n hn ↦ (Finset.mem_filter.mp hn).2) h

lemma crosses (hf : ∀ i, (visits i).Finite) (i : ℕ) : (rises i).Nonempty := by
  classical
  have hn : ∃ n, i < height n := by
    by_contra! h
    have fin := (Set.finite_Iic i).biUnion (fun j _ ↦ hf j)
    apply Set.infinite_univ (α := ℕ)
    apply fin.subset
    intro n _
    exact Set.mem_iUnion₂.mpr ⟨height n,h n,rfl⟩
  let n := Nat.find hn
  have hh : i < height n := Nat.find_spec hn
  obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by
    intro hz; rw [hz, height_zero] at hh; omega)
  have hle : height j ≤ i := le_of_not_gt (Nat.find_min hn (show j < n by omega))
  rw [hj] at hh
  change i < height (j+1) at hh
  have hs := height_step j
  unfold Adj at hs
  exact ⟨j, by change height j = i ∧ height (j+1) = i+1; omega⟩

def bucket (i x : ℕ) := (Finset.Icc 1 x).filter fun y ↦ omega y = i

lemma crossing_bounds (hf : ∀ i, (visits i).Finite) (i : ℕ) :
    ∃ x, (rises (i+2)).ncard ≤ (bucket (i+3) x).card ∧
      (bucket (i+1) x).card < (rises i).ncard + (rises (i+1)).ncard := by
  classical
  let r := rises (i+2)
  have hr : r.Finite := (hf (i+2)).subset fun _ h ↦ h.1
  obtain ⟨n,hn,hm⟩ := Set.exists_max_image r (fun j ↦ term (j+1)) hr (crosses hf _)
  obtain ⟨h0,h1⟩ : height n = i+2 ∧ height (n+1) = i+3 := hn
  refine ⟨term (n+1), ?_, ?_⟩
  · rw [← Set.ncard_coe_finset]
    apply Set.ncard_le_ncard_of_injOn (fun j ↦ term (j+1))
    · intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨term_pos _, hm _ hj⟩, hj.2⟩
    · intro j _ k _ he
      exact Nat.succ.inj (term_inj he)
  · have hc : (bucket (i+1) (term (n+1))).card ≤ hits (i+1) n := by
      apply Finset.card_le_card_of_surjOn (fun j ↦ term (j+1))
      intro y hy
      obtain ⟨hlo, hl⟩ := Finset.mem_filter.mp hy
      obtain ⟨hp, hle⟩ := Finset.mem_Icc.mp hlo
      have hlt : y < term (n+1) := by
        apply lt_of_le_of_ne hle
        intro he
        rw [he] at hl
        change height (n+1) = i+1 at hl
        omega
      have hmem : ∃ j ≤ n, term j = y := by
        by_contra! h
        have had : Adj (omega y) (height n) := Or.inr (by omega)
        exact (not_le.mpr hlt) (greedy_le hp h had)
      obtain ⟨j,hj,he⟩ := hmem
      cases j with
      | zero =>
        have : height 0 = i+1 := by change omega (term 0) = _; rw [he, hl]
        simp [height_zero] at this
      | succ j =>
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by change omega (term (j+1)) = _; rw [he,hl]⟩, he⟩
    have hb := balance (i+1) n
    rw [if_pos (show i+1 < height n by omega)] at hb
    rw [hit_count] at hc
    have h2 := up_le_total i n (hf _)
    have h3 := up_le_total (i+1) n (hf _)
    omega

lemma coverage_of_counts
    (hg : ∀ B : ℕ, ∃ T : ℕ → ℕ, Monotone T ∧ B ≤ T 0 ∧
      (∀ i, 2 * T (i+1) ≤ (bucket (i+1) (T (i+2))).card) ∧
      ∃ N, ∀ i ≥ N, ∀ x ≤ T (i+2),
        2 * (bucket (i+3) x).card ≤ (bucket (i+1) x).card) :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  intro m hm
  by_contra! habs
  have hmiss (n : ℕ) : term n ≠ m := habs (n+1) (by omega)
  have hf := finite_all hm hmiss
  choose x hx hy using crossing_bounds hf
  let u (i : ℕ) := (rises i).ncard
  obtain ⟨T,hT,hB,hg,N,hc⟩ := hg (max (u 0) (u 1))
  have hinit : u 0 ≤ T 0 ∧ u 1 ≤ T 1 := by
    have h01 := hT (show 0 ≤ 1 by decide)
    omega
  have bound (i : ℕ) (hi : u i ≤ T i) (hj : u (i+1) ≤ T (i+1)) :
      x i ≤ T (i+2) := by
    by_contra! h
    have hs : bucket (i+1) (T (i+2)) ⊆ bucket (i+1) (x i) := by
      unfold bucket
      exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h.le)
    have hcard := Finset.card_le_card hs
    have hy' : (bucket (i+1) (x i)).card < u i + u (i+1) := hy i
    have := hg i
    have hiT : T i ≤ T (i+1) := hT (Nat.le_succ i)
    omega
  have ub (i : ℕ) : u i ≤ T i ∧ u (i+1) ≤ T (i+1) := by
    induction i with
    | zero => exact hinit
    | succ i ih =>
      refine ⟨ih.2, ?_⟩
      have hb := bound i ih.1 ih.2
      have hs : (bucket (i+3) (x i)).card ≤ x i := by
        exact (Finset.card_filter_le ..).trans (by simp)
      exact (hx i).trans (hs.trans hb)
  apply contraction_impossible u N
  intro i hi
  have h := hc i hi (x i) (bound i (ub i).1 (ub i).2)
  have h1 : u (i+2) ≤ _ := hx i
  have h2 : _ < u i + u (i+1) := hy i
  omega

lemma prime_count_lower (k b : ℕ) (hk : 3 ≤ k) (hb : 2*k*b ≤ 2^k) :
    b ≤ Nat.primeCounting (2^k) := by
  have hp : 2*(k+1) ≤ 2^k := by
    clear hb
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k hk ih => rw [pow_succ]; omega
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow : (2^k : ℝ) + 1 ≤ 2^(k+1) := by
    rw [pow_succ]
    have := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)
    linarith
  have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^k+1) hpow
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hlog
  have hh := Chebyshev.pi_ge (2^k)
  push_cast at hh
  rw [Real.log_pow] at hh
  have hden : 0 < (k:ℝ)*Real.log 2 := by positivity
  rw [div_le_iff₀ hden] at hh
  have hp' : 2*((k:ℝ)+1) ≤ 2^k := by exact_mod_cast hp
  have hb' : 2*(k:ℝ)*b ≤ 2^k := by exact_mod_cast hb
  exact_mod_cast (show (b:ℝ) ≤ Nat.primeCounting (2^k) by
    apply le_of_mul_le_mul_right (a := (k:ℝ)*Real.log 2) _ hden
    nlinarith [mul_le_mul_of_nonneg_right hp' h2.le,
      mul_le_mul_of_nonneg_right hb' h2.le])

lemma small_product (i : ℕ) : ∃ b > 0, omega b = i ∧ b ≤ 2^(i^2) ∧
    ∀ p ∈ b.primeFactors, p ≤ 2^i := by
  induction i with
  | zero => exact ⟨1,by decide,by simp [omega],by simp,by simp⟩
  | succ i ih =>
    obtain ⟨b,hb,hw,hsize,hf⟩ := ih
    obtain ⟨p,hp,hl,hu⟩ := Nat.exists_prime_lt_and_le_two_mul (2^i) (by positivity)
    have hn : p ∉ b.primeFactors := fun h ↦ (not_le.mpr hl) (hf p h)
    have hf' : (p*b).primeFactors = insert p b.primeFactors := by
      simp [Nat.primeFactors_mul hp.ne_zero hb.ne', hp.primeFactors]
    refine ⟨p*b,Nat.mul_pos hp.pos hb,by simp [omega,hf',hn,← hw], ?_, ?_⟩
    · calc
        _ ≤ (2*2^i)*2^(i^2) := Nat.mul_le_mul hu hsize
        _ = 2^(1+i+i^2) := by rw [pow_add, pow_add, pow_one]
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by nlinarith)
    · intro q hq
      rw [hf',Finset.mem_insert] at hq
      rw [pow_succ, mul_comm]
      rcases hq with rfl | hq
      · exact hu
      · have := hf q hq; omega

def threshold (A i : ℕ) := 2^((A+i)^3)

lemma threshold_growth {A : ℕ} (hA : 32 ≤ A) (i : ℕ) :
    2*threshold A (i+1) ≤ (bucket (i+1) (threshold A (i+2))).card := by
  let j := A+(i+1)
  have hj : 32 ≤ j := by dsimp [j]; omega
  have poly (n : ℕ) (hn : 32 ≤ n) : 6*(n^3+n) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih =>
      rw [pow_succ 2]
      nlinarith [mul_nonneg (show 0 ≤ (n:ℤ)-32 by omega) (sq_nonneg (n:ℤ))]
  have hij : i ≤ j := by dsimp [j]; omega
  have hj3 : j ≤ j^3 := by simpa using (Nat.pow_le_pow_right (by omega : 0<j) (by decide : 1≤3))
  let y := 2^(j^3+j)
  have hnum : 2*(j^3+j)*(3*2^(j^3)) ≤ 2^(j^3+j) := by
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_right (2^(j^3)) (poly j hj)]
  have hp := prime_count_lower (j^3+j) (3*2^(j^3)) (by omega) hnum
  obtain ⟨b,hb,hw,hsize,hf⟩ := small_product i
  have hsub : (2^i).primesLE ⊆ y.primesLE := by
    intro p hh
    obtain ⟨hl,hp⟩ := Nat.mem_primesLE.mp hh
    exact Nat.mem_primesLE.mpr ⟨hl.trans (Nat.pow_le_pow_right (by decide) (by omega)),hp⟩
  have hpi : (2^i).primesLE.card ≤ 2^(j^3) := by
    have hs : (2^i).primesLE ⊆ Finset.Icc 1 (2^i) := fun p hp ↦
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE hp).pos,(Nat.mem_primesLE.mp hp).1⟩
    exact (Finset.card_le_card hs).trans (by simp; apply Nat.pow_le_pow_right (by decide); exact hij.trans hj3)
  have hcard : 2*threshold A (i+1) ≤ (y.primesLE \ (2^i).primesLE).card := by
    rw [Finset.card_sdiff_of_subset hsub, Nat.primesLE_card_eq_primeCounting]
    change 2*2^(j^3) ≤ _ 
    change 3*2^(j^3) ≤ y.primeCounting at hp
    omega
  apply hcard.trans
  apply Finset.card_le_card_of_injOn (fun p ↦ p*b)
  · intro p hp
    obtain ⟨hy,hnot⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hy
    have hn : p ∉ b.primeFactors := fun h ↦ hnot (Nat.mem_primesLE.mpr ⟨hf p h,hp⟩)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hp.pos hb,?_⟩,?_⟩
    · calc
        _ ≤ y*2^(i^2) := Nat.mul_le_mul hle hsize
        _ = 2^(j^3+j+i^2) := (pow_add ..).symm
        _ ≤ _ := Nat.pow_le_pow_right (by decide) (by dsimp [j]; nlinarith)
    · simp [omega,Nat.primeFactors_mul hp.ne_zero hb.ne',hp.primeFactors,hn,← hw]
  · intro p _ q _ he
    exact Nat.eq_of_mul_eq_mul_right hb he

def powers (x : ℕ) := (Finset.Icc 1 x).filter IsPrimePow

lemma powers_upper (n : ℕ) : (powers n).card ≤ n.primeCounting + n.sqrt * (Nat.log 2 n + 1) := by
  classical
  let pairs := Finset.Icc 1 n.sqrt ×ˢ Finset.range (Nat.log 2 n+1)
  have sub : powers n ⊆ n.primesLE ∪ pairs.image (fun z : ℕ × ℕ ↦ z.1^z.2) := by
    intro q hq
    obtain ⟨hi,hpp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hp0,hn⟩ := Finset.mem_Icc.mp hi
    by_cases hp : q.Prime
    · exact Finset.mem_union_left _ (Nat.mem_primesLE.mpr ⟨hn,hp⟩)
    obtain ⟨p,a,hp',ha,he⟩ := (isPrimePow_nat_iff _).mp hpp
    have ha2 : 2 ≤ a := by
      by_contra! h
      have := show a = 1 by omega
      simp [this] at he
      exact hp (he ▸ hp')
    have hpow : 2^a ≤ n := (Nat.pow_le_pow_left hp'.two_le _).trans (he ▸ hn)
    apply Finset.mem_union_right
    apply Finset.mem_image.mpr
    refine ⟨(p,a), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hp'.pos,?_⟩,
      Finset.mem_range.mpr ?_⟩, he⟩
    · apply Nat.le_sqrt'.mpr
      exact (Nat.pow_le_pow_right hp'.pos ha2).trans (he ▸ hn)
    · exact Nat.lt_succ_of_le ((Nat.le_log_iff_pow_le (by decide) (by omega)).mpr hpow)
  apply (Finset.card_le_card sub).trans
  apply (Finset.card_union_le ..).trans
  rw [Nat.primesLE_card_eq_primeCounting]
  apply Nat.add_le_add_left
  exact Finset.card_image_le.trans (by simp [pairs])

lemma dyadic_bounds : ∃ K : ℕ, 2 ≤ K ∧ (∀ l : ℕ,
    (l+1)*(powers (2^l)).card ≤ K*2^l) ∧
    ∀ n ≥ 2, n ≤ K*(Nat.log 2 n+1)*n.primeCounting := by
  have hp (l : ℕ) (hl : 1 ≤ l) : (l:ℝ)*(Nat.primeCounting (2^l):ℝ) ≤
      4*(2:ℝ)^l + l*Real.sqrt ((2:ℝ)^l) := by
    have hh := Chebyshev.pi_le_log4_mul_div (x := ((2^l:ℕ):ℝ)) (by
      exact_mod_cast Nat.one_lt_pow (by omega : l ≠ 0) (by decide : 1 < 2))
    rw [Nat.floor_natCast] at hh
    push_cast at hh
    rw [Real.log_sqrt (by positivity), Real.log_pow,
      show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hh
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    field_simp [show (l:ℝ) ≠ 0 by positivity, hlog.ne'] at hh
    norm_num at hh
    linarith only [hh]
  have he (a : ℕ) : (a+1)^2 ≤ 16*2^a := by
    by_cases ha : a < 2
    · interval_cases a <;> decide
    · have ha2 := le_of_not_gt ha
      clear ha
      induction a, ha2 using Nat.le_induction with
      | base => decide
      | succ a ha ih => rw [pow_succ 2]; nlinarith [Nat.mul_le_mul_left a ha]
  have hs (l : ℕ) : (l+1)^2*(2^l).sqrt ≤ 128*2^l := by
    let a := l/2
    have h0 : 2*a ≤ l ∧ l ≤ 2*a+1 := by dsimp [a]; omega
    have h1 : (2^l).sqrt ≤ 2^(a+1) := by
      apply (Nat.sqrt_le_sqrt (Nat.pow_le_pow_right (by decide : 0 < 2) (show l ≤ (a+1)*2 by omega))).trans
      rw [pow_mul, Nat.sqrt_eq']
    have h2 : (l+1)^2 ≤ 4*(a+1)^2 := by nlinarith [Nat.pow_le_pow_left (show l+1 ≤ 2*(a+1) by omega) 2]
    calc
      _ ≤ (4*(16*2^a))*2^(a+1) := Nat.mul_le_mul (h2.trans (Nat.mul_le_mul_left 4 (he a))) h1
      _ = 128*2^(2*a) := by rw [two_mul, pow_add 2 a a, pow_succ]; ring
      _ ≤ _ := Nat.mul_le_mul_left 128 (Nat.pow_le_pow_right (by decide) h0.1)
  refine ⟨512,by decide,?_,?_⟩
  · intro l
    by_cases hl : l = 0
    · subst l; decide
    have hcard := powers_upper (2^l)
    rw [Nat.log_pow (by decide)] at hcard
    have hl' : 1 ≤ l := by omega
    have h := hp l hl'
    have hroot : Real.sqrt ((2:ℝ)^l) ≤ ((2^l).sqrt:ℝ)+1 := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      exact_mod_cast (Nat.lt_succ_sqrt' (2^l)).le
    have hs' := hs l
    have hnat : l*(2^l).primeCounting ≤ 4*2^l + l*((2^l).sqrt+1) := by
      exact_mod_cast (h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hroot (Nat.cast_nonneg l)) _))
    have hlpow : l ≤ 2^l := Nat.lt_two_pow_self.le
    nlinarith [Nat.mul_le_mul_left (l+1) hcard, Nat.mul_le_mul_right (2^l).primeCounting hl',
      Nat.mul_le_mul_right (2^l).sqrt (show l ≤ (l+1)^2 by nlinarith)]
  · intro n hn
    let l := Nat.log 2 n
    have h1 : 2^l ≤ n := Nat.pow_log_le_self _ (by omega)
    have h2 := Nat.lt_pow_succ_log_self (by decide : 1<2) n
    change n < 2^(l+1) at h2
    rw [pow_succ] at h2
    have h3 : 1 ≤ n.primeCounting := (by decide : 1 ≤ Nat.primeCounting 2).trans (Nat.monotone_primeCounting hn)
    change n ≤ 512*(l+1)*n.primeCounting
    by_cases hl : l < 3
    · have := Nat.pow_le_pow_right (by decide : 0<2) (show l ≤ 2 by omega)
      nlinarith
    let b := 2^l/(2*l)
    have hb := prime_count_lower l b (by omega) (by
      simpa [b,mul_comm] using Nat.div_mul_le_self (2^l) (2*l))
    have := Nat.lt_mul_div_succ (2^l) (show 0 < 2*l by omega)
    change 2^l < 2*l*(b+1) at this
    have h4 := hb.trans (Nat.monotone_primeCounting h1)
    nlinarith [Nat.mul_le_mul_left l h4, Nat.mul_le_mul_left l h3]

lemma powers_mono {a b : ℕ} (h : a ≤ b) : powers a ⊆ powers b :=
  Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right h)

lemma prime_comparison {K : ℕ}
    (hU : ∀ l, (l+1)*(powers (2^l)).card ≤ K*2^l)
    (hL : ∀ n ≥ 2, n ≤ K*(Nat.log 2 n+1)*n.primeCounting)
    {t u : ℕ} (hu : 1 ≤ u) (htu : u*u ≤ t) (ht : 2 ≤ t) :
    u*(powers (t/u)).card ≤ 4*K*K*t.primeCounting := by
  let y := t/u
  let l := Nat.log 2 y
  have hy : u ≤ y := (Nat.le_div_iff_mul_le hu).mpr htu
  have hly : 2^l ≤ y := Nat.pow_log_le_self _ (by omega)
  have hylt : y < 2^(l+1) := Nat.lt_pow_succ_log_self (by decide) _
  have htlt : t < (y+1)*u := (Nat.div_lt_iff_lt_mul hu).mp (show y < y+1 by omega)
  have hlog : Nat.log 2 t < (l+1)*2 := by
    apply (Nat.log_lt_iff_lt_pow (by decide : 1<2) (by omega : t ≠ 0)).mpr
    rw [pow_mul,pow_two]
    exact htlt.trans_le (Nat.mul_le_mul hylt (by omega))
  have hc := Finset.card_le_card (powers_mono hylt.le)
  have hdy : (l+1)*(powers y).card ≤ 2*K*y := calc
    _ ≤ ((l+1)+1)*(powers (2^(l+1))).card := Nat.mul_le_mul (by omega) hc
    _ ≤ K*2^(l+1) := hU _
    _ ≤ _ := by rw [pow_succ]; nlinarith [Nat.mul_le_mul_left K hly]
  apply Nat.le_of_mul_le_mul_left (c := l+1) _ (by omega)
  calc
    _ = u*((l+1)*(powers y).card) := by ring
    _ ≤ u*(2*K*y) := Nat.mul_le_mul_left _ hdy
    _ ≤ 2*K*t := by
      have hyt : y*u ≤ t := Nat.div_mul_le_self t u
      nlinarith only [Nat.mul_le_mul_left (2*K) hyt]
    _ ≤ 2*K*(K*(Nat.log 2 t+1)*t.primeCounting) := Nat.mul_le_mul_left _ (hL t ht)
    _ ≤ _ := by
      have hh := Nat.mul_le_mul_right (2*K*K*t.primeCounting) (show Nat.log 2 t+1 ≤ 2*(l+1) by omega)
      nlinarith only [hh]

def largest (n : ℕ) := n.primeFactors.sup id

def lowerPrimes (b x : ℕ) := (x/b).primesLE \ (largest b).primesLE

def extensions (D b x : ℕ) := (powers x ×ˢ powers x).filter (fun z ↦
  D ≤ z.1 ∧ z.1 ≤ z.2 ∧ largest b ≤ z.2 ∧ b*(z.1*z.2) ≤ x)

lemma local_extensions {K : ℕ} (hK : 2 ≤ K)
    (hU : ∀ l, (l+1)*(powers (2^l)).card ≤ K*2^l)
    (hL : ∀ n ≥ 2, n ≤ K*(Nat.log 2 n+1)*n.primeCounting)
    (b x d : ℕ) (hb : 0 < b) (hx : x ≤ 2^d) :
    ((extensions (8*K*K) b x).card:ℝ) ≤
      (16*(K:ℝ)^3*(1+Real.log (d+1))) * (lowerPrimes b x).card := by
  classical
  let t := x/b
  let D := 8*K*K
  let E := extensions D b x
  have hD : 2 ≤ D := by dsimp [D]; nlinarith
  by_cases hE : E.Nonempty
  · obtain ⟨z,hz⟩ := hE
    obtain ⟨_,hDu,huv,hl,hprod⟩ := Finset.mem_filter.mp hz
    have hpair : z.1*z.2 ≤ t := (Nat.le_div_iff_mul_le hb).mpr (by simpa [mul_comm] using hprod)
    have hDt : D*D ≤ t := (Nat.mul_le_mul hDu (hDu.trans huv)).trans hpair
    have htl : 2 ≤ t := by nlinarith
    have hmax : largest b ≤ t/D := (Nat.le_div_iff_mul_le (by omega)).mpr
      ((Nat.mul_le_mul hl hDu).trans (by simpa [mul_comm] using hpair))
    have hppsub (n : ℕ) : n.primesLE ⊆ powers n := by
      intro p hp
      obtain ⟨hn,hp⟩ := Nat.mem_primesLE.mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.pos,hn⟩,hp.isPrimePow⟩
    have hp2 : t.primeCounting ≤ 2*(lowerPrimes b x).card := by
      have hcomp := prime_comparison hU hL (u := D) (by omega) hDt htl
      have hs : (largest b).primesLE ⊆ t.primesLE := by
        intro p hp
        obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
        exact Nat.mem_primesLE.mpr ⟨hle.trans (hmax.trans (Nat.div_le_self ..)),hp⟩
      change t.primeCounting ≤ 2*(t.primesLE \ (largest b).primesLE).card
      rw [Finset.card_sdiff_of_subset hs, Nat.primesLE_card_eq_primeCounting]
      have hle := Finset.card_le_card ((hppsub _).trans (powers_mono hmax))
      have hkk : 0 < 4*K*K := by positivity
      have hsmall : 2*(largest b).primesLE.card ≤ t.primeCounting := by
        apply Nat.le_of_mul_le_mul_left (c := 4*K*K) _ hkk
        calc
          _ ≤ D*(powers (t/D)).card := by dsimp [D]; nlinarith [Nat.mul_le_mul_left (8*K*K) hle]
          _ ≤ _ := hcomp
      omega
    let layer (j : ℕ) := E.filter (fun pair ↦ Nat.log 2 pair.1 = j)
    have hcount (j : ℕ) : ((layer j).card:ℝ) ≤
        8*(K:ℝ)^3*t.primeCounting / (j+1) := by
      by_cases hlayer : (layer j).Nonempty
      · have hcond {pair : ℕ × ℕ} (hh : pair ∈ layer j) :
            pair ∈ powers (2^(j+1)) ×ˢ powers (t/2^j) ∧ 2^j*2^j ≤ t := by
          obtain ⟨hmem,hj⟩ := Finset.mem_filter.mp hh
          obtain ⟨hp,haa,hab,_,hpz⟩ := Finset.mem_filter.mp hmem
          obtain ⟨hpu,hpv⟩ := Finset.mem_product.mp hp
          have hu0 : 2^j ≤ pair.1 := hj ▸ Nat.pow_log_le_self 2 (by omega)
          have hu1 : pair.1 < 2^(j+1) := hj ▸ Nat.lt_pow_succ_log_self (by decide) _
          have hprod' : pair.1*pair.2 ≤ t := (Nat.le_div_iff_mul_le hb).mpr (by simpa [mul_comm] using hpz)
          have hv1 : pair.2 ≤ t/2^j := (Nat.le_div_iff_mul_le (by positivity)).mpr
            ((Nat.mul_le_mul_left _ hu0).trans (by simpa [mul_comm] using hprod'))
          exact ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
            ⟨by omega,hu1.le⟩,(Finset.mem_filter.mp hpu).2⟩,Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨by omega,hv1⟩,(Finset.mem_filter.mp hpv).2⟩⟩,
            (Nat.mul_le_mul hu0 (hu0.trans hab)).trans hprod'⟩
        obtain ⟨p,hp⟩ := hlayer
        have hcomp := prime_comparison hU hL (u := 2^j) (Nat.one_le_pow _ _ (by decide)) (hcond hp).2 htl
        have hsize := Finset.card_le_card (fun z h ↦ (hcond h).1)
        change (layer j).card ≤ _ at hsize
        rw [Finset.card_product] at hsize
        have hu : (j+1)*(powers (2^(j+1))).card ≤ K*2^(j+1) :=
          (Nat.mul_le_mul_right _ (Nat.le_succ (j+1))).trans (hU (j+1))
        have hprod' := Nat.mul_le_mul hu hcomp
        rw [pow_succ 2 j] at hprod' hsize
        have hmult : (j+1)*(layer j).card ≤ 8*K^3*t.primeCounting := by
          apply Nat.le_of_mul_le_mul_left (c := 2^j) _ (by positivity)
          nlinarith only [hprod', Nat.mul_le_mul_left (2^j*(j+1)) hsize]
        rw [le_div_iff₀ (by positivity)]; exact_mod_cast (by simpa [Nat.mul_comm] using hmult :
          (layer j).card*(j+1) ≤ 8*K^3*t.primeCounting)
      · rw [Finset.not_nonempty_iff_eq_empty.mp hlayer,Finset.card_empty,Nat.cast_zero]
        positivity
    have hmaps : Set.MapsTo (fun z : ℕ × ℕ ↦ Nat.log 2 z.1) E (Finset.range (d+1)) := by
      intro z hz
      have hzx := (Finset.mem_Icc.mp (Finset.mem_filter.mp
        (Finset.mem_product.mp (Finset.mem_filter.mp hz).1).1).1).2
      have hj := Nat.log_mono_right (b := 2) (hzx.trans hx)
      rw [Nat.log_pow (by decide)] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hj)
    have he := Finset.card_eq_sum_card_fiberwise hmaps
    change E.card = ∑ j ∈ Finset.range (d+1), (layer j).card at he
    change (E.card:ℝ) ≤ _
    rw [he,Nat.cast_sum]
    calc
      _ ≤ ∑ j ∈ Finset.range (d+1), 8*(K:ℝ)^3*t.primeCounting / (j+1) :=
        Finset.sum_le_sum (fun j _ ↦ hcount j)
      _ = (8*(K:ℝ)^3*t.primeCounting) * harmonic (d+1) := by
        simp [harmonic,Finset.mul_sum,div_eq_mul_inv]
      _ ≤ _ := by
        have h1 := harmonic_le_one_add_log (d+1)
        push_cast at h1
        have h2 : (t.primeCounting:ℝ) ≤ 2*(lowerPrimes b x).card := by exact_mod_cast hp2
        have h3 : 0 ≤ 1+Real.log ((d:ℝ)+1) := by
          have := Real.log_nonneg (show (1:ℝ) ≤ d+1 by linarith [Nat.cast_nonneg (α := ℝ) d]); linarith
        calc
          _ ≤ (8*(K:ℝ)^3*t.primeCounting)*(1+Real.log (d+1)) := by gcongr
          _ ≤ (8*(K:ℝ)^3*(2*(lowerPrimes b x).card))*(1+Real.log (d+1)) := by gcongr
          _ = _ := by ring
  · change (E.card:ℝ) ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.card_empty,Nat.cast_zero]
    have := Real.log_nonneg (show (1:ℝ) ≤ d+1 by linarith [Nat.cast_nonneg (α := ℝ) d])
    positivity

def component (n p : ℕ) := p^(n.factorization p)
def remove (n p : ℕ) := n / component n p

lemma removed_factors (n p : ℕ) : (remove n p).primeFactors = n.primeFactors.erase p := by
  rw [← Nat.support_factorization,← Nat.support_factorization,remove,component,
    Nat.factorization_ordCompl,Finsupp.support_erase]

noncomputable def leader (n : ℕ) := if h : n.primeFactors.Nonempty then
    Classical.choose (n.primeFactors.exists_max_image (component n) h) else 0

lemma leader_spec {n : ℕ} (h : n.primeFactors.Nonempty) :
    leader n ∈ n.primeFactors ∧ ∀ p ∈ n.primeFactors, component n p ≤ component n (leader n) := by
  rw [leader,dif_pos h]
  exact Classical.choose_spec (n.primeFactors.exists_max_image (component n) h)

noncomputable def marks (D n : ℕ) := (n.primeFactors.erase (leader n)) \ Finset.range D

lemma mark_card (D n : ℕ) (hn : n.primeFactors.Nonempty) :
    omega n ≤ (marks D n).card+D+1 := by
  have h := Finset.card_le_card_sdiff_add_card (s := n.primeFactors.erase (leader n)) (t := Finset.range D)
  have h' := Finset.card_erase_add_one (leader_spec hn).1
  simp only [Finset.card_range] at h
  change n.primeFactors.card ≤ _ 
  unfold marks
  omega

noncomputable def datum (z : (_ : ℕ) × ℕ) : (_ : ℕ) × (ℕ × ℕ) :=
  ⟨remove (remove z.1 (leader z.1)) z.2,
    component (remove z.1 (leader z.1)) z.2, component z.1 (leader z.1)⟩

lemma datum_prod (z : (_ : ℕ) × ℕ) :
    (datum z).1*((datum z).2.1*(datum z).2.2) = z.1 := by
  let b := remove z.1 (leader z.1)
  have h1 : component z.1 (leader z.1)*b = z.1 := Nat.ordProj_mul_ordCompl_eq_self .. 
  have h2 : component b z.2*remove b z.2 = b := Nat.ordProj_mul_ordCompl_eq_self ..
  change remove b z.2*(component b z.2*component z.1 (leader z.1)) = _
  calc
    _ = component z.1 (leader z.1)*(component b z.2*remove b z.2) := by ac_rfl
    _ = _ := by rw [h2]; exact h1

lemma mark_info {D n p : ℕ} (hp : p ∈ marks D n) :
    p ∈ (remove n (leader n)).primeFactors ∧ D ≤ p ∧ p ≠ leader n ∧ p ∈ n.primeFactors := by
  obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
  obtain ⟨h3,h4⟩ := Finset.mem_erase.mp h1
  exact ⟨removed_factors .. ▸ h1,by simpa using h2,h3,h4⟩

lemma comp_spec {n p : ℕ} (hp : p ∈ n.primeFactors) :
    IsPrimePow (component n p) ∧ p ≤ component n p ∧ 0 < n.factorization p := by
  obtain ⟨hpr,hd,hn⟩ := Nat.mem_primeFactors.mp hp
  have he := hpr.factorization_pos_of_dvd hn hd
  exact ⟨(isPrimePow_nat_iff _).mpr ⟨p,_,hpr,he,rfl⟩,
    by simpa [component] using (Nat.pow_le_pow_right hpr.pos he : p^1 ≤ _),he⟩

lemma datum_member {D k x n p : ℕ} (hn : n ∈ bucket (k+2) x) (hp : p ∈ marks D n) :
    datum ⟨n,p⟩ ∈ (bucket k x).sigma (fun b ↦ extensions D b x) := by
  obtain ⟨hI,hw⟩ := Finset.mem_filter.mp hn
  obtain ⟨hn0,hnx⟩ := Finset.mem_Icc.mp hI
  obtain ⟨hpm,hD,hne,hpn⟩ := mark_info hp
  let r := leader n
  let m := remove n r
  let b := remove m p
  let u := component m p
  let v := component n r
  obtain ⟨hrn,hr⟩ := leader_spec (n := n) ⟨p,hpn⟩
  have hmn : 0 < m := Nat.ordCompl_pos r (by omega)
  have hb : 0 < b := Nat.ordCompl_pos p hmn.ne'
  have hw' : omega b = k := by
    have h1 := Finset.card_erase_add_one hrn
    have h2 := Finset.card_erase_add_one hpm
    rw [← removed_factors] at h1 h2
    change m.primeFactors.card+1 = n.primeFactors.card at h1
    change b.primeFactors.card+1 = m.primeFactors.card at h2
    change n.primeFactors.card = k+2 at hw
    change b.primeFactors.card = k
    omega
  have hprod : b*(u*v) = n := datum_prod ⟨n,p⟩
  have hbx : b ≤ x := (Nat.le_of_dvd hn0 (show b ∣ n from ⟨_,hprod.symm⟩)).trans hnx
  have huinfo := comp_spec hpm
  have hvinfo := comp_spec hrn
  have hu0 : 0 < u := Nat.ordProj_pos .. 
  have hv0 : 0 < v := Nat.ordProj_pos ..
  have hueq : u = component n p := by
    change p^((remove n r).factorization p) = p^(n.factorization p)
    rw [remove, component,Nat.factorization_ordCompl,Finsupp.erase_ne hne]
  have huvx : u*v ≤ x := by nlinarith [Nat.mul_le_mul_right (u*v) hb]
  have hu : u ∈ powers x := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hu0,by nlinarith [Nat.mul_le_mul_left u hv0]⟩,huinfo.1⟩
  have hv : v ∈ powers x := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨hv0,by nlinarith [Nat.mul_le_mul_right v hu0]⟩,hvinfo.1⟩
  have hmax : largest b ≤ v := by
    apply Finset.sup_le
    intro q hq
    have hbn : b ∣ n := ⟨_,hprod.symm⟩
    have hqn := Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
      (Nat.dvd_of_mem_primeFactors hq).trans hbn,by omega⟩
    exact (comp_spec hqn).2.1.trans (hr q hqn)
  apply Finset.mem_sigma.mpr
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb,hbx⟩,hw'⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu,hv⟩, hD.trans huinfo.2.1,
      (show u ≤ v by rw [hueq]; exact hr p hpn),hmax,hprod.le.trans hnx⟩⟩

lemma marked_bound (D k x : ℕ) :
    (k+2-D-1)*(bucket (k+2) x).card ≤ ∑ b ∈ bucket k x, (extensions D b x).card := by
  classical
  let S := (bucket (k+2) x).sigma (marks D)
  have hle : (k+2-D-1)*(bucket (k+2) x).card ≤ S.card := by
    rw [Finset.card_sigma, mul_comm, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro n hn
    have h := (Finset.mem_filter.mp hn).2
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by change 0 < omega n; omega)
    have := mark_card D n hne
    omega
  apply hle.trans
  rw [← Finset.card_sigma]
  apply Finset.card_le_card_of_injOn datum
  · rintro ⟨n,p⟩ h
    obtain ⟨hn,hp⟩ := Finset.mem_sigma.mp h
    exact datum_member hn hp
  · rintro ⟨n,p⟩ hh ⟨m,q⟩ hh' he
    have he1 := congrArg (fun z : (_ : ℕ) × (ℕ × ℕ) ↦ z.1*(z.2.1*z.2.2)) he
    rw [datum_prod,datum_prod] at he1
    change n = m at he1
    subst m
    have hp := (mark_info (Finset.mem_sigma.mp hh).2).1
    have hq := (mark_info (Finset.mem_sigma.mp hh').2).1
    have he2 := congrArg (fun z : (_ : ℕ) × (ℕ × ℕ) ↦ z.2.1) he
    have he3 := (Nat.prime_of_mem_primeFactors hp).pow_inj' (Nat.prime_of_mem_primeFactors hq)
      (comp_spec hp).2.2.ne' (comp_spec hq).2.2.ne' he2
    cases he3.1
    rfl

lemma lower_total (k x : ℕ) :
    ∑ b ∈ bucket k x, (lowerPrimes b x).card ≤ (bucket (k+1) x).card := by
  classical
  rw [← Finset.card_sigma]
  let mult (z : (_ : ℕ) × ℕ) := z.1*z.2
  have info {z : (_ : ℕ) × ℕ} (hz : z ∈ (bucket k x).sigma (fun b ↦ lowerPrimes b x)) :
      mult z ∈ bucket (k+1) x ∧ largest (mult z) = z.2 := by
    obtain ⟨hb,hp⟩ := Finset.mem_sigma.mp hz
    obtain ⟨hI,hw⟩ := Finset.mem_filter.mp hb
    have hb0 : 0 < z.1 := (Finset.mem_Icc.mp hI).1
    obtain ⟨hp1,hp2⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hp3,hp4⟩ := Nat.mem_primesLE.mp hp1
    have hlt : largest z.1 < z.2 := by
      by_contra! h
      exact hp2 (Nat.mem_primesLE.mpr ⟨h,hp4⟩)
    have hn : z.2 ∉ z.1.primeFactors := fun h ↦ (not_le.mpr hlt) (Finset.le_sup (f := id) h)
    have hpf : (mult z).primeFactors = insert z.2 z.1.primeFactors := by
      simp [mult,Nat.primeFactors_mul hb0.ne' hp4.ne_zero,hp4.primeFactors]
    refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hb0 hp4.pos,
      by simpa [mult,mul_comm] using (Nat.le_div_iff_mul_le hb0).mp hp3⟩,
      by simp [omega,hpf,hn,← hw]⟩, ?_⟩
    unfold largest
    rw [hpf, Finset.sup_insert]
    exact max_eq_left hlt.le
  apply Finset.card_le_card_of_injOn mult (fun z hz ↦ (info hz).1)
  rintro ⟨b,p⟩ h ⟨c,q⟩ h' he
  have he2 : p = q := (info h).2.symm.trans ((congrArg largest he).trans (info h').2)
  subst q
  have hp := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.mem_sigma.mp h).2).1).2.pos
  have hbc : b = c := Nat.eq_of_mul_eq_mul_right hp he
  subst c
  rfl

lemma ratio_estimate {K : ℕ} (hK : 2 ≤ K)
    (hU : ∀ l, (l+1)*(powers (2^l)).card ≤ K*2^l)
    (hL : ∀ n ≥ 2, n ≤ K*(Nat.log 2 n+1)*n.primeCounting)
    (k x d : ℕ) (hx : x ≤ 2^d) :
    ((k+2-8*K*K-1:ℕ):ℝ)*(bucket (k+2) x).card ≤
      16*(K:ℝ)^3*(1+Real.log (d+1))*(bucket (k+1) x).card := by
  have hl (b : ℕ) (hb : b ∈ bucket k x) := local_extensions hK hU hL b x d
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1 hx
  have h := Finset.sum_le_sum hl
  rw [← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum] at h
  have ht : (∑ b ∈ bucket k x, (lowerPrimes b x).card : ℕ) ≤ (bucket (k+1) x).card := lower_total k x
  have hh := marked_bound (8*K*K) k x
  calc
    _ ≤ ((∑ b ∈ bucket k x, (extensions (8*K*K) b x).card : ℕ):ℝ) := by exact_mod_cast hh
    _ ≤ _ := h
    _ ≤ _ := by
      have := Real.log_nonneg (show (1:ℝ) ≤ d+1 by linarith [Nat.cast_nonneg (α := ℝ) d])
      gcongr

open Filter Topology

lemma ratio_eventual (A K : ℕ) : ∃ N : ℕ, ∀ i : ℕ, N ≤ i →
    2*(16*(K:ℝ)^3*(1+Real.log (((A:ℝ)+i+2)^3+1))) ≤ ((i+2-8*K*K-1:ℕ):ℝ) := by
  let c : ℝ := 32*(K:ℝ)^3
  have hc : 0 ≤ c := by positivity
  have hl := (Real.isLittleO_log_id_atTop.comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1/(8*(c+1)) by positivity)
  obtain ⟨M,hM⟩ := eventually_atTop.mp hl
  obtain ⟨B,hB⟩ := exists_nat_ge (16*(c+1)+8*(K:ℝ)^2)
  refine ⟨max M (max (A+2) (2*B+1)),fun i hi ↦ ?_⟩
  have hi0 : 1 ≤ i := by omega
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi0
  have hb : (2:ℝ)*B+1 ≤ i := by exact_mod_cast (show 2*B+1 ≤ i by omega)
  have ha : (A:ℝ)+2 ≤ i := by exact_mod_cast (show A+2 ≤ i by omega)
  have hl' := hM i (by omega)
  change ‖Real.log i‖ ≤ _*‖(i:ℝ)‖ at hl'
  rw [Real.norm_of_nonneg (Real.log_nonneg hi'), Real.norm_of_nonneg (by positivity),
    one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hl'
  have hp : ((A:ℝ)+i+2)^3+1 ≤ (3*(i:ℝ))^3 := by
    calc
      _ ≤ (2*(i:ℝ))^3+1 := by gcongr; linarith
      _ ≤ _ := by nlinarith [pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1) hi' 3]
  have hlog := Real.log_le_log (by positivity) hp
  rw [Real.log_pow,Real.log_mul (by norm_num) (by positivity)] at hlog
  have hD : 8*K*K+1 ≤ i+2 := by
    have hD' : (8:ℝ)*K*K+1 ≤ i+2 := by nlinarith
    exact_mod_cast hD'
  rw [Nat.sub_sub, Nat.cast_sub hD]
  push_cast
  change 2*(16*(K:ℝ)^3*_) ≤ _
  have he : 2*(16*(K:ℝ)^3*(1+Real.log (((A:ℝ)+i+2)^3+1))) =
      c*(1+Real.log (((A:ℝ)+i+2)^3+1)) := by dsimp [c]; ring
  rw [he]
  norm_num at hlog
  have hlog3 : Real.log 3 ≤ 2 := by linarith [Real.log_three_lt_d9]
  nlinarith only [mul_le_mul_of_nonneg_left hlog hc,
    mul_le_mul_of_nonneg_left hlog3 hc,Real.log_nonneg hi',hl',hb,hB,hc]

lemma covers : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  apply coverage_of_counts
  intro B
  let A := B+32
  refine ⟨threshold A, fun i j hij ↦ Nat.pow_le_pow_right (by decide) (by gcongr), ?_,
    threshold_growth (by dsimp [A]; omega), ?_⟩
  · dsimp [threshold,A]
    have hh : B+32 ≤ (B+32)^3 := by simpa using (Nat.pow_le_pow_right (by omega : 0<B+32) (by decide : 1≤3))
    exact (Nat.lt_two_pow_self (n := B)).le.trans (Nat.pow_le_pow_right (by decide) (by simpa using (show B ≤ (B+32)^3 by omega)))
  obtain ⟨K,hK,hU,hL⟩ := dyadic_bounds
  obtain ⟨N,hN⟩ := ratio_eventual A K
  refine ⟨max N (8*K*K+1),fun i hi x hx ↦ ?_⟩
  let d := (A+(i+2))^3
  let c : ℝ := 16*(K:ℝ)^3*(1+Real.log ((d:ℝ)+1))
  have hc : 0 < c := by
    have := Real.log_nonneg (show (1:ℝ) ≤ d+1 by linarith [Nat.cast_nonneg (α := ℝ) d])
    dsimp [c]; positivity
  have he : 2*c ≤ ((i+2-8*K*K-1:ℕ):ℝ) := by simpa [c,d,add_assoc] using hN i (by omega)
  have hf (k : ℕ) (hk : i ≤ k) : 2*(bucket (k+2) x).card ≤ (bucket (k+1) x).card := by
    have hh := ratio_estimate hK hU hL k x d hx
    change _ ≤ c*_ at hh
    have hg : 2*c ≤ ((k+2-8*K*K-1:ℕ):ℝ) := he.trans (by exact_mod_cast (by omega :
      i+2-8*K*K-1 ≤ k+2-8*K*K-1))
    exact_mod_cast (show 2*((bucket (k+2) x).card:ℝ) ≤ (bucket (k+1) x).card by
      apply le_of_mul_le_mul_left (a := c) _ hc
      nlinarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg (bucket (k+2) x).card)])
  have h1 := hf i le_rfl
  have h2 := hf (i+1) (by omega)
  change 2*(bucket (i+3) x).card ≤ (bucket (i+2) x).card at h2
  omega

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a382376.main := by
  refine ⟨?_,?_,?_⟩
  · intro n hn
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from Nat.ne_of_gt hn)
    exact OMAproof.term_pos k
  · intro m hm n hn he
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show m ≠ 0 from Nat.ne_of_gt hm)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 from Nat.ne_of_gt hn)
    exact congrArg Nat.succ (OMAproof.term_inj he)
  · intro m hm
    obtain ⟨n,hn,he⟩ := OMAproof.covers m hm
    exact ⟨n,hn,he⟩
