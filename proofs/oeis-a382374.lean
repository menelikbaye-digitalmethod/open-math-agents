import OMAStatements.S_oeis_a382374
import Mathlib

-- Credit: @jsnider3

/-!
The greedy sequence of A382374 (each term the least unused positive integer whose Omega differs by
exactly one from the previous term) is a permutation of the positive integers. View the Omega values
as a walk on levels with steps of one. Each level is consumed in increasing order. If some level is
visited infinitely often, so are its neighbours, and then the least never-used integer m would be
taken at the next visit to a level next to Omega(m). It remains to rule out that the walk escapes to
infinity: if it did, the numbers U_i of upward crossings from level i would satisfy
2 U_i <= U_(i-1) + U_(i-2) - 1 at all large levels, by comparing the counts of integers with
Omega = i + 1 and Omega = i - 1 below the last term chosen at level i + 1 (an exact identity removing
factors of two, a bound on odd integers with many prime factors, and the Chebyshev-type estimate
21 pi(t) <= 10 pi(4 t)), which is impossible for positive integers.
-/

namespace OMAproof

open OMA.S_oeis_a382374 ArithmeticFunction

noncomputable abbrev term (n : ℕ) := a (n+1)

lemma head_eq (n : ℕ) : (f n).headD 1 = term n := by
  cases n <;> simp [term, a, f]

def Adj (x y : ℕ) := x + 1 = y ∨ x = y + 1

def choices (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ f n ∧ Adj (cardFactors m) (cardFactors (term n))}

lemma succ_eq (n : ℕ) : term (n+1) = sInf (choices n) := by
  change sInf {k : ℕ | 0 < k ∧ k ∉ f n ∧
    (cardFactors k + 1 = cardFactors ((f n).headD 1) ∨
      cardFactors k = cardFactors ((f n).headD 1) + 1)} = _
  rw [head_eq]
  rfl

lemma cons_eq (n : ℕ) : f (n+1) = term (n+1) :: f n := rfl

lemma many (k B : ℕ) : ∃ x > B, cardFactors x = k+1 := by
  obtain ⟨p,hp,hpp⟩ := Nat.exists_infinite_primes (B+1)
  have h : 0 < 2^k := pow_pos (by decide) _
  refine ⟨2^k*p, by nlinarith, ?_⟩
  rw [cardFactors_mul h.ne' hpp.ne_zero, cardFactors_apply_prime_pow Nat.prime_two,
    cardFactors_apply_prime hpp]

lemma mem_prefix (x n : ℕ) : x ∈ f n ↔ ∃ j ≤ n, term j = x := by
  induction n with
  | zero => simp [f, term, a, eq_comm]
  | succ n ih =>
    rw [cons_eq, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨j,hj,rfl⟩)
      · exact ⟨n+1, le_rfl, h.symm⟩
      · exact ⟨j, by omega, rfl⟩
    · rintro ⟨j,hj,rfl⟩
      rcases Nat.eq_or_lt_of_le hj with rfl | h
      · exact Or.inl rfl
      · exact Or.inr ⟨_, by omega, rfl⟩

lemma step_spec (n : ℕ) : term (n+1) ∈ choices n := by
  rw [succ_eq]
  apply Nat.sInf_mem
  obtain ⟨x,hx,hx'⟩ := many (cardFactors (term n)) ((f n).toFinset.sup id)
  exact ⟨x, by omega, fun h ↦ (not_le.mpr hx) (Finset.le_sup (f := id)
    (List.mem_toFinset.mpr h)), Or.inr hx'⟩

lemma term_pos (n : ℕ) : 0 < term n := by
  cases n with
  | zero => decide
  | succ n => exact (step_spec n).1

lemma term_inj : Function.Injective term := by
  have h (i j : ℕ) (hij : i < j) : term i ≠ term j := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show j ≠ 0 by omega)
    exact fun he ↦ (step_spec j).2.1
      ((mem_prefix _ _).2 ⟨i, by omega, he⟩)
  intro i j hij
  rcases lt_trichotomy i j with hh | hh | hh
  · exact (h i j hh hij).elim
  · exact hh
  · exact (h j i hh hij.symm).elim

lemma greedy_le {n x : ℕ} (hx : 0 < x) (hf : ∀ j ≤ n, term j ≠ x)
    (ha : Adj (cardFactors x) (cardFactors (term n))) : term (n+1) ≤ x := by
  rw [succ_eq]
  exact Nat.sInf_le (s := choices n) ⟨hx, fun h ↦ by obtain ⟨j,hj,h⟩ := (mem_prefix _ _).1 h; exact hf j hj h, ha⟩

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

noncomputable abbrev height (n : ℕ) := cardFactors (term n)

lemma height_zero : height 0 = 0 := by
  change cardFactors 1 = 0
  simp

lemma height_step (n : ℕ) : Adj (height (n+1)) (height n) := (step_spec n).2.2

def visits (i : ℕ) : Set ℕ := {n | height n = i}

lemma finite_near_missing {x i : ℕ} (hx : 0 < x) (hm : ∀ n, term n ≠ x)
    (ha : Adj (cardFactors x) i) : (visits i).Finite := by
  apply Set.Finite.of_injOn (f := fun n ↦ term (n+1)) (t := Set.Iic x)
  · intro n hn
    change height n = i at hn
    exact greedy_le hx (fun j _ ↦ hm j) (by change Adj (cardFactors x) (height n); rw [hn]; exact ha)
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
  let k := cardFactors x
  have hk : (visits (k+1)).Finite := finite_near_missing hx hm (Or.inl rfl)
  have down (j : ℕ) : (visits (k+1-j)).Finite := by
    induction j with
    | zero => exact hk
    | succ j ih =>
      by_cases h : j < k+1
      · exact finite_neighbor (i := k+1-j) (by omega) ih (Or.inr (by omega))
      · simpa [Nat.sub_eq_zero_of_le (show k+1 ≤ j by omega),
          Nat.sub_eq_zero_of_le (show k+1 ≤ j+1 by omega)] using ih
  have base := down k
  have h1 : (visits 1).Finite := by convert base using 1; congr 1; omega
  intro i
  cases i with
  | zero => exact finite_neighbor (by decide : 0 < 1) h1 (Or.inr rfl)
  | succ i =>
    induction i with
    | zero => exact h1
    | succ i ih => exact finite_neighbor (by omega) ih (Or.inl rfl)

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

def bucket (i x : ℕ) := (Finset.Icc 1 x).filter fun y ↦ cardFactors y = i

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
        have had : Adj (cardFactors y) (height n) := Or.inl (by omega)
        exact (not_le.mpr hlt) (greedy_le hp h had)
      obtain ⟨j,hj,he⟩ := hmem
      cases j with
      | zero =>
        have : height 0 = i+1 := by change cardFactors (term 0) = _; rw [he, hl]
        simp [height_zero] at this
      | succ j =>
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),
          by change cardFactors (term (j+1)) = _; rw [he,hl]⟩, he⟩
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

lemma prime_bucket (i y : ℕ) : Nat.primeCounting y ≤ (bucket (i+1) (2^i*y)).card := by
  rw [← Nat.primesLE_card_eq_primeCounting]
  apply Finset.card_le_card_of_injOn (fun p ↦ 2^i*p)
  · intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (pow_pos (by decide) i) hp.pos,
      Nat.mul_le_mul_left _ hle⟩, by
      rw [cardFactors_mul (by positivity) hp.ne_zero, cardFactors_apply_prime_pow Nat.prime_two,
        cardFactors_apply_prime hp]⟩
  · intro p _ q _ he
    exact Nat.eq_of_mul_eq_mul_left (pow_pos (by decide) i) he

def threshold (A i : ℕ) := 2^((A+i)^2)

lemma threshold_growth {A : ℕ} (hA : 12 ≤ A) (i : ℕ) :
    2*threshold A (i+1) ≤ (bucket (i+1) (threshold A (i+2))).card := by
  let j := A+(i+1)
  have hj : 12 ≤ j := by dsimp [j]; omega
  have hpoly (n : ℕ) (hn : 12 ≤ n) : 4*(n^2+n) ≤ 2^n := by
    induction n, hn using Nat.le_induction with
    | base => decide
    | succ n hn ih => rw [pow_succ 2]; nlinarith
  have hnum : 2*(j^2+j)*(2*2^(j^2)) ≤ 2^(j^2+j) := by
    rw [pow_add]
    nlinarith [Nat.mul_le_mul_right (2^(j^2)) (hpoly j hj)]
  have hp := prime_count_lower (j^2+j) (2*2^(j^2)) (by nlinarith) hnum
  have hsub : 2^i * 2^(j^2+j) ≤ threshold A (i+2) := by
    rw [← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [j]
    nlinarith
  have hs : bucket (i+1) (2^i * 2^(j^2+j)) ⊆ bucket (i+1) (threshold A (i+2)) :=
    Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hsub)
  exact hp.trans ((prime_bucket i _).trans (Finset.card_le_card hs))

def largest (n : ℕ) := n.primeFactors.sup id

lemma largest_mem {n : ℕ} (hn : 1 < n) : largest n ∈ n.primeFactors := by
  have h : n.primeFactors.Nonempty := by
    obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩⟩
  simpa [largest] using (Finset.sup_mem_of_nonempty (f := id) h)

lemma largest_mul {b p : ℕ} (hb : b ≠ 0) (hp : p.Prime) (hle : largest b ≤ p) :
    largest (b*p) = p := by
  simp [largest, Nat.primeFactors_mul hb hp.ne_zero, hp.primeFactors] at *
  exact hle

def base (n : ℕ) := n / largest n

lemma split_largest {n : ℕ} (hn : 1 < n) :
    (largest n).Prime ∧ 0 < base n ∧ base n * largest n = n ∧ largest (base n) ≤ largest n := by
  obtain ⟨hp,hd,h0⟩ := Nat.mem_primeFactors.mp (largest_mem hn)
  have he : base n * largest n = n := Nat.div_mul_cancel hd
  have hb : 0 < base n := by by_contra! h; simp [show base n = 0 by omega] at he; omega
  refine ⟨hp,hb,he,?_⟩
  apply Finset.sup_le
  intro p hp'
  apply Finset.le_sup (f := id)
  exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp',
    dvd_trans (Nat.dvd_of_mem_primeFactors hp') ⟨largest n, he.symm⟩, h0⟩

def primesFor (b x : ℕ) := (x/b).primesLE.filter fun p ↦ largest b ≤ p

lemma bucket_fiber {i x b : ℕ} (hb : 0 < b) (hi : cardFactors b = i) :
    ((bucket (i+1) x).filter fun n ↦ base n = b).card = (primesFor b x).card := by
  symm
  apply Finset.card_bij (fun p _ ↦ b*p)
  · intro p hp
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hp
    obtain ⟨h3,h4⟩ := Nat.mem_primesLE.mp h1
    have h5 := largest_mul hb.ne' h4 h2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hb h4.pos, ?_⟩, ?_⟩, ?_⟩
    · simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hb).mp h3
    · rw [cardFactors_mul hb.ne' h4.ne_zero, hi, cardFactors_apply_prime h4]
    · simp [base,h5,h4.pos]
  · intro p _ q _ he
    exact Nat.eq_of_mul_eq_mul_left hb he
  · intro n hn
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp hn
    obtain ⟨hpos,hl⟩ := Finset.mem_filter.mp hm
    obtain ⟨hp0,hle⟩ := Finset.mem_Icc.mp hpos
    have hne : 1 < n := by
      by_contra! h
      have hn1 : n = 1 := by omega
      simp [hn1] at hl
    obtain ⟨hp,_,hprod,hmax⟩ := split_largest hne
    rw [he] at hprod hmax
    refine ⟨largest n, Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨?_,hp⟩,hmax⟩, hprod⟩
    rw [Nat.le_div_iff_mul_le hb, mul_comm, hprod]
    exact hle

lemma bucket_partition (i x : ℕ) {X : ℕ} (hx : x ≤ X) :
    (bucket (i+1) x).card = ∑ b ∈ bucket i X, (primesFor b x).card := by
  have maps : Set.MapsTo base (bucket (i+1) x) (bucket i X) := by
    intro n hn
    obtain ⟨hpos,hl⟩ := Finset.mem_filter.mp hn
    obtain ⟨hp0,hle⟩ := Finset.mem_Icc.mp hpos
    have hne : 1 < n := by
      by_contra! h
      have hn1 : n = 1 := by omega
      simp [hn1] at hl
    obtain ⟨hp,hb,he,_⟩ := split_largest hne
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb,
      (Nat.div_le_self ..).trans (hle.trans hx)⟩, ?_⟩
    rw [← he, cardFactors_mul hb.ne' hp.ne_zero, cardFactors_apply_prime hp] at hl
    omega
  rw [Finset.card_eq_sum_card_fiberwise maps]
  apply Finset.sum_congr rfl
  intro b h
  obtain ⟨hpos,hi⟩ := Finset.mem_filter.mp h
  exact bucket_fiber (Finset.mem_Icc.mp hpos).1 hi

lemma filtered_pi (b x : ℕ) : (primesFor b x).card =
    (x/b).primeCounting - (largest b - 1).primeCounting := by
  unfold primesFor
  rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
  by_cases h : largest b - 1 ≤ x/b
  · have he : ((x/b).primesLE.filter fun p ↦ largest b ≤ p) =
        (x/b).primesLE \ (largest b - 1).primesLE := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, Finset.mem_sdiff]
      by_cases hp : p.Prime
      · simp only [hp, and_true]; have := hp.pos; omega
      · simp [hp]
    rw [he,Finset.card_sdiff_of_subset]
    intro p hp
    obtain ⟨h1,h2⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h1.trans h,h2⟩
  · have hh := Nat.monotone_primeCounting (le_of_not_ge h)
    rw [Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting,
      Nat.sub_eq_zero_of_le hh]
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    obtain ⟨hp1,hp2⟩ := Finset.mem_filter.mp hp
    have := (Nat.mem_primesLE.mp hp1).1
    omega

lemma quarter_bucket (hπ : ∀ n : ℕ, 21*n.primeCounting ≤ 10*(4*n).primeCounting)
    (i x : ℕ) : 21*(bucket (i+1) (x/4)).card ≤ 10*(bucket (i+1) x).card := by
  rw [bucket_partition i (x/4) (X := x) (Nat.div_le_self ..), bucket_partition i x le_rfl,
    Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b hb
  rw [filtered_pi, filtered_pi]
  have hn : 4*(x/4/b) ≤ x/b := by
    have hbpos := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    apply (Nat.le_div_iff_mul_le hbpos).mpr
    have he := Nat.div_mul_le_self (x/4) b
    have h4 := Nat.div_mul_le_self x 4
    nlinarith
  have h := hπ (x/4/b)
  have h' := Nat.monotone_primeCounting hn
  omega

noncomputable def weight (s : ℝ) : ℕ →* ℝ where
  toFun n := if Odd n then (5/2 : ℝ)^(cardFactors n) * (n:ℝ)^(-s) else 0
  map_one' := by simp
  map_mul' a b := by
    by_cases ha : Odd a <;> by_cases hb : Odd b
    · have ha' : a ≠ 0 := by rintro rfl; simp at ha
      have hb' : b ≠ 0 := by rintro rfl; simp at hb
      simp [ha, hb, cardFactors_mul ha' hb', pow_add,
        Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
      ring
    all_goals simp [Nat.odd_mul, ha, hb]

noncomputable def reciprocal (s : ℝ) : ℕ →* ℝ where
  toFun n := (n:ℝ)^(-s)
  map_one' := by simp
  map_mul' a b := by simp [Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]

lemma reciprocal_small {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    0 ≤ reciprocal s p ∧ reciprocal s p ≤ (p:ℝ)⁻¹ := by
  change 0 ≤ (p:ℝ)^(-s) ∧ _
  refine ⟨by positivity, ?_⟩
  change (p:ℝ)^(-s) ≤ _
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) (by linarith)

lemma reciprocal_norm {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    ‖reciprocal s p‖ < 1 := by
  obtain ⟨h1,h2⟩ := reciprocal_small hs hp
  rw [Real.norm_eq_abs, abs_of_nonneg h1]
  exact h2.trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))

lemma weight_nonneg (s : ℝ) (n : ℕ) : 0 ≤ weight s n := by
  change 0 ≤ if Odd n then (5/2:ℝ)^(cardFactors n)*(n:ℝ)^(-s) else 0
  split_ifs <;> positivity

lemma weight_prime {s : ℝ} {p : ℕ} (hp : p.Prime) :
    weight s p = if Odd p then 5/2 * reciprocal s p else 0 := by
  simp [weight, reciprocal, cardFactors_apply_prime hp]

lemma weight_small {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    ‖weight s p‖ < 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg ..), weight_prime hp]
  split_ifs with h
  · have h3 : (3:ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p by have := hp.two_le; obtain ⟨j,hj⟩ := h; omega)
    have h1 := (reciprocal_small hs hp).2
    have h2 : (p:ℝ)⁻¹ ≤ 1/3 := by rw [one_div]; exact inv_anti₀ (by norm_num) h3
    linarith
  · norm_num

lemma local_weight_bound {s : ℝ} (hs : 1 < s) {p : ℕ} (hp : p.Prime) :
    (1-weight s p)⁻¹ ≤ ((1-reciprocal s p)⁻¹)^16 := by
  let z := reciprocal s p
  have hz : 0 ≤ z := (reciprocal_small hs hp).1
  have hz1 : z < 1 := lt_of_le_of_lt (le_abs_self _) (reciprocal_norm hs hp)
  have hpos : 0 < 1-z := by linarith
  have hw := weight_small hs hp
  rw [Real.norm_eq_abs, abs_of_nonneg (weight_nonneg ..)] at hw
  change _ ≤ ((1-z)⁻¹)^16
  rw [inv_pow, inv_le_inv₀ (by linarith) (pow_pos hpos _)]
  rw [weight_prime hp]
  by_cases ho : Odd p
  · simp only [if_pos ho]
    change (1-z)^16 ≤ 1-5/2*z
    have h3 : (3:ℝ) ≤ p := by
      exact_mod_cast (show 3 ≤ p by have := hp.two_le; obtain ⟨j,hj⟩ := ho; omega)
    have hz3 : z ≤ 1/3 := (reciprocal_small hs hp).2.trans (by
      rw [one_div]; exact inv_anti₀ (by norm_num) h3)
    have hb := one_add_mul_le_pow (show -2 ≤ z by linarith) 16
    norm_num at hb
    have hh : (1-z)^16*(1+16*z) ≤ 1 := calc
      _ ≤ (1-z)^16*(1+z)^16 := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = ((1-z)*(1+z))^16 := (mul_pow ..).symm
      _ ≤ 1 := pow_le_one₀ (by positivity) (by nlinarith [sq_nonneg z])
    have hmul : 1 ≤ (1-5/2*z)*(1+16*z) := by nlinarith [mul_nonneg hz (show 0 ≤ 1/3-z by linarith)]
    exact le_of_mul_le_mul_right (hh.trans hmul) (by positivity : 0 < 1+16*z)
  · simp only [if_neg ho,sub_zero]
    exact pow_le_one₀ hpos.le (by linarith)

lemma reciprocal_sum {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, reciprocal s n ≤ 1 + 1/(s-1) := by
  have hneg : -s < -1 := by linarith
  have hsum : Summable (fun n : ℕ ↦ (n:ℝ)^(-s)) := Real.summable_nat_rpow.mpr hneg
  have htail := AntitoneOn.tsum_comp_add_le_integral (f := fun t : ℝ ↦ t^(-s)) 1
    (fun x hx y _ hxy ↦ Real.rpow_le_rpow_of_nonpos (by
      have hxx : 1 ≤ x := by simpa using hx
      linarith) hxy (by linarith))
    (integrableOn_Ioi_rpow_of_lt hneg (by norm_num)) (fun x hx ↦ by
      have : (0:ℝ) < x := lt_trans (by norm_num : (0:ℝ) < 1) (by simpa using hx : (1:ℝ) < x)
      positivity)
  rw [integral_Ioi_rpow_of_lt hneg (by norm_num)] at htail
  change ∑' n : ℕ, (n:ℝ)^(-s) ≤ _
  rw [← hsum.sum_add_tsum_nat_add 2]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, Nat.cast_one,
    Real.one_rpow, Real.zero_rpow (by linarith : -s ≠ 0), zero_add] 
  norm_num at htail
  have he : -1 / (-s + 1) = 1 / (s-1) := by field_simp [show -s+1 ≠ 0 by linarith, show s-1 ≠ 0 by linarith]; ring
  rw [he] at htail
  convert add_le_add_right htail 1 using 1; push_cast; ring_nf

def odds (k x : ℕ) := (bucket k x).filter Odd

lemma weight_sum {s : ℝ} (hs : 1 < s) (k x : ℕ) :
    ∑ n ∈ odds k x, weight s n ≤ (1+1/(s-1))^16 := by
  classical
  let P := Finset.range (x+1)
  let F := Nat.factoredNumbers P
  have hm : ∀ n ∈ odds k x, n ∈ F := by
    intro n hn
    obtain ⟨h1,_⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hn).1
    obtain ⟨hn1,hn2⟩ := Finset.mem_Icc.mp h1
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro p hp
    exact Finset.mem_range.mpr (by have := Nat.le_of_dvd hn1 (Nat.dvd_of_mem_primeFactors hp); omega)
  have hw := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := weight s) (weight_small hs) P).2
  have hr := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := reciprocal s) (reciprocal_norm hs) P).2
  let inc (n : ↥(odds k x)) : F := ⟨n, hm _ n.2⟩
  have inj : Function.Injective inc := fun _ _ h ↦ Subtype.ext (congrArg (fun t : F ↦ t.val) h)
  have h0 (p : ℕ) (hp : p.Prime) : 0 ≤ (1-reciprocal s p)⁻¹ := by
    apply inv_nonneg.mpr
    have h := reciprocal_norm hs hp
    have h' := le_abs_self (reciprocal s p)
    rw [Real.norm_eq_abs] at h
    linarith
  have hw0 (p : ℕ) (hp : p.Prime) : 0 ≤ (1-weight s p)⁻¹ := by
    apply inv_nonneg.mpr
    have h := weight_small hs hp
    have h' := le_abs_self (weight s p)
    rw [Real.norm_eq_abs] at h
    linarith
  calc
    _ = ∑' n : ↥(odds k x), weight s (inc n).val := by
      rw [tsum_fintype]
      exact (Finset.sum_attach (odds k x) (weight s)).symm
    _ ≤ ∑' n : F, weight s n.val := tsum_comp_le_tsum_of_inj hw.summable (fun _ ↦ weight_nonneg ..) inj
    _ = _ := hw.tsum_eq
    _ ≤ ∏ p ∈ P with p.Prime, ((1-reciprocal s p)⁻¹)^16 :=
      Finset.prod_le_prod (fun p hp ↦ hw0 _ (Finset.mem_filter.mp hp).2)
        (fun p hp ↦ local_weight_bound hs (Finset.mem_filter.mp hp).2)
    _ = (∑' n : F, reciprocal s n.val)^16 := by rw [Finset.prod_pow, hr.tsum_eq]
    _ ≤ _ := by
      have hsum : Summable (reciprocal s : ℕ → ℝ) := Real.summable_nat_rpow.mpr (by linarith)
      have hnn (n : ℕ) : 0 ≤ reciprocal s n := Real.rpow_nonneg (by positivity) _
      apply pow_le_pow_left₀ (tsum_nonneg (fun _ ↦ hnn _))
      exact (tsum_comp_le_tsum_of_inj hsum hnn (Subtype.coe_injective (p := fun n ↦ n ∈ F))).trans
        (reciprocal_sum hs)

lemma odd_count (k x d : ℕ) (hd : 0 < d) (hx : x ≤ 2^d) :
    (5/2:ℝ)^k*(odds k x).card ≤ 2*x*(1+(d:ℝ))^16 := by
  let s : ℝ := 1+(d:ℝ)⁻¹
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hs : 1 < s := by dsimp [s]; linarith [inv_pos.mpr hd']
  have h (n : ℕ) (hn : n ∈ odds k x) : (5/2:ℝ)^k ≤ 2*x*weight s n := by
    obtain ⟨hb,ho⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hb
    obtain ⟨hn1,hnx⟩ := Finset.mem_Icc.mp hI
    have hn' : 0 < (n:ℝ) := by exact_mod_cast hn1
    have hn2 : (n:ℝ)^((d:ℝ)⁻¹) ≤ 2 := by
      have h' := Real.rpow_le_rpow hn'.le (show (n:ℝ) ≤ (2:ℝ)^d by exact_mod_cast hnx.trans hx)
        (inv_nonneg.mpr hd'.le)
      rwa [← Real.rpow_natCast_mul (by norm_num), mul_inv_cancel₀ hd'.ne', Real.rpow_one] at h'
    have hpow : (n:ℝ)^s ≤ 2*x := by
      rw [show s = 1+(d:ℝ)⁻¹ from rfl, Real.rpow_add hn', Real.rpow_one]
      have := Nat.cast_le (α := ℝ).mpr hnx
      nlinarith [mul_le_mul_of_nonneg_left hn2 hn'.le]
    simp only [weight, MonoidHom.coe_mk, OneHom.coe_mk, if_pos ho, hk, Real.rpow_neg hn'.le]
    have hpos := Real.rpow_pos_of_pos hn' s
    calc
      _ = (n:ℝ)^s * ((5/2:ℝ)^k * ((n:ℝ)^s)⁻¹) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
  have hsum := Finset.sum_le_sum h
  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hsum
  rw [mul_comm ((5/2:ℝ)^k)]
  apply hsum.trans
  have hw := weight_sum hs k x
  have he : 1/(s-1) = d := by simp [s]
  rw [he] at hw
  exact mul_le_mul_of_nonneg_left hw (by positivity)

lemma bucket_minimum {k x n : ℕ} (hn : n ∈ bucket k x) : 2^k ≤ x := by
  obtain ⟨hm,h⟩ := Finset.mem_filter.mp hn
  obtain ⟨hpos,hx⟩ := Finset.mem_Icc.mp hm
  rw [← h, cardFactors_apply]
  have := n.primeFactorsList.pow_card_le_prod 2 (fun p hp ↦ (Nat.prime_of_mem_primeFactorsList hp).two_le)
  rw [Nat.prod_primeFactorsList (by omega)] at this
  exact this.trans hx

lemma bucket_split (k x : ℕ) : (bucket (k+1) x).card =
    (odds (k+1) x).card + (bucket k (x/2)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := bucket (k+1) x) Odd]
  congr 1
  symm
  apply Finset.card_bij (fun n _ ↦ 2*n)
  · intro n hn
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hn
    obtain ⟨hp,hl⟩ := Finset.mem_Icc.mp hI
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,
      by rw [cardFactors_mul (by decide) (by omega), cardFactors_apply_prime Nat.prime_two, hk]; omega⟩,
      by simp⟩
  · intro a _ b _ he
    omega
  · intro n hn
    obtain ⟨hb,ho⟩ := Finset.mem_filter.mp hn
    obtain ⟨hI,hk⟩ := Finset.mem_filter.mp hb
    obtain ⟨hp,hl⟩ := Finset.mem_Icc.mp hI
    obtain ⟨j,hj⟩ := Nat.not_odd_iff_even.mp ho
    have he : 2*j = n := by omega
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩,he⟩
    rw [← he, cardFactors_mul (by decide) (by omega), cardFactors_apply_prime Nat.prime_two] at hk
    omega

lemma count_lower {i x d : ℕ} (hx : 2^(i+3) ≤ x) (hd : x ≤ 2^d) :
    x ≤ 8*2^i*d*(bucket (i+1) x).card := by
  let y := x/2^i
  let l := Nat.log 2 y
  have hp : 0 < 2^i := pow_pos (by decide) _
  have hy : 2^3 ≤ y := (Nat.le_div_iff_mul_le hp).mpr (by simpa [pow_add, mul_comm] using hx)
  have hy0 : y ≠ 0 := by omega
  have hl : 3 ≤ l := (Nat.le_log_iff_pow_le (by decide) hy0).mpr hy
  have hpow : 2^l ≤ y := Nat.pow_log_le_self _ hy0
  have hld : l ≤ d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact hpow.trans ((Nat.div_le_self ..).trans hd)
  let b := 2^l/(2*l)
  have hπ := prime_count_lower l b hl (by
    dsimp [b]; simpa [mul_comm] using Nat.div_mul_le_self (2^l) (2*l))
  have hπ1 : 1 ≤ (2^l).primeCounting := by
    have h2 := Nat.monotone_primeCounting (show 2 ≤ 2^l by calc
      2 ≤ 2^3 := by decide
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hl)
    exact le_trans (by decide : 1 ≤ Nat.primeCounting 2) h2
  have he : 2^l ≤ 4*l*(2^l).primeCounting := by
    have := Nat.lt_mul_div_succ (2^l) (show 0 < 2*l by omega)
    change 2^l < 2*l*(b+1) at this
    nlinarith [Nat.mul_le_mul_left l hπ, Nat.mul_le_mul_left l hπ1]
  have hb : (2^l).primeCounting ≤ (bucket (i+1) x).card := by
    apply (prime_bucket i (2^l)).trans
    apply Finset.card_le_card
    apply Finset.filter_subset_filter
    apply Finset.Icc_subset_Icc_right
    simpa [mul_comm] using (Nat.le_div_iff_mul_le hp).mp hpow
  have hylt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) y
  change y < 2^(l+1) at hylt
  have hxlt : x < (2^l*2)*2^i := (Nat.div_lt_iff_lt_mul hp).mp (by simpa [pow_succ] using hylt)
  calc
    x ≤ 2^l*2*2^i := hxlt.le
    _ ≤ (4*l*(2^l).primeCounting)*2*2^i := by gcongr
    _ ≤ (4*d*(bucket (i+1) x).card)*2*2^i := by gcongr
    _ = _ := by ring

open Filter Topology

lemma small_error (A : ℕ) : ∃ N : ℕ, ∀ i : ℕ, i ≥ N →
    3200*(1+((A:ℝ)+i+2)^2)^17*(4/5:ℝ)^i ≤ 1 := by
  have lim := tendsto_pow_const_mul_const_pow_of_lt_one 34 (by norm_num : (0:ℝ) ≤ 4/5)
    (by norm_num : (4/5:ℝ)<1)
  have lim2 := lim.const_mul (3200*5^17)
  rw [mul_zero] at lim2
  have hh := lim2.eventually_le_const (by norm_num : (0:ℝ) < 1)
  obtain ⟨N,hN⟩ := eventually_atTop.mp hh
  refine ⟨max N (A+2), fun i hi ↦ ?_⟩
  have hbig : (A:ℝ)+2 ≤ i := by exact_mod_cast (show A+2 ≤ i by omega)
  have hi' : (1:ℝ) ≤ i := by exact_mod_cast (show 1 ≤ i by omega)
  have hsq : 1+((A:ℝ)+i+2)^2 ≤ 5*(i:ℝ)^2 := by
    nlinarith [sq_nonneg ((i:ℝ)-1), mul_nonneg (sub_nonneg.mpr hbig)
      (show 0 ≤ (A:ℝ)+3*i+2 by positivity)]
  calc
    _ ≤ 3200*(5*(i:ℝ)^2)^17*(4/5:ℝ)^i := by gcongr
    _ = (3200*5^17)*((i:ℝ)^34*(4/5)^i) := by ring
    _ ≤ 1 := hN i (by omega)

lemma numerical_coverage
    (hπ : ∀ n : ℕ, 21*n.primeCounting ≤ 10*(4*n).primeCounting) :
    ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  apply coverage_of_counts
  intro B
  let A := B+12
  refine ⟨threshold A, fun i j hij ↦ Nat.pow_le_pow_right (by decide) (by gcongr),
    ?_, threshold_growth (by dsimp [A]; omega), ?_⟩
  · dsimp [threshold,A]
    have : B < 2^B := Nat.lt_two_pow_self
    exact this.le.trans (Nat.pow_le_pow_right (by decide) (by nlinarith))
  obtain ⟨N,hN⟩ := small_error A
  refine ⟨N,fun i hi x hx ↦ ?_⟩
  by_cases h : (bucket (i+3) x).Nonempty
  · obtain ⟨m,hm⟩ := h
    let d := (A+(i+2))^2
    have hd : 0 < d := by dsimp [d]; positivity
    have low := count_lower (bucket_minimum hm) (d := d) hx (i := i)
    have e1 := odd_count (i+3) x d hd hx
    have e2 := odd_count (i+2) (x/2) d hd ((Nat.div_le_self ..).trans hx)
    let c := (bucket (i+1) x).card
    have hlow : (x:ℝ) ≤ 8*2^(i:ℕ)*(d:ℝ)*c := by exact_mod_cast low
    have hhalf : ((x/2:ℕ):ℝ) ≤ x := by exact_mod_cast Nat.div_le_self x 2
    have hpos : 0 < (5/2:ℝ)^i := by positivity
    have herr : (5/2:ℝ)^i * ((odds (i+3) x).card + ((odds (i+2) (x/2)).card:ℝ))
        ≤ 32*2^i*(1+(d:ℝ))^17*c := by
      rw [pow_add] at e1 e2
      norm_num at e1 e2
      nlinarith [mul_le_mul_of_nonneg_right hlow (show 0 ≤ (1+(d:ℝ))^16 by positivity),
        mul_le_mul_of_nonneg_right hhalf (show 0 ≤ (1+(d:ℝ))^16 by positivity),
        mul_nonneg hpos.le (Nat.cast_nonneg (odds (i+3) x).card),
        mul_nonneg hpos.le (Nat.cast_nonneg (odds (i+2) (x/2)).card),
        mul_nonneg (show (0:ℝ) ≤ 2^i*(1+(d:ℝ))^16 by positivity) (Nat.cast_nonneg c)]
    have hsmall : 3200*(1+(d:ℝ))^17*(4/5:ℝ)^i ≤ 1 := by
      simpa [d,add_assoc] using hN i hi
    have heq : (4/5:ℝ)^i*(5/2:ℝ)^i = 2^i := by rw [← mul_pow]; norm_num
    have herr' : 100*((odds (i+3) x).card+(odds (i+2) (x/2)).card) ≤ c := by
      exact_mod_cast (show 100*(((odds (i+3) x).card:ℝ)+(odds (i+2) (x/2)).card) ≤ c by
        apply le_of_mul_le_mul_left (a := (5/2:ℝ)^i) _ hpos
        calc
          _ ≤ 100*(32*2^i*(1+(d:ℝ))^17*c) := by linarith
          _ = (5/2:ℝ)^i*((3200*(1+(d:ℝ))^17*(4/5:ℝ)^i)*c) := by rw [← heq]; ring
          _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg c)) hpos.le)
    have hq := quarter_bucket hπ i x
    have hs1 := bucket_split (i+2) x
    have hs2 := bucket_split (i+1) (x/2)
    rw [Nat.div_div_eq_div_mul] at hs2
    change (bucket (i+2) (x/2)).card = _ + (bucket (i+1) (x/4)).card at hs2
    change (bucket (i+3) x).card = (odds (i+3) x).card + (bucket (i+2) (x/2)).card at hs1
    change (bucket (i+2) (x/2)).card = (odds (i+2) (x/2)).card + _ at hs2
    dsimp [c] at herr'
    omega
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

open Finset

lemma log_factorial_sum (X n : ℕ) (hn : n ≤ X) :
    Real.log n.factorial = ∑ d ∈ Icc 1 X, (n/d:ℕ)*vonMangoldt d := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
      ih (by omega)]
    have hl : Real.log (n+1 : ℕ) =
        ∑ d ∈ Icc 1 X, if d ∣ n+1 then vonMangoldt d else 0 := by
      rw [← Finset.sum_filter, ← vonMangoldt_sum]
      congr 1
      ext d
      simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨hd,_⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), (Nat.le_of_dvd (by omega) hd).trans hn⟩,hd⟩
      · exact fun h ↦ ⟨h.2, by omega⟩
    rw [hl, ← sum_add_distrib]
    apply sum_congr rfl
    intro d _
    rw [Nat.succ_div]
    split_ifs <;> push_cast <;> ring

noncomputable def factorialRatio (m : ℕ) :=
  Real.log (30*m).factorial + Real.log m.factorial - Real.log (15*m).factorial -
    Real.log (10*m).factorial - Real.log (6*m).factorial

def coefficient (t : ℕ) : ℤ := (t:ℤ) + (t/30:ℕ) - (t/2:ℕ) - (t/3:ℕ) - (t/5:ℕ)

lemma coeff_bounds (t : ℕ) : 0 ≤ coefficient t ∧ coefficient t ≤ 1 := by
  have h (j : Fin 30) : 0 ≤ coefficient j ∧ coefficient j ≤ 1 := by decide +revert
  have ht := h ⟨t%30,Nat.mod_lt _ (by decide)⟩
  dsimp [coefficient] at *
  omega

lemma ratio_sum (m : ℕ) : factorialRatio m =
    ∑ d ∈ Icc 1 (30*m), (coefficient (30*m/d):ℝ)*vonMangoldt d := by
  unfold factorialRatio
  repeat rw [log_factorial_sum (30*m) _ (by omega)]
  rw [← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have divc (c a : ℕ) (hc : 0 < c) (ha : 30*m = c*a) :
      30*m/d/c = a/d := by
    rw [ha,Nat.div_div_eq_div_mul,mul_comm d c,Nat.mul_div_mul_left _ _ hc]
  simp only [coefficient, Int.cast_sub, Int.cast_add, Int.cast_natCast]
  rw [divc 30 m (by decide) rfl,divc 2 (15*m) (by decide) (by ring),
    divc 3 (10*m) (by decide) (by ring),divc 5 (6*m) (by decide) (by ring)]
  ring

lemma ratio_le_psi (m : ℕ) : factorialRatio m ≤ Chebyshev.psi (30*m : ℕ) := by
  rw [ratio_sum, Chebyshev.psi]
  simp only [Nat.floor_natCast, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  apply sum_le_sum
  intro d _
  exact mul_le_of_le_one_left vonMangoldt_nonneg (by exact_mod_cast (coeff_bounds _).2)

lemma theta_le_ratio (m : ℕ) :
    Chebyshev.theta (30*m : ℕ) ≤ factorialRatio m + Chebyshev.theta (5*m : ℕ) := by
  rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE_log,
    ratio_sum]
  have hsub : (5*m).primesLE ⊆ (30*m).primesLE := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega,hp⟩
  rw [← sum_sdiff hsub]
  apply add_le_add_left
  calc
    _ = ∑ p ∈ (30*m).primesLE \ (5*m).primesLE,
        (coefficient (30*m/p):ℝ)*vonMangoldt p := by
      apply sum_congr rfl
      intro p hp
      obtain ⟨hp1,hp2⟩ := mem_sdiff.mp hp
      obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp1
      have hl : 5*m < p := by
        by_contra! h
        exact hp2 (Nat.mem_primesLE.mpr ⟨h,hpr⟩)
      have hlo : 1 ≤ 30*m/p := Nat.one_le_div_iff hpr.pos |>.mpr hle
      have hhi : 30*m/p < 6 := (Nat.div_lt_iff_lt_mul hpr.pos).mpr (by omega)
      have he : coefficient (30*m/p) = 1 := by unfold coefficient; omega
      rw [he, vonMangoldt_apply_prime hpr]
      simp
    _ ≤ _ := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp (mem_sdiff.mp hp).1
        exact mem_Icc.mpr ⟨hpr.one_le,hle⟩
      · intro d _ _
        exact mul_nonneg (by exact_mod_cast (coeff_bounds _).1) vonMangoldt_nonneg

noncomputable def logMain (t : ℝ) := t*Real.log t - t + Real.log t/2

lemma factorial_bounds {n : ℕ} (hn : 0 < n) :
    logMain n ≤ Real.log n.factorial ∧ Real.log n.factorial ≤ logMain n + 2 := by
  have low := Stirling.le_log_factorial_stirling hn.ne'
  have hpi : 0 ≤ Real.log (2*Real.pi) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  have hi := Stirling.log_stirlingSeq'_antitone (Nat.zero_le j)
  change Real.log (Stirling.stirlingSeq (j+1)) ≤ Real.log (Stirling.stirlingSeq 1) at hi
  rw [Stirling.log_stirlingSeq_formula, Stirling.stirlingSeq_one] at hi
  simp only [Real.log_div (by positivity : Real.exp 1 ≠ 0) (by positivity : Real.sqrt 2 ≠ 0),
    Real.log_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by positivity : ((j+1:ℕ):ℝ) ≠ 0),
    Real.log_div (by positivity : ((j+1:ℕ):ℝ) ≠ 0) (by positivity : Real.exp 1 ≠ 0), Real.log_exp] at hi
  dsimp [logMain]
  constructor <;> linarith

set_option maxHeartbeats 3000000 in
lemma ratio_bounds {m : ℕ} (hm : 0 < m) :
    27.4*m-13 ≤ factorialRatio m ∧ factorialRatio m ≤ 28*m+10 := by
  have hf (k : ℕ) (hk : 0 < k) := factorial_bounds (Nat.mul_pos hk hm)
  have h30 := hf 30 (by decide)
  have h15 := hf 15 (by decide)
  have h10 := hf 10 (by decide)
  have h6 := hf 6 (by decide)
  have h1 := factorial_bounds hm
  unfold logMain at h30 h15 h10 h6 h1
  push_cast at h30 h15 h10 h6
  rw [Real.log_mul (by norm_num) (by positivity)] at h30 h15 h10 h6
  have l30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  have l15 : Real.log 15 = Real.log 3 + Real.log 5 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have l10 : Real.log 10 = Real.log 2 + Real.log 5 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have l6 : Real.log 6 = Real.log 2 + Real.log 3 := by rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  rw [l30] at h30
  rw [l15] at h15
  rw [l10] at h10
  rw [l6] at h6
  have coeff : 27.6 ≤ 14*Real.log 2 + 9*Real.log 3 + 5*Real.log 5 ∧
      14*Real.log 2 + 9*Real.log 3 + 5*Real.log 5 ≤ 28 := by
    constructor <;> linarith [Real.log_two_gt_d9, Real.log_two_lt_d9,
      Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]
  have hlog := Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)/10)
  rw [Real.log_div (by positivity) (by norm_num),l10] at hlog
  have hln := Real.log_nonneg (show (1:ℝ) ≤ m by exact_mod_cast hm)
  unfold factorialRatio
  constructor <;> nlinarith [mul_le_mul_of_nonneg_right coeff.1 (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right coeff.2 (Nat.cast_nonneg m), Real.log_two_gt_d9, Real.log_two_lt_d9,
    Real.log_three_gt_d9, Real.log_three_lt_d9, Real.log_five_gt_d9, Real.log_five_lt_d9]

lemma large_psi {n : ℕ} (hn : 4096 ≤ n) : 0.9*n ≤ Chebyshev.psi n := by
  let m := n/30
  have hm : 0 < m := by dsimp [m]; omega
  have h1 := (ratio_bounds hm).1
  have h2 := ratio_le_psi m
  have h3 := Chebyshev.psi_mono (show ((30*m:ℕ):ℝ) ≤ n by
    exact_mod_cast (show 30*m ≤ n by dsimp [m]; omega))
  have h4 : (n:ℝ) ≤ 30*m+29 := by exact_mod_cast (show n ≤ 30*m+29 by dsimp [m]; omega)
  have h5 : (136:ℝ) ≤ m := by exact_mod_cast (show 136 ≤ m by dsimp [m]; omega)
  linarith

lemma large_theta {n : ℕ} (hn : 4096 ≤ n) : Chebyshev.theta n ≤ 1.18*n := by
  let m := (n+29)/30
  have hm : 0 < m := by dsimp [m]; omega
  have h1 := (ratio_bounds hm).2
  have h2 := theta_le_ratio m
  have h3 := Chebyshev.theta_mono (show (n:ℝ) ≤ (30*m:ℕ) by
    exact_mod_cast (show n ≤ 30*m by dsimp [m]; omega))
  have h4 := Chebyshev.theta_le_log4_mul_x (show 0 ≤ ((5*m:ℕ):ℝ) by positivity)
  have hl4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have h5 : (30:ℝ)*m ≤ n+29 := by exact_mod_cast (show 30*m ≤ n+29 by dsimp [m]; omega)
  have h6 : (4096:ℝ) ≤ n := by exact_mod_cast hn
  push_cast at h2 h3 h4
  nlinarith [mul_le_mul_of_nonneg_right hl4 (show 0 ≤ 5*(m:ℝ) by positivity)]

open MeasureTheory

lemma theta_integral {x : ℝ} (hx : 64 ≤ x) :
    ∫ t in (64:ℝ)..x, Chebyshev.theta t/(t*Real.log t^2) ≤ 2.8*x/(Real.log x)^2 := by
  have log64 : 4 < Real.log 64 := by
    rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]
    norm_num1 at *
    linarith [Real.log_two_gt_d9]
  have log4 : Real.log 4 ≤ 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
    linarith [Real.log_two_lt_d9]
  have hdiff (t : ℝ) (ht : 64 ≤ t) :
      HasDerivAt (fun z : ℝ ↦ 2.8*z/(Real.log z)^2)
        (2.8*(Real.log t-2)/(Real.log t)^3) t := by
    have ht0 : t ≠ 0 := by linarith
    have hl0 : Real.log t ≠ 0 := (Real.log_pos (by linarith)).ne'
    apply (((hasDerivAt_id t).const_mul (2.8:ℝ)).div
      ((Real.hasDerivAt_log ht0).pow 2) (pow_ne_zero _ hl0)).congr_deriv
    simp only [id_eq, mul_one, Pi.pow_apply]
    field_simp
    ring
  have hint := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le
    (φ := fun t ↦ Chebyshev.theta t/(t*Real.log t^2)) hx
    (fun t ht ↦ (hdiff t ht.1).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hdiff t ht.1.le).hasDerivWithinAt)
    ((Chebyshev.integrableOn_theta_div_id_mul_log_sq x).mono_set
      (Set.Icc_subset_Icc_left (by norm_num : (2:ℝ) ≤ 64)))
    (by
      intro t ht
      have ht0 : 0 < t := by linarith [ht.1]
      have hl := Real.log_le_log (by norm_num : (0:ℝ)<64) ht.1.le
      have hlt : 0 < Real.log t := by linarith
      have h := (Chebyshev.theta_le_log4_mul_x ht0.le).trans
        (mul_le_mul_of_nonneg_right log4 ht0.le)
      calc
        _ ≤ (1.4*t)/(t*Real.log t^2) := by gcongr
        _ = 1.4/(Real.log t)^2 := by field_simp
        _ ≤ _ := by
          apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
          nlinarith [mul_nonneg (sq_nonneg (Real.log t)) (show 0 ≤ Real.log t-4 by linarith)])
  exact hint.trans (sub_le_self _ (by positivity))

lemma pi_upper_large {n : ℕ} (hn : 32768 ≤ n) :
    (n.primeCounting : ℝ)*Real.log n ≤ 1.5*n := by
  have hn' : (32768:ℝ) ≤ n := by exact_mod_cast hn
  have L : 10 ≤ Real.log n := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<32768) hn'
    rw [show (32768:ℝ) = 2^15 by norm_num, Real.log_pow] at hl
    norm_num1 at *
    linarith [Real.log_two_gt_d9]
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/32768 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), show (32768:ℝ) = 2^15 by norm_num, Real.log_pow] at hlog
  have hconst : 64*Real.log n ≤ 0.023*n := by linarith [Real.log_two_lt_d9]
  have hh := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := (n:ℝ)) (by linarith)
  have hsmall := Chebyshev.primeCounting_eq_theta_div_log_add_integral (x := 64) (by norm_num)
  rw [Nat.floor_natCast] at hh
  norm_num only [Nat.floor_ofNat] at hsmall
  have pint (a b : ℝ) (hab : a ≤ b) (ha : 2 ≤ a) : IntervalIntegrable
      (fun t ↦ Chebyshev.theta t/(t*Real.log t^2)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact (Chebyshev.integrableOn_theta_div_id_mul_log_sq b).mono_set
      (fun t ht ↦ ⟨ha.trans ht.1.le, ht.2⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals (pint 2 64 (by norm_num) le_rfl)
    (pint 64 n (by linarith) (by norm_num))] at hh
  have hπ64 : Nat.primeCounting 64 ≤ 64 := by decide
  have h64 : (Nat.primeCounting 64:ℝ) ≤ 64 := by exact_mod_cast hπ64
  have hi := theta_integral (x := (n:ℝ)) (by linarith)
  have hθ := large_theta (show 4096 ≤ n by omega)
  have hθ64 : 0 ≤ Chebyshev.theta 64 / Real.log 64 :=
    div_nonneg (Chebyshev.theta_nonneg _) (Real.log_nonneg (by norm_num))
  have hL : 0 < Real.log n := by linarith
  have hh' : (n.primeCounting:ℝ) ≤ (1.18*n)/Real.log n + 64 + (2.8*n)/(Real.log n)^2 := by
    have := div_le_div_of_nonneg_right hθ hL.le
    linarith
  have hh'' := mul_le_mul_of_nonneg_right hh' hL.le
  have hterm : (2.8*n)/Real.log n ≤ 0.28*n := by
    rw [div_le_iff₀ hL]
    nlinarith [mul_le_mul_of_nonneg_right L (Nat.cast_nonneg n)]
  field_simp [hL.ne'] at hh''
  nlinarith [mul_le_mul_of_nonneg_right hconst hL.le,
    (div_le_iff₀ hL).mp hterm, mul_pos hL (show 0 < Real.log n by linarith)]

lemma prime_large {n : ℕ} (hn : 32768 ≤ n) :
    21*n.primeCounting ≤ 10*(4*n).primeCounting := by
  have hn' : (32768:ℝ) ≤ n := by exact_mod_cast hn
  have L : 10 ≤ Real.log n := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ)<32768) hn'
    rw [show (32768:ℝ) = 2^15 by norm_num, Real.log_pow] at hl
    norm_num1 at *
    linarith [Real.log_two_gt_d9]
  have hlow := (large_psi (show 4096 ≤ 4*n by omega)).trans (Chebyshev.psi_le_primeCounting_mul_log (4*n))
  push_cast at hlow
  rw [Real.log_mul (by norm_num) (by positivity), show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hlow
  have hUp := pi_upper_large hn
  have log4 : 2*Real.log 2 + Real.log n ≤ 1.14*Real.log n := by linarith [Real.log_two_lt_d9]
  have hlow' := mul_le_mul_of_nonneg_left log4 (Nat.cast_nonneg (4*n).primeCounting)
  apply (Nat.cast_le (α := ℝ)).mp
  push_cast
  apply le_of_mul_le_mul_right (a := Real.log n) _ (by linarith)
  nlinarith

def trial (n d : ℕ) : ℕ → Bool
  | 0 => true
  | f+1 => if n < d*d then true else if n%d = 0 then false else trial n (d+1) f

lemma trial_spec (n d f : ℕ) : trial n d f = true ↔
    ∀ q, d ≤ q → q < d+f → q*q ≤ n → ¬q ∣ n := by
  induction f generalizing d with
  | zero => simp [trial]; omega
  | succ f ih =>
    rw [trial]
    split_ifs with hs hd
    · simp only [true_iff]
      intro q hq _ hqn
      nlinarith [Nat.mul_self_le_mul_self hq]
    · simp only [false_iff, not_forall]
      push Not
      exact ⟨d, le_rfl, by omega, by omega, Nat.dvd_of_mod_eq_zero hd⟩
    · rw [ih]
      constructor
      · intro h q hq hf hsq
        rcases Nat.eq_or_lt_of_le hq with rfl | hq
        · exact fun hdiv ↦ hd (Nat.mod_eq_zero_of_dvd hdiv)
        · exact h q (by omega) (by omega) hsq
      · intro h q hq hf hsq
        exact h q (by omega) (by omega) hsq

def primeTest (n : ℕ) := decide (2 ≤ n) && trial n 2 363

lemma prime_test_spec {n : ℕ} (hn : n ≤ 131072) : primeTest n = true ↔ n.Prime := by
  rw [primeTest, Bool.and_eq_true, decide_eq_true_eq, trial_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨h1,h2⟩
    refine ⟨h1,fun q hq hs ↦ h2 q hq ?_ (Nat.le_sqrt.mp hs)⟩
    by_contra! h
    have hh := Nat.mul_self_le_mul_self h
    have := Nat.le_sqrt.mp hs
    omega
  · rintro ⟨h1,h2⟩
    exact ⟨h1,fun q hq _ hs ↦ h2 q hq (Nat.le_sqrt.mpr hs)⟩

def sift (ps : List ℕ) (x : ℕ) := (Finset.Icc 1 x).filter fun n ↦ ∀ p ∈ ps, ¬p ∣ n

def phi (ps : List ℕ) (x : ℕ) : ℕ := match ps with
  | [] => x
  | p::tl => if x ≤ 1 then x else phi tl x - phi tl (x/p)

lemma phi_correct (ps : List ℕ) (hn : ps.Nodup) (hp : ∀ p ∈ ps, p.Prime) (x : ℕ) :
    phi ps x = (sift ps x).card := by
  induction ps generalizing x with
  | nil => simp [sift,phi]
  | cons p ps ih =>
    obtain ⟨hnot,hns⟩ := List.nodup_cons.mp hn
    have hpp := hp p (by simp)
    have hps : ∀ q ∈ ps, q.Prime := fun q h ↦ hp q (List.mem_cons_of_mem _ h)
    by_cases hx : x ≤ 1
    · interval_cases x
      · simp [phi,sift]
      · have he : sift (p::ps) 1 = {1} := by
          ext n
          simp only [sift,Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h,h'⟩,_⟩; omega
          · rintro rfl
            exact ⟨⟨le_rfl,le_rfl⟩,fun q hq hd ↦ (hp q hq).ne_one (Nat.dvd_one.mp hd)⟩
        simp [phi,he]
    have he : sift (p::ps) x = (sift ps x).filter fun n ↦ ¬p ∣ n := by
      ext n
      simp only [sift, Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
      tauto
    have hd : ((sift ps x).filter fun n ↦ p ∣ n).card = (sift ps (x/p)).card := by
      symm
      apply Finset.card_bij (fun m _ ↦ p*m)
      · intro m hm
        obtain ⟨hI,hq⟩ := Finset.mem_filter.mp hm
        obtain ⟨hm0,hmx⟩ := Finset.mem_Icc.mp hI
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨Nat.mul_pos hpp.pos hm0, by simpa [mul_comm] using (Nat.le_div_iff_mul_le hpp.pos).mp hmx⟩,?_⟩,
          dvd_mul_right ..⟩
        intro q hmem hdiv
        rcases (hps q hmem).dvd_mul.mp hdiv with h | h
        · rcases (Nat.dvd_prime hpp).mp h with h1 | h1
          · exact (hps q hmem).ne_one h1
          · exact hnot (h1 ▸ hmem)
        · exact hq q hmem h
      · intro a _ b _ h
        exact Nat.eq_of_mul_eq_mul_left hpp.pos h
      · intro n hh
        obtain ⟨hm,⟨m,rfl⟩⟩ := Finset.mem_filter.mp hh
        obtain ⟨hI,hq⟩ := Finset.mem_filter.mp hm
        obtain ⟨hpos,hle⟩ := Finset.mem_Icc.mp hI
        exact ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by
          by_contra! hm
          have hm0 : m = 0 := by omega
          simp [hm0] at hpos,
          (Nat.le_div_iff_mul_le hpp.pos).mpr (by simpa [mul_comm] using hle)⟩,
          fun q hmem hdiv ↦ hq q hmem (dvd_mul_of_dvd_right hdiv _)⟩,rfl⟩
    rw [phi,if_neg hx,ih hns hps,ih hns hps,he]
    have heq := Finset.card_filter_add_card_filter_not (s := sift ps x) (fun n ↦ p ∣ n)
    omega

def trialPrimes : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281]

lemma trialPrimes_mem (p : ℕ) : p ∈ trialPrimes ↔ p ≤ 281 ∧ p.Prime := by
  have he : trialPrimes = (List.range 282).filter primeTest := by decide
  rw [he,List.mem_filter,List.mem_range]
  by_cases h : p ≤ 281
  · rw [prime_test_spec (by omega)]
    simp [h,show p < 282 by omega]
  · simp [h,show ¬ p < 282 by omega]

lemma sieve_count {n : ℕ} (hn0 : 1 ≤ n) (hn : n ≤ 77908) :
    n.primeCounting = phi trialPrimes n + (trialPrimes.filter fun p ↦ decide (p ≤ n)).length - 1 := by
  have hnod : trialPrimes.Nodup := by decide
  rw [phi_correct _ hnod (fun p hp ↦ ((trialPrimes_mem p).mp hp).2)]
  have hset : sift trialPrimes n = insert 1 (n.primesLE \ (min n 281).primesLE) := by
    ext q
    simp only [sift, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_sdiff,
      Nat.mem_primesLE,le_min_iff]
    constructor
    · rintro ⟨⟨hq0,hq⟩,hfree⟩
      by_cases h1 : q = 1
      · exact Or.inl h1
      have hprime : q.Prime := by
        apply Nat.prime_def_le_sqrt.mpr
        refine ⟨by omega,fun d hd hsq hdiv ↦ ?_⟩
        obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd (by omega : d ≠ 1)
        have hple := Nat.le_of_dvd (by omega) hpd
        have hdsmall : d ≤ 281 := by
          by_contra! hh
          have := Nat.mul_self_le_mul_self hh
          have := Nat.le_sqrt.mp hsq
          omega
        exact hfree p ((trialPrimes_mem p).mpr ⟨hple.trans hdsmall,hp⟩) (hpd.trans hdiv)
      exact Or.inr ⟨⟨hq,hprime⟩,fun hh ↦ hfree q ((trialPrimes_mem q).mpr ⟨hh.1.2,hprime⟩) dvd_rfl⟩
    · rintro (rfl | ⟨⟨h1,hprime⟩,h2⟩)
      · exact ⟨⟨le_rfl,hn0⟩,fun p h hd ↦ ((trialPrimes_mem p).mp h).2.ne_one (Nat.dvd_one.mp hd)⟩
      · refine ⟨⟨hprime.pos,h1⟩,fun p hh hd ↦ ?_⟩
        obtain ⟨hle,hp⟩ := (trialPrimes_mem p).mp hh
        rcases (Nat.dvd_prime hprime).mp hd with h | rfl
        · exact hp.ne_one h
        · exact h2 ⟨⟨h1,hle⟩,hprime⟩
  have htab : (trialPrimes.filter fun p ↦ decide (p ≤ n)).toFinset = (min n 281).primesLE := by
    ext p
    simp [trialPrimes_mem, Nat.mem_primesLE, and_comm, and_left_comm]
  have hlen := List.toFinset_card_of_nodup (hnod.filter (fun p ↦ decide (p ≤ n)))
  rw [htab,Nat.primesLE_card_eq_primeCounting] at hlen
  have hsub : (min n 281).primesLE ⊆ n.primesLE := by
    intro p hp
    obtain ⟨hle,hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans (min_le_left ..),hp⟩
  rw [hset, Finset.card_insert_of_notMem (by simp [Nat.mem_primesLE]), Finset.card_sdiff_of_subset hsub,
    Nat.primesLE_card_eq_primeCounting,Nat.primesLE_card_eq_primeCounting]
  have := Nat.monotone_primeCounting (min_le_left n 281)
  omega

lemma prime_interval {a b n v w : ℕ} (ha : (4*a).primeCounting = v)
    (hb : b.primeCounting = w) (hvw : 21*w ≤ 10*v) (hl : a ≤ n) (hu : n ≤ b) :
    21*n.primeCounting ≤ 10*(4*n).primeCounting := by
  have h1 := Nat.monotone_primeCounting hu
  have h2 := Nat.monotone_primeCounting (Nat.mul_le_mul_left 4 hl)
  omega

lemma pi0 : Nat.primeCounting 0 = 0 := rfl
set_option maxHeartbeats 4000000 in
lemma pi1 : Nat.primeCounting 1 = 0 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi2 : Nat.primeCounting 2 = 1 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi4 : Nat.primeCounting 4 = 2 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi6 : Nat.primeCounting 6 = 3 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi8 : Nat.primeCounting 8 = 4 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi10 : Nat.primeCounting 10 = 4 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi12 : Nat.primeCounting 12 = 5 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi16 : Nat.primeCounting 16 = 6 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi20 : Nat.primeCounting 20 = 8 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi28 : Nat.primeCounting 28 = 9 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi44 : Nat.primeCounting 44 = 14 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi46 : Nat.primeCounting 46 = 14 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi68 : Nat.primeCounting 68 = 19 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi72 : Nat.primeCounting 72 = 20 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi112 : Nat.primeCounting 112 = 29 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi116 : Nat.primeCounting 116 = 30 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi180 : Nat.primeCounting 180 = 41 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi188 : Nat.primeCounting 188 = 42 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi282 : Nat.primeCounting 282 = 60 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi292 : Nat.primeCounting 292 = 61 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi452 : Nat.primeCounting 452 = 87 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi466 : Nat.primeCounting 466 = 90 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi724 : Nat.primeCounting 724 = 128 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi768 : Nat.primeCounting 768 = 135 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi1132 : Nat.primeCounting 1132 = 189 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi1290 : Nat.primeCounting 1290 = 209 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi1868 : Nat.primeCounting 1868 = 285 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi2202 : Nat.primeCounting 2202 = 327 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi3076 : Nat.primeCounting 3076 = 439 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi3760 : Nat.primeCounting 3760 = 522 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi5164 : Nat.primeCounting 5164 = 687 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi6448 : Nat.primeCounting 6448 = 836 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi8812 : Nat.primeCounting 8812 = 1097 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi11160 : Nat.primeCounting 11160 = 1351 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi15044 : Nat.primeCounting 15044 = 1757 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi19476 : Nat.primeCounting 19476 = 2209 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi25796 : Nat.primeCounting 25796 = 2839 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi32768 : Nat.primeCounting 32768 = 3512 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi44644 : Nat.primeCounting 44644 = 4640 :=
  (sieve_count (by decide) (by decide)).trans (by decide)
set_option maxHeartbeats 4000000 in
lemma pi77908 : Nat.primeCounting 77908 = 7655 :=
  (sieve_count (by decide) (by decide)).trans (by decide)

lemma prime_four (n : ℕ) : 21*n.primeCounting ≤ 10*(4*n).primeCounting := by
  by_cases h1 : n ≤ 1
  · exact prime_interval (a := 0) pi0 pi1 (by decide) (by omega) h1
  by_cases h2 : n ≤ 2
  · exact prime_interval (a := 2) pi8 pi2 (by decide) (by omega) h2
  by_cases h4 : n ≤ 4
  · exact prime_interval (a := 3) pi12 pi4 (by decide) (by omega) h4
  by_cases h6 : n ≤ 6
  · exact prime_interval (a := 5) pi20 pi6 (by decide) (by omega) h6
  by_cases h10 : n ≤ 10
  · exact prime_interval (a := 7) pi28 pi10 (by decide) (by omega) h10
  by_cases h16 : n ≤ 16
  · exact prime_interval (a := 11) pi44 pi16 (by decide) (by omega) h16
  by_cases h28 : n ≤ 28
  · exact prime_interval (a := 17) pi68 pi28 (by decide) (by omega) h28
  by_cases h46 : n ≤ 46
  · exact prime_interval (a := 29) pi116 pi46 (by decide) (by omega) h46
  by_cases h72 : n ≤ 72
  · exact prime_interval (a := 47) pi188 pi72 (by decide) (by omega) h72
  by_cases h112 : n ≤ 112
  · exact prime_interval (a := 73) pi292 pi112 (by decide) (by omega) h112
  by_cases h180 : n ≤ 180
  · exact prime_interval (a := 113) pi452 pi180 (by decide) (by omega) h180
  by_cases h282 : n ≤ 282
  · exact prime_interval (a := 181) pi724 pi282 (by decide) (by omega) h282
  by_cases h466 : n ≤ 466
  · exact prime_interval (a := 283) pi1132 pi466 (by decide) (by omega) h466
  by_cases h768 : n ≤ 768
  · exact prime_interval (a := 467) pi1868 pi768 (by decide) (by omega) h768
  by_cases h1290 : n ≤ 1290
  · exact prime_interval (a := 769) pi3076 pi1290 (by decide) (by omega) h1290
  by_cases h2202 : n ≤ 2202
  · exact prime_interval (a := 1291) pi5164 pi2202 (by decide) (by omega) h2202
  by_cases h3760 : n ≤ 3760
  · exact prime_interval (a := 2203) pi8812 pi3760 (by decide) (by omega) h3760
  by_cases h6448 : n ≤ 6448
  · exact prime_interval (a := 3761) pi15044 pi6448 (by decide) (by omega) h6448
  by_cases h11160 : n ≤ 11160
  · exact prime_interval (a := 6449) pi25796 pi11160 (by decide) (by omega) h11160
  by_cases h19476 : n ≤ 19476
  · exact prime_interval (a := 11161) pi44644 pi19476 (by decide) (by omega) h19476
  by_cases h32768 : n ≤ 32768
  · exact prime_interval (a := 19477) pi77908 pi32768 (by decide) (by omega) h32768
  exact prime_large (by omega)

end OMAproof

theorem OMA.solution : type_of% @OMA.S_oeis_a382374.main := by
  exact OMAproof.numerical_coverage OMAproof.prime_four
