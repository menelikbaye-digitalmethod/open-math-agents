import OMAReductions.R_oeis_a367711_R1_H2_R2

-- Credit: @i-qedaudit

/-!
# Prime factors and the position of a term in OEIS A367711

A finite count of the earlier nonmultiples of each prime propagates through
the greedy rule. If the next term is selected through the prime q and
equals q*k, all k multiples q, 2q, ..., kq have appeared. They are
disjoint from the counted nonmultiples of q. Adding these two counts
bounds q+k, and hence the sum of the prime factors of the new term.

The ten-term initial certificate and the induction below use the original
one-based OEIS sequence. Earlier work on its permutation property and
the necessary neighbors of a prime fixed point is recorded by
@fundedkaizen in project PR 172144 and @ECqwq in the first reduction
of the fixed-point question.
-/
namespace A367711Position
open OMA.S_oeis_a367711

private theorem sum_of_prime (p : ℕ) (hp : p.Prime) : sopfr p = p := by
  simp [sopfr, Nat.primeFactorsList_prime hp]

private theorem sum_of_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    sopfr (a * b) = sopfr a + sopfr b := by
  rw [sopfr, (Nat.perm_primeFactorsList_mul ha hb).sum_eq, List.sum_append]
  rfl

private theorem sum_le_product (xs : List ℕ) (large : ∀ q ∈ xs, 2 ≤ q) :
    xs.sum ≤ xs.prod := by
  induction xs with
  | nil => decide
  | cons p t ih =>
    have hp := large p (by simp)
    have ht (q) (hq : q ∈ t) := large q (by simp [hq])
    have h := ih ht
    cases t with
    | nil => simp
    | cons q t =>
      have hq := ht q (by simp)
      have hsum : 2 ≤ (q :: t).sum := by simp only [List.sum_cons]; omega
      change p + (q :: t).sum ≤ p * (q :: t).prod
      exact (Nat.add_le_mul hp hsum).trans (Nat.mul_le_mul_left p h)

private theorem sum_le (k : ℕ) (hk : k ≠ 0) : sopfr k ≤ k := by
  simpa only [sopfr, Nat.prod_primeFactorsList hk] using
    sum_le_product k.primeFactorsList (fun _ h => (Nat.prime_of_mem_primeFactorsList h).two_le)

private theorem sum_pos {x : ℕ} (hx : 2 ≤ x) : 1 < sopfr x := by
  have hp := Nat.minFac_prime (show x ≠ 1 by omega)
  have mem := (Nat.mem_primeFactorsList (show x ≠ 0 by omega)).mpr ⟨hp, Nat.minFac_dvd x⟩
  have small : ∀ (l : List ℕ) (p : ℕ), p ∈ l → p ≤ l.sum := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro p mem
      rcases List.mem_cons.mp mem with rfl | prev
      · simp
      · have := ih p prev
        simp only [List.sum_cons]
        omega
  exact hp.one_lt.trans_le (small _ _ mem)

private def choices (s : Finset ℕ) (x : ℕ) : Set ℕ :=
  {m | 0 < m ∧ m ∉ s ∧ 1 < Nat.gcd m (sopfr x)}

private def outside (p : ℕ) (s : Finset ℕ) : ℕ := (s.filter (fun z => ¬ p ∣ z)).card

/-- For every prime which has already occurred, the history contains enough
nonmultiples to give a lower bound on the index of any newly reached multiple. -/
private structure Margin (L x : ℕ) (s : Finset ℕ) : Prop where
  factors : ∀ p : ℕ, p.Prime → (∃ z ∈ s, p ∣ z) → p + L ≤ outside p s + 1
  total : sopfr x + L ≤ s.card + 1

private theorem extend {x y L : ℕ} {s : Finset ℕ} (hx : 2 ≤ x)
    (old : Margin L x s) (pick : IsLeast (choices s x) y) : Margin L y (insert y s) := by
  obtain ⟨positive, fresh, shared⟩ := pick.1
  obtain ⟨q, prime, divisor⟩ := Nat.exists_prime_and_dvd (show y.gcd (sopfr x) ≠ 1 by omega)
  have qy := divisor.trans (Nat.gcd_dvd_left y (sopfr x))
  have qs := divisor.trans (Nat.gcd_dvd_right y (sopfr x))
  have small_q := Nat.le_of_dvd (Nat.zero_lt_of_lt (sum_pos hx)) qs
  obtain ⟨k, eq⟩ := qy
  have kp : 0 < k := by by_contra! h; simp [show k = 0 by omega] at eq; omega
  have carry (p : ℕ) (hp : p.Prime) (occurs : ∃ z ∈ s, p ∣ z) :
      p + L ≤ outside p (insert y s) + 1 := by
    have mono : outside p s ≤ outside p (insert y s) :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_insert _ _))
    exact (old.factors p hp occurs).trans (by omega)
  have first (p : ℕ) (d : p ∣ y) (absent : ¬ ∃ z ∈ s, p ∣ z) :
      outside p (insert y s) = s.card := by
    unfold outside
    rw [Finset.filter_insert, if_neg (not_not_intro d)]
    congr 1
    exact Finset.filter_true_of_mem (p := fun z => ¬ p ∣ z) (fun z hz hit => absent ⟨z,hz,hit⟩)
  have qbound : q + L ≤ outside q (insert y s) + 1 := by
    by_cases occurs : ∃ z ∈ s, q ∣ z
    · exact carry q prime occurs
    · rw [first q ⟨k,eq⟩ occurs]
      have := old.total
      omega
  have all_multiples : k ≤ ((insert y s).filter (fun z => q ∣ z)).card := by
    have images : ∀ i ∈ Finset.range k, q * (i+1) ∈ ((insert y s).filter (fun z => q ∣ z)) := by
      intro i hi
      have le : i + 1 ≤ k := Finset.mem_range.mp hi
      refine Finset.mem_filter.mpr ⟨?_,dvd_mul_right q (i+1)⟩
      rcases le.eq_or_lt with same | smaller
      · simp [same, ←eq]
      · apply Finset.mem_insert_of_mem
        by_contra unused
        have adj := Nat.dvd_gcd (dvd_mul_right q (i+1)) qs
        have pos := Nat.mul_pos prime.pos (Nat.succ_pos i)
        have gcdpos := Nat.gcd_pos_of_pos_left (sopfr x) pos
        have chosen := pick.2 (show q*(i+1) ∈ choices s x from
          ⟨pos, unused, prime.one_lt.trans_le (Nat.le_of_dvd gcdpos adj)⟩)
        rw [eq] at chosen
        exact (Nat.mul_lt_mul_of_pos_left smaller prime.pos).not_ge chosen
    have inject : Set.InjOn (fun i : ℕ => q*(i+1)) (↑(Finset.range k) : Set ℕ) := by
      intro a _ b _ same
      exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left prime.pos same)
    simpa using Finset.card_le_card_of_injOn (fun i : ℕ => q*(i+1)) images inject
  have partition := Finset.card_filter_add_card_filter_not (s := insert y s) (fun z => q ∣ z)
  change _ + outside q (insert y s) = _ at partition
  have size := Finset.card_insert_of_notMem fresh
  have combined : q + k + L ≤ (insert y s).card + 1 := by omega
  refine ⟨?_, ?_⟩
  · intro p hp occurs
    by_cases before : ∃ z ∈ s, p ∣ z
    · exact carry p hp before
    · obtain ⟨z,hz,pz⟩ := occurs
      have py : p ∣ y := by
        rcases Finset.mem_insert.mp hz with rfl | oldz
        · exact pz
        · exact (before ⟨z,oldz,pz⟩).elim
      rw [first p py before]
      rw [eq] at py
      rcases hp.dvd_mul.mp py with pq | pk
      · have := Nat.le_of_dvd prime.pos pq
        have := old.total
        omega
      · have := Nat.le_of_dvd kp pk
        have := prime.two_le
        omega
  · calc
      sopfr y + L = q + sopfr k + L := by
        rw [eq, sum_of_mul prime.ne_zero kp.ne', sum_of_prime q prime]
      _ ≤ (insert y s).card + 1 := by have := sum_le k kp.ne'; omega

private theorem step_spec (l : List ℕ) (hx : 2 ≤ l.headD 0) :
    IsLeast (choices l.toFinset (l.headD 0)) (next l) := by
  let F := sopfr (l.headD 0)
  let bound := l.toFinset.sup id
  have hf : 1 < F := sum_pos hx
  have exists_choice : (choices l.toFinset (l.headD 0)).Nonempty := by
    refine ⟨F * (bound + 1), Nat.mul_pos (by omega) (by omega), ?_, ?_⟩
    · intro mem
      have h : F * (bound + 1) ≤ bound := Finset.le_sup (f := id) mem
      have lower := Nat.mul_le_mul_right (bound + 1) (show 1 ≤ F by omega)
      omega
    · change 1 < Nat.gcd (F * (bound+1)) F
      rwa [Nat.gcd_eq_right (dvd_mul_right F (bound+1))]
  have eq : next l = sInf (choices l.toFinset (l.headD 0)) := by
    unfold next
    congr 1
    ext z
    simp [choices]
  rw [eq]
  exact ⟨Nat.sInf_mem exists_choice, fun _ h => Nat.sInf_le h⟩

private theorem head_large (k : ℕ) : 2 ≤ (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨positive, _, shared⟩ := (step_spec _ ih).1
    change 2 ≤ next (terms k)
    by_contra! low
    have one : next (terms k) = 1 := by omega
    simp [one] at shared

private theorem step_margin {k L : ℕ} (h : Margin L ((terms k).headD 0) (terms k).toFinset) :
    Margin L ((terms (k+1)).headD 0) (terms (k+1)).toFinset := by
  simpa [terms] using extend (head_large k) h (step_spec _ (head_large k))

private theorem length_terms (k : ℕ) : (terms k).length = k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem a_at (k : ℕ) : a (k+1) = (terms k).headD 0 := by
  have hk : k < (terms (k+1)).length := by rw [length_terms]; omega
  unfold a
  rw [if_neg (Nat.succ_ne_zero _), Nat.add_sub_cancel, List.getD_reverse k hk, length_terms]
  have eq : k+1+1-1-k=1 := by omega
  rw [eq]
  change (next (terms k) :: terms k).getD 1 0 = (terms k).headD 0
  cases terms k <;> rfl

private def allowed (l : List ℕ) (m : ℕ) : Bool :=
  decide (0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (sopfr (l.headD 0)))

private def checked (l : List ℕ) (y : ℕ) : Bool :=
  allowed l y && (List.range y).all (fun z => !(allowed l z))

private theorem checked_next (l : List ℕ) (y : ℕ) (pass : checked l y = true) : next l = y := by
  let A := {z : ℕ | 0 < z ∧ z ∉ l ∧ 1 < Nat.gcd z (sopfr (l.headD 0))}
  obtain ⟨hy, smaller⟩ := Bool.and_eq_true_iff.mp pass
  have info : y ∈ A := of_decide_eq_true hy
  change sInf A = y
  apply le_antisymm (Nat.sInf_le info) (le_csInf ⟨y,info⟩ ?_)
  intro z hz
  by_contra! low
  have blocked := List.all_eq_true.mp smaller z (List.mem_range.mpr low)
  have yes : allowed l z = true := decide_eq_true hz
  simp [yes] at blocked

private theorem table_succ {n : ℕ} {l : List ℕ} (old : terms n = l) (y : ℕ)
    (pass : checked l y = true) : terms (n+1) = y::l := by
  rw [terms,old,checked_next l y pass]

private theorem row0 : terms 0 = [2] := rfl
private theorem row1 : terms 1 = [4, 2] :=
  table_succ row0 4 (by decide +kernel)
private theorem row2 : terms 2 = [6, 4, 2] :=
  table_succ row1 6 (by decide +kernel)
private theorem row3 : terms 3 = [5, 6, 4, 2] :=
  table_succ row2 5 (by decide +kernel)
private theorem row4 : terms 4 = [10, 5, 6, 4, 2] :=
  table_succ row3 10 (by decide +kernel)
private theorem row5 : terms 5 = [7, 10, 5, 6, 4, 2] :=
  table_succ row4 7 (by decide +kernel)
private theorem row6 : terms 6 = [14, 7, 10, 5, 6, 4, 2] :=
  table_succ row5 14 (by decide +kernel)
private theorem row7 : terms 7 = [3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row6 3 (by decide +kernel)
private theorem row8 : terms 8 = [9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row7 9 (by decide +kernel)
private theorem row9 : terms 9 = [8, 9, 3, 14, 7, 10, 5, 6, 4, 2] :=
  table_succ row8 8 (by decide +kernel)

private theorem seed : Margin 2 ((terms 9).headD 0) (terms 9).toFinset := by
  rw [row9]
  let s := ([8, 9, 3, 14, 7, 10, 5, 6, 4, 2] : List ℕ).toFinset
  change Margin 2 8 s
  refine ⟨?_, by decide +kernel⟩
  have interval : ∀ z ∈ s, 0 < z ∧ z ≤ 14 := by decide +kernel
  have verified : ∀ p : Fin 15, p.val.Prime →
      (∃ z ∈ s, p.val ∣ z) → p.val + 2 ≤ outside p.val s + 1 := by decide +kernel
  intro p hp occ
  obtain ⟨z,hz,d⟩ := occ
  have h := interval z hz
  have := Nat.le_of_dvd h.1 d
  exact verified ⟨p,by omega⟩ hp ⟨z,hz,d⟩

private theorem margin_after (k : ℕ) (hk : 9 ≤ k) :
    Margin 2 ((terms k).headD 0) (terms k).toFinset := by
  induction k, hk using Nat.le_induction with
  | base => exact seed
  | succ k _ ih => exact step_margin ih

private theorem factor_sum_from_ten {n : ℕ} (hn : 10 ≤ n) : sopfr (a n) < n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  have h := (margin_after k (by omega)).total
  have small := List.toFinset_card_le (l := terms k)
  rw [length_terms] at small
  rw [a_at]
  omega

/-- The first seven terms exceed their one-based positions. -/
theorem initial_seven {n : ℕ} (positive : 1 ≤ n) (early : n < 8) : n < a n := by
  interval_cases n <;> simp [a_at, row0, row1, row2, row3, row4, row5, row6]

/-- The sum of a term's prime factors, with multiplicity, is strictly
smaller than its index from position 8 onward. -/
theorem factor_sum_lt {n : ℕ} (hn : 8 ≤ n) : sopfr (a n) < n := by
  by_cases large : 10 ≤ n
  · exact factor_sum_from_ten large
  · interval_cases n <;> simp only [a_at, row7, row8, List.headD_cons] <;> decide +kernel

/-- From the eighth position onward every prime term lies below its index. -/
theorem prime_term_lt {n : ℕ} (hn : 8 ≤ n) (hp : (a n).Prime) : a n < n := by
  simpa only [sum_of_prime _ hp] using factor_sum_lt hn

/-- The greedy sequence has no prime fixed point. -/
theorem no_prime_fixed {p : ℕ} (hp : p.Prime) : a p ≠ p := by
  by_cases early : p < 8
  · exact (initial_seven hp.pos early).ne'
  · intro hit
    have := prime_term_lt (by omega : 8 ≤ p) (hit.symm ▸ hp)
    omega

/-- Thus the fixed-point conjecture is equivalent to its restriction to
nonprime indices, the first hypothesis in the earlier neighbor reduction. -/
theorem fixed_iff_nonprime :
    (∀ n : ℕ, 1 ≤ n → a n = n → n = 9) ↔
    (∀ n : ℕ, 1 ≤ n → ¬ n.Prime → a n = n → n = 9) := by
  constructor
  · exact fun all n pos _ => all n pos
  · intro nonprime n pos hit
    exact nonprime n pos (fun hp => no_prime_fixed hp hit) hit

end A367711Position

theorem OMA.solution : OMA.R_oeis_a367711_R1_H2_R2.H1 :=
  ⟨fun _ => A367711Position.initial_seven, fun _ => A367711Position.factor_sum_lt⟩
