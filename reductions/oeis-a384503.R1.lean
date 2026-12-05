import OMAStatements.S_oeis_a384503

-- Credit: @Brean0
-- OEIS A384503 and conjecture by David James Sycamore.
-- The base project Lean statement credits Sudharsan Rajendiran.
namespace OMA.R_oeis_a384503_R1
open OMA.S_oeis_a384503

/-- Every positive integer occurs as a term exactly once. -/
def H1 : Prop := Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m}

/-- A prime p can first divide a term of the form r*p, for a distinct prime r.
If p itself occurs later, no larger prime occurs strictly between these two terms. -/
def H2 : Prop :=
  ∀ d l u p r : ℕ, d < l → l < u → p.Prime → r.Prime → r ≠ p →
    (∀ x ∈ terms d, ¬p ∣ x) → next (terms d) = r*p → next (terms u) = p →
    (next (terms l)).Prime → next (terms l) ≤ p

lemma next_eq (j i : ℕ) (t : List ℕ) :
    next (j :: i :: t) = sInf ({k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))}) := by
  simp [next, List.getD]

lemma candidate_le {j i k : ℕ} {t : List ℕ} (h : k ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))}) :
    next (j :: i :: t) ≤ k := by
  rw [next_eq]
  exact csInf_le (OrderBot.bddBelow _) h

lemma chosen_mem {j i : ℕ} {t : List ℕ} (h : ({k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))}).Nonempty) :
    next (j :: i :: t) ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))} := by
  rw [next_eq]
  exact Nat.sInf_mem h

lemma allowed_prime {j i q : ℕ} {t : List ℕ} (hj : 1 < i.gcd j)
    (hq : q.Prime) (fresh : (∀ x ∈ j :: i :: t, ¬q ∣ x)) : q ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))} := by
  refine ⟨hq.pos, fun h => fresh q h dvd_rfl, Or.inr ⟨hj, ?_⟩⟩
  exact ((hq.coprime_iff_not_dvd.mpr (fresh j (by simp))).symm)

lemma allowed_product {j i r q : ℕ} {t : List ℕ} (hi : 1 < i) (hij : i.gcd j = 1)
    (hr : r.Prime) (hri : r ∣ i) (hq : q.Prime) (fresh : (∀ x ∈ j :: i :: t, ¬q ∣ x)) :
    r*q ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))} := by
  have hdiv : r ∣ i.gcd (r*q) := Nat.dvd_gcd hri (dvd_mul_right r q)
  refine ⟨Nat.mul_pos hr.pos hq.pos, fun h => fresh _ h (dvd_mul_left q r),
    Or.inl ⟨hij, ?_⟩⟩
  exact hr.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega)) hdiv)

/-- In a greedy step with controller greater than one, a fresh prime factor is the least
unseen prime. The sharing branch appends the product with a distinct prime divisor of
the controller. The coprime-to-last branch appends the fresh prime itself. -/
theorem fresh_factor_step {j i p : ℕ} {t : List ℕ} (hi : 1 < i) (hp : p.Prime)
    (hf : (∀ x ∈ j :: i :: t, ¬p ∣ x)) (hd : p ∣ next (j :: i :: t)) :
    (∀ q : ℕ, q.Prime → (∀ x ∈ j :: i :: t, ¬q ∣ x) → p ≤ q) ∧
    (i.gcd j = 1 → ∃ r : ℕ, r.Prime ∧ r ∣ i ∧ r ≠ p ∧ next (j :: i :: t) = r*p) ∧
    (1 < i.gcd j → next (j :: i :: t) = p) := by
  by_cases h : i.gcd j = 1
  · obtain ⟨u, hu, hui⟩ := Nat.exists_prime_and_dvd (show i ≠ 1 by omega)
    have hn := chosen_mem (Set.nonempty_of_mem (allowed_product hi h hu hui hp hf))
    obtain ⟨hpos, _, hbranch⟩ := hn
    have hg : 1 < i.gcd (next (j :: i :: t)) := by
      rcases hbranch with hc | hc
      · exact hc.2
      · omega
    obtain ⟨r, hr, hrg⟩ := Nat.exists_prime_and_dvd (show i.gcd (next (j :: i :: t)) ≠ 1 by omega)
    have hri := hrg.trans (Nat.gcd_dvd_left _ _)
    have hrn := hrg.trans (Nat.gcd_dvd_right _ _)
    have hrp : r ≠ p := by rintro rfl; exact hf i (by simp) hri
    have hprod := ((Nat.coprime_primes hr hp).mpr hrp).mul_dvd_of_dvd_of_dvd hrn hd
    have he : next (j :: i :: t) = r*p :=
      Nat.le_antisymm (candidate_le (allowed_product hi h hr hri hp hf)) (Nat.le_of_dvd hpos hprod)
    refine ⟨?_, fun _ => ⟨r, hr, hri, hrp, he⟩, fun h' => by omega⟩
    intro q hq hqf
    have hle := candidate_le (allowed_product hi h hr hri hq hqf)
    rw [he] at hle
    exact Nat.le_of_mul_le_mul_left hle hr.pos
  · have hg := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have hij : 1 < i.gcd j := by omega
    have hc := allowed_prime hij hp hf
    have hn := chosen_mem (Set.nonempty_of_mem hc)
    have he := Nat.le_antisymm (candidate_le hc) (Nat.le_of_dvd hn.1 hd)
    refine ⟨?_, fun h' => False.elim (h h'), fun _ => he⟩
    intro q hq hqf
    exact he ▸ candidate_le (allowed_prime hij hq hqf)

/-- Every smaller prime has already divided a preceding term at the time of the debut. -/
theorem smaller_prime_previously_divides {j i p q : ℕ} {t : List ℕ} (hi : 1 < i)
    (hp : p.Prime) (hq : q.Prime) (hqp : q < p)
    (fp : (∀ x ∈ j :: i :: t, ¬p ∣ x)) (dp : p ∣ next (j :: i :: t)) :
    ∃ x ∈ j :: i :: t, q ∣ x := by
  by_contra! hn
  exact (not_le_of_gt hqp) ((fresh_factor_step hi hp fp dp).1 q hq hn)

lemma entry_le_sum {l : List ℕ} {x : ℕ} (hx : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · simp
    · exact (ih h).trans (by simp)

lemma next_valid {j i : ℕ} {t : List ℕ} (hj : 1 < j) (hi : 1 < i) :
    next (j :: i :: t) ∈ {k : ℕ | 0 < k ∧ k ∉ j :: i :: t ∧
      ((i.gcd j = 1 ∧ 1 < i.gcd k) ∨ (1 < i.gcd j ∧ j.gcd k = 1))} := by
  let m := (j :: i :: t).sum
  apply chosen_mem
  by_cases h : i.gcd j = 1
  · have hm : m < i * (m+1) := by nlinarith
    refine ⟨i*(m+1), by omega, fun hmem => (not_le_of_gt hm) (entry_le_sum hmem),
      Or.inl ⟨h, ?_⟩⟩
    simpa using hi
  · have hg := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
    have hm : m < 1 + (m+1)*j := by nlinarith
    refine ⟨1+(m+1)*j, by omega, fun hmem => (not_le_of_gt hm) (entry_le_sum hmem),
      Or.inr ⟨by omega, ?_⟩⟩
    simp

lemma histories_proper (k : ℕ) :
    ∃ j i t, terms k = j :: i :: t ∧ 1 < j ∧ 1 < i ∧ 1 ∈ terms k := by
  induction k with
  | zero => exact ⟨3, 2, [1], rfl, by decide, by decide, by decide⟩
  | succ k ih =>
    obtain ⟨j, i, t, he, hj, hi, hone⟩ := ih
    rw [he] at hone
    have hn := next_valid (t := t) hj hi
    have hne : next (j :: i :: t) ≠ 1 := fun e => hn.2.1 (e ▸ hone)
    have hpos := hn.1
    refine ⟨next (j :: i :: t), j, i::t, by simp [terms, he], by omega, hj, ?_⟩
    apply List.mem_cons_of_mem
    simpa [he] using hone

/-- The primes dividing each actual finite history form an initial segment of the primes. -/
theorem factor_initial_segment (k : ℕ) {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hqp : q < p) (hd : ∃ x ∈ terms k, p ∣ x) : ∃ y ∈ terms k, q ∣ y := by
  induction k with
  | zero =>
    obtain ⟨x, hx, hpx⟩ := hd
    have hx' : x = 3 ∨ x = 2 ∨ x = 1 := by simpa [terms] using hx
    have hpl : p ≤ 3 := (Nat.le_of_dvd (by omega) hpx).trans (by omega)
    have hql := hq.two_le
    have hq2 : q = 2 := by omega
    exact ⟨2, by decide, hq2 ▸ dvd_rfl⟩
  | succ k ih =>
    obtain ⟨j, i, t, he, _, hi, _⟩ := histories_proper k
    suffices old : ∃ y ∈ terms k, q ∣ y by
      obtain ⟨y, hy, hyq⟩ := old
      exact ⟨y, List.mem_cons_of_mem _ hy, hyq⟩
    by_cases seen : ∃ x ∈ terms k, p ∣ x
    · exact ih seen
    · obtain ⟨x, hx, hpx⟩ := hd
      rcases List.mem_cons.mp hx with rfl | hx
      · rw [he] at hpx seen ⊢
        push Not at seen
        exact smaller_prime_previously_divides hi hp hq hqp seen hpx
      · exact (seen ⟨x, hx, hpx⟩).elim

lemma history_mem_mono {m n x : ℕ} (hmn : m ≤ n) (hx : x ∈ terms m) :
    x ∈ terms n := by
  induction n, hmn using Nat.le_induction with
  | base => exact hx
  | succ n h ih => exact List.mem_cons_of_mem _ ih

lemma next_unused (k : ℕ) : next (terms k) ∉ terms k := by
  obtain ⟨j, i, t, he, hj, hi, _⟩ := histories_proper k
  rw [he]
  exact (next_valid hj hi).2.1

lemma initial_or_appended {k x : ℕ} (hx : x ∈ terms k) :
    x ∈ terms 0 ∨ ∃ l, l < k ∧ next (terms l) = x := by
  induction k with
  | zero => exact Or.inl hx
  | succ k ih =>
    rcases List.mem_cons.mp hx with rfl | hold
    · exact Or.inr ⟨k, by omega, rfl⟩
    · rcases ih hold with h | ⟨l, hl, he⟩
      · exact Or.inl h
      · exact Or.inr ⟨l, by omega, he⟩

lemma initial_prime_singleton {p : ℕ} (hp : p.Prime)
    (h : ∃ x ∈ terms 0, p ∣ x) : p ∈ terms 0 := by
  obtain ⟨x, hx, hdiv⟩ := h
  have hu : x = 3 ∨ x = 2 ∨ x = 1 := by simpa [terms] using hx
  have hp3 : p ≤ 3 := (Nat.le_of_dvd (by omega) hdiv).trans (by omega)
  have hp2 := hp.two_le
  simp [terms]
  omega

lemma composite_debut {k p : ℕ} (hp : p.Prime)
    (seen : ∃ x ∈ terms k, p ∣ x) (absent : p ∉ terms k) :
    ∃ d r, d < k ∧ r.Prime ∧ r ≠ p ∧ (∀ x ∈ terms d, ¬p ∣ x) ∧
      next (terms d) = r*p := by
  induction k with
  | zero => exact (absent (initial_prime_singleton hp seen)).elim
  | succ k ih =>
    by_cases old : ∃ x ∈ terms k, p ∣ x
    · obtain ⟨d, r, hd, hrest⟩ := ih old (fun h => absent (List.mem_cons_of_mem _ h))
      exact ⟨d, r, by omega, hrest⟩
    · have fresh : (∀ x ∈ terms k, ¬p ∣ x) := fun x hx h => old ⟨x, hx, h⟩
      obtain ⟨x, hx, hpx⟩ := seen
      rcases List.mem_cons.mp hx with rfl | hx
      · have hne : next (terms k) ≠ p := fun e => absent (e ▸ List.mem_cons_self)
        obtain ⟨j, i, t, he, _, hi, _⟩ := histories_proper k
        rw [he] at hpx fresh hne
        obtain ⟨_, hshare, hcop⟩ := fresh_factor_step hi hp fresh hpx
        have hg := Nat.gcd_pos_of_pos_left j (show 0 < i by omega)
        have h : i.gcd j = 1 := by
          by_contra hn
          exact hne (hcop (by omega))
        obtain ⟨r, hr, _, hdist, hnew⟩ := hshare h
        exact ⟨k, r, by omega, hr, hdist, by simpa [he] using fresh, by simpa [he] using hnew⟩
      · exact (old ⟨x, hx, hpx⟩).elim

lemma ordered_append (obstruction : H2) (k : ℕ)
    (hp : (next (terms k)).Prime) {q : ℕ} (hq : q.Prime) (hmem : q ∈ terms k) :
    q < next (terms k) := by
  let p := next (terms k)
  change q < p
  have unused : p ∉ terms k := next_unused k
  by_contra! hpq
  rcases hpq.lt_or_eq with hlt | he
  · rcases initial_or_appended hmem with hbase | ⟨l, hl, he⟩
    · have e : q = 3 ∨ q = 2 ∨ q = 1 := by simpa [terms] using hbase
      have hp2 : 2 ≤ p := hp.two_le
      have htwo := history_mem_mono (x := 2) (Nat.zero_le k) (by decide)
      have hpval : p = 2 := by omega
      exact unused (hpval ▸ htwo)
    · have hs := factor_initial_segment (k := l + 1) hq hp hlt
          ⟨q, he ▸ List.mem_cons_self, dvd_rfl⟩
      obtain ⟨x, hx, hpx⟩ := hs
      have old : ∃ x ∈ terms l, p ∣ x := by
        rcases List.mem_cons.mp hx with rfl | hx
        · rw [he] at hpx
          have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpx
          omega
        · exact ⟨x, hx, hpx⟩
      have habsent : p ∉ terms l := fun h => unused (history_mem_mono hl.le h)
      obtain ⟨d, r, hd, hr, hne, hf, hdeb⟩ := composite_debut hp old habsent
      have hle := obstruction d l k p r hd hl hp hr hne hf hdeb rfl (he ▸ hq)
      omega
  · exact unused (he ▸ hmem)

lemma terms_length (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma position_stable {k n m : ℕ} (hkn : k ≤ n) (hm : m < k+3) :
    (terms n).reverse.getD m 0 = (terms k).reverse.getD m 0 := by
  induction n, hkn using Nat.le_induction with
  | base => rfl
  | succ n h ih =>
    rw [terms, List.reverse_cons, List.getD_append, ih]
    simpa [terms_length] using (show m < n+3 by omega)

lemma append_position (k : ℕ) : a (k+4) = next (terms k) := by
  rw [a, if_neg (by omega), position_stable (k := k+1) (by omega) (by omega)]
  rw [terms, List.reverse_cons, List.getD_append_right]
  · simp [terms_length, List.getD, show k+4-1 = k+3 by omega]
  · simp [terms_length]

lemma prime_pairwise (h : H2) (k : ℕ) :
    (terms k).reverse.Pairwise (fun x y => x.Prime → y.Prime → x < y) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [terms, List.reverse_cons, List.pairwise_append]
    refine ⟨ih, by simp, ?_⟩
    intro x hx y hy hxp hyp
    simp only [List.mem_singleton] at hy
    subst y
    exact ordered_append h k hyp hxp (List.mem_reverse.mp hx)

/-- A384503's increasing-prime statement is equivalent to excluding precisely a
larger singleton strictly between a fresh semiprime debut and its later singleton. -/
theorem increasing_primes_iff_delayed :
    (∀ m n : ℕ, 1 ≤ m → m < n → (a m).Prime → (a n).Prime → a m < a n) ↔
    H2 := by
  constructor
  · intro ordered d l u p r _ hlu hp _ _ _ _ hu hl
    have hup : (a (u+4)).Prime := by simpa [append_position, hu] using hp
    have hlp : (a (l+4)).Prime := by simpa [append_position] using hl
    have h := ordered (l+4) (u+4) (by omega) (by omega) hlp hup
    simpa [append_position, hu] using h.le
  · intro h m n hm hmn
    have him : m-1 < (terms n).reverse.length := by simp [terms_length]; omega
    have hin : n-1 < (terms n).reverse.length := by simp [terms_length]; omega
    have pair := List.pairwise_iff_getElem.mp (prime_pairwise h n)
      (m-1) (n-1) him hin (by omega)
    have he : a m = (terms n).reverse[m-1] := by
      rw [a, if_neg (by omega), ← position_stable hmn.le (by omega), List.getD_eq_getElem _ _ him]
    have hn : a n = (terms n).reverse[n-1] := by
      rw [a, if_neg (by omega), List.getD_eq_getElem _ _ hin]
    simpa only [he, hn] using pair

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a384503.main := by
  intro permutation delayed
  exact ⟨permutation, increasing_primes_iff_delayed.mpr delayed⟩

end OMA.R_oeis_a384503_R1
