import OMAStatements.S_oeis_a240911

/-!
For each positive integer x consider the cost of all integers skipped by the
step from x, whether or not the sequence visits x. The ordinary costs have
period 60. At multiples of 420 a separate bound uses the powers of 2 and 3
that would both have to divide x if its least nondivisor were large.
-/

namespace OMA.S_oeis_a240911

private theorem least_spec {x : ℕ} (hx : 0 < x) :
    2 ≤ leastNondivisor x ∧ ¬ leastNondivisor x ∣ x := by
  unfold leastNondivisor
  rw [dif_pos hx]
  exact Nat.find_spec (p := fun q => 2 ≤ q ∧ ¬ q ∣ x) _

private theorem least_le {x t : ℕ} (hx : 0 < x) (ht : 2 ≤ t) (h : ¬ t ∣ x) :
    leastNondivisor x ≤ t := by
  unfold leastNondivisor
  rw [dif_pos hx]
  exact Nat.find_min' _ ⟨ht, h⟩

private def skip (x : ℕ) := leastNondivisor x - 1 - x % leastNondivisor x

private theorem next_eq {x : ℕ} (hx : 0 < x) : nextTerm x = x + 1 + skip x := by
  let q := leastNondivisor x
  have hq : 0 < q := lt_of_lt_of_le (by decide : 0 < 2) (least_spec hx).1
  have he := Nat.mod_add_div x q
  have hm := Nat.mod_lt x hq
  change (x / q + 1) * q = x + 1 + (q-1-x%q)
  rw [Nat.add_mul, one_mul, Nat.mul_comm (x/q) q]
  omega

/-- Sum through N, starting at one. -/
private def pref (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => pref f n + f (n+1)

private theorem pref_le {f g : ℕ → ℕ} (h : ∀ x, 0 < x → f x ≤ g x) (n : ℕ) :
    pref f n ≤ pref g n := by
  induction n with
  | zero => simp [pref]
  | succ n ih => exact Nat.add_le_add ih (h _ (by omega))

private theorem pref_add (f g : ℕ → ℕ) (n : ℕ) :
    pref (fun x => f x + g x) n = pref f n + pref g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pref, ih]; omega

private theorem pref_mul (c : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pref (fun x => c * f x) n = c * pref f n := by
  induction n with
  | zero => simp [pref]
  | succ n ih => simp [pref, ih, Nat.mul_add]

private theorem pref_const (c n : ℕ) : pref (fun _ => c) n = c*n := by
  induction n with
  | zero => simp [pref]
  | succ n ih => simp [pref, ih, Nat.mul_succ]

private def sparse (b : ℕ) (f : ℕ → ℕ) (x : ℕ) := if x%b=0 then f (x/b) else 0

private theorem pref_sparse (b : ℕ) (f : ℕ → ℕ) (n : ℕ) :
    pref (sparse b f) n = pref f (n/b) := by
  induction n with
  | zero => simp [pref]
  | succ n ih =>
    rw [pref, ih]
    by_cases h : (n+1)%b=0
    · simp [sparse, h, Nat.succ_div_of_mod_eq_zero h, pref]
    · simp [sparse, h, Nat.succ_div_of_mod_ne_zero h]

/-- On residues other than 0 modulo 60, the least nondivisor is at most 5. -/
private def regular (x : ℕ) :=
  if x%2 ≠ 0 then 0 else if x%3 ≠ 0 then 2-x%3 else
  if x%4 ≠ 0 then 3-x%4 else if x%5 ≠ 0 then 4-x%5 else 0

private theorem regular_cost {x : ℕ} (hx : 0 < x) (hr : x%60 ≠ 0) : skip x = regular x := by
  let q := leastNondivisor x
  have hs : 2 ≤ q ∧ x%q ≠ 0 := ⟨(least_spec hx).1, fun h => (least_spec hx).2 (Nat.dvd_of_mod_eq_zero h)⟩
  have hb (t : ℕ) (ht : 2 ≤ t) (hlt : t < q) : x%t=0 := by
    by_contra h
    exact (Nat.not_le_of_lt hlt) (least_le hx ht (fun hd => h (Nat.mod_eq_zero_of_dvd hd)))
  have hq : q ≤ 5 := by
    by_contra! h
    have := hb 3 (by decide) (by omega)
    have := hb 4 (by decide) (by omega)
    have := hb 5 (by decide) (by omega)
    omega
  have htwo := hs.1
  change q-1-x%q = regular x
  unfold regular
  interval_cases q <;> simp_all +decide

private theorem regular_period (x : ℕ) : regular x = regular (x%60) := by
  unfold regular
  have h (b : ℕ) (hb : b ∣ 60) : x%60%b = x%b := Nat.mod_mod_of_dvd _ hb
  rw [h 2 (by decide), h 3 (by decide), h 4 (by decide), h 5 (by decide)]

private theorem regular_sum (n : ℕ) :
    pref regular n = 21*(n/60) + pref regular (n%60) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pref, ih]
    by_cases h : (n+1)%60=0
    · have hm : n%60=59 := by omega
      rw [h, hm, Nat.succ_div_of_mod_eq_zero h, regular_period (n+1), h]
      have h₅₉ : pref regular 59 = 21 := by decide
      rw [h₅₉]
      simp [pref, regular]
      omega
    · have hm : (n+1)%60=n%60+1 := by omega
      rw [Nat.succ_div_of_mod_ne_zero h, regular_period (n+1), hm, pref]
      omega

private theorem regular_bound (n : ℕ) :
    2*pref regular n ≤ 42*(n/60)+n%60 := by
  have finite : ∀ r : Fin 60, 2*pref regular r.val ≤ r.val := by decide
  have hf : 2*pref regular (n%60) ≤ n%60 := finite ⟨n%60, Nat.mod_lt n (by decide)⟩
  rw [regular_sum]
  omega

/-- Removing one factor 6 multiplies the allowable cost bound by three. -/
private def envelope (y : ℕ) : ℕ :=
  if h : 0 < y ∧ y%6=0 then 3*envelope (y/6) else 9
termination_by y
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private theorem lift_missing {p s e z : ℕ} (hp : 0 < p) (hc : p.Coprime s)
    (missing : ¬ p^e ∣ z) : ¬ p^(e+1) ∣ p*(s*z) := by
  rw [pow_succ', Nat.mul_dvd_mul_iff_left hp]
  exact fun h => missing ((hc.pow_left e).dvd_of_dvd_mul_left h)

private theorem envelope_witness (y : ℕ) (hy : 0 < y) :
    ∃ p e : ℕ, (p=2 ∨ p=3) ∧ 2 ≤ p^e ∧ p^e ≤ envelope y ∧ ¬ p^e ∣ 420*y := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    rw [envelope]
    split_ifs with h
    · let z := y/6
      have hz : y = 6*z := by dsimp [z]; omega
      obtain ⟨p,e,hp,he,hle,hm⟩ := ih z (Nat.div_lt_self hy (by decide)) (by omega)
      refine ⟨p, e+1, hp, ?_, ?_, ?_⟩
      · rcases hp with rfl | rfl <;> rw [pow_succ] <;> omega
      · change p^(e+1) ≤ 3*envelope z
        rcases hp with rfl | rfl <;> rw [pow_succ] <;> omega
      · rcases hp with rfl | rfl
        · rw [show 420*y = 2*(3*(420*z)) by omega]
          exact lift_missing (by decide) (by decide) hm
        · rw [show 420*y = 3*(2*(420*z)) by omega]
          exact lift_missing (by decide) (by decide) hm
    · by_cases h₂ : y%2=0
      · exact ⟨3, 2, Or.inr rfl, by decide, by decide, by norm_num; omega⟩
      · exact ⟨2, 3, Or.inl rfl, by decide, by decide, by norm_num; omega⟩

private theorem envelope_sum (n : ℕ) : pref envelope n ≤ 18*n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n=0
    · subst n; decide
    have h (x : ℕ) (_ : 0 < x) :
        envelope x ≤ 9 + sparse 6 (fun y => 3*envelope y) x := by
      rw [envelope]
      unfold sparse
      split_ifs <;> dsimp <;> omega
    have hb := pref_le h n
    rw [pref_add, pref_const, pref_sparse, pref_mul] at hb
    have := ih (n/6) (Nat.div_lt_self (by omega) (by decide))
    omega

private theorem point_bound (x : ℕ) (hx : 0 < x) :
    skip x ≤ regular x + sparse 60 (fun _ => 5) x + sparse 420 envelope x := by
  by_cases h₆₀ : x%60=0
  · by_cases h₄₂₀ : x%420=0
    · have hpos : 0 < x/420 := by omega
      obtain ⟨p,e,_,he,hle,hm⟩ := envelope_witness (x/420) hpos
      have heq : 420*(x/420)=x := by omega
      rw [heq] at hm
      have := least_le hx he hm
      simp only [sparse, h₆₀, h₄₂₀, if_true]
      unfold skip
      omega
    · have h₇ : ¬ 7 ∣ x := by omega
      have hq := least_le hx (by decide : 2 ≤ 7) h₇
      have hr : x%leastNondivisor x ≠ 0 :=
        fun h => (least_spec hx).2 (Nat.dvd_of_mod_eq_zero h)
      simp only [sparse, h₆₀, h₄₂₀, if_true, if_false]
      unfold skip
      omega
  · rw [regular_cost hx h₆₀]
    omega

/-- Even permitting every integer up to a positive n to start a step, the
skipped costs total strictly less than half of n. -/
private theorem skip_budget (n : ℕ) (hn : 0 < n) : 2*pref skip n < n := by
  have h := pref_le point_bound n
  rw [pref_add, pref_add, pref_sparse, pref_const, pref_sparse] at h
  have := regular_bound n
  have := envelope_sum (n/420)
  by_cases hsmall : n < 60
  · have finite : ∀ r : Fin 60, 0 < r.val → 2*pref regular r.val < r.val := by decide
    have hh : 2*pref regular n < n := finite ⟨n,hsmall⟩ hn
    omega
  · omega

private theorem pref_mono (f : ℕ → ℕ) : Monotone (pref f) := by
  apply monotone_nat_of_le_succ
  intro n
  simp [pref]

/-- Distinct steps charge their skipped integers to distinct preceding terms. -/
private theorem visited_bound (n : ℕ) :
    0 < a (n+1) ∧ a (n+1) ≤ n+1 + pref skip (a (n+1)-1) := by
  induction n with
  | zero => decide
  | succ n ih =>
    let x := a (n+1)
    have hx : 0 < x := ih.1
    have hle : x ≤ n+1+pref skip (x-1) := ih.2
    have hstep : a (n+1+1) = x+1+skip x := next_eq hx
    have heq : pref skip x = pref skip (x-1) + skip x := by
      obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hx)
      simp [hj, pref]
    have hp := pref_mono skip (show x ≤ x+1+skip x-1 by omega)
    rw [hstep]
    omega

private theorem increasing : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro i
  cases i with
  | zero => decide
  | succ i =>
    have h := next_eq (visited_bound i).1
    change a (i+1) < nextTerm (a (i+1))
    omega

private theorem indexed_bound (n : ℕ) (hn : 2 ≤ n) : a n + 2 ≤ 2*n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hv := visited_bound j
  have ha : a 1 < a (j+1) := increasing (by omega)
  have h₁ : a 1 = 1 := rfl
  have := skip_budget (a (j+1)-1) (by omega)
  change a (j+1) + 2 ≤ 2*(j+1)
  omega

/-- Positive integers split into a strict majority of visited terms and their
complement below every cutoff for which the interval is nonempty. -/
theorem cutoff_majority (N : ℕ) (hN : 2 ≤ N) :
    ((Finset.Ico 1 N) \ membersBelow N).card < (membersBelow N).card := by
  classical
  let m := (N+1)/2
  have hm : 0 < m := by dsimp [m]; omega
  have ha : a m < N := by
    by_cases h : m=1
    · rw [h]; change 1 < N; omega
    · have := indexed_bound m (by omega)
      dsimp [m] at *
      omega
  have hs : (Finset.Icc 1 m).image a ⊆ membersBelow N := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hi₁,him⟩ := Finset.mem_Icc.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨?_, (increasing.monotone him).trans_lt ha⟩, i, hi₁, rfl⟩
    exact increasing.monotone (show 1 ≤ i from hi₁)
  have hc := Finset.card_le_card hs
  rw [Finset.card_image_of_injective _ increasing.injective, Nat.card_Icc] at hc
  have hs' : membersBelow N ⊆ Finset.Ico 1 N := Finset.filter_subset _ _
  rw [Finset.card_sdiff_of_subset hs', Nat.card_Ico]
  dsimp [m] at hc
  omega

end OMA.S_oeis_a240911

open OMA.S_oeis_a240911 in
theorem OMA.solution : type_of% @OMA.S_oeis_a240911.main := by
  constructor
  · intro N
    by_cases h : 2 ≤ N
    · exact (cutoff_majority N h).le
    · interval_cases N <;> simp [membersBelow]
  · intro n hn
    by_cases h : n=1
    · subst n; decide
    · have := indexed_bound n (by omega)
      omega
