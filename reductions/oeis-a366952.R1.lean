import OMAStatements.S_oeis_a366952

namespace OMA.R_oeis_a366952_R1

open OMA.S_oeis_a366952

-- Credit: @perturbedmuffin

lemma next_spec {n : ℕ} {l : List ℕ} (hn : 3 ≤ n) (hl : 2 ≤ l.headD 0) :
    0 < next n l ∧ next n l ∉ l ∧ 1 < (next n l).gcd n ∧
      next n l ≠ n ∧ 1 < (next n l).gcd (l.headD 0) := by
  unfold next
  apply Nat.sInf_mem (s := {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m n ∧ m ≠ n ∧
    1 < Nat.gcd m (l.headD 0)})
  let s := l.headD 0
  let B := l.sum + n + 1
  let m := (n * s) * B
  have hns : 0 < n * s := Nat.mul_pos (by omega) (by exact Nat.zero_lt_of_lt hl)
  have hm : B ≤ m := Nat.le_mul_of_pos_left _ hns
  have hc : n ∣ m := dvd_mul_of_dvd_left (dvd_mul_right n s) B
  have hs : s ∣ m := dvd_mul_of_dvd_left (dvd_mul_left s n) B
  refine ⟨m, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [B] at hm; omega
  · intro h
    have hle : m ≤ l.sum := List.le_sum_of_mem h
    dsimp [B] at hm
    omega
  · simpa [Nat.gcd_eq_right hc] using (show 1 < n by omega)
  · dsimp [B] at hm; omega
  · change 1 < m.gcd s
    rw [Nat.gcd_eq_right hs]
    exact hl

lemma next_le {n m : ℕ} {l : List ℕ} (hm : 0 < m) (hf : m ∉ l)
    (hn : 1 < m.gcd n) (hne : m ≠ n) (hh : 1 < m.gcd (l.headD 0)) :
    next n l ≤ m :=
  Nat.sInf_le (s := {u : ℕ | 0 < u ∧ u ∉ l ∧ 1 < u.gcd n ∧ u ≠ n ∧
    1 < u.gcd (l.headD 0)}) ⟨hm, hf, hn, hne, hh⟩

lemma terms_head_ge_two (k : ℕ) : 2 ≤ (terms k).headD 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    obtain ⟨hp, _, hg, _⟩ := next_spec (show 3 ≤ k+3 by omega) ih
    exact hg.trans_le (Nat.le_of_dvd hp (Nat.gcd_dvd_left _ _))

lemma next_fresh (k : ℕ) : next (k + 3) (terms k) ∉ terms k :=
  (next_spec (show 3 ≤ k+3 by omega) (terms_head_ge_two k)).2.1

lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero => decide
  | succ k ih => exact List.nodup_cons.mpr ⟨next_fresh k, ih⟩

lemma terms_positive {k x : ℕ} (hx : x ∈ terms k) : 0 < x := by
  induction k with
  | zero => simp [terms] at hx; omega
  | succ k ih =>
    rcases List.mem_cons.mp hx with rfl | h
    · exact (next_spec (show 3 ≤ k+3 by omega) (terms_head_ge_two k)).1
    · exact ih h

lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [terms, List.length_cons, ih]

lemma a_head (k : ℕ) : a (k+2) = (terms k).headD 0 := by
  unfold a
  rw [show k+2-1=k+1 by omega, List.getD_reverse (k+1) (by rw [terms_length]; omega), terms_length]
  rw [show k+1+2-1-(k+1)=1 by omega, terms, List.getD_cons_succ]
  cases k <;> rfl

lemma a_next (k : ℕ) : a (k+3) = next (k+3) (terms k) := a_head (k+1)

lemma mem_terms_iff_index {x k : ℕ} :
    x ∈ terms k ↔ ∃ n, 1 ≤ n ∧ n ≤ k+2 ∧ a n = x := by
  induction k with
  | zero =>
    change x ∈ [4,1] ↔ ∃ n, 1 ≤ n ∧ n ≤ 2 ∧ a n = x
    constructor
    · intro hx
      rcases (by simpa using hx : x = 4 ∨ x = 1) with rfl | rfl
      · exact ⟨2, by decide, by decide, rfl⟩
      · exact ⟨1, by decide, by decide, rfl⟩
    · rintro ⟨n, hn, hn', rfl⟩
      interval_cases n <;> decide
  | succ k ih =>
    rw [terms, List.mem_cons, ih, ← a_next]
    constructor
    · rintro (rfl | ⟨n, hn, hnk, hnx⟩)
      · exact ⟨k+3, by omega, by omega, rfl⟩
      · exact ⟨n, hn, by omega, hnx⟩
    · rintro ⟨n, hn, hnk, rfl⟩
      by_cases h : n = k+3
      · exact Or.inl (congrArg a h)
      · exact Or.inr ⟨n, hn, by omega, rfl⟩

lemma a_maps_pos : Set.MapsTo a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  intro n hn
  exact terms_positive (k := n) (mem_terms_iff_index.mpr ⟨n, hn, by omega, rfl⟩)

lemma a_inj_pos : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  have distinct {i j : ℕ} (hi : 1 ≤ i) (hij : i < j) : a i ≠ a j := by
    by_cases hj : j = 2
    · have h : i = 1 := by omega
      subst i j
      decide
    · let k := j-3
      have hjk : j = k+3 := by dsimp [k]; omega
      intro he
      have hmem : a i ∈ terms k := mem_terms_iff_index.mpr ⟨i, hi, by omega, rfl⟩
      rw [he, hjk, a_next] at hmem
      exact next_fresh k hmem
  intro i hi j hj he
  rcases lt_trichotomy i j with h | h | h
  · exact (distinct hi h he).elim
  · exact h
  · exact (distinct hj h he.symm).elim

lemma mem_terms_later {i j z : ℕ} (h : i ≤ j) : z ∈ terms i → z ∈ terms j := by
  induction h with
  | refl => exact id
  | step h ih => exact fun hz => List.mem_cons_of_mem _ (ih hz)

lemma insertion_after {z B : ℕ} (hz : z ∉ terms B) {k : ℕ} (hk : z ∈ terms k) :
    ∃ j ≥ B, next (j + 3) (terms j) = z := by
  induction k with
  | zero => exact (hz (mem_terms_later (Nat.zero_le B) hk)).elim
  | succ k ih =>
    by_cases hearly : k < B
    · exact (hz (mem_terms_later (by omega) hk)).elim
    · rcases List.mem_cons.mp hk with heq | hin
      · exact ⟨k, by omega, heq.symm⟩
      · exact ih hin

lemma visit_of_unbounded_powers
    (gcd_step : ∀ k : ℕ,
      1 < (next (k + 3) (terms k)).gcd (k + 3) ∧
      1 < (next (k + 3) (terms k)).gcd ((terms k).headD 0))
    {m p : ℕ} (hm : 1 < m) (hp : p.Prime) (hpm : p ∣ m)
    (powers : ∀ B : ℕ, ∃ e k : ℕ, B < p ^ e ∧ p ^ e ∈ terms k) :
    ∃ k, m ∈ terms k := by
  by_contra missing
  obtain ⟨e, k, hbig, hin⟩ := powers (max m (terms m).sum)
  have hlarge : m < p ^ e := (le_max_left _ _).trans_lt hbig
  have hold : p ^ e ∉ terms m := by
    intro h
    have bound : p ^ e ≤ (terms m).sum := List.le_sum_of_mem h
    exact (not_lt_of_ge bound) ((le_max_right _ _).trans_lt hbig)
  obtain ⟨j, hj, hnext⟩ := insertion_after hold hin
  obtain ⟨hi, hprev⟩ := gcd_step j
  rw [hnext] at hi hprev
  have transfer (n : ℕ) (h : 1 < (p ^ e).gcd n) : 1 < m.gcd n := by
    have hpn : p ∣ n := by
      by_contra hnot
      exact h.ne' ((hp.coprime_iff_not_dvd.mpr hnot).pow_left e)
    exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (by omega))
      (Nat.dvd_gcd hpm hpn))
  have hle : next (j + 3) (terms j) ≤ m := by
    apply Nat.sInf_le
    exact ⟨by omega, fun h => missing ⟨j, h⟩, transfer _ hi, by omega, transfer _ hprev⟩
  exact hlarge.not_ge (hnext ▸ hle)


/-- All values below a fixed bound that ever occur have occurred by a single stage. -/
lemma bounded_visits_stabilize (M : ℕ) :
    ∃ N : ℕ, ∀ z < M, (∃ k, z ∈ terms k) → z ∈ terms N := by
  induction M with
  | zero => exact ⟨0, fun _ hz => by omega⟩
  | succ M ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases happens : ∃ k, M ∈ terms k
    · obtain ⟨K, hK⟩ := happens
      refine ⟨max N K, ?_⟩
      intro z hz seen
      by_cases heq : z = M
      · subst z
        exact mem_terms_later (le_max_right _ _) hK
      · exact mem_terms_later (le_max_left _ _) (hN z (by omega) seen)
    · refine ⟨N, ?_⟩
      intro z hz seen
      have hne : z ≠ M := fun h => happens (h ▸ seen)
      exact hN z (by omega) seen

/-- Every term at a sufficiently large prime-power index is divisible by the base. -/
lemma prime_dvd_at_prime_power {q e : ℕ} (hq : q.Prime) (hindex : 3 ≤ q ^ e) :
    q ∣ a (q ^ e) := by
  let i := q ^ e - 3
  have heq : i + 3 = q ^ e := by dsimp [i]; omega
  have hg := (next_spec (show 3 ≤ i + 3 by omega) (terms_head_ge_two i)).2.2.1
  rw [← a_next, heq, Nat.gcd_comm] at hg
  by_contra hnot
  exact hg.ne' ((hq.coprime_iff_not_dvd.mpr hnot).pow_left e)

/-- Two distinct common factors can witness the two gcd conditions independently. -/
lemma visit_of_recurring_factors {m p q : ℕ} (hm : 0 < m) (hp : 1 < p) (hq : 1 < q)
    (hpm : p ∣ m) (hqm : q ∣ m)
    (sync : ∀ N : ℕ, ∃ k ≥ N, p ∣ k + 3 ∧ q ∣ (terms k).headD 0) :
    ∃ k, m ∈ terms k := by
  by_contra missing
  obtain ⟨B, hB⟩ := bounded_visits_stabilize (m + 1)
  obtain ⟨k, hk, hi, ha⟩ := sync (max B m)
  obtain ⟨hBk, hmk⟩ := max_le_iff.mp hk
  have common {d n : ℕ} (hd : 1 < d) (hdm : d ∣ m) (hdn : d ∣ n) : 1 < m.gcd n :=
    hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) (Nat.dvd_gcd hdm hdn))
  have hle : next (k + 3) (terms k) ≤ m := by
    apply Nat.sInf_le
    exact ⟨hm, fun h => missing ⟨k, h⟩, common hp hpm hi, by omega, common hq hqm ha⟩
  have hseen : next (k + 3) (terms k) ∈ terms (k + 1) := List.mem_cons_self
  exact next_fresh k (mem_terms_later hBk (hB _ (by omega) ⟨k + 1, hseen⟩))

/-- If a positive power of a prime divisor of `m` is `−1` modulo another divisor
of `m`, the recurrence must eventually visit `m`. -/
lemma visit_of_prime_power_congruence {m p q h : ℕ} (hm : 0 < m) (hp : 1 < p)
    (hq : q.Prime) (hpm : p ∣ m) (hqm : q ∣ m) (hh : 0 < h)
    (hmod : p ∣ q ^ h + 1) : ∃ n ≥ 1, a n = m := by
  obtain ⟨k, hk⟩ : ∃ k, m ∈ terms k := by
    apply visit_of_recurring_factors hm hp hq.one_lt hpm hqm
    intro N
    let r := 2 * (N + 3) + 1
    let e := h * r
    have hr : Odd r := ⟨N + 3, rfl⟩
    have hdiv : p ∣ q ^ e + 1 := by
      simpa [e, pow_mul] using hmod.trans (by simpa using hr.nat_add_dvd_pow_add_pow (x := q ^ h) (y := 1))
    have hrle : r ≤ e := Nat.le_mul_of_pos_left _ hh
    have hlarge : N + 3 ≤ q ^ e := by
      have he : e < q ^ e := Nat.lt_pow_self hq.one_lt
      dsimp [r] at hrle
      omega
    let k := q ^ e - 2
    have hkval : k + 2 = q ^ e := by dsimp [k]; omega
    refine ⟨k, by omega, ?_, ?_⟩
    · rwa [show k + 3 = q ^ e + 1 by omega]
    · rw [← a_head, hkval]
      exact prime_dvd_at_prime_power hq (by omega)
  obtain ⟨n, hn, _, hnm⟩ := mem_terms_iff_index.mp hk
  exact ⟨n, hn, hnm⟩

/-- Every positive even integer with an odd prime divisor occurs. -/
lemma visit_mixed_even {m q : ℕ} (hm : 0 < m) (heven : 2 ∣ m) (hq : q.Prime)
    (hodd : q ≠ 2) (hqm : q ∣ m) : ∃ n ≥ 1, a n = m := by
  apply visit_of_prime_power_congruence (h := 1) hm (by decide : 1 < 2) hq heven hqm (by decide)
  obtain ⟨j, hj⟩ := hq.odd_of_ne_two hodd
  refine ⟨j + 1, ?_⟩
  simp [hj]
  omega

/-- The even values outside the powers of two are all attained. -/
lemma visit_even_not_two_power {m : ℕ} (hm : 0 < m) (heven : 2 ∣ m)
    (hpow : ∀ e : ℕ, m ≠ 2 ^ e) : ∃ n ≥ 1, a n = m := by
  obtain ⟨k, d, hodd, hd⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' 2 (by decide)
  have hd1 : d ≠ 1 := fun h => hpow k (by simpa [h] using hd)
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hd1
  apply visit_mixed_even hm heven hq (fun heq => hodd (heq ▸ hqd))
  rw [hd]
  exact dvd_mul_of_dvd_right hqd _

/-- Two distinct prime divisors that are both `3` modulo `4` suffice, by
quadratic reciprocity and Euler's criterion. -/
lemma visit_of_two_primes_three_mod_four {m p q : ℕ} (hm : 0 < m)
    (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m)
    (hp3 : p % 4 = 3) (hq3 : q % 4 = 3) : ∃ n ≥ 1, a n = m := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  have via {u v : ℕ} [Fact u.Prime] (hu : u.Prime) (hv : v.Prime)
      (hum : u ∣ m) (hvm : v ∣ m) (hs : legendreSym u v = -1) : ∃ n ≥ 1, a n = m := by
    apply visit_of_prime_power_congruence (h := u / 2) hm hu.one_lt hv hum hvm
      (Nat.div_pos hu.two_le (by decide))
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    have he := legendreSym.eq_pow u (v : ℤ)
    rw [hs] at he
    push_cast at he ⊢
    rw [← he]
    simp
  have hn : ((q : ℤ) : ZMod p) ≠ 0 := by exact_mod_cast ZMod.prime_ne_zero p q hpq
  rcases legendreSym.eq_one_or_neg_one p hn with h | h
  · apply via hq hp hqm hpm
    rw [legendreSym.quadratic_reciprocity_three_mod_four hp3 hq3, h]
  · exact via hp hq hpm hqm h

/-- A prime first divides a term no earlier than its own index. -/
lemma prime_factor_index {n p : ℕ} (hn : 1 ≤ n) (hp : p.Prime) (hd : p ∣ a n) : p ≤ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn0 : n = 0
    · subst n
      change p ∣ 1 at hd
      have := Nat.dvd_one.mp hd
      omega
    by_cases hn1 : n = 1
    · subst n
      change p ∣ 2 ^ 2 at hd
      exact Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow hd)
    let k := n - 2
    have hk : n = k+2 := by dsimp [k]; omega
    let l := terms k
    let prev := l.headD 0
    have hprev : a n = prev := hk ▸ a_head k
    have hnext : a (n+1) = next (n+1) l := by rw [hk]; exact a_next k
    have spec := next_spec (l := l) (show 3 ≤ n+1 by omega) (terms_head_ge_two k)
    by_contra! hbig
    have hcopn := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ n+1 from fun h =>
      (not_le_of_gt hbig) (Nat.le_of_dvd (by omega) h))
    have hcopp := hp.coprime_iff_not_dvd.mpr (show ¬ p ∣ prev from fun h => by
      have hle := ih (by omega) (hprev ▸ h)
      omega)
    obtain ⟨t, ht⟩ := hd
    rw [← hnext, ht] at spec
    obtain ⟨hpos, _, hgn, _, hgp⟩ := spec
    have htpos : 0 < t := Nat.pos_of_mul_pos_left hpos
    rw [Nat.Coprime.gcd_mul_left_cancel t hcopn] at hgn
    change 1 < (p * t).gcd prev at hgp
    rw [Nat.Coprime.gcd_mul_left_cancel t hcopp] at hgp
    have ht2 := hgn.trans_le (Nat.le_of_dvd htpos (Nat.gcd_dvd_left _ _))
    let J := Finset.Icc 1 (p-1)
    let S := J.image (fun j => j*t)
    have hS : S.card = p-1 := by
      rw [Finset.card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right htpos h)]
      simp [J, Nat.card_Icc]
    have h1not : 1 ∉ S := by
      rintro hm
      obtain ⟨j, hj, he⟩ := Finset.mem_image.mp hm
      have hj1 := (Finset.mem_Icc.mp hj).1
      have := Nat.le_mul_of_pos_left t hj1
      omega
    have hsub : insert 1 S ⊆ insert (n+1) l.toFinset := by
      intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hm
      · apply Finset.mem_insert_of_mem
        exact List.mem_toFinset.mpr (mem_terms_iff_index.mpr ⟨1, by decide, by omega, rfl⟩)
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
      obtain ⟨hj1, hjp⟩ := Finset.mem_Icc.mp hj
      by_cases he : j*t = n+1
      · exact Finset.mem_insert.mpr (.inl he)
      apply Finset.mem_insert_of_mem
      apply List.mem_toFinset.mpr
      by_contra fresh
      have hpositive : 0 < j*t := Nat.mul_pos hj1 htpos
      have gcd_mul (q : ℕ) (hq : 1 < t.gcd q) : 1 < (j*t).gcd q :=
        hq.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hpositive) <|
          Nat.dvd_gcd ((Nat.gcd_dvd_left t q).trans (dvd_mul_left t j)) (Nat.gcd_dvd_right t q))
      have hle := next_le hpositive fresh (gcd_mul _ hgn) he (gcd_mul _ hgp)
      rw [← hnext, ht] at hle
      have hlt := Nat.mul_lt_mul_of_pos_right (by omega : j < p) htpos
      omega
    have hle := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    rw [Finset.card_insert_of_notMem h1not, hS] at hle
    have hlen : l.toFinset.card ≤ k+2 := l.toFinset_card_le.trans (terms_length k).le
    omega

lemma at_prime_index {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    a p = p * (a (p-1)).minFac := by
  let k := p-3
  let l := terms k
  let prev := l.headD 0
  have hkp : k+3 = p := by dsimp [k]; omega
  have hprev : a (p-1) = prev := by
    rw [show p-1=k+2 by omega]
    exact a_head k
  have hnext : a p = next p l := by simpa only [hkp] using a_next k
  have hprev2 : 2 ≤ prev := terms_head_ge_two k
  have hcop : p.Coprime prev := hp.coprime_iff_not_dvd.mpr (fun h => by
    have := prime_factor_index (by omega : 1 ≤ p-1) hp (hprev ▸ h)
    omega)
  let q := prev.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega : prev ≠ 1)
  have hqprev : q ∣ prev := Nat.minFac_dvd _
  have hbig : p < p*q := by
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
  have hfresh : p*q ∉ l := by
    intro h
    obtain ⟨i, hi, hik, he⟩ := mem_terms_iff_index.mp h
    have hpi : p ∣ a i := he ▸ dvd_mul_right p q
    have := prime_factor_index hi hp hpi
    omega
  have hgpq : 1 < (p*q).gcd prev :=
    hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hq.pos))
      (Nat.dvd_gcd (dvd_mul_left q p) hqprev))
  rw [hprev]
  apply le_antisymm
  · rw [hnext]
    exact next_le (Nat.mul_pos hp.pos hq.pos) hfresh
      (by simpa [Nat.gcd_eq_right (dvd_mul_right p q)] using hp.one_lt) hbig.ne' hgpq
  · have spec := next_spec (l := l) hp3 hprev2
    rw [← hnext] at spec
    obtain ⟨hpos, _, hgn, _, hgp⟩ := spec
    have hpd : p ∣ a p := hp.dvd_iff_not_coprime.mpr fun he => hgn.ne' he.symm
    obtain ⟨t, ht⟩ := hpd
    change 1 < (a p).gcd prev at hgp
    rw [ht, Nat.Coprime.gcd_mul_left_cancel t hcop] at hgp
    have htpos : 0 < t := Nat.pos_of_mul_pos_left (ht ▸ hpos)
    have hle : q ≤ t :=
      (Nat.minFac_le_of_dvd hgp (Nat.gcd_dvd_right t prev)).trans
        (Nat.le_of_dvd htpos (Nat.gcd_dvd_left t prev))
    rw [ht]
    exact Nat.mul_le_mul_left p hle

/-- Every odd prime has at least one positive power in the sequence. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → p ≠ 2 → ∃ e k : ℕ, 0 < e ∧ p ^ e ∈ terms k

/-- Each attained positive power is followed somewhere in the range by a higher power. -/
def H2 : Prop := ∀ p e k : ℕ, p.Prime → 0 < e → p ^ e ∈ terms k →
  ∃ f j : ℕ, e < f ∧ p ^ f ∈ terms j

lemma powers_unbounded (seed : H1) (growth : H2) {p : ℕ} (hp : p.Prime)
    (B : ℕ) : ∃ e k : ℕ, B < p ^ e ∧ p ^ e ∈ terms k := by
  have aux (b : ℕ) : ∃ e k : ℕ, 0 < e ∧ b ≤ e ∧ p ^ e ∈ terms k := by
    induction b with
    | zero =>
      by_cases ht : p = 2
      · subst p
        exact ⟨2, 0, by decide, Nat.zero_le _, by decide⟩
      · obtain ⟨e, k, he, hk⟩ := seed p hp ht
        exact ⟨e, k, he, Nat.zero_le _, hk⟩
    | succ b ih =>
      obtain ⟨e, k, he, hb, hk⟩ := ih
      obtain ⟨f, j, hf, hj⟩ := growth p e k hp he hk
      exact ⟨f, j, by omega, by omega, hj⟩
  obtain ⟨e, k, _, hB, hk⟩ := aux B
  exact ⟨e, k, hB.trans_lt (Nat.lt_pow_self hp.one_lt), hk⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a366952.main := by
  intro seed growth
  refine ⟨a_maps_pos, a_inj_pos, ?_⟩
  intro m hm
  change 1 ≤ m at hm
  by_cases hm1 : m = 1
  · subst m
    exact ⟨1, by decide, by decide⟩
  have hp := Nat.minFac_prime hm1
  obtain ⟨k, hk⟩ := visit_of_unbounded_powers (fun j => by
    have hs := next_spec (show 3 ≤ j + 3 by omega) (terms_head_ge_two j)
    exact ⟨hs.2.2.1, hs.2.2.2.2⟩) (by omega : 1 < m) hp (Nat.minFac_dvd m)
      (powers_unbounded seed growth hp)
  obtain ⟨n, hn, _, heq⟩ := mem_terms_iff_index.mp hk
  exact ⟨n, hn, heq⟩

end OMA.R_oeis_a366952_R1
