import OMAStatements.S_oeis_a348846
import Mathlib

namespace OMA.R_oeis_a348846_R2

open OMA.S_oeis_a348846

private theorem gpf_le (n : ℕ) : greatestPrimeFactor n ≤ max 1 n := by
  apply max_le (le_max_left ..)
  exact Finset.sup_le fun p hp => (Nat.le_of_mem_primeFactors hp).trans (le_max_right ..)

private theorem gpf_mem {n : ℕ} (hn : 1 < n) : greatestPrimeFactor n ∈ n.primeFactors := by
  obtain ⟨r, prime, dvd⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have nonempty : n.primeFactors.Nonempty := ⟨r, Nat.mem_primeFactors.mpr ⟨prime, dvd, by omega⟩⟩
  obtain ⟨q, hq, eq⟩ := Finset.sup_mem_of_nonempty (f := id) nonempty
  have qp := Nat.prime_of_mem_primeFactors hq
  have form : greatestPrimeFactor n = q := by
    unfold greatestPrimeFactor
    rw [← eq]
    exact max_eq_right qp.one_le
  rw [form]
  exact hq

private theorem gpf_dvd (n : ℕ) : greatestPrimeFactor n ∣ n := by
  by_cases h : 1 < n
  · exact (Nat.mem_primeFactors.mp (gpf_mem h)).2.1
  · interval_cases n <;> simp [greatestPrimeFactor]

private theorem gpf_upper {p n : ℕ} (hp : p.Prime) (d : p ∣ n) (hn : n ≠ 0) :
    p ≤ greatestPrimeFactor n :=
  (Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, d, hn⟩)).trans (le_max_right ..)

private theorem gpf_prime (p : ℕ) (hp : p.Prime) : greatestPrimeFactor p = p := by
  simp [greatestPrimeFactor, hp.primeFactors, hp.one_le]

private theorem gpf_mul {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (small : ∀ q, q.Prime → q ∣ t → q ≤ p) : greatestPrimeFactor (p * t) = p := by
  have positive : 0 < p * t := Nat.mul_pos hp.pos ht
  refine le_antisymm (max_le hp.one_le (Finset.sup_le ?_))
    (gpf_upper hp (dvd_mul_right p t) positive.ne')
  intro q hq
  obtain ⟨qp, qd, _⟩ := Nat.mem_primeFactors.mp hq
  rcases qp.dvd_mul.mp qd with left | right
  · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq qp hp).mp left)
  · exact small q qp right

private theorem value_at_update (table : ℕ → Option ℕ) (i v : ℕ) :
    value (Function.update table i (some v)) i = v := by simp [value]

private theorem value_at_other (table : ℕ → Option ℕ) {i n : ℕ} (v : ℕ) (hne : n ≠ i) :
    value (Function.update table i (some v)) n = value table n := by
  simp [value, Function.update_of_ne hne]

private theorem preserves_divisors (table : ℕ → Option ℕ) (i : ℕ)
    (valid : ∀ n, value table n ∣ n) : ∀ n, value (process table i) n ∣ n := by
  intro n
  let recd := Function.update table i (some (value table i))
  have record_map (m : ℕ) : value recd m = value table m := by
    by_cases h : m = i
    · subst m
      exact value_at_update table i (value table i)
    · exact value_at_other table (value table i) h
  let target := chosenIndex recd i (value table i)
  let k := value recd target
  change value (Function.update recd target (some (k / greatestPrimeFactor k))) n ∣ n
  by_cases h : n = target
  · subst n
    rw [value_at_update]
    exact (Nat.div_dvd_of_dvd (gpf_dvd k)).trans (by simpa only [k, record_map] using valid target)
  · rw [value_at_other _ _ h, record_map]
    exact valid n

private theorem table_divides (i n : ℕ) : value (before i) n ∣ n := by
  induction i generalizing n with
  | zero => simp [before, value]
  | succ i ih =>
    by_cases hi : 2 ≤ i
    · simpa only [before, if_pos hi] using
        preserves_divisors (before i) i ih n
    · simpa [before, hi] using ih n

private theorem a_dvd (i : ℕ) : a i ∣ i := table_divides i i

private theorem from_sInf {S : Set ℕ} {n : ℕ} (positive : 0 < n) (h : sInf S = n) : n ∈ S := by
  by_cases existsElem : S.Nonempty
  · exact h ▸ Nat.sInf_mem existsElem
  · rw [Set.not_nonempty_iff_eq_empty.mp existsElem, Nat.sInf_empty] at h
    omega

private theorem odd_prime_does_not_divide_two {p : ℕ} (hp : p.Prime) (pOdd : p % 2 = 1) :
    ¬ p ∣ 2 := by
  intro divide
  have eq := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp divide
  omega

private theorem tagged_hit {table : ℕ → Option ℕ} {i k n p : ℕ} (hp : p.Prime)
    (pOdd : p % 2 = 1) (hn : 1 < n) (tag : greatestPrimeFactor n = p) (dvd : k ∣ i)
    (hit : chosenIndex table i k = n) : i = p ∨ greatestPrimeFactor k = p := by
  classical
  have pDiv : p ∣ n := tag ▸ gpf_dvd n
  have noTwo := odd_prime_does_not_divide_two hp pOdd
  unfold chosenIndex at hit
  split at hit
  · rename_i ip
    have pDivK : p ∣ k := (hp.dvd_mul.mp (hit ▸ pDiv)).resolve_left noTwo
    exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp ip).mp (pDivK.trans dvd)).symm
  · split at hit
    · have member := from_sInf (by omega : 0 < n) hit
      rcases member.2.1 with ⟨e, he⟩
      exact (noTwo (hp.dvd_of_dvd_pow (he ▸ pDiv))).elim
    · have member := from_sInf (by omega : 0 < n) hit
      have lower : p ≤ greatestPrimeFactor k := tag ▸ member.2.2.1
      have bigK : 1 < k := by
        have := hp.one_lt
        have := gpf_le k
        omega
      have primeK := Nat.prime_of_mem_primeFactors (gpf_mem bigK)
      have upper := gpf_upper primeK member.2.1 (by omega : n ≠ 0)
      exact Or.inr (le_antisymm (tag ▸ upper) lower)

/-- All positions before the last one are consecutive multiples of p. -/
private def rowIndex (p count last rank : ℕ) : ℕ :=
  p * (if rank = count then last else rank)

private theorem row_regular {p count last rank : ℕ} (h : rank < count) :
    rowIndex p count last rank = p * rank := by simp [rowIndex, h.ne]

private theorem row_final (p count last : ℕ) : rowIndex p count last count = p * last := by
  simp [rowIndex]

private theorem row_strict {p count last x y : ℕ} (hp : 0 < p) (lastRank : count ≤ last)
    (xy : x < y) (yBound : y ≤ count) : rowIndex p count last x < rowIndex p count last y := by
  rw [row_regular (xy.trans_le yBound)]
  by_cases endRow : y = count
  · subst y
    rw [row_final]
    exact Nat.mul_lt_mul_of_pos_left (xy.trans_le lastRank) hp
  · rw [row_regular (lt_of_le_of_ne yBound endRow)]
    exact Nat.mul_lt_mul_of_pos_left xy hp

private theorem row_inj {p count last x y : ℕ} (hp : 0 < p) (endRank : count ≤ last)
    (hx : x ≤ count) (hy : y ≤ count) (eq : rowIndex p count last x = rowIndex p count last y) :
    x = y := by
  rcases lt_trichotomy x y with less | equal | greater
  · exact ((row_strict hp endRank less hy).ne eq).elim
  · exact equal
  · exact ((row_strict hp endRank greater hx).ne eq.symm).elim

private theorem row_le {p count last x y : ℕ} (hp : 0 < p) (endRank : count ≤ last)
    (xy : x ≤ y) (hy : y ≤ count) : rowIndex p count last x ≤ rowIndex p count last y := by
  rcases lt_or_eq_of_le xy with h | rfl
  · exact (row_strict hp endRank h hy).le
  · rfl

/-- An even-ranked entry is reduced at the preceding stage. An odd-ranked
entry holds its original value and is recorded at its own stage. -/
private def rowStatus (p count last time rank : ℕ) : Option ℕ :=
  if rank % 2 = 0 then
    if rowIndex p count last (rank - 1) < time then some rank else none
  else if rowIndex p count last rank < time then some (rowIndex p count last rank) else none

private theorem ordinary_selects {table : ℕ → Option ℕ} {i k p n : ℕ}
    (notPrime : ¬ i.Prime) (notPower : ¬ ∃ e : ℕ, k = 2 ^ e)
    (tag : greatestPrimeFactor k = p) (above : k < n) (dvd : p ∣ n)
    (upper : greatestPrimeFactor n ≤ p) (empty : table n = none)
    (minimal : ∀ m, k < m → p ∣ m → greatestPrimeFactor m ≤ p → table m = none → n ≤ m) :
    chosenIndex table i k = n := by
  classical
  unfold chosenIndex
  rw [if_neg notPrime, if_neg notPower]
  simp only [tag]
  let S : Set ℕ := {m | k < m ∧ p ∣ m ∧ greatestPrimeFactor m ≤ p ∧ table m = none}
  change sInf S = n
  have member : n ∈ S := ⟨above, dvd, upper, empty⟩
  have first : sInf S ∈ S := Nat.sInf_mem ⟨n, member⟩
  exact le_antisymm (Nat.sInf_le member) (minimal _ first.1 first.2.1 first.2.2.1 first.2.2.2)

private theorem earlier_pair_targets {p count last i j : ℕ}
    (hp : p.Prime) (pOdd : p % 2 = 1) (_countBig : 3 ≤ count) (countOdd : count % 2 = 1)
    (endRank : count ≤ last) (hj : 1 ≤ j) (inside : j < count) (oddRank : j % 2 = 1)
    (stage : i = rowIndex p count last j)
    (selected : value (before i) i = i)
    (available : before i (rowIndex p count last (j + 1)) = none)
    (tags : ∀ t, 1 ≤ t → t ≤ count → greatestPrimeFactor (rowIndex p count last t) = p)
    (cover : ∀ n, 1 < n → n < p * last → greatestPrimeFactor n = p →
      ∃ t, 1 ≤ t ∧ t < count ∧ rowIndex p count last t = n) :
    chosenIndex (Function.update (before i) i (some (value (before i) i)))
      i (value (before i) i) = rowIndex p count last (j + 1) := by
  classical
  have nextInside : j + 1 < count := by omega
  have nextAbove : i < rowIndex p count last (j + 1) := by
    rw [stage]
    exact row_strict hp.pos endRank (by omega) (by omega)
  by_cases first : j = 1
  · subst j
    rw [row_regular (by omega : 1 < count), mul_one] at stage
    subst i
    simp [chosenIndex, hp, selected, row_regular (by omega : 1 + 1 < count), Nat.mul_comm]
  have notPrime : ¬ i.Prime := by
    rw [stage, row_regular inside]
    intro hi
    have eq := (Nat.prime_dvd_prime_iff_eq hp hi).mp (dvd_mul_right p j)
    have hmul : p * 1 < p * j := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    omega
  have nDiv : p ∣ i := by rw [stage, row_regular inside]; exact dvd_mul_right p j
  have notPower : ¬ ∃ e : ℕ, i = 2 ^ e := by
    rintro ⟨e, he⟩
    exact odd_prime_does_not_divide_two hp pOdd (hp.dvd_of_dvd_pow (he ▸ nDiv))
  rw [selected]
  apply ordinary_selects notPrime notPower (stage ▸ tags j hj inside.le) nextAbove
  · rw [row_regular nextInside]
    exact dvd_mul_right p (j+1)
  · exact (tags (j+1) (by omega) nextInside.le).le
  · rw [Function.update_of_ne nextAbove.ne', available]
  · intro m mn md mq _
    have pos : 1 < m := by
      have sym := Nat.mul_le_mul_left p hj
      rw [mul_one] at sym
      have iEq := stage.trans (row_regular inside)
      omega
    by_contra! lack
    have mBound : m < p * last := lack.trans_le
      ((row_le hp.pos endRank nextInside.le le_rfl).trans_eq (row_final p count last))
    have mTag := le_antisymm mq (gpf_upper hp md (by omega))
    obtain ⟨t, ht, tInside, tAt⟩ := cover m pos mBound mTag
    have ltT : j < t := by
      by_contra! op
      have := row_le hp.pos endRank op inside.le
      omega
    have ltNext : t < j + 1 := by
      by_contra! op
      have := row_le hp.pos endRank op tInside.le
      omega
    omega

private theorem complete_row {p count last : ℕ} (hp : p.Prime) (pOdd : p % 2 = 1)
    (countBig : 3 ≤ count) (countOdd : count % 2 = 1) (endRank : count ≤ last)
    (tags : ∀ t, 1 ≤ t → t ≤ count → greatestPrimeFactor (rowIndex p count last t) = p)
    (cover : ∀ n, 1 < n → n < p * last → greatestPrimeFactor n = p →
      ∃ t, 1 ≤ t ∧ t < count ∧ rowIndex p count last t = n)
    (origin : ∀ i, 2 ≤ i → i < p * last → greatestPrimeFactor (a i) = p →
      greatestPrimeFactor i = p)
    (evenFree : ∀ t, 1 ≤ t → t < count → t % 2 = 0 → ¬ p ∣ t) :
    ∀ i, i ≤ p * last → ∀ t, 1 ≤ t → t ≤ count →
      before i (rowIndex p count last t) = rowStatus p count last i t := by
  classical
  have first : rowIndex p count last 1 = p := by
    rw [row_regular (by omega : 1 < count), mul_one]
  have lower {r : ℕ} (hr : 1 ≤ r) (rc : r ≤ count) : 2 ≤ rowIndex p count last r := by
    have ge := row_le hp.pos endRank hr rc
    change rowIndex p count last 1 ≤ rowIndex p count last r at ge
    rw [first] at ge
    exact hp.two_le.trans ge
  have start_empty {time t : ℕ} (small : time ≤ 2) (ht : 1 ≤ t) (tc : t ≤ count) :
      rowStatus p count last time t = none := by
    by_cases e : t % 2 = 0
    · have prev := lower (r := t-1) (by omega) (by omega)
      simp [rowStatus, e, show ¬ rowIndex p count last (t-1) < time by omega]
    · have here := lower ht tc
      simp [rowStatus, e, show ¬ rowIndex p count last t < time by omega]
  intro i
  induction i with
  | zero =>
    intro _ t ht tc
    exact (start_empty (by omega) ht tc).symm
  | succ i ih =>
    intro ib t ht tc
    have ib' : i < p * last := by omega
    have old (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ count) :
        before i (rowIndex p count last j) = rowStatus p count last i j :=
      ih ib'.le j hj jc
    by_cases inactive : ¬ 2 ≤ i
    · rw [before, if_neg inactive, old t ht tc, start_empty (by omega) ht tc,
        start_empty (by omega) ht tc]
    have active : 2 ≤ i := by omega
    let k := value (before i) i
    let recorded := Function.update (before i) i (some k)
    let target := chosenIndex recorded i k
    have at_own (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ count) (atStage : i = rowIndex p count last j) :
        k = if j % 2 = 0 then j else rowIndex p count last j := by
      change value (before i) i = _
      have current := congrArg (value (before i)) atStage
      rw [current, value, old j hj jc]
      by_cases parity : j % 2 = 0
      · have prev : rowIndex p count last (j-1) < i := by
          rw [atStage]
          exact row_strict hp.pos endRank (by omega) jc
        simp [rowStatus, parity, prev]
      · simp [rowStatus, parity, atStage]
    have selects (j : ℕ) (hj : 1 ≤ j) (jc : j < count) (oddJ : j % 2 = 1)
        (atStage : i = rowIndex p count last j) : target = rowIndex p count last (j+1) := by
      have available : before i (rowIndex p count last (j+1)) = none := by
        rw [old (j+1) (by omega) (by omega)]
        rw [rowStatus, if_pos (show (j+1)%2 = 0 by omega), show j + 1 - 1 = j by omega, ← atStage]
        simp
      have ki : k = i := by
        rw [at_own j hj jc.le atStage, if_neg (by omega), ← atStage]
      exact earlier_pair_targets hp pOdd countBig countOdd endRank hj jc oddJ atStage ki available tags cover
    have hit_rule (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ count) :
        target = rowIndex p count last j ↔ ∃ r, 1 ≤ r ∧ r < count ∧ r % 2 = 1 ∧ i = rowIndex p count last r ∧ j = r+1 := by
      constructor
      · intro hit
        have targetLarge : 1 < rowIndex p count last j := lower hj jc
        have why := tagged_hit hp pOdd targetLarge (tags j hj jc) (a_dvd i) hit
        obtain ⟨r, hr, rc, atStage⟩ : ∃ r, 1 ≤ r ∧ r < count ∧ i = rowIndex p count last r := by
          rcases why with stage1 | group
          · exact ⟨1, by omega, by omega, stage1.trans first.symm⟩
          · obtain ⟨r, hr, rc, whereAt⟩ := cover i (by omega) ib' (origin i active ib' group)
            exact ⟨r, hr, rc, whereAt.symm⟩
        have oddR : r % 2 = 1 := by
          by_contra! hEven
          have e : r % 2 = 0 := by omega
          rcases why with stage1 | group
          · have eq : rowIndex p count last r = rowIndex p count last 1 := atStage.symm.trans (stage1.trans first.symm)
            have rOne := row_inj hp.pos endRank rc.le (by omega : 1 ≤ count) eq
            omega
          · have keq : k = r := by simp [at_own r hr rc.le atStage, e]
            have tagR : greatestPrimeFactor r = p := keq ▸ group
            exact (evenFree r hr rc e) (tagR ▸ gpf_dvd r)
        have same := hit.symm.trans (selects r hr rc oddR atStage)
        exact ⟨r, hr, rc, oddR, atStage, row_inj hp.pos endRank jc (by omega) same⟩
      · rintro ⟨r, hr, rc, oddR, atStage, rfl⟩
        exact selects r hr rc oddR atStage
    rw [before, if_pos active]
    change Function.update recorded target
      (some (value recorded target / greatestPrimeFactor (value recorded target))) (rowIndex p count last t) = _
    by_cases parity : t % 2 = 0
    · have prevPos : 1 ≤ t-1 := by omega
      have prevLt : t-1 < count := by omega
      have prevOdd : (t-1)%2 = 1 := by omega
      have order : rowIndex p count last (t-1) < rowIndex p count last t :=
        row_strict hp.pos endRank (by omega) tc
      by_cases hit : target = rowIndex p count last t
      · obtain ⟨r, hr, rc, oddR, atStage, tEq⟩ := (hit_rule t ht tc).mp hit
        have prevEq : t-1 = r := by omega
        have now : rowIndex p count last (t-1) = i := by rw [prevEq, ← atStage]
        have recdEmpty : recorded (rowIndex p count last t) = none := by
          change Function.update (before i) i (some k) (rowIndex p count last t) = none
          rw [Function.update_of_ne (ne_of_gt (show i < rowIndex p count last t by omega)), old t ht tc]
          simp [rowStatus, parity, now]
        have valueKnown : value recorded (rowIndex p count last t) = rowIndex p count last t := by simp [value, recdEmpty]
        have tInside : t < count := by omega
        rw [hit, Function.update_self, valueKnown, tags t ht tc]
        rw [row_regular tInside, Nat.mul_div_cancel_left _ hp.pos]
        simp [rowStatus, parity, now]
      · have notPrev : i ≠ rowIndex p count last (t-1) := by
          intro h
          exact hit ((hit_rule t ht tc).mpr ⟨t-1, prevPos, prevLt, prevOdd, h, by omega⟩)
        rw [Function.update_of_ne (Ne.symm hit)]
        have unchanged : recorded (rowIndex p count last t) = before i (rowIndex p count last t) := by
          change Function.update (before i) i (some k) (rowIndex p count last t) = before i (rowIndex p count last t)
          by_cases own : rowIndex p count last t = i
          · have self : Function.update (before i) i (some k) (rowIndex p count last t) = some k := by
              rw [own, Function.update_self]
            rw [self, old t ht tc]
            have prevBefore : rowIndex p count last (t-1) < i := by omega
            simp [rowStatus, parity, prevBefore, at_own t ht tc own.symm]
          · exact Function.update_of_ne own _ _
        rw [unchanged, old t ht tc]
        simp [rowStatus, parity, show (rowIndex p count last (t-1) < i + 1) ↔ rowIndex p count last (t-1) < i by omega]
    · have notTarget : target ≠ rowIndex p count last t := by
        intro h
        obtain ⟨r, _, _, oddR, _, eq⟩ := (hit_rule t ht tc).mp h
        omega
      rw [Function.update_of_ne notTarget.symm]
      change Function.update (before i) i (some k) (rowIndex p count last t) = _
      by_cases own : rowIndex p count last t = i
      · rw [own, Function.update_self, at_own t ht tc own.symm]
        simp [rowStatus, parity, own]
      · rw [Function.update_of_ne own, old t ht tc]
        simp [rowStatus, parity, show (rowIndex p count last t < i+1) ↔ rowIndex p count last t < i by omega]



private theorem no_small_even_multiple {p t : ℕ} (pOdd : p % 2 = 1)
    (ht : 1 ≤ t) (upper : t < 2*p) (evenT : t%2 = 0) : ¬ p ∣ t := by
  rintro ⟨m, hm⟩
  have mPos : 0 < m := by
    by_contra! eq
    obtain rfl : m = 0 := by omega
    simp at hm
    omega
  have posP : 0 < p := by omega
  have mSmall : m < 2 := by
    by_contra! tooBig
    have v := Nat.mul_le_mul_left p tooBig
    omega
  have one : m = 1 := by omega
  rw [one, mul_one] at hm
  omega

private theorem two_prime_divisors {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (different : p ≠ q) (dp : p ∣ n) (dq : q ∣ n) : p*q ∣ n :=
  Nat.Coprime.mul_dvd_of_dvd_of_dvd ((Nat.coprime_primes hp hq).mpr different) dp dq

private theorem ordinal_inhabits_bound {p count last t : ℕ} (pPos : 0 < p)
    (endRank : count ≤ last) (tBound : t ≤ count) : rowIndex p count last t ≤ p * last :=
  (row_le pPos endRank tBound le_rfl).trans_eq (row_final p count last)

private theorem fixed_on_odd_rank {p count last t : ℕ} (pPos : 0 < p)
    (endRank : count ≤ last) (positive : 1 ≤ t) (tBound : t ≤ count) (oddRank : t % 2 = 1)
    (state : ∀ i, i ≤ p*last → ∀ j, 1 ≤ j → j ≤ count →
      before i (rowIndex p count last j) = rowStatus p count last i j) :
    a (rowIndex p count last t) = rowIndex p count last t := by
  have beforeSelf := state _ (ordinal_inhabits_bound pPos endRank tBound) t positive tBound
  simp [a, value, beforeSelf, rowStatus, show t%2 ≠ 0 by omega]

private theorem standard_row_state {p : ℕ} (hp : p.Prime) (pOdd : p%2 = 1) :
    ∀ i, i ≤ p*p → ∀ j, 1 ≤ j → j ≤ p →
      before i (rowIndex p p p j) = rowStatus p p p i j := by
  have pBig : 3 ≤ p := by have := hp.two_le; omega
  have tags (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ p) :
      greatestPrimeFactor (rowIndex p p p j) = p := by
    have index : rowIndex p p p j = p*j := by
      unfold rowIndex
      split <;> simp_all
    rw [index]
    refine gpf_mul hp hj (fun q qp d => ?_)
    exact (Nat.le_of_dvd hj d).trans jc
  have cover (n : ℕ) (nPos : 1 < n) (bound : n < p*p) (tag : greatestPrimeFactor n = p) :
      ∃ j, 1 ≤ j ∧ j < p ∧ rowIndex p p p j = n := by
    obtain ⟨j, hj⟩ : p ∣ n := tag ▸ gpf_dvd n
    have pos : 1 ≤ j := by
      by_contra! h
      have z : j = 0 := by omega
      simp [z] at hj
      omega
    have jc : j < p := by
      by_contra! h
      have v := Nat.mul_le_mul_left p h
      omega
    exact ⟨j, pos, jc, (row_regular jc).trans hj.symm⟩
  have origin (i : ℕ) (iPos : 2 ≤ i) (bound : i < p*p)
      (tag : greatestPrimeFactor (a i) = p) : greatestPrimeFactor i = p := by
    have di : p ∣ i := (tag ▸ gpf_dvd (a i)).trans (a_dvd i)
    apply le_antisymm _ (gpf_upper hp di (by omega))
    by_contra! large
    have qPrime := Nat.prime_of_mem_primeFactors (gpf_mem (show 1 < i by omega))
    have d := two_prime_divisors hp qPrime large.ne di (gpf_dvd i)
    have dBound := Nat.le_of_dvd (by omega : 0 < i) d
    have cmp := Nat.mul_le_mul_left p large.le
    omega
  exact complete_row hp pOdd pBig pOdd le_rfl tags cover origin
    (fun j hj jc e => no_small_even_multiple pOdd hj (by omega) e)

/-- Up to p², all the odd multiples of p survive to their stages. -/
private theorem odd_multiples_below_square {p t : ℕ} (hp : p.Prime) (pOdd : p%2 = 1)
    (positive : 1 ≤ t) (tBound : t ≤ p) (oddRank : t%2 = 1) : a (p*t) = p*t := by
  have state := standard_row_state hp pOdd
  have fixed := fixed_on_odd_rank hp.pos (show p ≤ p from le_rfl) positive tBound oddRank state
  by_cases terminal : t = p
  · simpa [rowIndex, terminal] using fixed
  · simpa [rowIndex, terminal] using fixed

private theorem two_or_more_multiple {d n : ℕ} (_hd : 0 < d) (hn : 0 < n) (dvd : d ∣ n)
    (bound : n < d*2) : n = d := by
  obtain ⟨k, hk⟩ := dvd
  have kPos : 0 < k := by
    by_contra! h
    have eq : k = 0 := by omega
    simp [eq] at hk
    omega
  have kSmall : k < 2 := by
    by_contra! h
    have cmp := Nat.mul_le_mul_left d h
    omega
  have kOne : k = 1 := by omega
  simpa [kOne] using hk

private theorem gpf_extend {p t : ℕ} (hp : p.Prime) (positive : 1 ≤ t) (bound : t ≤ 2*p)
    (largeComposite : p < t → ¬ t.Prime) : greatestPrimeFactor (p*t) = p := by
  refine gpf_mul hp positive (fun q qp d => ?_)
  by_contra! h
  have qBig : t < q*2 := by omega
  have equal := two_or_more_multiple qp.pos positive d qBig
  exact largeComposite (equal ▸ h) (equal.symm ▸ qp)

private theorem large_even_composite {n : ℕ} (large : 3 ≤ n) (evenN : n%2 = 0) :
    ¬ n.Prime := by
  intro h
  have := h.eq_two_or_odd
  omega

/-- The first surviving entry above p² occurs at this multiplier. -/
private noncomputable def endpoint (p : ℕ) : ℕ := by
  classical
  exact if (p+2).Prime then p+3 else p+2

private theorem endpoint_bounds {p : ℕ} (hp : 3 ≤ p) :
    p+2 ≤ endpoint p ∧ endpoint p ≤ 2*p := by
  classical
  unfold endpoint
  split <;> omega

private theorem endpoint_composite {p : ℕ} (pOdd : p%2 = 1) (hp : 3 ≤ p) :
    ¬ (endpoint p).Prime := by
  classical
  unfold endpoint
  split
  · exact large_even_composite (by omega) (by omega)
  · assumption

private theorem sharp_lower_witness {p : ℕ} (hp : p.Prime) (pOdd : p%2 = 1) :
    IsLeast {n | n ∈ fixedPoints p ∧ p^2 < n} (p * endpoint p) := by
  classical
  have pBig : 3 ≤ p := by have := hp.two_le; omega
  let last := endpoint p
  have finish := endpoint_bounds pBig
  have low : p+2 ≤ last := finish.1
  have high : last ≤ 2*p := finish.2
  have tags (j : ℕ) (hj : 1 ≤ j) (jc : j ≤ p+2) :
      greatestPrimeFactor (rowIndex p (p+2) last j) = p := by
    by_cases final : j = p+2
    · subst j
      rw [row_final]
      exact gpf_extend hp (by omega) high (fun _ => endpoint_composite pOdd pBig)
    · have regular : j < p+2 := by omega
      rw [row_regular regular]
      apply gpf_extend hp hj (by omega)
      intro high
      have eq : j = p+1 := by omega
      exact large_even_composite (by omega) (by omega)
  have cover (n : ℕ) (nPos : 1 < n) (bound : n < p*last) (tag : greatestPrimeFactor n = p) :
      ∃ j, 1 ≤ j ∧ j < p+2 ∧ rowIndex p (p+2) last j = n := by
    obtain ⟨j, hj⟩ : p ∣ n := tag ▸ gpf_dvd n
    have pos : 1 ≤ j := by
      by_contra! h
      have z : j = 0 := by omega
      simp [z] at hj
      omega
    have below : j < last := by
      by_contra! h
      have v := Nat.mul_le_mul_left p h
      omega
    have regular : j < p+2 := by
      by_contra! h
      have casePrime : (p+2).Prime := by
        by_contra notP
        have lastEq : last = p+2 := by simp [last, endpoint, notP]
        omega
      have lastEq : last = p+3 := by simp [last, endpoint, casePrime]
      have eq : j = p+2 := by omega
      have div : p+2 ∣ n := by rw [hj, eq]; exact dvd_mul_left (p+2) p
      have upper := gpf_upper casePrime div (by omega)
      omega
    exact ⟨j, pos, regular, (row_regular regular).trans hj.symm⟩
  have origin (i : ℕ) (iPos : 2 ≤ i) (bound : i < p*last)
      (tag : greatestPrimeFactor (a i) = p) : greatestPrimeFactor i = p := by
    have di : p ∣ i := (tag ▸ gpf_dvd (a i)).trans (a_dvd i)
    apply le_antisymm _ (gpf_upper hp di (by omega))
    by_contra! large
    let q := greatestPrimeFactor i
    have qPrime : q.Prime := Nat.prime_of_mem_primeFactors (gpf_mem (show 1 < i by omega))
    have pq : p < q := large
    have d := two_prime_divisors hp qPrime pq.ne di (gpf_dvd i)
    have short : i < (p*q)*2 := calc
      _ < p*last := bound
      _ ≤ p*(2*p) := Nat.mul_le_mul_left p high
      _ ≤ p*(2*q) := Nat.mul_le_mul_left p (by omega)
      _ = (p*q)*2 := by ring
    have eq := two_or_more_multiple (Nat.mul_pos hp.pos qPrime.pos) (by omega) d short
    have qOdd : q%2 = 1 := qPrime.eq_two_or_odd.resolve_left (by omega)
    have unchanged : a i = i := by
      rw [eq, mul_comm p q]
      exact odd_multiples_below_square qPrime qOdd hp.one_le pq.le pOdd
    rw [unchanged] at tag
    exact pq.ne tag.symm
  have state := complete_row hp pOdd (show 3 ≤ p+2 by omega) (show (p+2)%2=1 by omega) low
    tags cover origin (fun j hj jc e => no_small_even_multiple pOdd hj (by omega) e)
  have fixed := fixed_on_odd_rank hp.pos low (show 1 ≤ p+2 by omega) le_rfl
    (show (p+2)%2=1 by omega) state
  rw [row_final] at fixed
  constructor
  · refine ⟨⟨fixed, gpf_extend hp (by omega) high (fun _ => endpoint_composite pOdd pBig)⟩, ?_⟩
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
  · intro n hn
    obtain ⟨⟨survives, tag⟩, above⟩ := hn
    change p * last ≤ n
    by_contra! smaller
    have nPos : 1 < n := by
      have p2 : 3 ≤ p*p := by nlinarith
      rw [pow_two] at above
      omega
    obtain ⟨j, hj, jc, atRank⟩ := cover n nPos smaller tag
    have nEq : n = p*j := atRank.symm.trans (row_regular jc)
    have jBig : p<j := by
      by_contra! smallJ
      have cmp := Nat.mul_le_mul_left p smallJ
      rw [pow_two] at above
      omega
    have next : j=p+1 := by omega
    have evenJ : j%2=0 := by omega
    have earlier : rowIndex p (p+2) last (j-1) < n := by
      rw [← atRank]
      exact row_strict hp.pos low (by omega) jc.le
    have table := state n smaller.le j hj jc.le
    rw [rowStatus, if_pos evenJ, if_pos earlier, atRank] at table
    have reduced : a n = j := by simp [a, value, table]
    have jLt : j < n := by rw [nEq]; nlinarith
    exact jLt.ne (reduced.symm.trans survives)

private noncomputable def recordedAt (i : ℕ) : ℕ → Option ℕ :=
  Function.update (before i) i (some (a i))

private noncomputable def targetAt (i : ℕ) : ℕ :=
  chosenIndex (recordedAt i) i (a i)

private theorem next_table {i : ℕ} (active : 2 ≤ i) :
    before (i+1) = Function.update (recordedAt i) (targetAt i)
      (some (value (recordedAt i) (targetAt i) / greatestPrimeFactor (value (recordedAt i) (targetAt i)))) := by
  rw [before, if_pos active]
  rfl

private theorem value_after_record (i n : ℕ) : value (recordedAt i) n = value (before i) n := by
  by_cases eq : n = i
  · subst n
    exact value_at_update _ _ _
  · exact value_at_other _ _ eq

private theorem record_empty_of_other {i n : ℕ} (diff : n ≠ i)
    (h : before i n = none) : recordedAt i n = none := by
  rwa [recordedAt, Function.update_of_ne diff]

private theorem empty_before_record {i n : ℕ} (h : recordedAt i n = none) : before i n = none := by
  by_cases same : n = i
  · subst n
    simp [recordedAt] at h
  · rwa [recordedAt, Function.update_of_ne same] at h

private theorem ever_occupied {i j n : ℕ} (early : i ≤ j) (someEntry : before i n ≠ none) :
    before j n ≠ none := by
  induction j, early using Nat.le_induction with
  | base => exact someEntry
  | succ j hj ih =>
    by_cases active : 2 ≤ j
    · rw [next_table active]
      by_cases target : n = targetAt j
      · rw [target, Function.update_self]
        simp
      · rw [Function.update_of_ne target]
        exact fun h => ih (empty_before_record h)
    · simpa [before, active] using ih

private theorem occupied_after_hit {i : ℕ} (active : 2 ≤ i) : before (i+1) (targetAt i) ≠ none := by
  rw [next_table active, Function.update_self]
  simp

private theorem entry_smaller_after_reduction {v n : ℕ} (hn : 1<n) (hv : v≤n) :
    v / greatestPrimeFactor v < n := by
  by_cases large : 1 < v
  · have prime := Nat.prime_of_mem_primeFactors (gpf_mem large)
    exact (Nat.div_lt_self (by omega) prime.one_lt).trans_le hv
  · exact (Nat.div_le_self ..).trans_lt (by omega)

private theorem before_unseen_or_small {n : ℕ} (large : 1 < n) :
    ∀ i ≤ n, before i n = none ∨ ∃ v < n, before i n = some v := by
  intro i
  induction i with
  | zero =>
    intro _
    exact Or.inl rfl
  | succ i ih =>
    intro bound
    have earlier : i < n := by omega
    by_cases active : 2 ≤ i
    · rw [next_table active]
      by_cases hit : n = targetAt i
      · right
        have hv : value (recordedAt i) n ≤ n := by
          rw [value_after_record]
          exact Nat.le_of_dvd (by omega) (table_divides ..)
        let v := value (recordedAt i) n
        refine ⟨v / greatestPrimeFactor v, entry_smaller_after_reduction large hv, ?_⟩
        rw [hit, Function.update_self]
        simp only [v, hit]
      · rw [Function.update_of_ne hit, recordedAt, Function.update_of_ne (by omega : n ≠ i)]
        exact ih earlier.le
    · simpa [before, active] using ih earlier.le

private theorem fixed_is_empty_earlier {n i : ℕ} (large : 1 < n) (early : i ≤ n) (fixed : a n = n) :
    before i n = none := by
  have empty : before n n = none := by
    rcases before_unseen_or_small large n le_rfl with empty | ⟨v, smaller, found⟩
    · exact empty
    · have eq : a n = v := by simp [a, value, found]
      exact (smaller.ne (eq.symm.trans fixed)).elim
  by_contra h
  exact ever_occupied early h empty

private theorem even_multiples_below_square {q t : ℕ} (qp : q.Prime) (qOdd : q%2=1)
    (positive : 1 ≤ t) (tBound : t < q) (parity : t%2=0) : a (q*t) = t := by
  have st := standard_row_state qp qOdd
  have time : q*t ≤ q*q := Nat.mul_le_mul_left q tBound.le
  have earlier : rowIndex q q q (t-1) < q*t := by
    rw [← row_regular (p := q) (last := q) tBound]
    exact row_strict qp.pos le_rfl (by omega) tBound.le
  have known := st _ time t positive tBound.le
  rw [row_regular tBound, rowStatus, if_pos parity, if_pos earlier] at known
  simp [a, value, known]

/-- Each sufficiently large prime q yields an external trigger for class p at stage 2pq. -/
private theorem exterior_trigger {p q n : ℕ} (hp : p.Prime) (pOdd : p % 2=1)
    (hq : q.Prime) (qBig : 2*p<q) (beforeN : 2*p*q<n)
    (nTag : greatestPrimeFactor n=p) (fixed : a n=n) :
    let i := 2*p*q
    let t := targetAt i
    t ≤ n ∧ 1 < t ∧ greatestPrimeFactor t = p ∧ recordedAt i t = none := by
  classical
  dsimp only
  let i := 2*p*q
  let t := targetAt i
  change t ≤ n ∧ 1 < t ∧ greatestPrimeFactor t=p ∧ recordedAt i t=none
  have noTwo := odd_prime_does_not_divide_two hp pOdd
  have qOdd : q%2=1 := hq.eq_two_or_odd.resolve_left (by have := hp.two_le; omega)
  have pBig : 2 ≤ p := hp.two_le
  have timeP : 2*p ≤ i := by
    dsimp [i]
    simpa only [mul_one] using Nat.mul_le_mul_left (2*p) hq.one_le
  have valI : a i = 2*p := by
    rw [show i=q*(2*p) by unfold i; ring]
    exact even_multiples_below_square hq qOdd (by omega) qBig (by omega)
  have notPrime : ¬i.Prime := by
    intro prime
    have d : 2∣i := by dsimp [i]; exact (dvd_mul_right 2 p).trans (dvd_mul_right _ _)
    have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two prime).mp d
    omega
  have notPower : ¬∃ e : ℕ, a i = 2^e := by
    rw [valI]
    rintro ⟨e, eq⟩
    have d : p ∣ 2^e := by rw [← eq]; exact dvd_mul_left _ _
    exact noTwo (hp.dvd_of_dvd_pow d)
  have valGpf : greatestPrimeFactor (a i)=p := by
    rw [valI, mul_comm 2 p]
    apply gpf_mul hp (by decide)
    intro r rp dr
    exact (Nat.le_of_dvd (by decide : 0 < 2) dr).trans pBig
  have empty : recordedAt i n = none :=
    record_empty_of_other (by omega) (fixed_is_empty_earlier (by omega) (by omega) fixed)
  let S : Set ℕ := {m | a i < m ∧ p ∣ m ∧ greatestPrimeFactor m ≤ p ∧ recordedAt i m = none}
  have teq : t = sInf S := by
    unfold t targetAt chosenIndex
    rw [if_neg notPrime, if_neg notPower, valGpf]
  have nS : n ∈ S := ⟨by omega, nTag ▸ gpf_dvd n, nTag.le, empty⟩
  have ts : t ∈ S := teq.symm ▸ Nat.sInf_mem ⟨n,nS⟩
  obtain ⟨low, dvd, up, openCol⟩ := ts
  have tBig : 1<t := by omega
  exact ⟨teq ▸ Nat.sInf_le nS, tBig, le_antisymm up (gpf_upper hp dvd (by omega)), openCol⟩

private def groupColumns (p n : ℕ) : Finset ℕ :=
  (Finset.Icc 2 n).filter fun m => greatestPrimeFactor m = p

private def externalPrimes (p m : ℕ) : Finset ℕ :=
  (Finset.Ioc (2*p) (2*m)).filter Nat.Prime

private theorem trigger_count_bound {p n m : ℕ} (hp : p.Prime) (pOdd : p%2=1)
    (room : 2*p*(2*m)<n) (tag : greatestPrimeFactor n=p) (fixed : a n=n) :
    (externalPrimes p m).card ≤ (groupColumns p n).card := by
  classical
  let f := fun q : ℕ => targetAt (2*p*q)
  have hits (q) (hq : q ∈ externalPrimes p m) :
      f q ≤ n ∧ 1 < f q ∧ greatestPrimeFactor (f q)=p ∧ recordedAt (2*p*q) (f q)=none := by
    rcases Finset.mem_filter.mp hq with ⟨range, prime⟩
    rcases Finset.mem_Ioc.mp range with ⟨qBig,qUpper⟩
    exact exterior_trigger hp pOdd prime qBig
      ((Nat.mul_le_mul_left _ qUpper).trans_lt room) tag fixed
  have noCollision (q r : ℕ) (hq : q ∈ externalPrimes p m) (hr : r ∈ externalPrimes p m)
      (order : q < r) : f q ≠ f r := by
    intro equal
    have q2 : 2 ≤ q := (Finset.mem_filter.mp hq).2.two_le
    have pos : 0 < 2*p := by have := hp.pos; positivity
    have stageFirst : 2 ≤ 2*p*q := by
      have ge := Nat.mul_le_mul_right q (show 1 ≤ 2*p from pos)
      rw [one_mul] at ge
      omega
    have strict := Nat.mul_lt_mul_of_pos_left order pos
    have occupied := ever_occupied (show 2*p*q+1 ≤ 2*p*r by omega) (occupied_after_hit stageFirst)
    have untouched := empty_before_record (hits r hr).2.2.2
    apply occupied
    change before (2*p*r) (f q) = none
    rw [equal]
    exact untouched
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro q hq
    obtain ⟨high,low,classEq,_⟩ := hits q hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨low,high⟩, classEq⟩
  · intro q hq r hr same
    rcases lt_trichotomy q r with earlier | eq | later
    · exact (noCollision q r hq hr earlier same).elim
    · exact eq
    · exact (noCollision r q hr hq later same.symm).elim

private def smallPrimes (m : ℕ) : Finset ℕ :=
  (Finset.range (2*m+1)).filter Nat.Prime

private theorem large_primes_discarded (p m : ℕ) :
    (smallPrimes m).card ≤ (externalPrimes p m).card + (2*p+1) := by
  classical
  have sub : smallPrimes m ⊆ externalPrimes p m ∪ Finset.range (2*p+1) := by
    intro q hq
    rcases Finset.mem_filter.mp hq with ⟨range, prime⟩
    have bound := Finset.mem_range.mp range
    by_cases small : q ≤ 2*p
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, prime⟩)
  have unionBound := Finset.card_union_le (externalPrimes p m) (Finset.range (2*p+1))
  exact (Finset.card_le_card sub).trans (by simpa using unionBound)

private theorem two_pow_le_central (m : ℕ) : 2^m ≤ Nat.centralBinom m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ]
    refine (Nat.mul_le_mul_right 2 ih).trans ?_
    have step : (m+1)*(Nat.centralBinom m*2) ≤ (m+1)*Nat.centralBinom (m+1) := by
      rw [Nat.succ_mul_centralBinom_succ]
      calc (m+1)*(Nat.centralBinom m*2) = (2*(m+1))*Nat.centralBinom m := by ring
      _ ≤ (2*(2*m+1))*Nat.centralBinom m := Nat.mul_le_mul_right _ (by omega)
    exact Nat.le_of_mul_le_mul_left step (by omega)

private theorem prime_count_exponent {m n : ℕ} (mPos : 0 < m) (leN : 2*m ≤ n) :
    m ≤ (Nat.log 2 n+1)*(smallPrimes m).card := by
  classical
  have eq : (∏ q ∈ smallPrimes m, q ^ (Nat.centralBinom m).factorization q) = Nat.centralBinom m := by
    have subset : smallPrimes m ⊆ Finset.range (2*m+1) :=
      Finset.filter_subset Nat.Prime (Finset.range (2*m+1))
    refine (Finset.prod_subset (f := fun q : ℕ => q ^ (Nat.centralBinom m).factorization q) subset
      ?_).trans (Nat.prod_pow_factorization_centralBinom m)
    intro q inRange notIn
    have notPrime : ¬ q.Prime := fun qp => notIn (Finset.mem_filter.mpr ⟨inRange,qp⟩)
    rw [Nat.factorization_eq_zero_of_not_prime _ notPrime, pow_zero]
  have primeBound : Nat.centralBinom m ≤ (2*m)^(smallPrimes m).card := by
    rw [← eq, ← Finset.prod_const]
    apply Finset.prod_le_prod'
    intro q _
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact Nat.pow_factorization_choose_le (by omega)
  have below : 2*m ≤ 2^(Nat.log 2 n+1) :=
    leN.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n).le
  have combined : (2:ℕ)^m ≤ 2^((Nat.log 2 n+1)*(smallPrimes m).card) := calc
    _ ≤ Nat.centralBinom m := two_pow_le_central m
    _ ≤ (2*m)^(smallPrimes m).card := primeBound
    _ ≤ (2^(Nat.log 2 n+1))^(smallPrimes m).card := Nat.pow_le_pow_left below _
    _ = _ := (pow_mul ..).symm
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp combined

private theorem le_log_factorization {m n q : ℕ} (mPos : 0 < m) (bound : m ≤ n) :
    m.factorization q ≤ Nat.log 2 n := by
  by_cases qp : q.Prime
  · have powerDvd : q ^ m.factorization q ∣ m :=
      (qp.pow_dvd_iff_le_factorization mPos.ne').mpr le_rfl
    have qBound : q ^ m.factorization q ≤ n := (Nat.le_of_dvd mPos powerDvd).trans bound
    apply (Nat.le_log_iff_pow_le (by decide : 1<2) (show n ≠ 0 by omega)).mpr
    exact (Nat.pow_le_pow_left qp.two_le _).trans qBound
  · simp [Nat.factorization_eq_zero_of_not_prime _ qp]

private theorem outside_factor_zero {p m q : ℕ} (mPos : 0 < m) (tag : greatestPrimeFactor m = p)
    (above : p < q) : m.factorization q = 0 := by
  by_cases qp : q.Prime
  · apply Nat.factorization_eq_zero_of_not_dvd
    intro d
    have h := gpf_upper qp d mPos.ne'
    omega
  · exact Nat.factorization_eq_zero_of_not_prime _ qp

private theorem group_count_log_bound (p n : ℕ) :
    (groupColumns p n).card ≤ (Nat.log 2 n+1)^(p+1) := by
  classical
  let D := Fin (p+1) → Fin (Nat.log 2 n+1)
  let f : ℕ → D := fun m q =>
    ⟨min (m.factorization q.val) (Nat.log 2 n), Nat.lt_succ_of_le (min_le_right ..)⟩
  have count : (groupColumns p n).card ≤ (Finset.univ : Finset D).card := by
    refine Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) ?_
    intro t ht s hs equal
    rcases Finset.mem_filter.mp ht with ⟨tRange,tTag⟩
    rcases Finset.mem_filter.mp hs with ⟨sRange,sTag⟩
    rcases Finset.mem_Icc.mp tRange with ⟨tPos,tBound⟩
    rcases Finset.mem_Icc.mp sRange with ⟨sPos,sBound⟩
    have tpos : 0<t := by omega
    have spos : 0<s := by omega
    refine Nat.eq_of_factorization_eq tpos.ne' spos.ne' (fun q => ?_)
    by_cases small : q≤p
    · let k : Fin (p+1) := ⟨q,by omega⟩
      have h := congrArg (fun v : D => (v k).val) equal
      simpa only [f, k, min_eq_left (le_log_factorization (q := q) tpos tBound),
        min_eq_left (le_log_factorization (q := q) spos sBound)] using h
    · rw [outside_factor_zero tpos tTag (by omega), outside_factor_zero spos sTag (by omega)]
  simpa [D, Fintype.card_fun] using count

/-- The computable inequality required of every surviving class-p entry. -/
private theorem condition_on_fixed {p n m : ℕ} (hp : p.Prime) (odd : p%2=1)
    (pos : 0 < m) (room : 2*p*(2*m) < n) (tag : greatestPrimeFactor n=p) (fixed : a n=n) :
    m ≤ (Nat.log 2 n+1) * ((Nat.log 2 n+1)^(p+1)+(2*p+1)) := by
  have pPos := hp.pos
  have le : 2*m ≤ n := by
    have h := Nat.mul_le_mul_right (2*m) (show 1 ≤ 2*p by omega)
    rw [one_mul] at h
    omega
  refine (prime_count_exponent pos le).trans (Nat.mul_le_mul_left _ ?_)
  calc (smallPrimes m).card ≤ (externalPrimes p m).card+(2*p+1) := large_primes_discarded _ _
    _ ≤ (groupColumns p n).card+(2*p+1) := Nat.add_le_add_right (trigger_count_bound hp odd room tag fixed) _
    _ ≤ (Nat.log 2 n+1)^(p+1)+(2*p+1) := Nat.add_le_add_right (group_count_log_bound _ _) _


private theorem log_square_exponential (j : ℕ) (large : 6 ≤ j) :
    (j+1)^2 ≤ (2:ℕ)^j := by
  induction j, large using Nat.le_induction with
  | base => decide
  | succ j big ih =>
    rw [pow_succ]
    have assists := Nat.mul_le_mul_left j (show 1 ≤ j by omega)
    have lower : (j+1+1)^2 ≤ (j+1)^2*2 := by nlinarith
    exact lower.trans (Nat.mul_le_mul_right 2 ih)

/-- An effective upper limit obtained by comparing the two counts. -/
private def cutoff (p : ℕ) : ℕ :=
  2^(16*(p+2)^2)

private theorem trigger_budget_fits {p n : ℕ} (pBig : 3 ≤ p) (large : cutoff p ≤ n) :
    2*p*(2*((Nat.log 2 n+1)*((Nat.log 2 n+1)^(p+1)+(2*p+1)) + 1)) < n := by
  let L := Nat.log 2 n
  let z := L+1
  let s := p+2
  let D := 4*p*(2*p+3)+1
  let R := z*(z^(p+1)+(2*p+1))
  let u := Nat.log 2 z+1
  have zPos : 0 < z := by dsimp [z]; omega
  have nPos : 0 < n := (by unfold cutoff; positivity : 0 < cutoff p).trans_le large
  have Llarge : 16*s^2 ≤ L := (Nat.le_log_iff_pow_le (by decide : 1 < 2) nPos.ne').mpr (by
    simpa only [cutoff, s] using large)
  have sBig : 5 ≤ s := by dsimp [s]; omega
  have uLower : 6 ≤ Nat.log 2 z := by
    apply (Nat.le_log_iff_pow_le (by decide : 1 < 2) zPos.ne').mpr
    have square : 25 ≤ s^2 := Nat.pow_le_pow_left sBig 2
    have big : 64 ≤ z := by dsimp [z]; omega
    exact big
  have uSq : u^2 ≤ z :=
    (log_square_exponential (Nat.log 2 z) uLower).trans (Nat.pow_log_le_self 2 zPos.ne')
  have halfBound : 2*(u*s) ≤ z := by
    by_cases big : 2*s ≤ u
    · calc 2*(u*s) = u*(2*s) := by ring
        _ ≤ u*u := Nat.mul_le_mul_left _ big
        _ ≤ z := by simpa only [pow_two] using uSq
    · calc 2*(u*s) = 2*s*u := by ring
        _ ≤ 2*s*(2*s) := Nat.mul_le_mul_left _ (by omega)
        _ ≤ z := by
          have eq : 2*s*(2*s) = 4*s^2 := by ring
          rw [eq]
          dsimp [z]
          omega
  have doubleConstant : 2*D+2 ≤ L := by
    dsimp [D,s] at Llarge ⊢
    nlinarith
  have exponent : D+u*s < L := by dsimp [z] at halfBound; omega
  have zRange : z ≤ 2^u := (Nat.lt_pow_succ_log_self (by decide : 1<2) z).le
  have zPower : z ≤ z^s := by
    simpa only [pow_one] using Nat.pow_le_pow_right zPos (show 1 ≤ s by omega)
  have posPow : 1 ≤ z^s := (show 1 ≤ z from zPos).trans zPower
  have calcR : R+1 ≤ (2*p+3)*z^s := by
    have power : z^s = z*z^(p+1) := by
      dsimp [s]
      rw [pow_succ]
      ring
    calc
      R+1 = z^s + z*(2*p+1)+1 := by
        dsimp [R]
        rw [Nat.mul_add, power]
      _ ≤ z^s + z^s*(2*p+1)+z^s := by
        exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right _ zPower) _) posPow
      _ = _ := by ring
  have target : 4*p*(R+1)+1 ≤ D*z^s := by
    calc
      _ ≤ 4*p*((2*p+3)*z^s)+z^s :=
        Nat.add_le_add (Nat.mul_le_mul_left _ calcR) posPow
      _ = _ := by dsimp [D]; ring
  have growth : D*z^s < n := calc
    _ ≤ (2^D)*(2^u)^s :=
      Nat.mul_le_mul (show D < 2^D from Nat.lt_two_pow_self).le (Nat.pow_le_pow_left zRange _)
    _ = 2^D * 2^(u*s) := congrArg ((2:ℕ)^D * ·) (pow_mul (2:ℕ) u s).symm
    _ = 2^(D+u*s) := (pow_add (2:ℕ) D (u*s)).symm
    _ < 2^L := Nat.pow_lt_pow_right (by decide : 1<2) exponent
    _ ≤ n := Nat.pow_log_le_self 2 nPos.ne'
  have goal := target.trans_lt growth
  change 2*p*(2*(R+1)) < n
  rw [show 2*p*(2*(R+1)) = 4*p*(R+1) by ring]
  omega

private theorem no_fixed_above_cutoff {p n : ℕ} (hp : p.Prime) (pOdd : p%2=1)
    (large : cutoff p ≤ n) : n ∉ fixedPoints p := by
  intro belongs
  obtain ⟨fixed,tag⟩ := belongs
  have pBig : 3 ≤ p := by have := hp.two_le; omega
  have room := trigger_budget_fits pBig large
  have count := condition_on_fixed hp pOdd (by positivity) room tag fixed
  omega

/-- The remaining finite interval for an odd prime with primality also at p+2. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → Odd p → (p+2).Prime →
  ∀ n ∈ fixedPoints p, n < cutoff p → n ≤ p^3

/-- The remaining finite interval for an odd prime with composite p+2. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → ¬ (p+2).Prime →
  ∀ n ∈ fixedPoints p, n < cutoff p → n ≤ p^3

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a348846.main := by
  intro twins others p hp pOdd
  have parity : p%2 = 1 := Nat.odd_iff.mp pOdd
  obtain ⟨member, above⟩ := (sharp_lower_witness hp parity).1
  have upper (n : ℕ) (hn : n ∈ fixedPoints p) : n ≤ p^3 := by
    have inRange : n < cutoff p := by
      by_contra! outside
      exact (no_fixed_above_cutoff hp parity outside) hn
    by_cases h : (p+2).Prime
    · exact twins p hp pOdd h n hn inRange
    · exact others p hp pOdd h n hn inRange
  have subset : fixedPoints p ⊆ Set.Iic (p^3) := fun n hn => upper n hn
  have finite := (Set.finite_Iic (p^3)).subset subset
  obtain ⟨m,greatest⟩ := (show BddAbove (fixedPoints p) from ⟨p^3,subset⟩).exists_isGreatest_of_nonempty ⟨_,member⟩
  exact ⟨finite,m,greatest,above.trans_le (greatest.2 member),upper m greatest.1⟩


end OMA.R_oeis_a348846_R2
