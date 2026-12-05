import OMAStatements.S_oeis_a251413

namespace OMA.R_oeis_a251413_R1

open OMA.S_oeis_a251413

private noncomputable def value : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 3
  | 3 => 5
  | k+4 => next (terms k)

private theorem terms_length (k : ℕ) : (terms k).length = k+3 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [terms, ih]

private theorem reverse_value (k i : ℕ) (hi : i < k+3) :
    (terms k).reverse.getD i 0 = value (i+1) := by
  induction k with
  | zero =>
    interval_cases i <;> rfl
  | succ k ih =>
    rw [terms, List.reverse_cons]
    by_cases old : i < k+3
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa [terms_length] using old),
        ← List.getD_eq_getElem?_getD]
      exact ih old
    · have last : i = k+3 := by omega
      subst i
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [terms_length])]
      simp [terms_length, value]

private theorem eq_value {i : ℕ} (hi : 1 ≤ i) : a i = value i := by
  rw [a, if_neg (by omega : i ≠ 0), reverse_value i (i-1) (by omega)]
  rw [Nat.sub_add_cancel hi]

private theorem head_value (k : ℕ) : (terms k).headD 0 = value (k+3) := by
  cases k
  · rfl
  · rfl

private theorem second_value (k : ℕ) : (terms k).getD 1 0 = value (k+2) := by
  cases k with
  | zero => rfl
  | succ k =>
    rw [terms, List.getD_cons_succ, ← List.headD_eq_getD]
    exact head_value k

private def candidate (l : List ℕ) : Set ℕ :=
  {m | Odd m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.Coprime m (l.headD 0)}

private def Valid (l : List ℕ) : Prop :=
  Odd (l.getD 1 0) ∧ 1 < l.getD 1 0 ∧ Odd (l.headD 0) ∧ 1 < l.headD 0 ∧
    Nat.Coprime (l.getD 1 0) (l.headD 0)

private theorem gcd_large {p m n : ℕ} (hp : 1 < p) (hm : 0 < m)
    (pm : p ∣ m) (pn : p ∣ n) : 1 < Nat.gcd m n :=
  hp.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left n hm) (Nat.dvd_gcd pm pn))

private theorem candidate_exists {l : List ℕ} (h : Valid l) : (candidate l).Nonempty := by
  let d := l.getD 1 0
  let b := l.headD 0
  obtain ⟨p, lower, pp⟩ := Nat.exists_infinite_primes (l.sum + b + 3)
  have small : b < p := by omega
  have pOdd := pp.odd_of_ne_two (by omega)
  have prod : l.sum < d*p := calc
    l.sum < p := by omega
    _ = 1*p := (one_mul p).symm
    _ ≤ d*p := Nat.mul_le_mul_right p (by have := h.2.1; omega)
  refine ⟨d*p, h.1.mul pOdd, ?_, ?_, ?_⟩
  · intro mem
    exact prod.not_ge (List.le_sum_of_mem mem)
  · exact gcd_large h.2.1 (Nat.mul_pos (by have := h.2.1; omega) pp.pos) (dvd_mul_right d p) dvd_rfl
  · exact Nat.coprime_mul_iff_left.mpr ⟨h.2.2.2.2,
      pp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by have := h.2.2.2.1; omega) small)⟩

private theorem history (k : ℕ) : Valid (terms k) := by
  induction k with
  | zero =>
    change Odd (3 : ℕ) ∧ 1 < 3 ∧ Odd (5 : ℕ) ∧ 1 < 5 ∧ Nat.Coprime 3 5
    decide
  | succ k ih =>
    have h : next (terms k) ∈ candidate (terms k) := Nat.sInf_mem (candidate_exists ih)
    have gt : 1 < next (terms k) :=
      h.2.2.1.trans_le (Nat.le_of_dvd h.1.pos (Nat.gcd_dvd_left _ _))
    change Valid (next (terms k) :: terms k)
    simp only [Valid, List.getD_cons_succ, List.headD_cons, ← List.headD_eq_getD]
    exact ⟨ih.2.2.1, ih.2.2.2.1, h.1, gt, h.2.2.2.symm⟩

private theorem chosen (k : ℕ) : value (k+4) ∈ candidate (terms k) :=
  Nat.sInf_mem (candidate_exists (history k))

private theorem chosen_le {k m : ℕ} (hm : m ∈ candidate (terms k)) :
    value (k+4) ≤ m := Nat.sInf_le hm

private theorem occurrence {m k : ℕ} :
    m ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k+3 ∧ value i = m := by
  induction k with
  | zero =>
    constructor
    · intro h
      simp only [terms, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with e | e | e
      · exact ⟨3, by decide, by decide, e.symm⟩
      · exact ⟨2, by decide, by decide, e.symm⟩
      · exact ⟨1, by decide, by decide, e.symm⟩
    · rintro ⟨i, il, ih, eq⟩
      interval_cases i <;> simp_all [value, terms]
  | succ k ih =>
    change m ∈ value (k+4) :: terms k ↔ _
    rw [List.mem_cons, ih]
    constructor
    · rintro (eq | ⟨i, hi, hk, eq⟩)
      · exact ⟨k+4, by omega, by omega, eq.symm⟩
      · exact ⟨i, hi, by omega, eq⟩
    · rintro ⟨i, hi, hk, eq⟩
      by_cases atEnd : i = k+4
      · exact Or.inl (by simpa [atEnd] using eq.symm)
      · exact Or.inr ⟨i, hi, by omega, eq⟩

private theorem distinct_of_lt {i j : ℕ} (hi : 1 ≤ i) (lt : i < j) :
    value i ≠ value j := by
  by_cases short : j ≤ 3
  · interval_cases j <;> interval_cases i <;> decide
  · let k := j-4
    have eq : j = k+4 := by dsimp [k]; omega
    intro same
    have mem : value (k+4) ∈ terms k :=
      occurrence.mpr ⟨i, hi, by omega, same.trans (congrArg value eq)⟩
    exact (chosen k).2.1 mem

private theorem odd_term {i : ℕ} (hi : 1 ≤ i) : Odd (value i) := by
  by_cases short : i ≤ 3
  · interval_cases i <;> decide
  · have eq : i-4+4=i := Nat.sub_add_cancel (by omega)
    rw [← eq]
    exact (chosen (i-4)).1

private theorem odd_prime_divisor {p m : ℕ} (pp : p.Prime) (odd : Odd m) (d : p ∣ m) :
    Odd p := by
  apply pp.odd_of_ne_two
  intro eq
  subst p
  exact (Nat.not_even_iff_odd.mpr odd) (even_iff_two_dvd.mpr d)

private def FirstMultiple (p s : ℕ) : Prop :=
  1 ≤ s ∧ p ∣ value s ∧ ∀ i : ℕ, 1 ≤ i → i < s → ¬p ∣ value i

private theorem first_exists {p i : ℕ} (hi : 1 ≤ i) (d : p ∣ value i) :
    ∃ s ≤ i, FirstMultiple p s := by
  let E : ℕ → Prop := fun s => 1 ≤ s ∧ p ∣ value s
  classical
  have e : ∃ s, E s := ⟨i, hi, d⟩
  refine ⟨Nat.find e, Nat.find_min' e ⟨hi,d⟩, (Nat.find_spec e).1, (Nat.find_spec e).2, ?_⟩
  intro j hj js jd
  exact (not_le_of_gt js) (Nat.find_min' e ⟨hj,jd⟩)

private theorem first_large {p s : ℕ} (pgt : 5 < p) (h : FirstMultiple p s) : 4 ≤ s := by
  by_contra! small
  have lower := h.1
  have d := h.2.1
  interval_cases s
  · have := Nat.le_of_dvd (by decide : 0 < 1) d
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) d
    omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) d
    omega

private theorem first_product {p s : ℕ} (pp : p.Prime) (pgt : 5 < p)
    (h : FirstMultiple p s) : ∃ q, q.Prime ∧ Odd q ∧ q ∣ value (s-2) ∧ value s = p*q := by
  let k := s-4
  have hs : s = k+4 := by have := first_large pgt h; dsimp [k]; omega
  have hgood := chosen k
  obtain ⟨q, qp, qg⟩ := Nat.exists_prime_and_dvd (ne_of_gt hgood.2.2.1)
  have qv : q ∣ value (k+4) := qg.trans (Nat.gcd_dvd_left _ _)
  have qprev : q ∣ value (k+2) := by simpa only [second_value] using qg.trans (Nat.gcd_dvd_right _ _)
  have pv : p ∣ value (k+4) := hs ▸ h.2.1
  have pq : p ≠ q := by
    intro eq
    exact h.2.2 (k+2) (by omega) (by omega) (eq ▸ qprev)
  have cop : Nat.Coprime p q := pp.coprime_iff_not_dvd.mpr
    (fun d => pq ((qp.eq_one_or_self_of_dvd p d).resolve_left pp.ne_one))
  have dv : p*q ∣ value (k+4) := cop.mul_dvd_of_dvd_of_dvd pv qv
  have oddP := pp.odd_of_ne_two (by omega)
  have oddQ := odd_prime_divisor qp hgood.1 qv
  have cand : p*q ∈ candidate (terms k) := by
    refine ⟨oddP.mul oddQ, ?_, ?_, hgood.2.2.2.of_dvd_left dv⟩
    · intro earlier
      obtain ⟨i, hi, before, eq⟩ := occurrence.mp earlier
      exact h.2.2 i hi (by omega) (eq ▸ dvd_mul_right p q)
    · exact gcd_large qp.one_lt (Nat.mul_pos pp.pos qp.pos) (dvd_mul_left q p)
        (by simpa only [second_value] using qprev)
  have v_eq := le_antisymm (chosen_le cand) (Nat.le_of_dvd hgood.1.pos dv)
  exact ⟨q, qp, oddQ, by rwa [show s-2=k+2 by omega], hs.symm ▸ v_eq⟩

private theorem first_order {p r s t : ℕ} (pp : p.Prime) (rp : r.Prime)
    (pgt : 5 < p) (pr : p < r) (hp : FirstMultiple p s) (hr : FirstMultiple r t) : s < t := by
  by_contra! late
  obtain ⟨q, qp, qodd, q2, tq⟩ := first_product rp (pgt.trans pr) hr
  let k := t-4
  have ht : t = k+4 := by have := first_large (pgt.trans pr) hr; dsimp [k]; omega
  have rGood := chosen k
  have qd : q ∣ value (k+4) := by rw [← ht, tq]; exact dvd_mul_left q r
  have prev := rGood.2.2.2
  have pPrev : Nat.Coprime p ((terms k).headD 0) :=
    pp.coprime_iff_not_dvd.mpr (by
      rw [head_value]
      exact hp.2.2 (k+3) (by omega) (by omega))
  have qPrev : Nat.Coprime q ((terms k).headD 0) := prev.of_dvd_left qd
  have pqGood : p*q ∈ candidate (terms k) := by
    refine ⟨(pp.odd_of_ne_two (by omega)).mul qodd, ?_, ?_, Nat.coprime_mul_iff_left.mpr ⟨pPrev,qPrev⟩⟩
    · intro earlier
      obtain ⟨i, hi, before, eq⟩ := occurrence.mp earlier
      exact hp.2.2 i hi (by omega) (eq ▸ dvd_mul_right p q)
    · apply gcd_large qp.one_lt (Nat.mul_pos pp.pos qp.pos) (dvd_mul_left q p)
      rwa [second_value, show k+2=t-2 by omega]
  have le := chosen_le pqGood
  rw [← ht, tq] at le
  exact (Nat.mul_lt_mul_of_pos_right pr qp.pos).not_ge le

private def Blocked (p s q : ℕ) : Prop :=
  value (s+2) < p ∧ q ∣ value (s+2) ∧
    ¬Nat.Coprime (value (s+2)) (value (s-1)) ∧ Nat.Coprime (value (s+2)) (value (s+1))

private theorem delayed {p q s i : ℕ} (pp : p.Prime) (qp : q.Prime) (pgt : 5 < p)
    (h : FirstMultiple p s) (v : value s = p*q) (qprev : q ∣ value (s-2))
    (atP : value i = p) (late : s+2 < i) : Blocked p s q := by
  let k := s-4
  have hs : s = k+4 := by have := first_large pgt h; dsimp [k]; omega
  have pGood : p ∈ candidate (terms (k+2)) := by
    refine ⟨pp.odd_of_ne_two (by omega), ?_, ?_, ?_⟩
    · intro found
      obtain ⟨j, hj, old, eq⟩ := occurrence.mp found
      exact distinct_of_lt hj (by omega : j < i) (eq.trans atP.symm)
    · exact gcd_large pp.one_lt pp.pos dvd_rfl (by
        rw [second_value, show k+2+2 = s by omega]
        exact h.2.1)
    · have ok := (chosen (k+1)).2.2.2
      rw [head_value, show k+1+3 = s by omega] at ok
      rw [head_value]
      simpa only [Nat.add_assoc] using ok.symm.of_dvd_left h.2.1
  have le := chosen_le pGood
  have xEq : k+2+4 = s+2 := by omega
  rw [xEq] at le
  have lt : value (s+2) < p := by
    refine lt_of_le_of_ne le ?_
    intro eq
    exact distinct_of_lt (by omega : 1 ≤ s+2) late (eq.trans atP.symm)
  have xgood := chosen (k+2)
  have g : 1 < Nat.gcd (value (s+2)) (p*q) := by
    have he := xgood.2.2.1
    rwa [xEq, second_value, show k+2+2 = s by omega, v] at he
  obtain ⟨d, dp, dg⟩ := Nat.exists_prime_and_dvd (ne_of_gt g)
  have dx : d ∣ value (s+2) := dg.trans (Nat.gcd_dvd_left _ _)
  have dxPos : 0 < value (s+2) := (odd_term (by omega : 1 ≤ s+2)).pos
  have qx : q ∣ value (s+2) := by
    rcases dp.dvd_mul.mp (dg.trans (Nat.gcd_dvd_right _ _)) with dl | dr
    · have eq := (pp.eq_one_or_self_of_dvd d dl).resolve_left dp.ne_one
      exact False.elim (lt.not_ge (Nat.le_of_dvd dxPos (eq ▸ dx)))
    · have eq := (qp.eq_one_or_self_of_dvd d dr).resolve_left dp.ne_one
      exact eq ▸ dx
  have xP : Nat.Coprime (value (s+2)) (value (s+1)) := by
    have e := xgood.2.2.2
    rwa [xEq, head_value, show k+2+3 = s+1 by omega] at e
  refine ⟨lt,qx,?_,xP⟩
  intro cop
  have earlier : value (s+2) ∈ candidate (terms k) := by
    refine ⟨odd_term (by omega), ?_, ?_, ?_⟩
    · intro hit
      obtain ⟨j,hj, old, eq⟩ := occurrence.mp hit
      exact distinct_of_lt hj (by omega : j < s+2) eq
    · apply gcd_large qp.one_lt dxPos qx
      rwa [second_value, show k+2=s-2 by omega]
    · rwa [head_value, show k+3=s-1 by omega]
  have z := chosen_le earlier
  rw [← hs, v] at z
  exact lt.not_ge ((Nat.le_mul_of_pos_right _ qp.pos).trans z)

/-! Sloane's first-multiple properties follow from the least admissible choice.
An inversion requires a smaller unused multiple of the partner prime to be
admissible two steps later and blocked by the earlier intervening term.
These are the remaining cases according to whether the partner is three. -/

def H1 : Prop :=
  ∀ p s : ℕ, p.Prime → 5 < p → FirstMultiple p s → value s = p*3 →
    3 ∣ value (s-2) → ¬Blocked p s 3

def H2 : Prop :=
  ∀ p s q : ℕ, p.Prime → 5 < p → FirstMultiple p s → q.Prime → 5 ≤ q →
    value s = p*q → q ∣ value (s-2) → ¬Blocked p s q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a251413.main := by
  intro h1 h2 i j hi hj
  rw [eq_value hi, eq_value hj]
  intro pp rp gt order
  let p := value i
  let r := value j
  change p.Prime at pp
  change r.Prime at rp
  change 2 < p at gt
  change p < r at order
  by_cases small : p ≤ 5
  · have notFour : p ≠ 4 := fun eq => (by decide : ¬Nat.Prime 4) (eq ▸ pp)
    have pCase : p = 3 ∨ p = 5 := by omega
    have iCase : (p = 3 → i = 2) ∧ (p = 5 → i = 3) := by
      refine ⟨fun eq => ?_, fun eq => ?_⟩
      · by_contra different
        rcases lt_or_gt_of_ne different with lt | lt
        · exact distinct_of_lt hi lt eq
        · exact distinct_of_lt (by decide : 1 ≤ 2) lt eq.symm
      · by_contra different
        rcases lt_or_gt_of_ne different with lt | lt
        · exact distinct_of_lt hi lt eq
        · exact distinct_of_lt (by decide : 1 ≤ 3) lt eq.symm
    by_contra! other
    rcases pCase with eq | eq
    · have ie := iCase.1 eq
      have j2 : j ≤ 2 := by omega
      have smallR : r ≤ 3 := by
        change value j ≤ 3
        interval_cases j <;> decide
      omega
    · have ie := iCase.2 eq
      have j3 : j ≤ 3 := by omega
      have smallR : r ≤ 5 := by
        change value j ≤ 5
        interval_cases j <;> decide
      omega
  · have pgt : 5 < p := by omega
    obtain ⟨s, si, fs⟩ := first_exists hi (dvd_rfl : p ∣ value i)
    obtain ⟨t, tj, ft⟩ := first_exists hj (dvd_rfl : r ∣ value j)
    have st := first_order pp rp pgt order fs ft
    obtain ⟨u, up, _, _, vt⟩ := first_product rp (pgt.trans order) ft
    have tj' : t < j := by
      by_contra! no
      have eq : t = j := by omega
      have impossible : r < r*u := by
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left up.one_lt rp.pos
      have eqn : r = r*u := by rw [← vt, eq]
      exact (ne_of_lt impossible) eqn
    obtain ⟨q, qp, qOdd, qprev, vs⟩ := first_product pp pgt fs
    have no : ¬Blocked p s q := by
      by_cases three : q = 3
      · subst q
        exact h1 p s pp pgt fs vs qprev
      · have five : 5 ≤ q := by obtain ⟨k, hk⟩ := qOdd; have := qp.two_le; omega
        exact h2 p s q pp pgt fs qp five vs qprev
    have soon : i ≤ s+2 := by
      by_contra! late
      exact no (delayed pp qp pgt fs vs qprev rfl late)
    have ij : i ≤ j := by omega
    refine lt_of_le_of_ne ij ?_
    intro eq
    subst j
    exact (lt_irrefl (value i)) order

end OMA.R_oeis_a251413_R1
