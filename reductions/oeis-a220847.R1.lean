import OMAStatements.S_oeis_a220847

/-!
# Finite candidate sets for collisions in A220847

With divisors in increasing order, adjoining a new largest divisor b changes
the unreduced numerator N to b*N+1. Every prime in the denominator divides
the original input, so this numerator is already in lowest terms.

The divisor product and its double bound the numerator from below and above.
Consequently a collision cannot increase both index and divisor count, or
occur along a divisibility chain. Prime inputs are isolated, as are pairs of
semiprime inputs with distinct factors. The two hypotheses only compare an
input to finitely many divisors of its numerator minus one.

Source: https://oeis.org/A220847 (Jaroslav Krizek). Credit: @diptobiswas.
-/

namespace OMA.R_oeis_a220847_R1
open OMA.S_oeis_a220847


theorem append_max (s : Finset ℕ) (b : ℕ) (hb : ∀ x ∈ s, x<b) :
    ((∑ d ∈ insert b s, ∏ e ∈ Finset.filter (d < ·) (insert b s : Finset ℕ), e) : ℕ) = b * ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ) + 1 := by
  have bn : b ∉ s := fun h => (lt_irrefl b) (hb b h)
  have last : (insert b s).filter (b < ·) = ∅ := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_insert,Finset.notMem_empty,iff_false,not_and]
    rintro (rfl|h) <;> first | omega | exact not_lt.mpr (hb _ h).le
  rw [Finset.sum_insert bn,last,Finset.prod_empty,add_comm,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  rw [Finset.filter_insert,if_pos (hb d hd),Finset.prod_insert]
  exact fun h => bn (Finset.mem_filter.mp h).1

theorem size_bounds (s : Finset ℕ) (hpos : ∀ d ∈ s, 0<d) :
    ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ) < 2*((∏ d ∈ (s : Finset ℕ), d) : ℕ) ∧ (1 ∈ s → ((∏ d ∈ (s : Finset ℕ), d) : ℕ) ≤ ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert b s hb ih =>
    have h := ih (fun d hd => hpos d (Finset.mem_insert_of_mem hd))
    have bp := hpos b (Finset.mem_insert_self b s)
    have bn : b ∉ s := fun h => (lt_irrefl b) (hb b h)
    rw [append_max s b hb,Finset.prod_insert bn]
    by_cases b1 : b=1
    · subst b
      have es : s=∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro d hd
        have := hpos d (Finset.mem_insert_of_mem hd)
        have := hb d hd
        omega
      simp [es]
    · constructor
      · have hle : ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)+1 ≤ 2*((∏ d ∈ (s : Finset ℕ), d) : ℕ) := h.1
        have hmul := Nat.mul_le_mul_left b hle
        have hb2 : 2≤b := by omega
        nlinarith only [hmul,hb2]
      · intro ho
        have ho' : 1 ∈ s := (Finset.mem_insert.mp ho).resolve_left (Ne.symm b1)
        exact (Nat.mul_le_mul_left b (h.2 ho')).trans (by omega)

theorem num_formula {n : ℕ} (hn : 0<n) : a n = (((∑ d ∈ n.divisors, ∏ e ∈ Finset.filter (d < ·) (n.divisors : Finset ℕ), e) : ℕ) : ℤ) := by
  let s := n.divisors
  have pos (d) (hd : d ∈ s) := Nat.pos_of_mem_divisors hd
  have denom : 0 < ((∏ d ∈ (s : Finset ℕ), d) : ℕ) := Finset.prod_pos pos
  have formula : engelValue n = (((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ) : ℚ) / (((∏ d ∈ (s : Finset ℕ), d) : ℕ) : ℚ) := by
    apply (eq_div_iff (by exact_mod_cast denom.ne')).mpr
    unfold engelValue
    change (∑ d ∈ s, 1 / ∏ e ∈ s.filter (· ≤ d), (e : ℚ)) * (((∏ d ∈ (s : Finset ℕ), d) : ℕ) : ℚ) = _
    rw [Finset.sum_mul,Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro d hd
    have split := Finset.prod_filter_mul_prod_filter_not s (· ≤ d) id
    simp only [id_eq,not_le] at split
    have prefixPos : 0 < ∏ e ∈ s.filter (· ≤ d), e :=
      Finset.prod_pos fun e he => pos e (Finset.mem_filter.mp he).1
    rw [← split,Nat.cast_mul,← Nat.cast_prod]
    field_simp
  have hnmem : n ∈ s := Nat.mem_divisors_self _ hn.ne'
  have hmax : ∀ x ∈ s.erase n, x<n := by
    intro x hx
    exact lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hx).2)) (Finset.mem_erase.mp hx).1
  have en : ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ) = n*((∑ d ∈ s.erase n, ∏ e ∈ Finset.filter (d < ·) (s.erase n : Finset ℕ), e) : ℕ)+1 := by
    simpa only [Finset.insert_erase hnmem] using append_max (s.erase n) n hmax
  have co : (((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)).Coprime n := by simp [en,Nat.coprime_comm]
  have cop : (((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)).Coprime ((∏ d ∈ (s : Finset ℕ), d) : ℕ) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro d hd
    exact co.coprime_dvd_right (Nat.dvd_of_mem_divisors hd)
  unfold a
  rw [formula]
  have eqn := Rat.num_div_eq_of_coprime (a := Int.ofNat ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)) (b := Int.ofNat ((∏ d ∈ (s : Finset ℕ), d) : ℕ))
    (Int.natCast_pos.mpr denom) (show Nat.Coprime (Int.ofNat ((∑ d ∈ s, ∏ e ∈ Finset.filter (d < ·) (s : Finset ℕ), e) : ℕ)).natAbs (Int.ofNat ((∏ d ∈ (s : Finset ℕ), d) : ℕ)).natAbs from cop)
  simpa only [Int.ofNat_eq_natCast,Int.cast_natCast] using eqn

theorem denominator_square {n : ℕ} (_hn : 0<n) : ((∏ d ∈ (n.divisors : Finset ℕ), d) : ℕ)^2 = n ^ n.divisors.card := by
  calc
    _ = (∏ d ∈ n.divisors, d)*(∏ d ∈ n.divisors, n/d) := by
      have e := Nat.prod_div_divisors n id
      simp only [id_eq] at e
      rw [e,sq]
    _ = ∏ d ∈ n.divisors, n := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun d hd => Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
    _ = _ := by simp


theorem input_divides {n : ℕ} (hn : 0<n) : n ∣ ((∑ d ∈ n.divisors, ∏ e ∈ Finset.filter (d < ·) (n.divisors : Finset ℕ), e) : ℕ)-1 := by
  have mem := Nat.mem_divisors_self n hn.ne'
  have h : ∀ x ∈ n.divisors.erase n, x<n := by
    intro x hx
    exact lt_of_le_of_ne (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors (Finset.mem_erase.mp hx).2)) (Finset.mem_erase.mp hx).1
  have eqn := append_max _ n h
  rw [Finset.insert_erase mem] at eqn
  rw [eqn,Nat.add_sub_cancel]
  exact dvd_mul_right _ _

theorem prime_formula {p : ℕ} (hp : p.Prime) : ((∑ d ∈ p.divisors, ∏ e ∈ Finset.filter (d < ·) (p.divisors : Finset ℕ), e) : ℕ)=p+1 := by
  rw [hp.divisors,Finset.pair_comm,append_max {1} p]
  · rw [show ((∑ d ∈ ({1} : Finset ℕ), ∏ e ∈ Finset.filter (d < ·) (({1} : Finset ℕ) : Finset ℕ), e) : ℕ)=1 by decide,mul_one]
  · simpa using hp.one_lt

theorem separated_by_card {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hn : 4≤n)
    (cards : m.divisors.card < n.divisors.card) : ((∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) (m.divisors : Finset ℕ), e) : ℕ) < ((∑ d ∈ n.divisors, ∏ e ∈ Finset.filter (d < ·) (n.divisors : Finset ℕ), e) : ℕ) := by
  have bm := (size_bounds m.divisors fun d hd => Nat.pos_of_mem_divisors hd).1
  have bn := (size_bounds n.divisors fun d hd => Nat.pos_of_mem_divisors hd).2 (Nat.one_mem_divisors.mpr (by omega))
  have comp : (2*((∏ d ∈ (m.divisors : Finset ℕ), d) : ℕ))^2 ≤ ((∏ d ∈ (n.divisors : Finset ℕ), d) : ℕ)^2 := calc
    (2*((∏ d ∈ (m.divisors : Finset ℕ), d) : ℕ))^2 = 4 * m^m.divisors.card := by rw [mul_pow,denominator_square hm]; norm_num
    _ ≤ n * n^m.divisors.card := Nat.mul_le_mul hn (Nat.pow_le_pow_left hmn.le _)
    _ = n^(m.divisors.card+1) := by ring
    _ ≤ n^n.divisors.card := Nat.pow_le_pow_right (by omega) cards
    _ = ((∏ d ∈ (n.divisors : Finset ℕ), d) : ℕ)^2 := (denominator_square (by omega)).symm
  have sqbound : 2*((∏ d ∈ (m.divisors : Finset ℕ), d) : ℕ) ≤ ((∏ d ∈ (n.divisors : Finset ℕ), d) : ℕ) := (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) (by decide : (2:ℕ) ≠ 0)).mp comp
  omega

theorem semiprime_formula {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (pq : p<q) :
    ((∑ d ∈ (p*q).divisors, ∏ e ∈ Finset.filter (d < ·) ((p*q).divisors : Finset ℕ), e) : ℕ) = 1+(p*q)*(p*q+q+1) := by
  have p1 := hp.one_lt
  have qp : q < p*q := by nlinarith [hp.one_lt,hq.pos]
  have ds : (p*q).divisors = insert (p*q) (insert q (insert p {1})) := by
    ext d
    rw [Nat.mem_divisors, and_iff_left (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)]
    simp only [Finset.mem_insert,Finset.mem_singleton]
    constructor
    · intro hd
      obtain ⟨a,b,ha,hb,rfl⟩ := Nat.dvd_mul.mp hd
      rcases hp.eq_one_or_self_of_dvd _ ha with rfl|rfl <;>
        rcases hq.eq_one_or_self_of_dvd _ hb with rfl|rfl <;> simp
    · rintro (rfl|rfl|rfl|rfl) <;> simp
  rw [ds,append_max _ (p*q) (by simp only [Finset.mem_insert,Finset.mem_singleton]; rintro x (rfl|rfl|rfl) <;> omega),
    append_max _ q (by simp only [Finset.mem_insert,Finset.mem_singleton]; rintro x (rfl|rfl) <;> omega),
    append_max _ p (by simpa using hp.one_lt)]
  rw [show ((∑ d ∈ ({1} : Finset ℕ), ∏ e ∈ Finset.filter (d < ·) (({1} : Finset ℕ) : Finset ℕ), e) : ℕ)=1 by decide]
  ring

theorem separate_semiprimes {p q r s : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hs : s.Prime) (pq : p<q) (rs : r<s) (lt : p*q<r*s) :
    ((∑ d ∈ (p*q).divisors, ∏ e ∈ Finset.filter (d < ·) ((p*q).divisors : Finset ℕ), e) : ℕ) ≠ ((∑ d ∈ (r*s).divisors, ∏ e ∈ Finset.filter (d < ·) ((r*s).divisors : Finset ℕ), e) : ℕ) := by
  rw [semiprime_formula hp hq pq,semiprime_formula hr hs rs]
  intro eqn
  have eqp : (p*q)*(p*q+q+1) = (r*s)*(r*s+s+1) := by omega
  have sq : s<q := by
    by_contra! h
    have t := Nat.mul_lt_mul_of_lt_of_le lt (show p*q+q+1≤r*s+s+1 by omega)
    nlinarith [t (by positivity)]
  have pr : p<r := by
    by_contra! h
    exact lt.not_ge (Nat.mul_le_mul h sq.le)
  have co : (r*s).Coprime (p*q) := by
    simp only [Nat.coprime_mul_iff_left,Nat.coprime_mul_iff_right]
    exact ⟨⟨(Nat.coprime_primes hr hp).2 (by omega),(Nat.coprime_primes hs hp).2 (by omega)⟩,
      ⟨(Nat.coprime_primes hr hq).2 (by omega),(Nat.coprime_primes hs hq).2 (by omega)⟩⟩
  have dv : r*s ∣ p*q+q+1 := co.dvd_of_dvd_mul_left ⟨_,eqp⟩
  have low : r*s < p*q+q+1 := by
    by_contra! hn
    have hsmall := Nat.mul_le_mul lt.le hn
    have hpos : 0 < r*s := Nat.mul_pos hr.pos hs.pos
    nlinarith [Nat.mul_lt_mul_of_pos_left (show r*s < r*s+s+1 by omega) hpos]
  have up : p*q+q+1 < 2*(r*s) := by
    have := hp.one_lt
    have := hq.one_lt
    nlinarith only [lt, Nat.mul_le_mul_right q (show 2≤p by omega),hq.one_lt]
  obtain ⟨k,hk⟩ := dv
  by_cases small : k≤1
  · have := Nat.mul_le_mul_left (r*s) small
    omega
  · have := Nat.mul_le_mul_left (r*s) (show 2≤k by omega)
    nlinarith only [this,hk,up]

theorem input_le {n : ℕ} (hn : 0<n) : n ≤ ((∑ d ∈ n.divisors, ∏ e ∈ Finset.filter (d < ·) (n.divisors : Finset ℕ), e) : ℕ) := by
  have mem := Nat.mem_divisors_self n hn.ne'
  have pos := Finset.prod_pos (fun d (hd : d ∈ n.divisors) => Nat.pos_of_mem_divisors hd)
  exact (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem id mem)).trans
    ((size_bounds _ (fun d hd => Nat.pos_of_mem_divisors hd)).2 (Nat.one_mem_divisors.mpr hn.ne'))

theorem prime_unique {n p : ℕ} (hn : 0<n) (hp : p.Prime)
    (h : ((∑ d ∈ n.divisors, ∏ e ∈ Finset.filter (d < ·) (n.divisors : Finset ℕ), e) : ℕ)=((∑ d ∈ p.divisors, ∏ e ∈ Finset.filter (d < ·) (p.divisors : Finset ℕ), e) : ℕ)) : n=p := by
  have hd := input_divides hn
  rw [h,prime_formula hp,Nat.add_sub_cancel] at hd
  rcases hp.eq_one_or_self_of_dvd _ hd with rfl|eqp
  · rw [prime_formula hp,show ((∑ d ∈ Nat.divisors 1, ∏ e ∈ Finset.filter (d < ·) (Nat.divisors 1 : Finset ℕ), e) : ℕ)=1 by decide] at h
    have := hp.pos
    omega
  · exact eqp

/-- Equal divisor counts: the larger index lies in a finite candidate set computed from the
smaller. Products of two distinct primes on both sides have been excluded. -/
def H1 : Prop := ∀ m n : ℕ, 1 < m → m < n → ¬ m.Prime → ¬ n.Prime → ¬ m ∣ n →
    m.divisors.card = n.divisors.card →
    ¬ ((∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ m=p*q) ∧
       (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p<q ∧ n=p*q)) →
    n ∣ (∑ d ∈ m.divisors, ∏ e ∈ m.divisors.filter (d < ·), e) - 1 →
    (∑ d ∈ m.divisors, ∏ e ∈ m.divisors.filter (d < ·), e) ≠
    (∑ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (d < ·), e)

/-- Decreasing divisor counts: exclude a collision among the same finite divisibility candidates. -/
def H2 : Prop := ∀ m n : ℕ, 1 < m → m < n → ¬ m.Prime → ¬ n.Prime → ¬ m ∣ n →
    n.divisors.card < m.divisors.card →
    n ∣ (∑ d ∈ m.divisors, ∏ e ∈ m.divisors.filter (d < ·), e) - 1 →
    (∑ d ∈ m.divisors, ∏ e ∈ m.divisors.filter (d < ·), e) ≠
    (∑ d ∈ n.divisors, ∏ e ∈ n.divisors.filter (d < ·), e)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a220847.main := by
  intro same decreasing
  suffices ordered : ∀ m n : ℕ, 0 < m → m < n → a m ≠ a n by
    intro m n hm hn eqn
    rcases lt_trichotomy m n with h|h|h
    · exact False.elim (ordered m n hm h eqn)
    · exact h
    · exact False.elim (ordered n m hn h eqn.symm)
  intro m n hm lt eqn
  have hn : 0<n := by omega
  rw [num_formula hm,num_formula hn] at eqn
  have e : ((∑ d ∈ m.divisors, ∏ e ∈ Finset.filter (d < ·) (m.divisors : Finset ℕ), e) : ℕ)=((∑ d ∈ n.divisors, ∏ e ∈ Finset.filter (d < ·) (n.divisors : Finset ℕ), e) : ℕ) := by exact_mod_cast eqn
  have mm : 1 < m := by
    by_contra! h
    have me : m=1 := by omega
    rw [me,show ((∑ d ∈ Nat.divisors 1, ∏ e ∈ Finset.filter (d < ·) (Nat.divisors 1 : Finset ℕ), e) : ℕ)=1 by decide] at e
    have := input_le hn
    omega
  have mp : ¬ m.Prime := fun hp => lt.ne' (prime_unique hn hp e.symm)
  have np : ¬ n.Prime := fun hp => lt.ne (prime_unique hm hp e)
  have n4 : 4≤n := by
    by_contra! h
    have n3 : n=3 := by omega
    exact np (n3 ▸ (by decide : Nat.Prime 3))
  have notGrowing := fun c => (separated_by_card hm lt n4 c).ne e
  have notDvd : ¬ m ∣ n := by
    intro dv
    apply notGrowing
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset (fun d hd => Nat.mem_divisors.mpr
      ⟨(Nat.dvd_of_mem_divisors hd).trans dv,hn.ne'⟩) |>.mpr ?_
    exact ⟨n,Nat.mem_divisors_self _ hn.ne',fun h => lt.not_ge (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors h))⟩
  have cand := input_divides hn
  rw [←e] at cand
  rcases lt_or_eq_of_le (Nat.le_of_not_gt notGrowing) with dec|tie
  · exact decreasing m n mm lt mp np notDvd dec cand e
  · apply same m n mm lt mp np notDvd tie.symm _ cand e
    rintro ⟨⟨p,q,hp,hq,pq,rfl⟩,⟨r,s,hr,hs,rs,rfl⟩⟩
    exact separate_semiprimes hp hq hr hs pq rs lt e

end OMA.R_oeis_a220847_R1
