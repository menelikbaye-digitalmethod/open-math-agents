import OMAStatements.S_oeis_a373623

/-!
Scott R. Shannon's permutation conjecture, A373623. The first hypothesis is the even coverage
identified in the earlier @fundedkaizen split. The second concerns the neighbors of doubled
odd-prime powers. If such a number follows an even term, its selecting odd target must share
the odd prime. If it precedes an odd term, the doubled power itself becomes the target.
Arbitrarily late activation of a prime forces all its multiples into the sequence.
-/
namespace OMA.R_oeis_a373623_R2
open OMA.S_oeis_a373623 Filter

private theorem belowSum {x : ℕ} {l : List ℕ} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := ih h
      simp only [List.sum_cons]
      omega

private theorem target_insert (b u : ℕ) (r : List ℕ) :
    target (b::u::r) = if b%2 = u%2 then target (u::r) else u := by
  by_cases h : b%2=u%2
  · simp [target,h]
  · have hh : u%2 ≠ b%2 := Ne.symm h
    simp [target,h,hh]

theorem vstep (k : ℕ) : ((terms (k+1)).headD 0) = OMA.S_oeis_a373623.next (terms k) := rfl

theorem tstep (k : ℕ) :
    (target (terms (k+1))) = if ((terms (k+1)).headD 0)%2 = ((terms k).headD 0)%2 then (target (terms k)) else ((terms k).headD 0) := by
  cases k with
  | zero => exact target_insert _ _ _
  | succ k => exact target_insert _ _ _

theorem least {l : List ℕ} (ht : 1 < target l) :
    IsLeast {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < m.gcd (target l)} (OMA.S_oeis_a373623.next l) := by
  let b := (l.sum+1)*target l
  have hb : l.sum < b := by exact lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_right _ (by omega))
  have hd : target l ∣ b := dvd_mul_left _ _
  have hv : 0 < b ∧ b ∉ l ∧ 1 < b.gcd (target l) := ⟨by omega,fun h => (Nat.not_le_of_lt hb) (belowSum h),by
    simpa [Nat.gcd_eq_right hd] using ht⟩
  exact ⟨Nat.sInf_mem ⟨b,hv⟩, fun _ h => Nat.sInf_le h⟩

theorem invariant (k : ℕ) : 1 < ((terms k).headD 0) ∧ 1 < (target (terms k)) ∧ ((terms k).headD 0)%2 ≠ (target (terms k))%2 := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hc := (least ih.2.1).1.2.2
    have hh : 1 < ((terms (k+1)).headD 0) := lt_of_lt_of_le hc (Nat.gcd_le_left _ (least ih.2.1).1.1)
    rw [tstep]
    split <;> omega

theorem selected (k : ℕ) : IsLeast {m : ℕ | 0 < m ∧ m ∉ terms k ∧ 1 < m.gcd (target (terms k))} (((terms (k+1)).headD 0)) :=
  least (invariant k).2.1

theorem past {i j : ℕ} (h : i ≤ j) : ((terms i).headD 0) ∈ terms j := by
  induction j, h using Nat.le_induction with
  | base => cases i <;> simp [terms]
  | succ j _ ih => exact List.mem_cons_of_mem _ ih

theorem v_inj : Function.Injective (fun k => (terms k).headD 0) := by
  suffices h : ∀ i j : ℕ, i < j → ((terms i).headD 0) ≠ ((terms j).headD 0) by
    intro i j he
    rcases lt_trichotomy i j with h' | h' | h'
    · exact False.elim (h i j h' he)
    · exact h'
    · exact False.elim (h j i h' he.symm)
  intro i j h
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  intro eqv
  exact (selected j).1.2.1 (eqv ▸ past (show i ≤ j by omega))

theorem large (B : ℕ) : ∃ K, ∀ k ≥ K, B < ((terms k).headD 0) :=
  eventually_atTop.mp (v_inj.nat_tendsto_atTop.eventually_gt_atTop B)

theorem mem_terms {m k : ℕ} : m ∈ terms k ↔ m=1 ∨ m=2 ∨ ∃ j ≤ k, ((terms j).headD 0)=m := by
  induction k with
  | zero => simp [terms]; tauto
  | succ k ih =>
    change (m ∈ ((terms (k+1)).headD 0) :: terms k) ↔ _
    rw [List.mem_cons,ih]
    constructor
    · rintro (h|h|h|⟨j,hj,h⟩)
      · exact Or.inr (Or.inr ⟨_,le_rfl,h.symm⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j,by omega,h⟩)
    · rintro (h|h|⟨j,hj,h⟩)
      · tauto
      · tauto
      · rcases Nat.eq_or_lt_of_le hj with rfl|hj
        · exact Or.inl h.symm
        · exact Or.inr (Or.inr (Or.inr ⟨j,by omega,h⟩))

theorem a_tail (k : ℕ) : a (k+3) = ((terms k).headD 0) := by
  cases k with
  | zero => rfl
  | succ k =>
    unfold a
    rw [if_neg (by omega),show k+1+3-3=k+1 by omega]

theorem historical {k m : ℕ} (h : m ∈ terms k) : ∃ n ≥ 1, a n=m := by
  rcases mem_terms.mp h with rfl|rfl|⟨j,_,rfl⟩
  · exact ⟨1,by decide,rfl⟩
  · exact ⟨2,by decide,rfl⟩
  · exact ⟨j+3,by omega,a_tail j⟩

theorem force_multiple {p m : ℕ} (hp : 1 < p) (hpm : p ∣ m) (hm : 0 < m)
    (active : ∀ K, ∃ k ≥ K, p ∣ (target (terms k))) : ∃ n ≥ 1, a n=m := by
  by_contra no
  obtain ⟨N, hN⟩ := large m
  obtain ⟨k,hk,hkt⟩ := active N
  have gd := Nat.dvd_gcd hpm hkt
  have hg := Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hm) gd
  have hn := hN (k+1) (by omega)
  have hs := (selected k).2 (show 0 < m ∧ m ∉ terms k ∧ 1 < m.gcd (target (terms k)) from
    ⟨hm, fun h => no (historical h),lt_of_lt_of_le hp hg⟩)
  omega

theorem head_gt_two (k : ℕ) : 2 < ((terms k).headD 0) := by
  cases k with
  | zero => decide
  | succ k =>
    have h := (selected k).1.2.1
    have h2 : 2 ∈ terms k := mem_terms.mpr (Or.inr (Or.inl rfl))
    have neq : ((terms (k+1)).headD 0) ≠ 2 := fun eq => h (eq ▸ h2)
    have := (invariant (k+1)).1
    omega

private theorem split_index {n : ℕ} (hn : 1 ≤ n) :
    n=1 ∨ n=2 ∨ ∃ j, n=j+3 := by
  by_cases h : n<3
  · omega
  · exact Or.inr (Or.inr ⟨n-3,by omega⟩)

theorem a_positive {n : ℕ} (hn : 1 ≤ n) : 1 ≤ a n := by
  rcases split_index hn with rfl|rfl|⟨j,rfl⟩
  · decide
  · decide
  · rw [a_tail]; exact le_of_lt (invariant j).1

theorem a_injective : Set.InjOn a {n : ℕ | 1 ≤ n} := by
  intro n hn m hm eq
  rcases split_index hn with rfl|rfl|⟨i,rfl⟩ <;>
    rcases split_index hm with rfl|rfl|⟨j,rfl⟩ <;> try rfl
  all_goals try simp only [a_tail] at eq
  all_goals try change 1 = 2 at eq
  all_goals try change 2 = 1 at eq
  all_goals try change 1 = ((terms _).headD 0) at eq
  all_goals try change 2 = ((terms _).headD 0) at eq
  all_goals try change ((terms _).headD 0) = 1 at eq
  all_goals try change ((terms _).headD 0) = 2 at eq
  all_goals first | exact congrArg (·+3) (v_inj eq) | have := head_gt_two (by assumption : ℕ); omega | omega

theorem double_activation {p j k : ℕ} (hp : p.Prime) (hj : 0 < j)
    (val : ((terms (k+1)).headD 0) = 2*p^j)
    (localPattern : Even (((terms k).headD 0)) ∨ Odd (((terms (k+2)).headD 0))) : p ∣ (target (terms k)) ∨ p ∣ (target (terms (k+2))) := by
  rcases localPattern with he|ho
  · left
    have oddTarget : (target (terms k))%2=1 := by
      have := (invariant k).2.2
      have := Nat.even_iff.mp he
      omega
    by_contra no
    have h2 : Nat.Coprime 2 ((target (terms k))) := Nat.prime_two.coprime_iff_not_dvd.mpr (by
      intro hd; have := Nat.mod_eq_zero_of_dvd hd; omega)
    have hcop := h2.mul_left ((hp.coprime_iff_not_dvd.mpr no).pow_left j)
    have hgt : 1 < (((terms (k+1)).headD 0)).gcd ((target (terms k))) := (selected k).1.2.2
    rw [val,hcop.gcd_eq_one] at hgt
    omega
  · right
    have diff : ((terms (k+2)).headD 0)%2 ≠ ((terms (k+1)).headD 0)%2 := by
      rw [val]
      have := Nat.odd_iff.mp ho
      omega
    rw [tstep (k+1),if_neg diff,val]
    exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega : j ≠ 0)) _

theorem later_index {m K : ℕ} (big : (terms K).sum < m) (hm : 2 < m)
    (hit : ∃ n ≥ 1, a n=m) : ∃ k ≥ K, ((terms (k+1)).headD 0)=m := by
  obtain ⟨n,hn,hmn⟩ := hit
  rcases split_index hn with rfl|rfl|⟨j,rfl⟩
  · change 1=m at hmn; omega
  · change 2=m at hmn; omega
  rw [a_tail] at hmn
  have hj : K < j := by
    by_contra! small
    have := belowSum (past small)
    omega
  exact ⟨j-1,by omega,by simpa [show j-1+1=j by omega] using hmn⟩

theorem surj_of_active
    (evenHit : ∀ m : ℕ, 1 ≤ m → Even m → ∃ n ≥ 1, a n=m)
    (activate : ∀ p : ℕ, p.Prime → Odd p → ∀ K, ∃ k ≥ K, p ∣ (target (terms k))) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  refine ⟨fun n hn => a_positive hn,a_injective,?_⟩
  intro m hm
  change 1 ≤ m at hm
  rcases Nat.even_or_odd m with he|ho
  · exact evenHit m hm he
  by_cases h1 : m=1
  · exact ⟨1,by decide,by subst m; rfl⟩
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have po : Odd p := by
    rcases hp.eq_two_or_odd with rfl|h
    · have := (even_iff_two_dvd.mpr hd); exact False.elim ((Nat.not_even_iff_odd.mpr ho) this)
    · exact Nat.odd_iff.mpr h
  exact force_multiple hp.one_lt hd hm (activate p hp po)

/-- A local sufficient condition involving the positions of doubled powers. -/
theorem doubled_powers_suffice
    (evenHit : ∀ m : ℕ, 1 ≤ m → Even m → ∃ n ≥ 1, a n=m)
    (escape : ∀ p : ℕ, p.Prime → Odd p → ∀ B : ℕ, ∃ j : ℕ, 0 < j ∧ B < 2*p^j ∧
      ∀ n : ℕ, 2 ≤ n → a n=2*p^j → Even (a (n-1)) ∨ Odd (a (n+1))) :
    Set.BijOn a {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  apply surj_of_active evenHit
  intro p hp po K
  obtain ⟨j,hj,b,pat⟩ := escape p hp po ((terms K).sum+2)
  obtain ⟨k,hk,hv⟩ := later_index (by omega : (terms K).sum < 2*p^j) (by omega)
    (evenHit _ (by omega) (by simp))
  have va : a ((k+1)+3)=2*p^j := (a_tail _).trans hv
  have loc := pat _ (by omega) va
  rw [show k+1+3-1=k+3 by omega,show k+1+3+1=(k+2)+3 by omega,a_tail,a_tail] at loc
  rcases double_activation hp hj hv loc with h|h
  · exact ⟨k,hk,h⟩
  · exact ⟨k+2,by omega,h⟩


/-- Every positive even value appears. -/
def H1 : Prop := ∀ m : ℕ, 1 ≤ m → Even m → ∃ n ≥ 1, a n=m

/-- For each odd prime, arbitrarily large doubled powers avoid starting a run of two or more
even entries. The implication specifies positions and makes no assumption about occurrence. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → Odd p → ∀ B : ℕ, ∃ j : ℕ, 0 < j ∧ B < 2*p^j ∧
  ∀ n : ℕ, 2 ≤ n → a n=2*p^j → Even (a (n-1)) ∨ Odd (a (n+1))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a373623.main :=
  doubled_powers_suffice

end OMA.R_oeis_a373623_R2
