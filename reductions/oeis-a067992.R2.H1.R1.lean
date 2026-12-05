import OMAReductions.R_oeis_a067992_R2

namespace OMA.R_oeis_a067992_R2_H1_R1
open Finset OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2


private theorem count_arrivals {a : ℕ → ℕ} (start : a 0 = 1) (m : ℕ) :
    ((range m).filter (fun i => a (i+1)=2)).card =
      ((range m).filter (fun i => a i=2)).card + if a m=2 then 1 else 0 := by
  induction m with
  | zero => simp [start]
  | succ m ih =>
    rw [range_add_one, filter_insert, filter_insert]
    have h₁ : m ∉ (range m).filter (fun i => a (i+1)=2) := by simp
    have h₂ : m ∉ (range m).filter (fun i => a i=2) := by simp
    split_ifs <;> simp_all [card_insert_of_notMem]

private theorem card_odds (v : ℕ) : ((range (2*v)).filter Odd).card = v := by
  have same : (range v).image (fun j => 2*j+1) = (range (2*v)).filter Odd := by
    ext j
    simp only [mem_image, mem_range, mem_filter, Nat.odd_iff]
    constructor
    · rintro ⟨k,hk,rfl⟩
      omega
    · rintro ⟨bound,odd⟩
      exact ⟨j/2,by omega,by omega⟩
  rw [← same, card_image_of_injective _ (fun i j h => by omega), card_range]

/-- Before a first nonprimitive jump from 2 to twice an even index, a larger
odd index was already the source of an edge entering 2. -/
theorem earlier_large_arrival {a : ℕ → ℕ} {n v : ℕ}
    (g : a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m)
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))
    (at_two : a n = 2) (next : a (n+1) = 2*v) (ev : Even v) :
    ∃ i < n, 2*v < a i ∧ Odd (a i) ∧ a (i+1) = 2 := by
  let I := (range n).filter (fun i => a (i+1)=2)
  let O := (range n).filter (fun i => a i=2)
  let E := I ∪ O
  let nbr (i : ℕ) := if a i=2 then a (i+1) else a i
  have mem (i : ℕ) : i ∈ E ↔ i<n ∧ (a (i+1)=2 ∨ a i=2) := by
    simp only [E,I,O,mem_union,mem_filter,mem_range]
    tauto
  have cop (i : ℕ) (hi : i<n) : Nat.Coprime (a (i+1)) (a i) := by
    simpa using prim (i+1) (by omega) (by omega)
  have no_loop (i : ℕ) (hi : i<n) (left : a i=2) (right : a (i+1)=2) : False := by
    have h := cop i hi
    rw [left,right] at h
    exact (by decide : ¬Nat.Coprime 2 2) h
  have disj : Disjoint I O := by
    apply Finset.disjoint_left.mpr
    intro i hi ho
    simp only [I,mem_filter,mem_range] at hi
    simp only [O,mem_filter,mem_range] at ho
    exact no_loop i hi.1 ho.2 hi.2
  have cards : E.card = 2 * O.card + 1 := by
    have bal := count_arrivals g.1 n
    rw [at_two,if_pos rfl] at bal
    change I.card = O.card+1 at bal
    change (I ∪ O).card = 2 * O.card + 1
    rw [card_union_of_disjoint disj,bal]
    omega
  have eqrat (i : ℕ) (hi : i ∈ E) : ratio (a (i+1)) (a i) = ratio (nbr i) 2 := by
    obtain ⟨le, h⟩ := (mem i).mp hi
    rcases h with h | h
    · have no : a i≠2 := fun y => no_loop i le y h
      simp [nbr,no,h,ratio_symm 2 (a i)]
    · simp [nbr,h]
  have odd_nbr (i : ℕ) (hi : i ∈ E) : Odd (nbr i) := by
    obtain ⟨le,h⟩ := (mem i).mp hi
    rcases h with h | h
    · have no : a i≠2 := fun y => no_loop i le y h
      have c := cop i le
      rw [h, Nat.coprime_two_left] at c
      simpa [nbr,no] using c
    · have c := cop i le
      rw [h, Nat.coprime_two_right] at c
      simpa [nbr,h] using c
  have inj : Set.InjOn nbr (E : Set ℕ) := by
    intro i hi j hj same
    have hi' : i<n := ((mem i).mp hi).1
    have hj' : j<n := ((mem j).mp hj).1
    have qr := (eqrat i hi).trans (same ▸ (eqrat j hj).symm)
    rcases lt_trichotomy i j with less | eq | less
    · exact False.elim ((g.2 (j+1) (by omega)).2.1 (i+1) (by omega) (by omega) (by simpa using qr))
    · exact eq
    · exact False.elim ((g.2 (i+1) (by omega)).2.1 (j+1) (by omega) (by omega) (by simpa using qr.symm))
  have all : (range (2*v)).filter Odd ⊆ E.image nbr := by
    intro j hj
    have ⟨bound,odd⟩ := mem_filter.mp hj
    have co := Nat.coprime_two_right.mpr odd
    have jpos := Nat.odd_iff.mp odd
    obtain ⟨k,hk,hkn,hq⟩ := collision ((g.2 (n+1) (by omega)).2.2 j (by omega)
      (by rw [next]; exact mem_range.mp bound))
    have hh : ratio (a k) (a (k-1)) = ratio j 2 := by simpa [at_two] using hq
    have edge := primitive_unique (positive g k) (positive g (k-1)) (by omega) (by decide)
      (prim k hk (by omega)) co hh
    have back : k-1+1=k := by omega
    refine mem_image.mpr ⟨k-1, ?_, ?_⟩
    · apply (mem _).mpr
      rw [back]
      exact ⟨by omega, edge.elim (fun e => Or.inr e.2) (fun e => Or.inl e.1)⟩
    · unfold nbr
      rw [back]
      rcases edge with h | h
      · simp [h.1,h.2]
      · have jne : j≠2 := by omega
        simp [h.2,jne]
  by_contra! none
  have reverse : E.image nbr ⊆ (range (2*v)).filter Odd := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    obtain ⟨lt,h⟩ := (mem i).mp hi
    have odd := odd_nbr i hi
    have odd_mod := Nat.odd_iff.mp odd
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,odd⟩
    have out_bound (out : a i=2) : a (i+1) ≤ 2*v := by
      by_contra! larger
      apply (g.2 (i+1) (by omega)).2.2 (2*v) (by
        have hpos := positive g (n+1)
        rw [next] at hpos
        exact hpos) larger
      intro k hk hki he
      have banned := (g.2 (n+1) (by omega)).2.1 k hk (by omega)
      apply banned
      simpa [at_two,next,out] using he
    rcases h with h | h
    · have no : a i≠2 := fun out => no_loop i lt out h
      have aodd : Odd (a i) := by simpa [nbr,no] using odd
      have le : a i ≤ 2*v := by
        by_contra! big
        exact ((none i lt) big aodd) h
      dsimp [nbr] at odd_mod ⊢
      rw [if_neg no] at odd_mod ⊢
      omega
    · have le := out_bound h
      dsimp [nbr] at odd_mod ⊢
      rw [if_pos h] at odd_mod ⊢
      omega
  have eqsets := le_antisymm reverse all
  have ce := congrArg Finset.card eqsets
  rw [card_image_of_injOn inj,card_odds,cards] at ce
  obtain ⟨k,hk⟩ := ev
  omega


theorem missing_before_double {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n v : ℕ}
    (cur : a n = 2) (nxt : a (n+1) = 2*v) :
    ∀ i < n, a i ≠ v := by
  intro i hi hv
  obtain ⟨k, hk, hk', h⟩ := unit_used_on_departure g i
  have s := ratio_scale 2 v 1 (by decide)
  have fresh := (g.2 (n+1) (by omega)).2.1 k hk (by omega)
  apply fresh
  rw [show n+1-1 = n by omega, cur, nxt]
  simpa [hv, ratio_symm 1 v] using h.trans (by simpa [hv, ratio_symm 1 v] using s.symm)

theorem missing_multiples {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n v : ℕ}
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))
    (hv : 0 < v) (cur : a n = 2) (nxt : a (n+1) = 2*v) :
    ∀ i < n, ¬ v ∣ a i := by
  intro i hi hd
  have hlt : v < a i := lt_of_le_of_ne (Nat.le_of_dvd (positive g i) hd)
    (Ne.symm (missing_before_double g cur nxt i hi))
  obtain ⟨j,hj,h⟩ := proper_divisor_precedes g
    (fun k hk hki => prim k hk (by omega : k ≤ n)) hv hd hlt
  exact missing_before_double g cur nxt j (by omega) h

theorem high_arrival {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n v j : ℕ}
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))
    (hv : 0 < v) (cur : a n = 2) (nxt : a (n+1) = 2*v)
    (hj : 0 < j) (hjn : j ≤ n) (high : v < a j) :
    ¬ Nat.Coprime v (a (j-1)) := by
  intro cop
  obtain ⟨k,hk,hkj,he⟩ := collision ((g.2 j hj).2.2 v hv high)
  rcases primitive_unique (positive g _) (positive g _) hv (positive g _)
      (prim k hk (by omega)) cop he with hh | hh
  · exact missing_before_double g cur nxt k (by omega) hh.1
  · exact missing_before_double g cur nxt (k-1) (by omega) hh.2


theorem departure_barrier {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n v j d x : ℕ}
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))
    (hv : 0 < v) (cur : a n = 2) (nxt : a (n+1) = 2*v)
    (hj : 0 < j) (hjn : j ≤ n) (hd : 0 < d) (hx : a (j-1) = d*x)
    (cop : Nat.Coprime v x) : a j ≤ d*v := by
  by_contra! h
  obtain ⟨k,hk,hkj,he⟩ := collision ((g.2 j hj).2.2 (d*v) (Nat.mul_pos hd hv) h)
  rw [hx, ratio_scale d v x hd] at he
  have xp : 0 < x := by
    have hp := positive g (j-1)
    by_contra! hz
    simp [hx, Nat.eq_zero_of_le_zero hz] at hp
  rcases primitive_unique (positive g _) (positive g _) hv xp
      (prim k hk (by omega)) cop he with hh | hh
  · exact missing_before_double g cur nxt k (by omega) hh.1
  · exact missing_before_double g cur nxt (k-1) (by omega) hh.2

theorem high_revisited {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n v i : ℕ}
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))
    (hv : 1 < v) (cur : a n = 2) (nxt : a (n+1) = 2*v)
    (hi : i < n) (high : 2*v < a i) (toTwo : a (i+1) = 2) :
    ∃ t < i, a t = a i ∧ a (t+1) = 1 ∧ a (t-1) ≠ a (i-1) := by
  obtain ⟨k,hk,hki,h⟩ := collision ((g.2 (i+1) (by omega)).2.2 1 (by decide) (by omega))
  simp only [Nat.add_one_sub_one] at h
  rcases primitive_unique (positive g _) (positive g _) (by decide : 0 < 1) (positive g i)
    (prim k hk (by omega)) (Nat.coprime_one_left _) h with h' | h'
  · have ht : 0 < k-1 := by
      by_contra! hz
      have hz' : k-1 = 0 := by omega
      rw [hz',g.1] at h'
      omega
    have hi0 : 0 < i := by
      by_contra! hz
      rw [show i = 0 by omega,g.1] at high
      omega
    refine ⟨k-1, by omega, h'.2, by simpa [Nat.sub_add_cancel hk] using h'.1, ?_⟩
    intro he
    have := arrival_injective g ht hi0 h'.2 he
    omega
  · have hh := high_arrival g prim (by omega : 0 < v) cur nxt hk (by omega : k ≤ n)
          (show v < a k by rw [h'.1]; omega)
    rw [h'.2] at hh
    exact (hh (Nat.coprime_one_right _)).elim

theorem power_two_large_input {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n b i : ℕ}
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))
    (cur : a n = 2) (nxt : a (n+1) = 2*(2^b))
    (hi : 0 < i) (hin : i ≤ n) (high : 2*(2^b) < a i) :
    4 ∣ a (i-1) ∧ a (i-1) < 2^b := by
  let v := 2^b
  have hv : 0 < v := by dsimp [v]; positivity
  have ev : 2 ∣ a (i-1) := by
    by_contra h
    exact high_arrival g prim hv cur nxt hi hin (by omega : v < a i)
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left b)
  obtain ⟨x,hx⟩ := ev
  have ex : 2 ∣ x := by
    by_contra h
    have bound := departure_barrier g prim hv cur nxt hi hin (by decide : 0 < 2) hx
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left b)
    omega
  refine ⟨by omega, ?_⟩
  have ne := missing_before_double g cur nxt (i-1) (by omega)
  by_contra! small
  have big : v < a (i-1) := by change a (i-1) ≠ v at ne; change _ ≤ _ at small; omega
  have hpos : 0 < i-1 := by
    by_contra! hz
    rw [show i-1 = 0 by omega,g.1] at hx
    omega
  have ee : 2 ∣ a ((i-1)-1) := by
    by_contra h
    exact high_arrival g prim hv cur nxt hpos (by omega) big
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h).pow_left b)
  exact (Nat.not_coprime_of_dvd_of_dvd (by decide : 1 < 2) (by omega) ee) (prim _ hpos (by omega))


theorem dyadic_obstruction {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n b : ℕ}
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))
    (hb : 0 < b) (cur : a n = 2) (nxt : a (n+1) = 2*(2^b)) :
    ∃ i t, t < i ∧ i < n ∧ a t = a i ∧ 2*(2^b) < a i ∧
      a (t+1) = 1 ∧ a (i+1) = 2 ∧
      4 ∣ a (t-1) ∧ a (t-1) < 2^b ∧ 4 ∣ a (i-1) ∧ a (i-1) < 2^b ∧ a (t-1) ≠ a (i-1) := by
  have hv : 1 < (2:ℕ)^b := Nat.one_lt_pow (by omega) (by decide)
  obtain ⟨i,hin,hi,_,hn2⟩ := earlier_large_arrival
    g prim cur nxt (Even.pow_of_ne_zero (by decide : Even (2:ℕ)) (by omega))
  obtain ⟨t,hti,eq,ht1,ne⟩ := high_revisited g prim hv cur nxt hin hi hn2
  have pos (j : ℕ) (h : 2*(2^b) < a j) : 0 < j := by
    by_contra! z
    rw [show j = 0 by omega,g.1] at h
    omega
  have iB := power_two_large_input g prim cur nxt (pos _ hi) hin.le hi
  have hit : 2*(2^b) < a t := eq ▸ hi
  have tB := power_two_large_input g prim cur nxt (pos _ hit) (by omega) hit
  exact ⟨i,t,hti,hin,eq,hi,ht1,hn2,tB.1,tB.2,iB.1,iB.2,ne⟩

theorem dyadic_exponent {a : ℕ → ℕ} (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n b : ℕ}
    (prim : ∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1)))
    (hb : 0 < b) (cur : a n = 2) (nxt : a (n+1) = 2*(2^b)) : 4 ≤ b := by
  obtain ⟨i,t,_,_,_,_,_,_,ht,lt,hi,li,ne⟩ := dyadic_obstruction g prim hb cur nxt
  have p := positive g (i-1)
  have q := positive g (t-1)
  by_contra! small
  have bound : (2:ℕ)^b ≤ 8 := Nat.pow_le_pow_right (by decide) (show b ≤ 3 by omega)
  omega


/-- When the first missing unit denominator is a power of two, a possible failure requires
two separate entrances to the same oversized odd vertex, both from positive multiples of
four below the missing denominator. Find a smaller admissible move in that situation. -/
def H1 : Prop :=
  ∀ (a : ℕ → ℕ) (n b : ℕ), (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m) → (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) → a n = 2 → 4 ≤ b →
    (∀ j < n, ¬ 2^b ∣ a j) →
    (∃ i t, t < i ∧ i < n ∧ a t = a i ∧ 2*(2^b) < a i ∧
      a (t+1) = 1 ∧ a (i+1) = 2 ∧
      4 ∣ a (t-1) ∧ a (t-1) < 2^b ∧ 4 ∣ a (i-1) ∧ a (i-1) < 2^b ∧
      a (t-1) ≠ a (i-1)) →
    ∃ m : ℕ, 0 < m ∧ m < 2*(2^b) ∧ Admissible a (n+1) m

/-- For a mixed even denominator, both entrances to the oversized vertex must come from
different predecessors sharing a factor with the missing denominator. At every earlier
entrance the factorizations of the source bound the height that the move can reach. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n v : ℕ), (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m) → (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) → a n = 2 → Even v → 1 < v →
    (¬ ∃ b : ℕ, v = 2^b) → (∀ j < n, ¬ v ∣ a j) →
    (∀ j d x : ℕ, 0 < j → j ≤ n → 0 < d → a (j-1) = d*x →
      Nat.Coprime v x → a j ≤ d*v) →
    (∃ i t, t < i ∧ i < n ∧ a t = a i ∧ 2*v < a i ∧ Odd (a i) ∧
      a (t+1) = 1 ∧ a (i+1) = 2 ∧
      ¬ Nat.Coprime v (a (t-1)) ∧ ¬ Nat.Coprime v (a (i-1)) ∧ a (t-1) ≠ a (i-1)) →
    ∃ m : ℕ, 0 < m ∧ m < 2*v ∧ Admissible a (n+1) m

theorem main : H1 → H2 → OMA.R_oeis_a067992_R2.H1 := by
  intro hd hm a n ha hg prim cur hbad
  obtain ⟨k,hk⟩ := hbad
  let v := 2*k
  have g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧ ∀ m, 0 < m → m < a k → ¬ Admissible a k m) := ⟨ha,hg⟩
  have ap := positive g (n+1)
  have hv : 1 < v := by dsimp [v]; omega
  have nxt : a (n+1) = 2*v := by dsimp [v]; omega
  have ev : Even v := ⟨k,by dsimp [v]; omega⟩
  have no := missing_multiples g prim (by omega : 0 < v) cur nxt
  suffices h : ∃ m : ℕ, 0 < m ∧ m < 2*v ∧ Admissible a (n+1) m by
    obtain ⟨m,hp,hl,had⟩ := h
    exact (hg (n+1) (by omega)).2.2 m hp (by omega) had
  by_cases pow : ∃ b : ℕ, v = 2^b
  · obtain ⟨b,hb⟩ := pow
    have posb : 0 < b := by
      by_contra! hz
      simp [show b = 0 by omega] at hb
      omega
    rw [hb] at nxt no ⊢
    exact hd a n b g prim cur (dyadic_exponent g prim posb cur nxt) no
      (dyadic_obstruction g prim posb cur nxt)
  · obtain ⟨i,hin,hi,odd,hn2⟩ := earlier_large_arrival g prim cur nxt ev
    obtain ⟨t,hti,eq,ht1,ne⟩ := high_revisited g prim hv cur nxt hin hi hn2
    have pos (j : ℕ) (h : v < a j) : 0 < j := by
      by_contra! hz
      rw [show j = 0 by omega,ha] at h
      omega
    have ht : v < a t := by omega
    have hi' : v < a i := by omega
    exact hm a n v g prim cur ev hv pow no
      (fun _ _ _ hj hle hd' hx hc => departure_barrier g prim (by omega) cur nxt hj hle hd' hx hc)
      ⟨i,t,hti,hin,eq,hi,odd,ht1,hn2,
        high_arrival g prim (by omega) cur nxt (pos _ ht) (by omega) ht,
        high_arrival g prim (by omega) cur nxt (pos _ hi') (by omega) hi',ne⟩

end OMA.R_oeis_a067992_R2_H1_R1
