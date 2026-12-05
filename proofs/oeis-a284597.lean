import OMAStatements.S_oeis_a284597

open Finset Nat
open scoped BigOperators

namespace OMA.S_oeis_a284597

private theorem divisor_pairing {x Q : ℕ} (hx : 0 < x) (hmax : x < (Q + 1)^2) :
    divisorCount x ≤ 2 * ((Icc 1 Q).filter (· ∣ x)).card := by
  let low := x.divisors.filter (· ≤ Q)
  let high := x.divisors.filter (fun d => ¬ d ≤ Q)
  have hlow : low = (Icc 1 Q).filter (· ∣ x) := by
    ext d
    simp only [low, mem_filter, mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd, _⟩, hQ⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hd hx, hQ⟩, hd⟩
    · rintro ⟨⟨_, hQ⟩, hd⟩
      exact ⟨⟨hd, hx.ne'⟩, hQ⟩
  have hinj : high.card ≤ low.card := by
    apply card_le_card_of_injOn (x / ·)
    · intro d hd
      obtain ⟨hd, hdQ⟩ := mem_filter.mp hd
      have hdiv := dvd_of_mem_divisors hd
      obtain ⟨y, hy⟩ := hdiv
      have hdpos := pos_of_mem_divisors hd
      have hyQ : y ≤ Q := by
        by_contra! h
        have hprod := Nat.mul_le_mul (show Q + 1 ≤ d by omega) (show Q + 1 ≤ y by omega)
        nlinarith
      have he : x / d = y := by rw [hy, Nat.mul_div_cancel_left _ hdpos]
      change x / d ∈ low
      rw [he]
      exact mem_filter.mpr ⟨mem_divisors.mpr ⟨⟨d, hy.trans (mul_comm d y)⟩, hx.ne'⟩, hyQ⟩
    · intro a ha b hb he
      have ha' := dvd_of_mem_divisors (mem_filter.mp ha).1
      have hb' := dvd_of_mem_divisors (mem_filter.mp hb).1
      have hp : 0 < x / a := Nat.div_pos (Nat.le_of_dvd hx ha') (Nat.pos_of_dvd_of_pos ha' hx)
      change x / a = x / b at he
      apply Nat.eq_of_mul_eq_mul_left hp
      rw [Nat.div_mul_cancel ha', he, Nat.div_mul_cancel hb']
  rw [divisorCount, ← card_filter_add_card_filter_not (p := (· ≤ Q)), ← hlow]
  change low.card + high.card ≤ 2 * low.card
  omega

private theorem sample_divisibility {Q a b d : ℕ}
    (coprime : ∀ t < Q, a.Coprime (a*t + b)) :
    ((range Q).filter (fun t => d ∣ a*t + b)).card ≤ Q / d + 1 := by
  apply le_trans (card_le_card_of_injOn (· / d)
    (t := range (Q / d + 1)) ?_ ?_) (by simp)
  · intro t ht
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right
      (mem_range.mp (mem_filter.mp ht).1).le))
  · intro t ht u hu he
    obtain ⟨htQ, htD⟩ := mem_filter.mp ht
    obtain ⟨_, huD⟩ := mem_filter.mp hu
    have hcop : d.Coprime a := ((coprime t (mem_range.mp htQ)).coprime_dvd_right htD).symm
    have hh := (modEq_zero_iff_dvd.mpr htD).trans (modEq_zero_iff_dvd.mpr huD).symm
    have hmod := ModEq.cancel_left_of_coprime hcop (ModEq.add_right_cancel' b hh)
    change t % d = u % d at hmod
    change t / d = u / d at he
    have ht' := Nat.div_add_mod t d
    rw [he, hmod] at ht'
    exact ht'.symm.trans (Nat.div_add_mod u d)

private theorem dyadic_general (Q L : ℕ) :
    (∑ d ∈ Icc 1 (2^L), Q / d) ≤ Q * (L + 1) := by
  induction L with
  | zero => simp
  | succ L ih =>
    have hpow : 2^L ≤ 2^(L+1) := by
      rw [pow_succ]
      omega
    have hs : Icc 1 (2^(L+1)) = Icc 1 (2^L) ∪ Ioc (2^L) (2^(L+1)) := by
      ext d
      have hp : 0 < 2^L := by positivity
      simp only [mem_Icc, mem_union, mem_Ioc]
      omega
    have hd : Disjoint (Icc 1 (2^L)) (Ioc (2^L) (2^(L+1))) := by
      refine disjoint_left.mpr fun d hd he => ?_
      exact (not_lt_of_ge (mem_Icc.mp hd).2) (mem_Ioc.mp he).1
    rw [hs, sum_union hd]
    have hrest : (∑ d ∈ Ioc (2^L) (2^(L+1)), Q / d) ≤ Q := by
      calc
        _ ≤ ∑ _d ∈ Ioc (2^L) (2^(L+1)), Q / 2^L := by
          exact sum_le_sum fun d hd => Nat.div_le_div_left (mem_Ioc.mp hd).1.le (by positivity)
        _ = 2^L * (Q / 2^L) := by
          rw [sum_const, nsmul_eq_mul, Nat.card_Ioc, pow_succ, Nat.mul_two, Nat.add_sub_cancel]
          rfl
        _ ≤ Q := Nat.mul_div_le _ _
    rw [show L.succ + 1 = (L + 1) + 1 by omega, Nat.mul_add, Nat.mul_one]
    exact Nat.add_le_add ih hrest

/-- An elementary average bound for divisor counts in a coprime progression. -/
private theorem progression_average {Q L a b : ℕ} (hlog : Q ≤ 2^L)
    (h : ∀ t < Q, 0 < a*t + b ∧ a*t + b < (Q + 1)^2 ∧ a.Coprime (a*t + b)) :
    (∑ t ∈ range Q, divisorCount (a*t + b)) ≤ 2 * Q * (L + 2) := by
  calc
    _ ≤ ∑ t ∈ range Q, 2 * ((Icc 1 Q).filter (fun d => d ∣ a*t + b)).card := by
      exact sum_le_sum fun t ht => divisor_pairing (h t (mem_range.mp ht)).1
        (h t (mem_range.mp ht)).2.1
    _ = 2 * ∑ d ∈ Icc 1 Q, ((range Q).filter (fun t => d ∣ a*t + b)).card := by
      rw [← mul_sum]
      congr 1
      simp only [card_eq_sum_ones, sum_filter]
      exact sum_comm
    _ ≤ 2 * ∑ d ∈ Icc 1 Q, (Q / d + 1) := by
      exact Nat.mul_le_mul_left 2 (sum_le_sum fun d _ =>
        sample_divisibility (fun t ht => (h t ht).2.2))
    _ ≤ _ := by
      have hs : (∑ d ∈ Icc 1 Q, Q / d) ≤ Q * (L + 1) :=
        (sum_le_sum_of_subset (Icc_subset_Icc_right hlog)).trans (dyadic_general Q L)
      simp only [sum_add_distrib, sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one,
        show Q + 1 - 1 = Q by omega]
      rw [mul_assoc, show L + 2 = (L + 1) + 1 by omega, Nat.mul_add Q, Nat.mul_one]
      exact Nat.mul_le_mul_left 2 (Nat.add_le_add_right hs Q)

private theorem nth_prime_bound (k : ℕ) : Nat.nth Nat.Prime k ≤ 2^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q, hq, hkq, hqk⟩ := Nat.bertrand _ (Nat.prime_nth_prime k).ne_zero
    have hnext : Nat.nth Nat.Prime (k+1) ≤ q := by
      by_contra! h
      exact hkq.not_ge (Nat.le_nth_of_lt_nth_succ h hq)
    exact hnext.trans (hqk.trans (by rw [pow_succ]; omega))

private theorem choose_scale (B : ℕ) (hB : 0 < B) :
    ∃ T : ℕ, 0 < T ∧
      2 * B * (2 * (B * (B*T)) * (B + B * (B*T) + 1) + 2) < 2^T := by
  let C : ℕ := 4*B^5 + 4*B^4 + 4*B^3 + 4*B
  have hC : (0 : ℝ) < (C : ℝ) := by dsimp [C]; positivity
  have hlim := tendsto_pow_const_div_const_pow_of_one_lt 2 (r := (2 : ℝ)) (by norm_num)
  have hsmall := hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 / C by positivity))
  obtain ⟨T, hT, hs⟩ := (hsmall.and (Filter.eventually_ge_atTop (1 : ℕ))).exists
  have hbound : (C : ℝ) * (T : ℝ)^2 < 2^T := by
    have he := (div_lt_iff₀ (show (0 : ℝ) < 2^T by positivity)).mp hT
    have hh := (lt_div_iff₀ hC).mp (show (T : ℝ)^2 < 2^T / C by simpa [div_eq_mul_inv, mul_comm] using he)
    simpa [mul_comm] using hh
  refine ⟨T, by omega, lt_of_le_of_lt ?_ (by exact_mod_cast hbound)⟩
  have hTT : T ≤ T^2 := by nlinarith
  have h1 : 1 ≤ T^2 := by nlinarith
  calc
    _ = 4*B^5*T^2 + 4*B^4*T + 4*B^3*T + 4*B := by ring
    _ ≤ 4*B^5*T^2 + 4*B^4*T^2 + 4*B^3*T^2 + 4*B*T^2 :=
      Nat.add_le_add
        (Nat.add_le_add
          (Nat.add_le_add le_rfl (Nat.mul_le_mul_left (4*B^4) hTT))
          (Nat.mul_le_mul_left (4*B^3) hTT))
        (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (4*B) h1)
    _ = C*T^2 := by dsimp [C]; ring

private theorem distinct_primes_coprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hne : p ≠ q) : p.Coprime q :=
  hp.coprime_iff_not_dvd.mpr (fun hd => hne ((Nat.dvd_prime hq).mp hd |>.resolve_left hp.ne_one))

private theorem prime_prod_factor {α : Type*} (s : Finset α) (p : α → ℕ)
    (hprime : ∀ x ∈ s, (p x).Prime) (hinj : Set.InjOn p s) :
    divisorCount (∏ x ∈ s, p x) = 2^s.card ∧
      ∀ n : ℕ, (∀ x ∈ s, p x ∣ n) → (∏ x ∈ s, p x) ∣ n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [divisorCount]
  | @insert x s hxs ih =>
    have hprime' : ∀ y ∈ s, (p y).Prime := fun y hy => hprime y (mem_insert_of_mem hy)
    have hinj' : Set.InjOn p s := hinj.mono (fun _ hy => mem_insert_of_mem hy)
    obtain ⟨hc, hd⟩ := ih hprime' hinj'
    have hpx := hprime x (mem_insert_self _ _)
    have hcop : (p x).Coprime (∏ y ∈ s, p y) := by
      refine coprime_prod_right_iff.mpr fun y hy => distinct_primes_coprime hpx (hprime' y hy) ?_
      intro he
      have hxy := hinj (mem_insert_self _ _) (mem_insert_of_mem hy) he
      exact hxs (hxy ▸ hy)
    rw [prod_insert hxs, card_insert_of_notMem hxs]
    constructor
    · rw [divisorCount, hcop.card_divisors_mul, hpx.divisors, pow_succ, mul_comm]
      have hp2 : #{1, p x} = 2 := by simp [Ne.symm hpx.ne_one]
      rw [hp2]
      exact congrArg (· * 2) hc
    · intro n hn
      exact hcop.mul_dvd_of_dvd_of_dvd (hn x (mem_insert_self _ _))
        (hd n (fun y hy => hn y (mem_insert_of_mem hy)))

private theorem align_primes {α : Type*} (s : Finset α) (p tag : α → ℕ)
    (hprime : ∀ x ∈ s, (p x).Prime) (hinj : Set.InjOn p s)
    (htag : ∀ x ∈ s, tag x < p x) :
    ∃ r < (∏ x ∈ s, p x ^ 2), ∀ t x, x ∈ s →
      r + (∏ y ∈ s, p y ^ 2)*(t+1) + tag x ≡ p x [MOD p x ^ 2] := by
  let a (x : α) := p x ^ 2 + p x - tag x
  let modulus (x : α) := p x ^ 2
  have hpos (x) (hx : x ∈ s) : modulus x ≠ 0 := pow_ne_zero _ (hprime x hx).ne_zero
  have hcop : Set.Pairwise (↑s) (fun x y => (modulus x).Coprime (modulus y)) := by
    intro x hx y hy hxy
    exact Nat.Coprime.pow 2 2
      (distinct_primes_coprime (hprime x hx) (hprime y hy) (fun h => hxy (hinj hx hy h)))
  let r := Nat.chineseRemainderOfFinset a modulus s hpos hcop
  refine ⟨r.val, Nat.chineseRemainderOfFinset_lt_prod a modulus hpos hcop, ?_⟩
  intro t x hx
  have hQ : p x ^ 2 ∣ (∏ y ∈ s, p y ^ 2)*(t+1) :=
    (Finset.dvd_prod_of_mem (fun y => p y ^ 2) hx).mul_right _
  have hQ' := modEq_zero_iff_dvd.mpr hQ
  have ha := ((r.property x hx).add hQ').add_right (tag x)
  have hxle : tag x ≤ p x ^ 2 + p x := by have := htag x hx; omega
  simp only [Nat.add_zero] at ha
  rw [show a x + tag x = p x ^ 2 + p x by exact Nat.sub_add_cancel hxle] at ha
  apply ha.trans
  simpa only [modulus, Nat.zero_add] using
    (modEq_zero_iff_dvd.mpr (dvd_refl (p x ^ 2))).add_right (p x)

private theorem exists_small_samples {B Q L : ℕ} (hQ : 0 < Q) (hlog : Q ≤ 2^L)
    (a b : ℕ → ℕ)
    (h : ∀ i < B, ∀ t < Q, 0 < a i*t + b i ∧ a i*t + b i < (Q+1)^2 ∧
      (a i).Coprime (a i*t + b i)) :
    ∃ t < Q, ∀ i < B, divisorCount (a i*t + b i) ≤ 2*B*(L+2) := by
  let counts (t i : ℕ) := divisorCount (a i*t + b i)
  have sumBounds : (∑ t ∈ range Q, ∑ i ∈ range B, counts t i) ≤ Q * (2*B*(L+2)) := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _i ∈ range B, 2*Q*(L+2) :=
        sum_le_sum fun i hi => progression_average hlog (h i (mem_range.mp hi))
      _ = _ := by simp [mul_left_comm, mul_comm]
  obtain ⟨t, ht, hmin⟩ := exists_min_image (range Q)
    (fun t => ∑ i ∈ range B, counts t i) ⟨0, mem_range.mpr hQ⟩
  have hsum : (∑ i ∈ range B, counts t i) ≤ 2*B*(L+2) := by
    apply Nat.le_of_mul_le_mul_left _ hQ
    calc
      _ = ∑ _u ∈ range Q, ∑ i ∈ range B, counts t i := by simp
      _ ≤ _ := (sum_le_sum hmin).trans sumBounds
  exact ⟨t, mem_range.mp ht, fun i hi => (single_le_sum (f := counts t)
    (fun _ _ => Nat.zero_le _) (mem_range.mpr hi)).trans hsum⟩

theorem realize_order (B : ℕ) (hB : 0 < B) (rank : ℕ → ℕ)
    (hrank : ∀ i < B, rank i < B) :
    ∃ start : ℕ, 0 < start ∧
      ∀ i < B, ∀ j < B, rank i < rank j →
        divisorCount (start+i) < divisorCount (start+j) := by
  classical
  obtain ⟨T, hT, hscale⟩ := choose_scale B hB
  let W := B*T
  let L := 2*(B*W)*(B+B*W+1)
  let group (i : ℕ) := ({i} : Finset ℕ) ×ˢ range ((rank i+1)*T)
  let s := (range B).biUnion group
  let p (x : ℕ × ℕ) := Nat.nth Nat.Prime (B + (x.1*W + x.2))
  let Q := ∏ x ∈ s, p x ^ 2
  have group_mem {i : ℕ} {x : ℕ × ℕ} :
      x ∈ group i ↔ x.1 = i ∧ x.2 < (rank i+1)*T := by
    simp only [group, mem_product, mem_singleton, mem_range]
  have subsetGroup {i : ℕ} (hi : i < B) : group i ⊆ s :=
    fun x hx => mem_biUnion.mpr ⟨i, mem_range.mpr hi, hx⟩
  have indices (x : ℕ × ℕ) (hx : x ∈ s) : x.1 < B ∧ x.2 < W := by
    obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
    obtain ⟨hxi', hlt⟩ := group_mem.mp hxi
    have hiB := mem_range.mp hi
    exact ⟨hxi' ▸ hiB, hlt.trans_le (Nat.mul_le_mul_right _ (by have := hrank i hiB; omega))⟩
  have pp (x : ℕ × ℕ) : (p x).Prime := Nat.prime_nth_prime _
  have pLarge (x : ℕ × ℕ) : B < p x := by
    have := Nat.add_two_le_nth_prime (B + (x.1*W + x.2))
    exact lt_of_lt_of_le (by omega) this
  have pInj : Set.InjOn p s := by
    intro x hx y hy he
    have h := Nat.add_left_cancel ((Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective he)
    have hmod := congrArg (· % W) h
    have right : x.2 = y.2 := by
      simpa only [Nat.mul_add_mod', Nat.mod_eq_of_lt (indices x hx).2,
        Nat.mod_eq_of_lt (indices y hy).2] using hmod
    have left : x.1 = y.1 := by
      rw [right] at h
      exact Nat.eq_of_mul_eq_mul_right (by dsimp [W]; positivity) (Nat.add_right_cancel h)
    exact Prod.ext left right
  have Qpos : 0 < Q := prod_pos fun x _ => pow_pos (pp x).pos _
  have Qlarge : B < Q := by
    have hmem : (0,0) ∈ s := subsetGroup hB (group_mem.mpr ⟨rfl, by positivity⟩)
    have hdiv : p (0,0) ∣ Q :=
      (dvd_pow_self _ (by decide)).trans (dvd_prod_of_mem (fun x => p x ^ 2) hmem)
    exact (pLarge _).trans_le (Nat.le_of_dvd Qpos hdiv)
  have Qbound : Q ≤ 2^L := by
    have count : s.card ≤ B*W := by
      rw [← card_range B, ← card_range W, ← card_product]
      exact card_le_card fun x hx => mem_product.mpr
        ⟨mem_range.mpr (indices x hx).1, mem_range.mpr (indices x hx).2⟩
    have pBound {x} (hx : x ∈ s) : p x ≤ 2^(B+B*W+1) := by
      have hrow := Nat.mul_le_mul_right W (show x.1+1 ≤ B by
        have := (indices x hx).1
        omega)
      have hcol := (indices x hx).2
      refine (nth_prime_bound _).trans ?_
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.add_mul, Nat.one_mul] at hrow
      omega
    calc
      _ ≤ ∏ _ ∈ s, (2^(B+B*W+1) : ℕ)^2 := by
        exact prod_le_prod' fun x hx => Nat.pow_le_pow_left (pBound hx) _
      _ = 2^(2*s.card*(B+B*W+1)) := by rw [Finset.prod_const, ← pow_mul, ← pow_mul]; congr 1; ring
      _ ≤ _ := by apply Nat.pow_le_pow_right (by decide); dsimp [L]; gcongr
  obtain ⟨r, hr, align⟩ := align_primes s p Prod.fst (fun x _ => pp x) pInj
    (fun x hx => (indices x hx).1.trans (pLarge x))
  let value (t i : ℕ) := r + Q*(t+1) + i
  let factor (i : ℕ) := ∏ x ∈ group i, p x
  have group_div_count (i) (hi : i < B) :
      divisorCount (factor i) = 2^((rank i+1)*T) ∧ ∀ y : ℕ,
        (∀ x ∈ group i, p x ∣ y) → factor i ∣ y := by
    have hgroup := prime_prod_factor (group i) p (fun x _ => pp x)
      (pInj.mono (subsetGroup hi))
    simpa [factor, group, card_product] using hgroup
  have pDvd {x} (hx : x ∈ s) (t : ℕ) : p x ∣ value t x.1 := by
    exact ((align t x hx).dvd_iff (dvd_pow_self _ (by decide))).mpr dvd_rfl
  have pSquare {x} (hx : x ∈ s) (t : ℕ) : ¬ p x^2 ∣ value t x.1 := by
    intro hd
    have hd' := ((align t x hx).dvd_iff dvd_rfl).mp hd
    have hle := Nat.le_of_dvd (pp x).pos hd'
    nlinarith [(pp x).two_le]
  have pOnly {x : ℕ × ℕ} (hx : x ∈ s) (t i : ℕ) (hi : i < B)
      (hdvd : p x ∣ value t i) : i = x.1 := by
    have same := (modEq_zero_iff_dvd.mpr hdvd).trans (modEq_zero_iff_dvd.mpr (pDvd hx t)).symm
    have hs := ModEq.add_left_cancel' (r + Q*(t+1)) same
    change i % p x = x.1 % p x at hs
    rwa [Nat.mod_eq_of_lt (hi.trans (pLarge x)),
      Nat.mod_eq_of_lt ((indices x hx).1.trans (pLarge x))] at hs
  have fValue (t i) (hi : i < B) : factor i ∣ value t i := by
    apply (group_div_count i hi).2
    intro x hx
    have he := (group_mem.mp hx).1
    simpa only [he] using pDvd (subsetGroup hi hx) t
  have fQ (i) (hi : i < B) : factor i ∣ Q := by
    apply (group_div_count i hi).2
    intro x hx
    exact (dvd_pow_self _ (by decide)).trans
      (dvd_prod_of_mem (fun x => p x^2) (subsetGroup hi hx))
  let a (i : ℕ) := Q / factor i
  let b (i : ℕ) := value 0 i / factor i
  let c (t i : ℕ) := a i*t + b i
  have fv (t i) (hi : i < B) : factor i * c t i = value t i := by
    simp only [c, a, b, mul_add, ← mul_assoc]
    rw [Nat.mul_div_cancel' (fQ i hi), Nat.mul_div_cancel' (fValue 0 i hi)]
    unfold value
    ring
  have cop (t i) (hi : i < B) : Q.Coprime (c t i) := by
    refine Nat.coprime_prod_left_iff.mpr fun x hx => Nat.Coprime.pow_left 2 ?_
    apply (pp x).coprime_iff_not_dvd.mpr
    intro hdvd
    have hval : p x ∣ value t i := (fv t i hi) ▸ hdvd.mul_left (factor i)
    have he := pOnly hx t i hi hval
    have hxg : x ∈ group i := by
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp hx
      have hjx := (group_mem.mp hj).1
      exact (he.trans hjx).symm ▸ hj
    have hsquare : p x^2 ∣ value t i := by
      rw [← fv t i hi, pow_two]
      exact Nat.mul_dvd_mul (dvd_prod_of_mem p hxg) hdvd
    exact pSquare hx t (he ▸ hsquare)
  have cPositive (t i) (hi : i < B) : 0 < c t i := by
    have hvalue : 0 < value t i := by dsimp [value]; positivity
    have hprod : 0 < factor i * c t i := fv t i hi ▸ hvalue
    exact Nat.pos_of_mul_pos_left hprod
  have factors (t i) (hi : i < B) :
      divisorCount (value t i) = 2^((rank i+1)*T) * divisorCount (c t i) := by
    rw [← fv t i hi, divisorCount, ((cop t i hi).coprime_dvd_left (fQ i hi)).card_divisors_mul]
    exact congrArg (· * divisorCount (c t i)) (group_div_count i hi).1
  obtain ⟨t, ht, hs⟩ := exists_small_samples Qpos Qbound a b (fun i hi t ht => by
    refine ⟨cPositive t i hi, ?_, (cop t i hi).coprime_dvd_left (Nat.div_dvd_of_dvd (fQ i hi))⟩
    have hc : c t i ≤ value t i :=
      Nat.le_of_dvd (by dsimp [value]; positivity) ⟨factor i, by rw [mul_comm]; exact (fv t i hi).symm⟩
    refine hc.trans_lt ?_
    have hstep := Nat.mul_le_mul_left Q (show t+1 ≤ Q by omega)
    have hiQ : i < Q := hi.trans Qlarge
    change r < Q at hr
    dsimp [value]
    nlinarith only [hr, hiQ, hstep])
  refine ⟨r + Q*(t+1), by positivity, fun i hi j hj hlt => ?_⟩
  change divisorCount (value t i) < divisorCount (value t j)
  rw [factors t i hi, factors t j hj]
  have bound_i : divisorCount (c t i) < 2^T := (hs i hi).trans_lt hscale
  have bound_j : 1 ≤ divisorCount (c t j) := by
    exact card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (cPositive t j hj).ne'⟩
  calc
    _ < 2^((rank i+1)*T) * 2^T := Nat.mul_lt_mul_of_pos_left bound_i (by positivity)
    _ ≤ 2^((rank j+1)*T) := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right (by decide)
      rw [← Nat.add_one_mul]
      exact Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by simpa using Nat.mul_le_mul_left (2^((rank j+1)*T)) bound_j

theorem every_length : type_of% main := by
  intro n hn
  let rank (i : ℕ) := if i = 0 then n+1 else if i = n+1 then 0 else i
  obtain ⟨s, hs, order⟩ := realize_order (n+2) (by omega) rank (by
    intro i hi
    simp only [rank]
    split_ifs <;> omega)
  have inside (i : ℕ) (hi : 0 < i) (hin : i ≤ n) : rank i = i := by
    have h0 : i ≠ 0 := Nat.ne_of_gt hi
    have h1 : i ≠ n+1 := by omega
    simp only [rank, if_neg h0, if_neg h1]
  have first : rank 0 = n+1 := by simp only [rank, if_pos rfl]
  have last : rank (n+1) = 0 := by
    change (if n+1 = 0 then n+1 else if n+1 = n+1 then 0 else n+1) = 0
    rw [if_neg (Nat.succ_ne_zero n), if_pos (show n+1 = n+1 from rfl)]
  have left : rank 1 < rank 0 := by
    rw [inside 1 (by decide) hn, first]
    omega
  have right : rank (n+1) < rank n := by
    rwa [last, inside n hn le_rfl]
  refine ⟨s+1, by omega, hn, Or.inr ?_, ?_, ?_⟩
  · simpa using order 1 (by omega) 0 (by omega) left
  · intro i hi
    have hlt : rank (i+1) < rank (i+2) := by
      rw [inside (i+1) (by omega) (by omega), inside (i+2) (by omega) (by omega)]
      omega
    simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      (order (i+1) (by omega) (i+2) (by omega) hlt).le
  · rw [show s+1+n-1 = s+n by omega, show s+1+n = s+(n+1) by omega]
    exact order (n+1) (by omega) n (by omega) right

end OMA.S_oeis_a284597

theorem OMA.solution : type_of% @OMA.S_oeis_a284597.main := OMA.S_oeis_a284597.every_length
