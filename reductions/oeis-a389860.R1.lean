import OMAStatements.S_oeis_a389860

namespace OMA.R_oeis_a389860_R1

/-- A nonempty fibre contained in 4ℕ has at least three elements. This includes
Carmichael's singleton obstruction and the same-parity two-element case. -/
def H1 : Prop := ∀ k : ℕ, 4 ∣ k → ∀ s : Finset ℕ,
  (∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k) → s.Nonempty →
  (∀ t ∈ s, 4 ∣ t) → 3 ≤ s.card

/-- The integral-mean obstruction for three preimages all divisible by four. -/
def H2 : Prop := ∀ k : ℕ, 4 ∣ k → ∀ s : Finset ℕ,
  (∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k) → s.card = 3 →
  (∀ t ∈ s, 4 ∣ t) → ¬ 3 ∣ ∑ t ∈ s, t

/-- When an odd preimage has a partner of the indicated shape, there is a
fourth preimage in addition to the odd one, its double and the partner. -/
def H3 : Prop := ∀ x y : ℕ, Odd x → 0 < y → (108 ∣ y ∨ 252 ∣ y) → x.totient = y.totient →
  ∃ z : ℕ, 0 < z ∧ z.totient = y.totient ∧ z ≠ x ∧ z ≠ 2*x ∧ z ≠ y

/-- The odd preimages of the totient come in pairs with their doubles. The
remaining preimages contribute their own cardinality and sum. -/
theorem fiber_partition {k : ℕ} (s : Finset ℕ)
    (hs : ∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k) :
    s.card = 2 * (s.filter Odd).card + (s.filter (4 ∣ ·)).card ∧
    (∑ t ∈ s, t) = 3 * (∑ t ∈ s.filter Odd, t) + ∑ t ∈ s.filter (4 ∣ ·), t := by
  classical
  let o := s.filter Odd
  let d := o.image (2 * ·)
  let q := s.filter (4 ∣ ·)
  have h2 (x : ℕ) (hx : Odd x) : 2*x ∈ s ↔ x ∈ s := by
    rw [hs, hs, Nat.totient_mul (Nat.coprime_two_left.mpr hx), Nat.totient_two, one_mul]
    simp
  have eqs : s = o ∪ d ∪ q := by
    ext t
    simp only [o,d,q,Finset.mem_union,Finset.mem_filter,Finset.mem_image]
    constructor
    · intro ht
      obtain ⟨u, rfl | rfl⟩ := Nat.even_or_odd' t
      · by_cases hu : Odd u
        · exact Or.inl (Or.inr ⟨u, ⟨(h2 _ hu).mp ht, hu⟩,rfl⟩)
        · exact Or.inr ⟨ht, by rw [Nat.odd_iff] at hu; omega⟩
      · exact Or.inl (Or.inl ⟨ht, u, rfl⟩)
    · rintro ((⟨ht,_⟩ | ⟨u,⟨hu,hodd⟩,rfl⟩) | ⟨ht,_⟩)
      · exact ht
      · exact (h2 _ hodd).mpr hu
      · exact ht
  have od : Disjoint o d := by
    apply Finset.disjoint_left.mpr
    rintro t ht htd
    obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp htd
    have hodd := (Finset.mem_filter.mp ht).2
    rw [Nat.odd_iff] at hodd
    omega
  have oq : Disjoint (o ∪ d) q := by
    apply Finset.disjoint_left.mpr
    intro t ht hq
    have hm := (Finset.mem_filter.mp hq).2
    rcases Finset.mem_union.mp ht with ho | hd
    · have hz := (Finset.mem_filter.mp ho).2
      rw [Nat.odd_iff] at hz
      omega
    · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hd
      have hz := (Finset.mem_filter.mp hx).2
      rw [Nat.odd_iff] at hz
      omega
  have hinj : Function.Injective (fun x : ℕ => 2*x) := by
    intro x y h
    change 2*x = 2*y at h
    omega
  have hcard : d.card = o.card := Finset.card_image_of_injective _ hinj
  have hsum : (∑ t ∈ d, t) = 2 * ∑ t ∈ o, t := by
    rw [Finset.mul_sum]
    exact Finset.sum_image (fun _ _ _ _ h => hinj h)
  change s.card = 2*o.card+q.card ∧ (∑ t ∈ s,t) = 3*(∑ t ∈ o,t) + ∑ t ∈ q,t
  rw [eqs,Finset.card_union_of_disjoint oq,Finset.card_union_of_disjoint od,
    Finset.sum_union oq,Finset.sum_union od,hcard,hsum]
  omega

theorem triple_fiber {k x : ℕ} (s : Finset ℕ)
    (hs : ∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k)
    (hc : s.card = 3) (hx : x ∈ s) (ho : Odd x) :
    ∃ y : ℕ, 0 < y ∧ 4 ∣ y ∧ y.totient = k ∧ s = {x, 2 * x, y} ∧
      ∀ z : ℕ, 0 < z → 4 ∣ z → z.totient = k → z = y := by
  obtain ⟨hxp, hxt⟩ := (hs x).mp hx
  have htwo : 2 * x ∈ s := (hs _).mpr
    ⟨by omega, (Nat.totient_two_mul_of_odd ho).trans hxt⟩
  have hd : 2 * x ∈ s.erase x := Finset.mem_erase.mpr ⟨by omega, htwo⟩
  have hcard : ((s.erase x).erase (2*x)).card = 1 := by
    rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hx, hc]
  obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
  have hrem : y ∈ (s.erase x).erase (2*x) := by simp [hy]
  obtain ⟨hyd, hy₁⟩ := Finset.mem_erase.mp hrem
  obtain ⟨hyx, hym⟩ := Finset.mem_erase.mp hy₁
  obtain ⟨hyp, hyt⟩ := (hs y).mp hym
  have heq : s = {x, 2*x, y} := calc
    s = insert x (s.erase x) := (Finset.insert_erase hx).symm
    _ = insert x (insert (2*x) ((s.erase x).erase (2*x))) := by rw [Finset.insert_erase hd]
    _ = {x, 2*x, y} := by rw [hy]
  have hxo := Nat.odd_iff.mp ho
  have unique_odd {z : ℕ} (hz : z ∈ s) (hzo : Odd z) : z = x := by
    obtain ⟨hzp, hzt⟩ := (hs z).mp hz
    have hdouble : 2*z ∈ s := (hs _).mpr
      ⟨by omega, (Nat.totient_two_mul_of_odd hzo).trans hzt⟩
    rw [heq] at hz hdouble
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz hdouble
    have := Nat.odd_iff.mp hzo
    omega
  have hyno : ¬Odd y := fun h => hyx (unique_odd hym h)
  rw [Nat.odd_iff] at hyno
  have hyfour : 4 ∣ y := by
    by_contra hn
    have hhalf : Odd (y/2) := Nat.odd_iff.mpr (by omega)
    have hyy : 2*(y/2) = y := by omega
    have hmem : y/2 ∈ s := (hs _).mpr ⟨by omega, by
      rw [← Nat.totient_two_mul_of_odd hhalf, hyy, hyt]⟩
    have := unique_odd hmem hhalf
    omega
  refine ⟨y, hyp, hyfour, hyt, heq, ?_⟩
  intro z hzp hzfour hzt
  have hmem := (hs z).mpr ⟨hzp, hzt⟩
  rw [heq] at hmem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  omega

theorem totient_isolation_divisibility (y : ℕ) (hy : 0 < y) (h4 : 4 ∣ y) (h3 : 3 ∣ y)
    (unique : ∀ z : ℕ, 0 < z → 4 ∣ z → z.totient = y.totient → z = y) :
    108 ∣ y ∨ 252 ∣ y := by
  have h9 : 9 ∣ y := by
    by_contra h9
    obtain ⟨t, rfl⟩ := h3
    have heq : (2 * t).totient = (3 * t).totient := by
      rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_two (by omega),
        Nat.totient_mul_of_prime_of_not_dvd Nat.prime_three (by omega)]
    have := unique (2 * t) (by omega) (by omega) heq
    omega
  obtain ⟨t, rfl⟩ := h9
  by_cases h27 : 27 ∣ 9 * t
  · left
    omega
  by_cases h7 : 7 ∣ t
  · right
    omega
  have h9t : Nat.Coprime 9 t :=
    (Nat.coprime_pow_left_iff (by decide : 0 < 2) 3 t).2
      (Nat.prime_three.coprime_iff_not_dvd.2 (by omega))
  have heq : (7 * t).totient = (9 * t).totient := by
    rw [Nat.totient_mul_of_prime_of_not_dvd (by decide : Nat.Prime 7) h7,
      Nat.totient_mul h9t, show Nat.totient 9 = 6 by decide]
  have := unique (7 * t) (by omega) (by omega) heq
  omega

theorem four_dvd_preimage_exception {y : ℕ} (hy : 4 ∣ y) (hpos : 0 < y)
    (ht : ¬ 4 ∣ y.totient) : y = 4 := by
  obtain ⟨u, rfl⟩ := hy
  by_contra h
  have hu : 2 < 2*u := by omega
  obtain ⟨b, hb⟩ := Nat.totient_even hu
  apply ht
  refine ⟨b, ?_⟩
  rw [show 4*u = 2*(2*u) by omega, Nat.totient_two_mul_of_even (even_two_mul u), hb]
  omega

theorem four_dvd_of_fiber {k : ℕ} {s : Finset ℕ}
    (hs : ∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k) (hne : s.Nonempty)
    (hall : ∀ t ∈ s, 4 ∣ t) : 4 ∣ k := by
  by_contra hk
  obtain ⟨y, hy⟩ := hne
  obtain ⟨hpos, hval⟩ := (hs y).mp hy
  have hy4 := four_dvd_preimage_exception (hall y hy) hpos (hval ▸ hk)
  subst y
  have hk2 : k = 2 := hval.symm.trans (by decide)
  have h3 := hall 3 ((hs 3).mpr ⟨by decide, hk2 ▸ (by decide)⟩)
  omega


/-- With an odd preimage x and at most two elements, the fibre is {x,2x}. -/
theorem small_with_odd {k x : ℕ} {s : Finset ℕ}
    (hs : ∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k) (hx : x ∈ s) (ho : Odd x)
    (hcard : s.card ≤ 2) : s = {x,2*x} := by
  have hxpos := ((hs _).mp hx).1
  have hne : x ≠ 2*x := by omega
  have hdx : 2*x ∈ s := by
    apply (hs _).mpr
    rw [Nat.totient_mul (Nat.coprime_two_left.mpr ho), Nat.totient_two, one_mul]
    exact ⟨by omega,((hs _).mp hx).2⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · simp [Finset.insert_subset_iff, hx, hdx]
  · simpa [hne] using hcard

/-- A hypothetical integral mean must have totient divisible by four. Its
fibre is either contained in 4ℕ or has the displayed restricted third term. -/
theorem integral_mean_cases {n k : ℕ} (hn : n = 1 ∨ n = 2 ∨ n = 3)
    (s : Finset ℕ) (hs : ∀ t : ℕ, t ∈ s ↔ 0 < t ∧ t.totient = k)
    (hc : s.card = n) (hdvd : n ∣ ∑ t ∈ s,t) :
    4 ∣ k ∧ ((∀ t ∈ s, 4 ∣ t) ∨ ∃ x y : ℕ, Odd x ∧ 0 < y ∧ (108 ∣ y ∨ 252 ∣ y) ∧
      x.totient = y.totient ∧ y.totient = k ∧ s = {x,2*x,y}) := by
  obtain ⟨hsize,_⟩ := fiber_partition s hs
  by_cases he : (s.filter Odd).Nonempty
  · obtain ⟨x,hx⟩ := he
    obtain ⟨hx,ho⟩ := Finset.mem_filter.mp hx
    have hxpos := ((hs _).mp hx).1
    have hxmod := Nat.odd_iff.mp ho
    by_cases hsmall : n ≤ 2
    · have hp := small_with_odd hs hx ho (by omega)
      have hnex : x ≠ 2*x := by omega
      have hc2 : s.card = 2 := by simp [hp, hnex]
      have hn2 : n = 2 := by omega
      rw [hn2,hp] at hdvd
      simp [hnex] at hdvd
      omega
    · have hthree : s.card = 3 := by omega
      obtain ⟨y,hypos,hy4,hyk,heq,huniq⟩ := triple_fiber s hs hthree hx ho
      have hnex : x ≠ 2*x := by omega
      have hxy : x ≠ y := by omega
      have hdxy : 2*x ≠ y := by omega
      have hn3 : n = 3 := by omega
      rw [heq,hn3] at hdvd
      simp [hnex,hxy,hdxy] at hdvd
      have hy3 : 3 ∣ y := by omega
      have hint := totient_isolation_divisibility y hypos hy4 hy3 (fun z hz h4 hzphi => huniq z hz h4 (hzphi.trans hyk))
      have hk4 : 4 ∣ k := by
        by_contra hk
        have hy := four_dvd_preimage_exception hy4 hypos (hyk ▸ hk)
        omega
      exact ⟨hk4, Or.inr ⟨x,y,ho,hypos,hint,((hs x).mp hx).2.trans hyk.symm,hyk,heq⟩⟩
  · have hz : (s.filter Odd).card = 0 := by simpa using he
    have hsub : s.filter (4 ∣ ·) = s := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
    have hfour : ∀ t ∈ s, 4 ∣ t := fun t ht => (Finset.mem_filter.mp (hsub ▸ ht)).2
    exact ⟨four_dvd_of_fiber hs (Finset.card_pos.mp (by omega)) hfour, Or.inl hfour⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a389860.main := by
  intro lower triple fourth n k hn s hs hc hdvd
  obtain ⟨hk4,hall | ⟨x,y,ho,hy,hshape,hphi,hyk,heq⟩⟩ := integral_mean_cases hn s hs hc hdvd
  · have hmin := lower k hk4 s hs (Finset.card_pos.mp (by omega)) hall
    have hn3 : n = 3 := by omega
    exact triple k hk4 s hs (by omega) hall (hn3 ▸ hdvd)
  · obtain ⟨z,hzp,hzphi,hzx,hzdx,hzy⟩ := fourth x y ho hy hshape hphi
    have hzmem := (hs z).mpr ⟨hzp,hzphi.trans hyk⟩
    simp [heq,hzx,hzdx,hzy] at hzmem

end OMA.R_oeis_a389860_R1
