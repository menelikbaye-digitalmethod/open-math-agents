import OMAReductions.R_oeis_a067992_R2

-- Reduction oeis-a067992.R2.H2.R1 of step oeis-a067992.R2.H2
-- Credit: @cruxial-x
--
-- A sharper first-failure count. At a first nonprimitive upward move du -> dv,
-- every arrival at du comes from some x coprime to du. That x is a neighbour of u.
-- Since x is coprime to d, it is either a predecessor of u or a successor of u
-- that is coprime to d. Successors of u lie below v, so
--   #{j < dv coprime to du} < 2 #{j < v coprime to u} + 2 #{j < v coprime to du}.
-- H1 is the arithmetic fact that this is impossible for d in {5,8,10,12}. It has
-- been checked by computer for all coprime 2 <= u < v with u < 300, v < 1500.
-- H2 is the step restricted to the remaining gcds {2,3,4,6}.

namespace OMA.R_oeis_a067992_R2_H2_R1

open Finset
open OMA.S_oeis_a067992 OMA.R_oeis_a067992_R2

/-- Counting inequality: for `d ∈ {5,8,10,12}` and coprime `2 ≤ u < v`, the integers
below `d*v` coprime to `d*u` are at least twice as many as those below `v` coprime to
`u` plus twice as many as those below `v` coprime to `d*u`. -/
def H1 : Prop :=
  ∀ d u v : ℕ, d ∈ ({5, 8, 10, 12} : Finset ℕ) → 2 ≤ u → u < v → Nat.Coprime u v →
    2 * ((range v).filter (Nat.Coprime u)).card +
      2 * ((range v).filter (Nat.Coprime (d * u))).card ≤
    ((range (d * v)).filter (Nat.Coprime (d * u))).card

/-- The step restricted to the gcds `{2,3,4,6}`. -/
def H2 : Prop :=
  ∀ (a : ℕ → ℕ) (n : ℕ), a 0 = 1 →
    (∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) →
    (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))) →
    a n < a (n+1) → ¬ a n ∣ a (n+1) →
    ¬ Nat.Prime (a n) → ¬ Nat.Prime (a (n+1)) →
    Nat.gcd (a n) (a (n+1)) ∉ ({2, 3, 4, 6} : Finset ℕ)

theorem refined_count {a : ℕ → ℕ}
    (g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m)) {n d u v : ℕ}
    (prim : (∀ k, 0 < k → k ≤ n → Nat.Coprime (a k) (a (k-1))))
    (hd : 1 < d) (hu : 0 < u) (hv : 0 < v)
    (hcur : a n = d*u) (hnxt : a (n+1) = d*v) :
    ((range (d*v)).filter (Nat.Coprime (d*u))).card <
      2 * ((range v).filter (Nat.Coprime u)).card +
        2 * ((range v).filter (Nat.Coprime (d*u))).card := by
  have hbu : u < d*u := by nlinarith
  have hb : 1 < d*u := by nlinarith
  have hfr : ∀ k, 0 < k → k ≤ n → ratio (a k) (a (k-1)) ≠ ratio v u := by
    intro k hk hkn
    rw [← ratio_scale d v u (by omega)]
    simpa [hnxt,hcur] using (g.2 (n+1) (by omega)).2.1 k hk (by omega : k < n+1)
  -- arrivals and departures at a value x
  have req : (range (d*v)).filter (Nat.Coprime (d*u)) ⊆
      ((range (n+1)).filter (fun k => 0 < k ∧ a k = d*u)).image (fun k => a (k-1)) ∪
      ((range n).filter (fun k => a k = d*u)).image (fun k => a (k+1)) := by
    intro j hj
    obtain ⟨hjlt,hcop⟩ := mem_filter.mp hj
    have hlt := mem_range.mp hjlt
    have hjpos : 0 < j := by
      by_contra! hh
      have hj0 : j = 0 := by omega
      simp [hj0] at hcop
      omega
    obtain ⟨k,hk,hkn,coll⟩ := collision ((g.2 (n+1) (by omega)).2.2 j hjpos (by omega))
    exact seen_neighbor g prim (by omega) hjpos hcop.symm hk (by omega) (by simpa [hcur] using coll)
  have less : (range n).filter (fun k => a k = d*u) ⊂
      (range (n+1)).filter (fun k => 0 < k ∧ a k = d*u) := by
    refine (Finset.ssubset_iff_of_subset ?_).2 ?_
    · intro k h
      obtain ⟨hk,he⟩ := mem_filter.mp h
      have hlt := mem_range.mp hk
      have hk0 : k ≠ 0 := by intro h0; rw [h0,g.1] at he; omega
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,he⟩
    · refine ⟨n,mem_filter.mpr ⟨mem_range.mpr (by omega),?_,hcur⟩,?_⟩
      · by_contra! hh
        have : n = 0 := by omega
        rw [this,g.1] at hcur
        omega
      · simp
  -- successors of u lie below v
  have hylt : ∀ k, k < n → a k = u → a (k+1) < v := by
    intro k hkn he
    by_contra! hh
    rcases lt_or_eq_of_le hh with hl | heq
    · apply (g.2 (k+1) (by omega)).2.2 v hv hl
      intro l hl hlk
      simpa [he] using hfr l hl (by omega)
    · apply hfr (k+1) (by omega) (by omega)
      simp [he,heq]
  -- the refined lift: arrivals at du inject into predecessors of u and
  -- successors of u coprime to d
  have lift : ((range (n+1)).filter (fun k => 0 < k ∧ a k = d*u)).card ≤
      (((range (n+1)).filter (fun k => 0 < k ∧ a k = u)).image (fun k => a (k-1)) ∪
        (((range n).filter (fun k => a k = u)).image (fun k => a (k+1))).filter
          (Nat.Coprime d)).card := by
    apply card_le_card_of_injOn (fun k => a (k-1))
    · intro k hk
      obtain ⟨hkn,hkpos,he⟩ := mem_filter.mp hk
      have hkn' := mem_range.mp hkn
      have hcop := (prim k hkpos (by omega)).symm
      rw [he] at hcop
      have hc := hcop.coprime_dvd_right (dvd_mul_left u d)
      have hcd : Nat.Coprime d (a (k-1)) := (hcop.coprime_dvd_right (dvd_mul_right d u)).symm
      obtain ⟨l,hl,hlk,hcoll⟩ := collision ((g.2 k hkpos).2.2 u hu (by omega))
      have hmem := seen_neighbor g prim hu (positive g _) hc hl (by omega)
        (hcoll.trans (ratio_symm _ _))
      rcases mem_union.mp hmem with h1 | h2
      · exact mem_union_left _ h1
      · exact mem_union_right _ (mem_filter.mpr ⟨h2, hcd⟩)
    · intro i hi j hj h
      obtain ⟨_, hip, hix⟩ := mem_filter.mp hi
      obtain ⟨_, hjp, hjx⟩ := mem_filter.mp hj
      exact arrival_injective g hip hjp (hix.trans hjx.symm) h
  have inc : (range (n+1)).filter (fun k => 0 < k ∧ a k = u) ⊆
      (range n).filter (fun k => a k = u) := by
    intro k hk
    obtain ⟨hk',_,he⟩ := mem_filter.mp hk
    have hkn := mem_range.mp hk'
    have hne : k ≠ n := by intro h; rw [h,hcur] at he; omega
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),he⟩
  have down : ((range n).filter (fun k => a k = u)).card ≤
      ((range v).filter (Nat.Coprime u)).card := by
    apply card_le_card_of_injOn (fun k => a (k+1))
    · intro k hk
      obtain ⟨hkr,he⟩ := mem_filter.mp hk
      have hkn := mem_range.mp hkr
      have hc := (prim (k+1) (by omega) (by omega)).symm
      simp only [Nat.add_one_sub_one,he] at hc
      exact mem_filter.mpr ⟨mem_range.mpr (hylt k hkn he),hc⟩
    · intro i hi j hj heq
      have hij := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hh : i+1 = j+1 := arrival_injective g (by omega) (by omega) heq (by simpa using hij)
      omega
  have succd : (((range n).filter (fun k => a k = u)).image (fun k => a (k+1))).filter
      (Nat.Coprime d) ⊆ (range v).filter (Nat.Coprime (d*u)) := by
    intro y hy
    obtain ⟨hy1, hyd⟩ := mem_filter.mp hy
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hy1
    obtain ⟨hkr, he⟩ := mem_filter.mp hk
    have hkn := mem_range.mp hkr
    have hc := (prim (k+1) (by omega) (by omega)).symm
    simp only [Nat.add_one_sub_one,he] at hc
    exact mem_filter.mpr ⟨mem_range.mpr (hylt k hkn he), Nat.Coprime.mul hyd hc⟩
  have h1 := card_le_card req
  have h2 := card_union_le
    (((range (n+1)).filter (fun k => 0 < k ∧ a k = d*u)).image (fun k => a (k-1)))
    (((range n).filter (fun k => a k = d*u)).image (fun k => a (k+1)))
  have h2a := card_image_le (s := (range (n+1)).filter (fun k => 0 < k ∧ a k = d*u))
    (f := fun k => a (k-1))
  have h2b := card_image_le (s := (range n).filter (fun k => a k = d*u))
    (f := fun k => a (k+1))
  have h3 := card_lt_card less
  have h4 := card_union_le
    (((range (n+1)).filter (fun k => 0 < k ∧ a k = u)).image (fun k => a (k-1)))
    ((((range n).filter (fun k => a k = u)).image (fun k => a (k+1))).filter (Nat.Coprime d))
  have h4a := card_image_le (s := (range (n+1)).filter (fun k => 0 < k ∧ a k = u))
    (f := fun k => a (k-1))
  have h5 := card_le_card inc
  have h6 := card_le_card succd
  omega

theorem main : H1 → H2 → OMA.R_oeis_a067992_R2.H2 := by
  intro hcount hsmall a n ha hg prim hlt hnd hpn hpn1 hmem
  have hns := hsmall a n ha hg prim hlt hnd hpn hpn1
  have g : (a 0 = 1 ∧ ∀ k, 0 < k → 0 < a k ∧ Admissible a k (a k) ∧
      ∀ m, 0 < m → m < a k → ¬ Admissible a k m) := ⟨ha, hg⟩
  have hpos : 0 < Nat.gcd (a n) (a (n+1)) := Nat.gcd_pos_of_pos_left _ (positive g n)
  have hd5 : Nat.gcd (a n) (a (n+1)) ∈ ({5, 8, 10, 12} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem hns ⊢
    omega
  have hd1 : 1 < Nat.gcd (a n) (a (n+1)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd5
    omega
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left (a n) (a (n+1))
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right (a n) (a (n+1))
  have hcop : Nat.Coprime u v := by
    have h := Nat.coprime_div_gcd_div_gcd (m := a n) (n := a (n+1)) hpos
    have e1 : a n / Nat.gcd (a n) (a (n+1)) = u := by
      conv_lhs => arg 1; rw [hu]
      exact Nat.mul_div_cancel_left u hpos
    have e2 : a (n+1) / Nat.gcd (a n) (a (n+1)) = v := by
      conv_lhs => arg 1; rw [hv]
      exact Nat.mul_div_cancel_left v hpos
    rwa [e1, e2] at h
  generalize Nat.gcd (a n) (a (n+1)) = d at hd5 hd1 hpos hu hv
  have hup : 0 < u := by
    rcases Nat.eq_zero_or_pos u with h | h
    · have := positive g n; rw [hu, h, Nat.mul_zero] at this; omega
    · exact h
  have hvp : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h | h
    · have := positive g (n+1); rw [hv, h, Nat.mul_zero] at this; omega
    · exact h
  have hu2 : 2 ≤ u := by
    by_contra hh
    have h1 : u = 1 := by omega
    apply hnd
    rw [hu, hv, h1, Nat.mul_one]
    exact Dvd.intro v rfl
  have huv : u < v := by
    have h := hlt
    rw [hu, hv] at h
    exact Nat.lt_of_mul_lt_mul_left h
  have key := refined_count g prim hd1 hup hvp hu hv
  have hc := hcount _ u v hd5 hu2 huv hcop
  omega

end OMA.R_oeis_a067992_R2_H2_R1
