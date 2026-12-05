import OMAReductions.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1

-- Reduction Erdos711.erdos_711.parts.i.R2.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @AmfixXx
/-!
We refine studer's block cutoff (PR #32453) by partitioning divisors according
to a chosen prime above sqrt(n). Small groups have twice their cardinality
in hits, by applying the established block lemma in two disjoint windows.
Two distinct groups share at most one hit per length-n block. Inclusion-
exclusion through pairs then rules out the small-group, low-collision case.
The remaining two hypotheses are separate large-group and many-group cases.
-/
namespace OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1

open Filter Finset

/-- A critical family with a prime group above the quarter-window cutoff. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    let b := q/2
    let c := q/4
    ∀ r : ℕ, n^2 < r → r < (Icc 1 n).lcm id →
      let I := Icc (r+1) (r+n*q)
      let N := fun W : Finset ℕ => I.filter fun y => ∃ d ∈ W, d ∣ y
      ∀ V : Finset ℕ,
        (∀ d ∈ V, 1 ≤ d ∧ d ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) →
        (∃ y ∈ I, q < (V.filter (· ∣ y)).card) →
        (∀ C ⊆ I, C.card ≤ ⌊(n:ℝ)^(δ/4)⌋₊ → ∃ d ∈ V, ∀ x ∈ C, ¬ d ∣ x) →
        b*(4*b+1) < V.card →
        (N V).card + 1 = V.card →
        (∀ W ⊂ V, W.card ≤ (N W).card) →
        (∀ d ∈ V, N (V.erase d) = N V) →
        (∃ p : ℕ, p.Prime ∧ Nat.sqrt n < p ∧
          c*(4*c+1) < (V.filter (fun d => p ∣ d)).card) → False

/-- The remaining small-group regime requires many pairs of occupied primes. -/
def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → δ < 1/2 → ∀ᶠ n : ℕ in atTop,
    let q := ⌊(n:ℝ)^δ⌋₊
    let b := q/2
    let c := q/4
    ∀ r : ℕ, n^2 < r → r < (Icc 1 n).lcm id →
      let I := Icc (r+1) (r+n*q)
      let N := fun W : Finset ℕ => I.filter fun y => ∃ d ∈ W, d ∣ y
      ∀ V : Finset ℕ,
        (∀ d ∈ V, 1 ≤ d ∧ d ≤ n ∧ ∃ p : ℕ, p.Prime ∧ p ∣ d ∧ Nat.sqrt n < p) →
        (∃ y ∈ I, q < (V.filter (· ∣ y)).card) →
        (∀ C ⊆ I, C.card ≤ ⌊(n:ℝ)^(δ/4)⌋₊ → ∃ d ∈ V, ∀ x ∈ C, ¬ d ∣ x) →
        b*(4*b+1) < V.card →
        (N V).card + 1 = V.card →
        (∀ W ⊂ V, W.card ≤ (N W).card) →
        (∀ d ∈ V, N (V.erase d) = N V) →
        ∀ f : ℕ → ℕ,
          (∀ d ∈ V, (f d).Prime ∧ Nat.sqrt n < f d ∧ f d ∣ d) →
          (∀ p ∈ V.image f, (V.filter (fun d => f d = p)).card ≤ c*(4*c+1)) →
          2*(V.card+1) ≤ q*(V.image f).card*((V.image f).card-1) → False

theorem pair_prod_gt {n p t : ℕ} (hp : n.sqrt < p) (ht : n.sqrt < t) :
    n < p*t := by
  calc
    n < (n.sqrt+1)^2 := Nat.lt_succ_sqrt' n
    _ = (n.sqrt+1)*(n.sqrt+1) := by ring
    _ ≤ p*t := Nat.mul_le_mul (by omega) (by omega)

private theorem pair_dvd {p t x : ℕ} (hp : p.Prime) (ht : t.Prime)
    (hne : p ≠ t) (hpx : p ∣ x) (htx : t ∣ x) : p*t ∣ x := by
  have hc : p.Coprime t := hp.coprime_iff_not_dvd.mpr
    (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp ht).mp h))
  rw [← hc.lcm_eq_mul]
  exact Nat.lcm_dvd hpx htx

private theorem block_unique {n p t x y : ℕ} (hp : p.Prime) (ht : t.Prime)
    (hne : p ≠ t) (hpbig : n.sqrt < p) (htbig : n.sqrt < t)
    (hxy : x ≤ y) (hw : y-x < n)
    (hpx : p ∣ x) (htx : t ∣ x) (hpy : p ∣ y) (hty : t ∣ y) : x = y := by
  by_contra h
  have hd : p*t ∣ y-x := Nat.dvd_sub (pair_dvd hp ht hne hpy hty)
    (pair_dvd hp ht hne hpx htx)
  have hl := Nat.le_of_dvd (show 0 < y-x by omega) hd
  have hg := pair_prod_gt hpbig htbig
  omega

private theorem common_hits_bound (r n q p t : ℕ) (hn : 0 < n)
    (hp : p.Prime) (ht : t.Prime) (hne : p ≠ t)
    (hpbig : n.sqrt < p) (htbig : n.sqrt < t) :
    ((Icc (r+1) (r+n*q)).filter (fun y => p ∣ y ∧ t ∣ y)).card ≤ q := by
  classical
  let S := (Icc (r+1) (r+n*q)).filter (fun y => p ∣ y ∧ t ∣ y)
  let f (y : ℕ) := (y-(r+1))/n
  change S.card ≤ q
  rw [← Finset.card_range q]
  apply Finset.card_le_card_of_injOn f
  · intro y hy
    have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
    have he := Nat.mod_add_div (y-(r+1)) n
    apply Finset.mem_range.mpr
    change (y-(r+1))/n < q
    by_contra! h
    have hm := Nat.mul_le_mul_left n h
    omega
  · intro x hx y hy heq
    have hxI := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
    have hyI := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
    have hxd := (Finset.mem_filter.mp hx).2
    have hyd := (Finset.mem_filter.mp hy).2
    have ex := Nat.mod_add_div (x-(r+1)) n
    have ey := Nat.mod_add_div (y-(r+1)) n
    have mx := Nat.mod_lt (x-(r+1)) hn
    have my := Nat.mod_lt (y-(r+1)) hn
    change (x-(r+1))/n = (y-(r+1))/n at heq
    rw [← heq] at ey
    by_cases hxy : x ≤ y
    · exact block_unique hp ht hne hpbig htbig hxy (by omega)
        hxd.1 hxd.2 hyd.1 hyd.2
    · exact (block_unique hp ht hne hpbig htbig (show y ≤ x by omega)
        (by omega) hyd.1 hyd.2 hxd.1 hxd.2).symm

/-- Two uses of studer's checked block lemma in disjoint subintervals. -/
private theorem double_group (r n q : ℕ) (U : Finset ℕ)
    (bounds : ∀ d ∈ U, 1 ≤ d ∧ d ≤ n)
    (small : U.card ≤ (q/4)*(4*(q/4)+1)) :
    2*U.card ≤ ((Icc (r+1) (r+n*q)).filter (fun y => ∃ d ∈ U, d ∣ y)).card := by
  have hdiv : q/2/2 = q/4 := by omega
  have small' : U.card ≤ ((q/2)/2)*(4*((q/2)/2)+1) := by
    simpa only [hdiv] using small
  have h1 := OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1.blocks_hall r n (q/2) U bounds small'
  have h2 := OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1.blocks_hall (r+n*(q/2)) n (q/2) U bounds small'
  have hmass : 2*U.card ≤
      ((Icc (r+1) (r+(n*(q/2)+n*(q/2)))).filter
        (fun y => ∃ d ∈ U, d ∣ y)).card := by
    rw [OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1.card_append]
    omega
  have hwidth : n*(q/2)+n*(q/2) ≤ n*q := by
    calc
      n*(q/2)+n*(q/2) = n*(q/2+q/2) := by ring
      _ ≤ n*q := Nat.mul_le_mul_left n (by omega)
  refine hmass.trans (Finset.card_le_card ?_)
  intro y hy
  obtain ⟨hyI,hd⟩ := Finset.mem_filter.mp hy
  obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hyI
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hlo,by omega⟩,hd⟩

private theorem budget_succ (q k : ℕ) :
    q*(k+1)*((k+1)-1) = q*k*(k-1)+2*(q*k) := by
  cases k with
  | zero => simp
  | succ k =>
    have h1 : k.succ+1-1 = k.succ := by omega
    have h2 : k.succ-1 = k := by omega
    rw [h1,h2]
    simp only [Nat.succ_eq_add_one]
    ring

/-- Pairwise inclusion-exclusion, retaining the exact unordered-pair budget. -/
private theorem union_lower (S : Finset ℕ) (F : ℕ → Finset ℕ) (q : ℕ)
    (pair : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → (F a ∩ F b).card ≤ q) :
    2*(∑ a ∈ S, (F a).card) ≤
      2*(S.biUnion F).card+q*S.card*(S.card-1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have htail := ih (fun x hx y hy hxy =>
      pair x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy)
    have hset : F a ∩ s.biUnion F = s.biUnion (fun b => F a ∩ F b) := by
      ext y
      simp only [Finset.mem_inter, Finset.mem_biUnion]
      constructor
      · rintro ⟨hy,b,hb,hyb⟩
        exact ⟨b,hb,hy,hyb⟩
      · rintro ⟨b,hb,hy,hyb⟩
        exact ⟨hy,b,hb,hyb⟩
    have hI : (F a ∩ s.biUnion F).card ≤ q*s.card := by
      rw [hset]
      calc
        _ ≤ ∑ b ∈ s, (F a ∩ F b).card := Finset.card_biUnion_le
        _ ≤ ∑ b ∈ s, q := Finset.sum_le_sum (fun b hb =>
          pair a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
            (fun h => ha (by simpa [h] using hb)))
        _ = q*s.card := by simp [Nat.mul_comm]
    have hcard := Finset.card_union_add_card_inter (F a) (s.biUnion F)
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finset.card_insert_of_notMem ha,
      budget_succ]
    omega

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro large many δ hd hh
  filter_upwards [large δ hd hh, many δ hd hh, eventually_ge_atTop (1 : ℕ)] with n hlarge hmany hn
  dsimp only at hlarge hmany ⊢
  intro r hr hm V rough dense cover big exactCard minimal erased
  let q := ⌊(n:ℝ)^δ⌋₊
  let I := Icc (r+1) (r+n*q)
  let N (U : Finset ℕ) := I.filter fun y => ∃ d ∈ U, d ∣ y
  have hspec (d : ℕ) : ∃ p : ℕ, d ∈ V → p.Prime ∧ n.sqrt < p ∧ p ∣ d := by
    by_cases hdv : d ∈ V
    · obtain ⟨p,hp,hpd,hbig⟩ := (rough d hdv).2.2
      exact ⟨p,fun _ => ⟨hp,hbig,hpd⟩⟩
    · exact ⟨0,fun h => False.elim (hdv h)⟩
  choose f hf using hspec
  let P := V.image f
  let U (p : ℕ) := V.filter (fun d => f d = p)
  let T (p : ℕ) := N (U p)
  have hsmall (p : ℕ) (hp : p ∈ P) : (U p).card ≤ (q/4)*(4*(q/4)+1) := by
    obtain ⟨d,hdv,heq⟩ := Finset.mem_image.mp hp
    have hs := hf d hdv
    rw [heq] at hs
    have hsub : U p ⊆ V.filter (fun e => p ∣ e) := by
      intro e he
      obtain ⟨hev,hfe⟩ := Finset.mem_filter.mp he
      have h := (hf e hev).2.2
      rw [hfe] at h
      exact Finset.mem_filter.mpr ⟨hev,h⟩
    by_contra! h
    exact hlarge r hr hm V rough dense cover big exactCard minimal erased
      ⟨p,hs.1,hs.2.1,h.trans_le (Finset.card_le_card hsub)⟩
  have hp (p : ℕ) (h : p ∈ P) : p.Prime ∧ n.sqrt < p := by
    obtain ⟨d,hdv,heq⟩ := Finset.mem_image.mp h
    have hs := hf d hdv
    rw [heq] at hs
    exact ⟨hs.1,hs.2.1⟩
  have groupSum : (∑ p ∈ P, (U p).card) = V.card := by
    change (∑ p ∈ V.image f, (V.filter (fun d => f d = p)).card) = V.card
    rw [Finset.sum_card_fiberwise_eq_card_filter V (V.image f) f]
    congr 1
    ext d
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.1, fun h => ⟨h,Finset.mem_image.mpr ⟨d,h,rfl⟩⟩⟩
  have hdouble (p : ℕ) (h : p ∈ P) : 2*(U p).card ≤ (T p).card := by
    exact double_group r n q (U p)
      (fun d hdv => ⟨(rough d (Finset.mem_filter.mp hdv).1).1,
        (rough d (Finset.mem_filter.mp hdv).1).2.1⟩) (hsmall p h)
  have hsum : 2*V.card ≤ ∑ p ∈ P, (T p).card := by
    rw [← groupSum, Finset.mul_sum]
    exact Finset.sum_le_sum hdouble
  have hhit {p y : ℕ} (hy : y ∈ T p) : y ∈ I ∧ p ∣ y := by
    obtain ⟨hyI,d,hdv,hdy⟩ := Finset.mem_filter.mp hy
    obtain ⟨hdV,hfd⟩ := Finset.mem_filter.mp hdv
    have hpd := (hf d hdV).2.2
    rw [hfd] at hpd
    exact ⟨hyI,hpd.trans hdy⟩
  have hpairs (a : ℕ) (ha : a ∈ P) (b : ℕ) (hb : b ∈ P)
      (hne : a ≠ b) : (T a ∩ T b).card ≤ q := by
    refine (Finset.card_le_card (show T a ∩ T b ⊆
      I.filter (fun y => a ∣ y ∧ b ∣ y) from ?_)).trans
      (common_hits_bound r n q a b (by omega) (hp a ha).1 (hp b hb).1 hne
        (hp a ha).2 (hp b hb).2)
    intro y hy
    obtain ⟨hya,hyb⟩ := Finset.mem_inter.mp hy
    exact Finset.mem_filter.mpr ⟨(hhit hya).1,(hhit hya).2,(hhit hyb).2⟩
  have hunion : P.biUnion T = N V := by
    ext y
    constructor
    · intro hy
      obtain ⟨p,_,hyp⟩ := Finset.mem_biUnion.mp hy
      obtain ⟨hyI,d,hdv,hdy⟩ := Finset.mem_filter.mp hyp
      exact Finset.mem_filter.mpr ⟨hyI,d,(Finset.mem_filter.mp hdv).1,hdy⟩
    · intro hy
      obtain ⟨hyI,d,hdv,hdy⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_biUnion.mpr ⟨f d,Finset.mem_image.mpr ⟨d,hdv,rfl⟩,
        Finset.mem_filter.mpr ⟨hyI,d,Finset.mem_filter.mpr ⟨hdv,rfl⟩,hdy⟩⟩
  have hbudget := union_lower P T q hpairs
  rw [hunion] at hbudget
  change (N V).card+1 = V.card at exactCard
  have hneed : 2*(V.card+1) ≤ q*P.card*(P.card-1) := by omega
  exact hmany r hr hm V rough dense cover big exactCard minimal erased f hf hsmall hneed

end OMA.R_Erdos711_erdos_711_parts_i_R2_H2_R1_H2_R1_H2_R1_H2_R1
