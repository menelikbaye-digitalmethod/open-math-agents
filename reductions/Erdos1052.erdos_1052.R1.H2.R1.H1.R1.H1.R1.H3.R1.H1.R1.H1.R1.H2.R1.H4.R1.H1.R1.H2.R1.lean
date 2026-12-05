import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1

/-!
Let `F = 1 + 3^(2^s)`. Starting from the prime divisors of `F` greater
than three, repeatedly adjoin every prime divisor greater than three of
`q + 1` for each prime `q` already present. After `Nat.log 2 F` rounds
the set is closed. The resulting shifted product gives an exact test for
the existence of the exponents and the supplier set in the parent.

For `s ≥ 4`, each root has a successor. If `q + 1 = 2 * 3^k`, the root
congruence and lifting the exponent give `2^(s-2) ∣ k`. Taking eighth
powers modulo `q` gives `q ∣ 255`. The parent congruence excludes its
prime factors. In an admissible configuration these successors are new
and distinct, so the first expansion at least doubles the number of roots.

The two remaining cases ask for a prime square in the canonical product
when the odd part of `F` is semiprime or has at least three prime factors.

The prime-chain method appears in S. W. Graham, *Unitary Perfect Numbers
with Squarefree Odd Part* (1989). Desk notes #325179 (@defvs) and #346283
(@erichschmidt) describe the closure criterion. The parent reduction by
@7fff-zip supplies the root congruence and the collision lemmas.
@joffewilliam used the two-adic lifting lemma for the related binary seed.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H2.R1.H4.R1.H1.R1.H2.R1
-- Credit: @UlteriorAI
-- Uses: #325179, #346283
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1 (proth_mod_of_dvd child_mem root_mem no_collide no_root_child not_sq_dvd_lhs)

/-- Above the exceptional level 3 (where 17 divides 3^8 + 1), every odd
prime divisor has a successor greater than 3. -/
theorem root_has_successor {s q : ℕ} (hs : 4 ≤ s) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + 3 ^ (2 ^ s)) : ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ q + 1 := by
  have hmod := proth_mod_of_dvd hq hq2 hd
  have hpow : 32 ≤ 2 ^ (s + 1) := by
    exact (show 2 ^ 5 ≤ 2 ^ (s + 1) from Nat.pow_le_pow_right (by decide) (by omega))
  have hqge := hq.two_le
  have hdiv : 2 ^ (s + 1) ∣ q - 1 := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp (by
    change 1 % _ = q % _
    rw [hmod, Nat.mod_eq_of_lt (by omega)])
  have hlarge : 17 < q := by
    have := Nat.le_of_dvd (by omega : 0 < q - 1) hdiv
    omega
  obtain ⟨t, ht⟩ := hdiv
  rw [pow_succ', Nat.mul_assoc] at ht
  let m := 2 ^ s * t + 1
  have hhalf : q + 1 = 2 * m := by dsimp [m]; omega
  have hmgt : 1 < m := by omega
  have hmultiple : 2 ^ s ∣ m - 1 := ⟨t, rfl⟩
  have hfour : 4 ∣ m - 1 := (show 2 ^ 2 ∣ 2 ^ s from Nat.pow_dvd_pow 2 (by omega)).trans hmultiple
  by_contra h
  let k := m.primeFactorsList.length
  have hsmooth : m = 3 ^ k := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro r hr hdr
    have hle : r ≤ 3 := by
      by_contra! hgt
      exact h ⟨r, hr, hgt, hhalf ▸ hdr.trans (dvd_mul_left m 2)⟩
    have hr2 := hr.two_le
    by_contra hne
    have he : r = 2 := by omega
    subst r
    omega
  have hk : k ≠ 0 := by
    intro hz
    rw [hz, pow_zero] at hsmooth
    omega
  have hke : Even k := by
    by_contra hn
    obtain ⟨b, hb⟩ := Nat.not_even_iff_odd.mp hn
    have hmod4 : 3 ^ k % 4 = 3 := by
      rw [hb, pow_succ, pow_mul]
      have h9 : 9 ^ b % 4 = 1 := by rw [Nat.pow_mod]; norm_num
      rw [Nat.mul_mod, show 3 ^ 2 = 9 by decide, h9]
    omega
  have hlte := padicValNat.pow_two_sub_one (by decide : 1 < 3) (by decide : ¬ 2 ∣ 3) hk hke
  have hv4 : padicValNat 2 (3 + 1) = 2 := by
    rw [show 3 + 1 = 2 ^ 2 by decide, padicValNat.prime_pow]
  have hv2 : padicValNat 2 (3 - 1) = 1 := by
    rw [show 3 - 1 = 2 by decide, padicValNat.self (by decide : 1 < 2)]
  rw [hv4, hv2, ← hsmooth] at hlte
  have hval := (padicValNat_dvd_iff_le (by omega : m - 1 ≠ 0)).mp hmultiple
  obtain ⟨j, hj⟩ := (padicValNat_dvd_iff_le hk).mpr (by omega : s - 2 ≤ padicValNat 2 k)
  have hexp : k * 8 = 2 ^ (s + 1) * j := by
    rw [hj, show s + 1 = (s - 2) + 3 by omega, pow_add]
    ring
  have hneg : (3 : ZMod q) ^ (2 ^ s) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    linear_combination hz
  have hperiod : (3 : ZMod q) ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    ring
  have hprod : (2 : ZMod q) * 3 ^ k = 1 := by
    have hh : q + 1 = 2 * 3 ^ k := hhalf.trans (by rw [hsmooth])
    have hz := congrArg (fun n : ℕ => (n : ZMod q)) hh
    push_cast at hz
    simpa using hz.symm
  have hpow8 : ((3 : ZMod q) ^ k) ^ 8 = 1 := by
    rw [← pow_mul, hexp, pow_mul, hperiod, one_pow]
  have h := congrArg (fun x : ZMod q => x ^ 8) hprod
  rw [mul_pow, hpow8, mul_one, one_pow] at h
  have h255 : q ∣ 255 := (ZMod.natCast_eq_zero_iff _ _).mp (by
    push_cast
    linear_combination h)
  have hf : q ∣ (3 * 5) * 17 := h255
  rcases hq.dvd_mul.mp hf with h15 | h17
  · exact (by omega : ¬ q ≤ 15) (Nat.le_of_dvd (by decide) h15)
  · exact (by omega : ¬ q ≤ 17) (Nat.le_of_dvd (by decide) h17)


private theorem mem_expansion {S : Finset ℕ} {r : ℕ} :
    r ∈ S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·)) ↔
    r ∈ S ∨ ∃ q ∈ S, r.Prime ∧ 3 < r ∧ r ∣ q + 1 := by
  simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_filter, Nat.mem_primeFactors]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨q, hq, ⟨hr, hd, _⟩, hr3⟩
    exact ⟨q, hq, hr, hr3, hd⟩
  · rintro ⟨q, hq, hr, hr3, hd⟩
    exact ⟨q, hq, ⟨hr, hd, by omega⟩, hr3⟩

private theorem expansion_invariant (R : Finset ℕ) (pred : ℕ → Prop)
    (seeds : ∀ p ∈ R, pred p)
    (children : ∀ {p r : ℕ}, pred p → r.Prime → 3 < r → r ∣ p + 1 → pred r)
    (k : ℕ) :
    let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
    ∀ p ∈ grow^[k] R, pred p := by
  let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
  change ∀ p ∈ grow^[k] R, pred p
  induction k with
  | zero => exact seeds
  | succ k ih =>
    intro r hr
    rw [Function.iterate_succ_apply'] at hr
    rcases mem_expansion.mp hr with old | ⟨p, hp, hrp, hr3, hd⟩
    · exact ih r old
    · exact children (ih p hp) hrp hr3 hd

/-- A prime child of an odd prime has at most half its parent's shifted size. -/
private theorem child_size {p r : ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ p + 1) : 2 * (r - 1) ≤ p - 1 := by
  have hopen := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have hcop := Nat.coprime_two_left.mpr (hr.odd_of_ne_two (by omega))
  have h := Nat.le_of_dvd (by omega : 0 < p + 1) (hcop.mul_dvd_of_dvd_of_dvd (by omega) hd)
  omega

/-- Expanding all prime successors greater than three stabilizes within
`log₂ F` rounds when every starting prime is at most `F`. -/
theorem closure_stable (F : ℕ) (R : Finset ℕ)
    (hR : ∀ q ∈ R, q.Prime ∧ 3 < q ∧ q ≤ F) :
    let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
    let C := grow^[Nat.log 2 F] R
    grow C = C := by
  let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
  let A := fun n : ℕ => grow^[n] R
  have step (n : ℕ) : A (n + 1) = grow (A n) := Function.iterate_succ_apply' grow n R
  have valid (n : ℕ) : ∀ p ∈ A n, p.Prime ∧ 3 < p :=
    expansion_invariant R _ (fun q hq => ⟨(hR q hq).1, (hR q hq).2.1⟩)
      (fun _ hr hr3 _ => ⟨hr, hr3⟩) n
  have bound (n : ℕ) : ∀ r ∈ A (n + 1), r ∉ A n → 2 ^ (n + 1) * (r - 1) ≤ F := by
    induction n with
    | zero =>
      intro r hr hnew
      rw [step] at hr
      obtain ⟨q, hq, hrp, hr3, hd⟩ := (mem_expansion.mp hr).resolve_left hnew
      obtain ⟨hqp, hq3, hqF⟩ := hR q hq
      have hc := child_size hqp hq3 hrp hr3 hd
      simpa using (hc.trans (by omega : q - 1 ≤ F))
    | succ n ih =>
      intro r hr hnew
      rw [step (n + 1)] at hr
      obtain ⟨q, hq, hrp, hr3, hd⟩ := (mem_expansion.mp hr).resolve_left hnew
      have hprior : q ∉ A n := fun h => hnew ((step n).symm ▸
        mem_expansion.mpr (Or.inr ⟨q, h, hrp, hr3, hd⟩))
      obtain ⟨hqp, hq3⟩ := valid _ q hq
      calc
        2 ^ (n + 1 + 1) * (r - 1) = 2 ^ (n + 1) * (2 * (r - 1)) := by
          rw [pow_succ 2 (n + 1), Nat.mul_assoc]
        _ ≤ 2 ^ (n + 1) * (q - 1) := Nat.mul_le_mul_left _ (child_size hqp hq3 hrp hr3 hd)
        _ ≤ F := ih q hq hprior
  let k := Nat.log 2 F
  change grow (A k) = A k
  apply Finset.Subset.antisymm _ Finset.subset_union_left
  intro p hp
  by_contra hnew
  have hnext : p ∈ A (k + 1) := (step k).symm ▸ hp
  have hbound := bound k p hnext hnew
  have hp3 := (valid (k + 1) p hnext).2
  have hscale : 2 ^ (k + 1) ≤ 2 ^ (k + 1) * (p - 1) :=
    Nat.le_mul_of_pos_right _ (by omega)
  have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) F
  exact (not_lt_of_ge (hscale.trans hbound)) hlog

/-- The first expansion of admissible roots contains a different new
successor for every root. -/
theorem first_layer_double {s u v : ℕ} {P : Finset ℕ} (hs : 4 ≤ s)
    (hP : ∀ p ∈ P, p.Prime ∧ 3 < p)
    (hdiv : (1 + 3 ^ (2 ^ s)) * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) :
    let R := (1 + 3 ^ (2 ^ s)).primeFactors.filter (3 < ·)
    2 * R.card ≤ (R ∪ R.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))).card := by
  classical
  let R := (1 + 3 ^ (2 ^ s)).primeFactors.filter (3 < ·)
  let S := R ∪ R.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
  change 2 * R.card ≤ S.card
  have roots (q : ℕ) (h : q ∈ R) : q.Prime ∧ 3 < q ∧ q ∣ 1 + 3 ^ (2 ^ s) := by
    obtain ⟨ha, hb⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors ha, hb, Nat.dvd_of_mem_primeFactors ha⟩
  have inP {q : ℕ} (h : q ∈ R) : q ∈ P := by
    obtain ⟨hqp, hq3, hd⟩ := roots q h
    exact root_mem hP hdiv hqp hq3 hd
  have hasChild (q : ℕ) (hq : q ∈ R) : ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ∣ q + 1 := by
    obtain ⟨hqp, hq3, hd⟩ := roots q hq
    exact root_has_successor hs hqp (by omega) hd
  let child (q : ℕ) := if h : q ∈ R then (hasChild q h).choose else 0
  have hchild (q : ℕ) (h : q ∈ R) :
      (child q).Prime ∧ 3 < child q ∧ child q ∣ q + 1 := by
    simpa [child, h] using (hasChild q h).choose_spec
  have hmap : Set.MapsTo child (R : Set ℕ) ((S \ R : Finset ℕ) : Set ℕ) := by
    intro q hq
    obtain ⟨hr, hr3, hd⟩ := hchild q hq
    refine Finset.mem_sdiff.mpr ⟨mem_expansion.mpr (Or.inr ⟨q, hq, hr, hr3, hd⟩), ?_⟩
    intro hroot
    exact no_root_child hP hdiv hr hr3 (roots _ hroot).2.2 (inP hq) hd
  have hinj : (R : Set ℕ).InjOn child := by
    intro p hp q hq heq
    by_contra hpq
    obtain ⟨hr, hr3, hd⟩ := hchild p hp
    exact no_collide hP hdiv hr hr3 (inP hp) (inP hq) hd (heq ▸ (hchild q hq).2.2) hpq
  have hinjCard := Finset.card_le_card_of_injOn child hmap hinj
  have hcard := Finset.card_sdiff_add_card_eq_card (show R ⊆ S from Finset.subset_union_left)
  omega


/-- A single finite product decides whether some supplier set and exponents
satisfy the divisibility. All its prime factors greater than three have to
occur just once. -/
theorem canonical_divisibility_iff (s : ℕ) :
    let F := 1 + 3 ^ (2 ^ s)
    let R := F.primeFactors.filter (3 < ·)
    let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
    let C := grow^[Nat.log 2 F] R
    (∃ (u v : ℕ) (P : Finset ℕ), (∀ p ∈ P, p.Prime ∧ 3 < p) ∧
      F * ∏ p ∈ P, (p + 1) ∣ 2 ^ u * 3 ^ v * ∏ p ∈ P, p) ↔
      ∀ r : ℕ, r.Prime → 3 < r → ¬ r ^ 2 ∣ F * ∏ p ∈ C, (p + 1) := by
  let F := 1 + 3 ^ (2 ^ s)
  let R := F.primeFactors.filter (3 < ·)
  let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
  let C := grow^[Nat.log 2 F] R
  let L := F * ∏ p ∈ C, (p + 1)
  have hF : F ≠ 0 := by dsimp [F]; positivity
  have seeds (q : ℕ) (hq : q ∈ R) : q.Prime ∧ 3 < q ∧ q ∣ F := by
    obtain ⟨hf, hq3⟩ := Finset.mem_filter.mp hq
    exact ⟨Nat.prime_of_mem_primeFactors hf, hq3, Nat.dvd_of_mem_primeFactors hf⟩
  constructor
  · rintro ⟨u, v, P, hP, hdiv⟩ r hr hr3 hd
    have subset : C ⊆ P := expansion_invariant R (· ∈ P) (fun q hq =>
      root_mem hP hdiv (seeds q hq).1 (seeds q hq).2.1 (seeds q hq).2.2)
      (fun hp hpr hp3 h => child_mem hP hdiv hpr hp3 hp h) _
    have hsub := Finset.prod_dvd_prod_of_subset C P (fun q => q + 1) subset
    apply not_sq_dvd_lhs hP hdiv hr hr3
    rw [← pow_two]
    exact hd.trans (Nat.mul_dvd_mul_left F hsub)
  · intro hsafe
    have valid : ∀ q ∈ C, q.Prime ∧ 3 < q := expansion_invariant R _
      (fun q hq => ⟨(seeds q hq).1, (seeds q hq).2.1⟩) (fun _ hr hr3 _ => ⟨hr, hr3⟩) _
    have stable : grow C = C := closure_stable F R fun q hq =>
      ⟨(seeds q hq).1, (seeds q hq).2.1, Nat.le_of_dvd (Nat.pos_of_ne_zero hF) (seeds q hq).2.2⟩
    have rootIn (n : ℕ) : R ⊆ grow^[n] R := by
      induction n with
      | zero => exact Finset.Subset.refl _
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact ih.trans Finset.subset_union_left
    have factor_mem {r : ℕ} (hr : r.Prime) (hr3 : 3 < r) (hd : r ∣ L) : r ∈ C := by
      rcases hr.dvd_mul.mp hd with hf | hprod
      · exact rootIn _ (Finset.mem_filter.mpr ⟨hr.mem_primeFactors hf hF, hr3⟩)
      · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff hr.prime _).mp hprod
        exact stable ▸ mem_expansion.mpr (Or.inr ⟨p, hp, hr, hr3, hdp⟩)
    have hL : L ≠ 0 := mul_ne_zero hF (Finset.prod_ne_zero_iff.mpr (fun p _ => by omega))
    refine ⟨L.factorization 2, L.factorization 3, C, valid, ?_⟩
    apply (Nat.dvd_iff_prime_pow_dvd_dvd _ L).mpr
    intro p k hp hd
    by_cases hp2 : p = 2
    · subst p
      have hh := Nat.pow_dvd_pow 2 ((Nat.prime_two.pow_dvd_iff_le_factorization hL).mp hd)
      exact (hh.mul_right _).mul_right _
    by_cases hp3 : p = 3
    · subst p
      have hh := Nat.pow_dvd_pow 3 ((Nat.prime_three.pow_dvd_iff_le_factorization hL).mp hd)
      exact (hh.mul_left _).mul_right _
    have hlarge : 3 < p := by have := hp.two_le; omega
    cases k with
    | zero => simp
    | succ k =>
      cases k with
      | zero =>
        change p ^ 1 ∣ L at hd
        change p ^ 1 ∣ _
        rw [pow_one] at hd ⊢
        exact (Finset.dvd_prod_of_mem (fun x : ℕ => x) (factor_mem hp hlarge hd)).mul_left _
      | succ k =>
        exact (hsafe p hp hlarge ((Nat.pow_dvd_pow p (by omega : 2 ≤ k + 1 + 1)).trans hd)).elim

/-- The odd part of the generalized Fermat number is a product of two
distinct primes. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ s : ℕ, B < s →
    let F := 1 + 3 ^ (2 ^ s)
    let R := F.primeFactors.filter (3 < ·)
    let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
    Squarefree F → R.card = 2 → 2 * R.card ≤ (grow R).card →
      ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ^ 2 ∣ F * ∏ p ∈ grow^[Nat.log 2 F] R, (p + 1)

/-- The odd part has at least three distinct prime factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ s : ℕ, B < s →
    let F := 1 + 3 ^ (2 ^ s)
    let R := F.primeFactors.filter (3 < ·)
    let grow := fun S : Finset ℕ => S ∪ S.biUnion (fun q => (q + 1).primeFactors.filter (3 < ·))
    Squarefree F → 3 ≤ R.card → 2 * R.card ≤ (grow R).card →
      ∃ r : ℕ, r.Prime ∧ 3 < r ∧ r ^ 2 ∣ F * ∏ p ∈ grow^[Nat.log 2 F] R, (p + 1)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H2 := by
  rintro ⟨B₁, h₁⟩ ⟨B₂, h₂⟩
  refine ⟨max B₁ B₂, ?_⟩
  intro s u v P hs _ _ hsq hroots hP hdiv
  by_contra! hbig
  let F := 1 + 3 ^ (2 ^ s)
  let R := F.primeFactors.filter (3 < ·)
  obtain ⟨a, ha, b, hb, hab, _, _, hd⟩ := hroots
  have hF : F ≠ 0 := by dsimp [F]; positivity
  have ha' : a ∈ R := Finset.mem_filter.mpr ⟨(hP a ha).1.mem_primeFactors
    (((dvd_mul_left a 2).trans (dvd_mul_right _ b)).trans hd) hF, (hP a ha).2⟩
  have hb' : b ∈ R := Finset.mem_filter.mpr ⟨(hP b hb).1.mem_primeFactors
    ((dvd_mul_left b _).trans hd) hF, (hP b hb).2⟩
  have hcard : 2 ≤ R.card := Finset.one_lt_card.mpr ⟨a, ha', b, hb', hab.ne⟩
  have hdouble := first_layer_double (by omega : 4 ≤ s) hP hdiv
  have hsafe := (canonical_divisibility_iff s).mp ⟨u, v, P, hP, hdiv⟩
  by_cases htwo : R.card = 2
  · obtain ⟨r, hr, hr3, hr2⟩ := h₁ s (by omega) hsq htwo hdouble
    exact hsafe r hr hr3 hr2
  · obtain ⟨r, hr, hr3, hr2⟩ := h₂ s (by omega) hsq (by omega : 3 ≤ R.card) hdouble
    exact hsafe r hr hr3 hr2

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
