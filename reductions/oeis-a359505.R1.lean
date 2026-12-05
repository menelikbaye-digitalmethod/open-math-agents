import OMAStatements.S_oeis_a359505
import Mathlib

/-! In Brennan's sequence the least product is bounded above by any squarefree
integer greater than one, congruent to one modulo the least missing prime p,
whose prime factors are all smaller than p. If the witness is at most p²,
two distinct missing prime factors of the selected product minus one are
impossible. A squarefree p+1 gives such a witness immediately. -/

namespace OMA.R_oeis_a359505_R1
open OMA.S_oeis_a359505

/-- Short squarefree representatives for small missing primes. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 5 ≤ p → p ≤ 65536 → p ≠ 11 → ¬ Squarefree (p+1) →
  ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧
    ∀ q ∈ w.primeFactors, q < p

/-- Short squarefree representatives for larger missing primes. -/
def H2 : Prop := ∀ p : ℕ, p.Prime → 65536 < p → ¬ Squarefree (p+1) →
  ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧
    ∀ q ∈ w.primeFactors, q < p

theorem plus_one_witness (p : ℕ) (hp : p.Prime) (h₅ : 5 ≤ p) :
    ∀ q ∈ (p+1).primeFactors, q < p := by
  intro q hq
  obtain ⟨hprime,hdvd,_⟩ := Nat.mem_primeFactors.mp hq
  have h₂ : 2 ∣ p+1 := by rcases hp.eq_two_or_odd with h | h <;> omega
  obtain ⟨k,hk⟩ := h₂
  have hk' : p+1 = 2*k := hk
  rw [hk'] at hdvd
  rcases hprime.dvd_mul.mp hdvd with h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h
    omega
  · have := Nat.le_of_dvd (by omega : 0 < k) h
    omega

theorem card_of_chosen_le (S : Finset ℕ) (p : ℕ)
    (hprevious : ∀ q : ℕ, q.Prime → q < p → q ∈ S) (hle : chosenP S ≤ p*p) :
    (((chosenP S-1).primeFactors).filter (fun q => q ∉ S)).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  obtain ⟨ha',haS⟩ := Finset.mem_filter.mp ha
  obtain ⟨hb',hbS⟩ := Finset.mem_filter.mp hb
  obtain ⟨hap,had,hn⟩ := Nat.mem_primeFactors.mp ha'
  obtain ⟨hbp,hbd,_⟩ := Nat.mem_primeFactors.mp hb'
  have hpa : p ≤ a := by by_contra! h; exact haS (hprevious _ hap h)
  have hpb : p ≤ b := by by_contra! h; exact hbS (hprevious _ hbp h)
  by_contra hne
  have hc : a.Coprime b := (Nat.coprime_primes hap hbp).mpr hne
  have hprod := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (hc.mul_dvd_of_dvd_of_dvd had hbd)
  have hlow := Nat.mul_le_mul hpa hpb
  omega

theorem short_witness_bound (S : Finset ℕ) (p w : ℕ) (hp : p.Prime) (hmiss : p ∉ S)
    (hprevious : ∀ q : ℕ, q.Prime → q < p → q ∈ S)
    (hw : 1 < w) (hwp : w ≤ p*p) (hd : p ∣ w-1) (hsq : Squarefree w)
    (hsmall : ∀ q ∈ w.primeFactors, q < p) :
    chosenP S ≤ w ∧ (((chosenP S-1).primeFactors).filter (fun q => q ∉ S)).card ≤ 1 := by
  have hsubset : w.primeFactors ⊆ S := by
    intro q hq
    exact hprevious q (Nat.prime_of_mem_primeFactors hq) (hsmall q hq)
  have hle : chosenP S ≤ w := by
    apply Nat.sInf_le
    refine ⟨⟨w.primeFactors, Finset.mem_powerset.mpr hsubset,
      Nat.nonempty_primeFactors.mpr hw, Nat.prod_primeFactors_of_squarefree hsq⟩,p,hp,hd,hmiss⟩
  exact ⟨hle,card_of_chosen_le S p hprevious (hle.trans hwp)⟩

/-- Eleven needs a witness that depends on whether thirteen has already appeared. -/
theorem eleven_case (S : Finset ℕ) (hmiss : 11 ∉ S)
    (hprevious : ∀ q : ℕ, q.Prime → q < 11 → q ∈ S) :
    (((chosenP S-1).primeFactors).filter (fun q => q ∉ S)).card ≤ 1 := by
  have h2 := hprevious 2 (by decide) (by decide)
  have h3 := hprevious 3 (by decide) (by decide)
  have h7 := hprevious 7 (by decide) (by decide)
  apply card_of_chosen_le S 11 hprevious
  by_cases h13 : 13 ∈ S
  · have hle : chosenP S ≤ 78 := by
      apply Nat.sInf_le
      refine ⟨⟨{2,3,13}, Finset.mem_powerset.mpr ?_, by decide, by decide⟩,
        11, by decide, by decide, hmiss⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
    omega
  · have hle : chosenP S ≤ 14 := by
      apply Nat.sInf_le
      refine ⟨⟨{2,7}, Finset.mem_powerset.mpr ?_, by decide, by decide⟩,
        13, by decide, by decide, h13⟩
      intro q hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl <;> assumption
    omega

private theorem least_missing (S : Finset ℕ) :
    ∃ p : ℕ, p.Prime ∧ p ∉ S ∧ ∀ q : ℕ, q.Prime → q < p → q ∈ S := by
  have ex : ∃ p : ℕ, p.Prime ∧ p ∉ S := by
    obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (S.sup id+1)
    refine ⟨p,hprime,?_⟩
    intro hmem
    have h := Finset.le_sup (s := S) (f := id) hmem
    change p ≤ S.sup id at h
    omega
  classical
  let p := Nat.find ex
  obtain ⟨hprime,hmissing⟩ := Nat.find_spec ex
  refine ⟨p,hprime,hmissing,?_⟩
  intro q hq hlt
  by_contra hmem
  exact (Nat.not_le_of_gt hlt) (Nat.find_min' ex ⟨hq,hmem⟩)

private theorem subset_product_gt_one {T : Finset ℕ} (hn : T.Nonempty)
    (hpr : ∀ q ∈ T, Nat.Prime q) : 1 < ∏ q ∈ T, q := by
  obtain ⟨a,ha⟩ := hn
  have pos : 0 < ∏ q ∈ T, q := Finset.prod_pos fun q hq => (hpr q hq).pos
  exact lt_of_lt_of_le (hpr a ha).one_lt (Nat.le_of_dvd pos (Finset.dvd_prod_of_mem id ha))

private theorem next_properties (S : Finset ℕ) (hthree : 3 ∈ S) (hpr : ∀ q ∈ S, Nat.Prime q) :
    (OMA.S_oeis_a359505.next S).Prime ∧ OMA.S_oeis_a359505.next S ∉ S ∧
      OMA.S_oeis_a359505.next S < chosenP S := by
  let W := ∏ q ∈ S, q
  have pos : 0 < W := Finset.prod_pos fun q hq => (hpr q hq).pos
  have h3 : 3 ≤ W := Nat.le_of_dvd pos (Finset.dvd_prod_of_mem id hthree)
  obtain ⟨q,hq,hdq⟩ := Nat.exists_prime_and_dvd (n := W-1) (by omega)
  have outside : q ∉ S := by
    intro h
    have d : q ∣ W := Finset.dvd_prod_of_mem id h
    have d1 := Nat.dvd_sub d hdq
    rw [show W-(W-1)=1 by omega, Nat.dvd_one] at d1
    exact hq.ne_one d1
  have hc : (∃ T ∈ S.powerset, T.Nonempty ∧ ∏ x ∈ T, x = chosenP S) ∧
      ∃ q, q.Prime ∧ q ∣ chosenP S-1 ∧ q ∉ S :=
    Nat.sInf_mem (s := {P : ℕ | (∃ T ∈ S.powerset, T.Nonempty ∧ ∏ x ∈ T, x = P) ∧
      ∃ p : ℕ, Nat.Prime p ∧ p ∣ P-1 ∧ p ∉ S})
      ⟨W,⟨S,Finset.mem_powerset.mpr (by rfl),⟨3,hthree⟩,rfl⟩,q,hq,hdq,outside⟩
  obtain ⟨⟨T,hsub,hne,hprod⟩,hex⟩ := hc
  have hlo : 1 < chosenP S := hprod ▸ subset_product_gt_one hne
    (fun a ha => hpr a (Finset.mem_powerset.mp hsub ha))
  have hn : (OMA.S_oeis_a359505.next S).Prime ∧ OMA.S_oeis_a359505.next S ∣ chosenP S-1 ∧
      OMA.S_oeis_a359505.next S ∉ S :=
    Nat.sInf_mem (s := {p : ℕ | Nat.Prime p ∧ p ∣ chosenP S-1 ∧ p ∉ S}) hex
  have hle := Nat.le_of_dvd (by omega : 0 < chosenP S-1) hn.2.1
  exact ⟨hn.1,hn.2.2,by omega⟩

private theorem seq_prime (k : ℕ) : 3 ∈ A k ∧ ∀ q ∈ A k, Nat.Prime q := by
  induction k with
  | zero =>
    refine ⟨by simp [A], ?_⟩
    intro q hq
    simp only [A, Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl <;> decide
  | succ k ih =>
    refine ⟨Finset.mem_insert_of_mem ih.1, ?_⟩
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | h
    · exact (next_properties _ ih.1 ih.2).1
    · exact ih.2 q h

private theorem A_mono : Monotone A :=
  monotone_nat_of_le_succ fun _ => Finset.subset_insert _ _

/-- Every prime eventually appears in Brennan's sequence. -/
theorem every_prime_appears (p : ℕ) (hp : p.Prime) : ∃ k, p ∈ A k := by
  classical
  by_contra! hmissing
  let f := fun i => OMA.S_oeis_a359505.next (A i)
  have prop (i : ℕ) : (f i).Prime ∧ f i ∉ A i ∧ f i < chosenP (A i) :=
    next_properties _ (seq_prime i).1 (seq_prime i).2
  have member (i : ℕ) : f i ∈ A (i+1) := Finset.mem_insert_self _ _
  have distinct {i j : ℕ} (hlt : i < j) : f i ≠ f j := by
    intro eq
    exact (prop j).2.1 (eq ▸ A_mono (show i+1 ≤ j by omega) (member i))
  have inj : Function.Injective f := by
    intro i j eq
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact distinct h eq
    · exact distinct h eq.symm
  have : Fact p.Prime := ⟨hp⟩
  have nzero (i : ℕ) : (f i : ZMod p) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    rcases (Nat.dvd_prime (prop i).1).mp hd with h | h
    · exact hp.ne_one h
    · exact hmissing (i+1) (h ▸ member i)
  let pre := fun n : ℕ => ∏ i ∈ Finset.range n, (f i : ZMod p)
  obtain ⟨a,b,hab,heq⟩ := Finite.exists_ne_map_eq_of_infinite pre
  have ordered : ∃ i j, i < j ∧ pre i = pre j := by
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a,b,h,heq⟩
    · exact ⟨b,a,h,heq.symm⟩
  obtain ⟨i,j,hij,hpre⟩ := ordered
  let I := Finset.Ico i j
  have hmod : (∏ k ∈ I, (f k : ZMod p)) = 1 := by
    apply mul_left_cancel₀ (a := pre i) (Finset.prod_ne_zero_iff.mpr fun k _ => nzero k)
    rw [mul_one]
    exact (Finset.prod_range_mul_prod_Ico _ hij.le).trans hpre.symm
  let T := I.image f
  let W := ∏ q ∈ T, q
  have hT : T ⊆ A j := by
    intro q hq
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
    exact A_mono (show k+1 ≤ j from (Finset.mem_Ico.mp hk).2) (member k)
  have hnT : T.Nonempty := (Finset.nonempty_Ico.mpr hij).image f
  have hW : 1 < W := subset_product_gt_one hnT (fun q hq => (seq_prime j).2 q (hT hq))
  have hcast : (W : ZMod p) = 1 := by
    change ((∏ q ∈ I.image f, q : ℕ) : ZMod p) = 1
    rw [Nat.cast_prod,Finset.prod_image inj.injOn]
    exact hmod
  have hdiv : p ∣ W-1 := (Nat.modEq_iff_dvd' hW.le).mp
    ((ZMod.natCast_eq_natCast_iff W 1 p).mp (by simpa using hcast)).symm
  have bound (n : ℕ) : f (j+n) < W := by
    have hle : chosenP (A (j+n)) ≤ W := by
      apply Nat.sInf_le
      exact ⟨⟨T,Finset.mem_powerset.mpr (hT.trans (A_mono (by omega))),hnT,rfl⟩,
        p,hp,hdiv,hmissing _⟩
    exact lt_of_lt_of_le (prop _).2.2 hle
  obtain ⟨u,v,huv,hsame⟩ := Finite.exists_ne_map_eq_of_infinite
    (fun n : ℕ => (⟨f (j+n),bound n⟩ : Fin W))
  have hh := inj (congrArg Fin.val hsame)
  omega

/-- A tail bound for witnesses implies a tail bound for the actual sequence. -/
theorem eventually_from_large_witnesses (B : ℕ) (hb : ∀ p : ℕ, p.Prime → B < p →
    ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧
      ∀ q ∈ w.primeFactors, q < p) :
    ∃ N, ∀ k ≥ N, (((chosenP (A k)-1).primeFactors).filter (fun q => q ∉ A k)).card ≤ 1 := by
  have all_below (b : ℕ) : ∃ n, ∀ q ≤ b, Nat.Prime q → q ∈ A n := by
    induction b with
    | zero =>
      refine ⟨0,?_⟩
      intro q hq hpr
      have := hpr.two_le
      omega
    | succ b ih =>
      obtain ⟨n,hn⟩ := ih
      by_cases hp : (b+1).Prime
      · obtain ⟨m,hm⟩ := every_prime_appears (b+1) hp
        refine ⟨max n m,?_⟩
        intro q hq hpr
        rcases Nat.eq_or_lt_of_le hq with rfl | hlt
        · exact A_mono (le_max_right n m) hm
        · exact A_mono (le_max_left n m) (hn q (by omega) hpr)
      · refine ⟨n,?_⟩
        intro q hq hpr
        exact hn q (by by_contra! h; exact hp ((show q = b+1 by omega) ▸ hpr)) hpr
  obtain ⟨n,hn⟩ := all_below B
  refine ⟨n,?_⟩
  intro k hnk
  obtain ⟨p,hp,hm,hprev⟩ := least_missing (A k)
  have large : B < p := by
    by_contra! h
    exact hm (A_mono hnk (hn _ h hp))
  obtain ⟨w,hw,hle,hd,hs,hsmall⟩ := hb p hp large
  exact (short_witness_bound (A k) p w hp hm hprev hw hle hd hs hsmall).2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a359505.main := by
  intro h₁ h₂ k
  let S := A k
  obtain ⟨p,hprime,hmissing,hprevious⟩ := least_missing S
  have h5 : 5 ≤ p := by
    have htwo : 2 ∈ S := A_mono (Nat.zero_le k) (by simp [A] : 2 ∈ A 0)
    have hthree : 3 ∈ S := (seq_prime k).1
    have lower := hprime.two_le
    change 2 ≤ p at lower
    change p ∉ S at hmissing
    by_contra! h
    interval_cases p <;> first | contradiction | norm_num at hprime
  by_cases h11 : p = 11
  · exact eleven_case S (h11 ▸ hmissing) (h11 ▸ hprevious)
  have w : ∃ w : ℕ, 1 < w ∧ w ≤ p*p ∧ p ∣ w-1 ∧ Squarefree w ∧
      ∀ q ∈ w.primeFactors, q < p := by
    by_cases hs : Squarefree (p+1)
    · exact ⟨p+1,by omega,by nlinarith,by simp,hs,plus_one_witness p hprime h5⟩
    · by_cases hl : p ≤ 65536
      · exact h₁ p hprime h5 hl h11 hs
      · exact h₂ p hprime (by omega) hs
  obtain ⟨w,hw,hwp,hd,hsq,hsmall⟩ := w
  exact (short_witness_bound S p w hprime hmissing hprevious hw hwp hd hsq hsmall).2

end OMA.R_oeis_a359505_R1
