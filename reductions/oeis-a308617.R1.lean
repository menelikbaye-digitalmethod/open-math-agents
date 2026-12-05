import OMAStatements.S_oeis_a308617
namespace OMA.GapSmooth
open Nat Finset OMA.S_oeis_a308617

theorem dominant {i p : ℕ} (hi : 1 < i) (h : a088387 i=p) :
    p∈i.primeFactors ∧ ∀ t∈i.primeFactors, t^i.factorization t ≤ p^i.factorization p := by
  rw [a088387,if_neg (by omega)] at h
  simp only [Nat.primeFactorsList_count_eq] at h
  obtain ⟨t,ht,eq⟩ := Finset.exists_mem_eq_sup i.primeFactors
    (Nat.nonempty_primeFactors.mpr hi) (fun t => t^i.factorization t)
  have tp := Nat.prime_of_mem_primeFactors ht
  have pos := tp.factorization_pos_of_dvd (by omega : i≠0) (Nat.dvd_of_mem_primeFactors ht)
  rw [eq,tp.pow_minFac (by omega)] at h
  subst p
  refine ⟨ht,fun s hs => ?_⟩
  rw [←eq]
  exact Finset.le_sup (f:=fun t => t^i.factorization t) hs

theorem smooth_divisor {i p t : ℕ} (hi : 1 < i) (h : a088387 i=p)
    (b : p^i.factorization p ≤ t) : i ∣ (Icc 1 t).lcm id := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr
  intro q e qp d
  by_cases ez : e=0
  · simp [ez]
  · have qi : q∣i := (dvd_pow_self q ez).trans d
    have exp := (qp.pow_dvd_iff_le_factorization (by omega : i≠0)).mp d
    have low := Nat.pow_le_pow_right qp.pos exp
    have hiq := (dominant hi h).2 q (Nat.mem_primeFactors.mpr ⟨qp,qi,by omega⟩)
    apply Finset.dvd_lcm (f:=id) (b:=q^e)
    exact mem_Icc.mpr ⟨pow_pos qp.pos _,by omega⟩
private theorem spacing {D q r x y z : ℕ} (_pos : 0 < D)
    (d1 : D∣x) (d2 : D∣y) (d3 : D∣z)
    (hx : q≤x ∧ x≤r) (hy : q≤y ∧ y≤r) (hz : q≤z ∧ z≤r)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) : 2*D≤r-q := by
  obtain ⟨i,rfl⟩ := d1
  obtain ⟨j,rfl⟩ := d2
  obtain ⟨k,rfl⟩ := d3
  have ij : i≠j := fun e => xy (congrArg (D*·) e)
  have ik : i≠k := fun e => xz (congrArg (D*·) e)
  have jk : j≠k := fun e => yz (congrArg (D*·) e)
  by_contra! small
  have near {a b : ℕ} (qa : q≤D*a) (br : D*b≤r) : b<a+2 := by
    by_contra! h
    have u := Nat.mul_le_mul_left D h
    rw [Nat.mul_add] at u
    omega
  have := near hx.1 hy.2
  have := near hy.1 hx.2
  have := near hx.1 hz.2
  have := near hz.1 hx.2
  have := near hy.1 hz.2
  have := near hz.1 hy.2
  omega
private theorem prime_label {x : ℕ} (hx : x.Prime) : a088387 x=x := by
  rw [a088387,if_neg (not_le.mpr hx.one_lt),hx.primeFactors]
  simp [Nat.primeFactorsList_count_eq,hx.factorization_self,hx.minFac_eq]
private theorem consecutive_bound {q r : ℕ} (qr : consecutivePrimes q r) : r ≤ 2*q := by
  obtain ⟨s,sp,qs,ub⟩ := Nat.exists_prime_lt_and_le_two_mul q qr.1.ne_zero
  by_contra! bad
  exact qr.2.2.2 s (Finset.mem_Ioo.mpr ⟨qs,by omega⟩) sp

theorem localize {q r p : ℕ} (qr : consecutivePrimes q r) (pp : p.Prime)
    (three : 2 < (solutions q r p).card) :
    ∃ i e : ℕ, 1 < i ∧ 0<e ∧ e=i.factorization p ∧ i ∣ (Icc 1 (p^e)).lcm id ∧
      2*p^e ≤ r-q ∧ a088387 i=p ∧
      2 < ((Icc (i/2) (2*i)).filter (fun x => p^e ∣ x ∧ a088387 x=p ∧
        ∀ t∈Icc (min i x) (max i x), ¬ t.Prime)).card := by
  let S := solutions q r p
  have ne : S.Nonempty := Finset.card_pos.mp (by change 0 < (solutions q r p).card; omega)
  obtain ⟨i,hi,hm⟩ := Finset.exists_min_image S (fun x => Nat.factorization x p) ne
  let e := i.factorization p
  let D := p^e
  have prop {x : ℕ} (hx : x∈S) : (q≤x ∧ x≤r) ∧ a088387 x=p :=
    ⟨Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1,(Finset.mem_filter.mp hx).2⟩
  have dvd {x : ℕ} (hx : x∈S) : D∣x :=
    (pow_dvd_pow p (hm x hx)).trans (Nat.ordProj_dvd x p)
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := Finset.two_lt_card_iff.mp three
  have gap := spacing (D:=D) (pow_pos pp.pos _) (dvd hx) (dvd hy) (dvd hz)
    (prop hx).1 (prop hy).1 (prop hz).1 xy xz yz
  have qi := (prop hi).1
  have large : 1 < i := by have := qr.1.one_lt; omega
  have dom := (dominant large (prop hi).2).1
  have ep : 0 < e := pp.factorization_pos_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors dom)
  have pD : p≤D := by simpa only [pow_one] using Nat.pow_le_pow_right pp.pos (show 1≤e from ep)
  have rb := consecutive_bound qr
  have interior {a : ℕ} (ha : a∈S) : q<a ∧ a<r := by
    have e1 := (prop ha).2
    have e2 := (prop ha).1
    have nq : a≠q := by rintro rfl; rw [prime_label qr.1] at e1; have := pp.pos; omega
    have nr : a≠r := by rintro rfl; rw [prime_label qr.2.1] at e1; have := pp.pos; omega
    omega
  refine ⟨i,e,large,ep,rfl,smooth_divisor large (prop hi).2 le_rfl,gap,(prop hi).2,?_⟩
  refine lt_of_lt_of_le three (Finset.card_le_card ?_)
  intro a ha
  have ia := interior hi
  have aa := interior ha
  apply mem_filter.mpr
  refine ⟨mem_Icc.mpr ⟨by omega,by omega⟩,dvd ha,(prop ha).2,?_⟩
  intro t ht
  apply qr.2.2.2 t
  obtain ⟨l,u⟩ := mem_Icc.mp ht
  exact mem_Ioo.mpr ⟨lt_of_lt_of_le (lt_min ia.1 aa.1) l,lt_of_le_of_lt u (max_lt ia.2 aa.2)⟩
/- Check the two neighbouring primes of every possible seed whose largest
prime power is at most 8. Each such seed divides lcm(1,...,8)=840. -/
set_option maxRecDepth 90000 in
set_option maxHeartbeats 2000000 in
theorem small_seed {i D p : ℕ} (large : 1 < i) (label : a088387 i=p) (dvd : i∣840) :
    ((Icc (i/2) (2*i)).filter (fun x => D∣x ∧ a088387 x=p ∧
      ∀ t∈Icc (min i x) (max i x), ¬t.Prime)).card ≤ 2 := by
  let seedCheck := fun i : ℕ =>
    if i<2 ∨ i.Prime then true else
      let L := i-((List.range 80).find? (fun k => decide (i-k).Prime)).getD 0
      let R := i+((List.range 80).find? (fun k => decide (i+k).Prime)).getD 0
      decide (L.Prime ∧ R.Prime ∧ L < i ∧ i < R ∧
        ((Ioo L R).filter (fun x => a088387 x=a088387 i)).card ≤ 2)
  have checked_seed {i D p : ℕ} (large : 1 < i) (label : a088387 i=p)
      (ok : seedCheck i = true) :
      ((Icc (i/2) (2*i)).filter (fun x => D∣x ∧ a088387 x=p ∧
        ∀ t∈Icc (min i x) (max i x), ¬t.Prime)).card ≤ 2 := by
    let S := ((Icc (i/2) (2*i)).filter (fun x => D∣x ∧ a088387 x=p ∧
        ∀ t∈Icc (min i x) (max i x), ¬t.Prime))
    change S.card ≤ 2
    by_cases prime : i.Prime
    · have he : S=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        (Finset.mem_filter.mp hx).2.2.2 i (mem_Icc.mpr ⟨min_le_left _ _,le_max_left _ _⟩) prime
      simp [he]
    · let L := i-((List.range 80).find? (fun k => decide (i-k).Prime)).getD 0
      let R := i+((List.range 80).find? (fun k => decide (i+k).Prime)).getD 0
      have facts : L.Prime ∧ R.Prime ∧ L < i ∧ i < R ∧
          ((Ioo L R).filter (fun x => a088387 x=a088387 i)).card ≤ 2 := by
        have cond : ¬ (i < 2 ∨ i.Prime) := by
          rintro (h | h)
          · omega
          · exact prime h
        dsimp only [seedCheck] at ok
        rw [if_neg cond] at ok
        exact of_decide_eq_true ok
      refine le_trans (Finset.card_le_card ?_) facts.2.2.2.2
      intro x hx
      obtain ⟨_,_,lab,nop⟩ := Finset.mem_filter.mp hx
      apply mem_filter.mpr
      refine ⟨mem_Ioo.mpr ⟨?_,?_⟩,lab.trans label.symm⟩
      · by_contra! h
        exact nop L (mem_Icc.mpr ⟨le_trans (min_le_right _ _) h,le_trans facts.2.2.1.le (le_max_left _ _)⟩) facts.1
      · by_contra! h
        exact nop R (mem_Icc.mpr ⟨le_trans (min_le_left _ _) facts.2.2.2.1.le,le_trans h (le_max_right _ _)⟩) facts.2.1
  apply checked_seed large label
  have bound := Nat.le_of_dvd (by decide : 0<840) dvd
  have cert : ∀ b : Fin 9, ∀ a : Fin 100, (100*b.val+a.val)∣840 → seedCheck (100*b.val+a.val) = true := by
    decide +kernel
  have rep := Nat.div_add_mod i 100
  have := cert ⟨i/100,by omega⟩ ⟨i%100,by omega⟩
  simpa only [Nat.div_add_mod] using this (by simpa only [Nat.div_add_mod] using dvd)

end OMA.GapSmooth

namespace OMA.R_oeis_a308617_R1
open Nat Finset OMA.S_oeis_a308617 OMA.GapSmooth

/-- The least dominant exponent is one. For each prime the seed list is finite:
the seed divides lcm(1,...,p). Only the composite run containing it matters. -/
def H1 : Prop := ∀ p : ℕ, p.Prime → 8<p → ∀ i ∈ ((Icc 1 p).lcm id).divisors,
    i.factorization p = 1 → a088387 i=p →
    ((Icc (i/2) (2*i)).filter (fun x => p∣x ∧ a088387 x=p ∧
      ∀ t∈Icc (min i x) (max i x), ¬t.Prime)).card ≤ 2

/-- The least exponent is at least two. In this case all hits are multiples
of the same higher power; the seed divides an explicit LCM for that power. -/
def H2 : Prop := ∀ p e : ℕ, p.Prime → 2≤e → 8<p^e →
    ∀ i ∈ ((Icc 1 (p^e)).lcm id).divisors, i.factorization p = e → a088387 i=p →
    ((Icc (i/2) (2*i)).filter (fun x => p^e∣x ∧ a088387 x=p ∧
      ∀ t∈Icc (min i x) (max i x), ¬t.Prime)).card ≤ 2

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a308617.main := by
  intro linear higher q r p qr pp repeats
  by_contra! ne
  have three : 2 < (solutions q r p).card := by omega
  obtain ⟨i,e,large,ep,ev,dl,_,label,overflow⟩ := localize qr pp three
  have nz : (Icc 1 (p^e)).lcm id ≠ 0 := by
    rw [Finset.lcm_ne_zero_iff]
    intro x hx
    have := (Finset.mem_Icc.mp hx).1
    simp only [id_eq]
    omega
  have member := Nat.mem_divisors.mpr ⟨dl,nz⟩
  by_cases small : p^e≤8
  · have rel : i∣840 := by
      apply dl.trans
      have cert : (Icc 1 8).lcm id = 840 := by decide
      rw [←cert]
      apply Finset.lcm_dvd
      intro x hx
      exact Finset.dvd_lcm (f:=id) (Finset.mem_Icc.mpr
        ⟨(Finset.mem_Icc.mp hx).1,le_trans (Finset.mem_Icc.mp hx).2 small⟩)
    exact (not_le_of_gt overflow) (small_seed large label rel)
  · by_cases one : e=1
    · rw [one,pow_one] at member overflow small
      exact (not_le_of_gt overflow) (linear p pp (by omega) i member (ev.symm.trans one) label)
    · exact (not_le_of_gt overflow) (higher p e pp (by omega) (by omega) i member ev.symm label)
end OMA.R_oeis_a308617_R1

