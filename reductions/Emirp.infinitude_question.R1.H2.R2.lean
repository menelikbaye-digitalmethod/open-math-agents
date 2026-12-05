import OMAReductions.R_Emirp_infinitude_question_R1

/-! Short and long divisors in the von Mangoldt sum on decimal semiprime reversals. -/

-- Reduction Emirp.infinitude_question.R1.H2.R2 of step Emirp.infinitude_question.R1.H2
-- Credit: @qma951654-ctrl

namespace OMA.R_Emirp_infinitude_question_R1_H2_R2

open Finset Emirp

theorem digits_reverse {m : ℕ} (h : ¬10 ∣ m) :
    Nat.digits 10 (reverse10 m) = (Nat.digits 10 m).reverse := by
  apply Nat.digits_ofDigits 10 (by decide)
  · intro x hx
    exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hx)
  · intro nonempty
    have hm : 0 < m := by by_contra! zero; simp [show m=0 by omega] at h
    have last : m % 10 ≠ 0 := fun z => h (Nat.dvd_of_mod_eq_zero z)
    simp [Nat.digits_def' (b:=10) (by decide) hm, List.reverse_cons, last]

theorem reverse_involution {m : ℕ} (h : ¬10 ∣ m) :
    reverse10 (reverse10 m) = m := by
  unfold reverse10
  rw [show Nat.digits 10 (Nat.ofDigits 10 (Nat.digits 10 m).reverse) =
      (Nat.digits 10 m).reverse from digits_reverse h,List.reverse_reverse,Nat.ofDigits_digits]

theorem smaller_prime_factor {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hab : a ≤ b) :
    (a*b).minFac = a := by
  have p : (a*b).minFac.Prime := Nat.minFac_prime (by nlinarith [ha.two_le,hb.two_le])
  have upper := Nat.minFac_le_of_dvd ha.two_le (dvd_mul_right a b)
  rcases (p.dvd_mul.mp (Nat.minFac_dvd (a*b))) with h | h
  · exact (Nat.prime_dvd_prime_iff_eq p ha).mp h
  · exact le_antisymm upper (hab.trans ((Nat.prime_dvd_prime_iff_eq p hb).mp h).ge)


private theorem divisors_eq_filtered {n X : ℕ} (pos : 0<n) (lt : n<X) :
    n.divisors = (range X).filter (fun d => d ∣ n) := by
  ext d
  simp only [Nat.mem_divisors, mem_filter, mem_range]
  constructor
  · rintro ⟨h,_⟩; exact ⟨(Nat.le_of_dvd pos h).trans_lt lt,h⟩
  · rintro ⟨_,h⟩; exact ⟨h,pos.ne'⟩

theorem finite_divisor_identity (S : Finset ℕ) (X : ℕ)
    (bounds : ∀ n∈S, 0<n ∧ n<X) :
    (∑ n∈S, ArithmeticFunction.vonMangoldt n) =
      -∑ d∈range X, ((ArithmeticFunction.moebius d:ℤ):ℝ)*Real.log d*
          ((S.filter (fun n => d ∣ n)).card:ℝ) := by
  classical
  let w : ℕ → ℝ := fun d => ((ArithmeticFunction.moebius d:ℤ):ℝ)*Real.log d
  have local_eq (n : ℕ) (hn : n∈S) :
      ArithmeticFunction.vonMangoldt n = -∑ d∈range X, if d∣n then w d else 0 := by
    have h := ArithmeticFunction.sum_moebius_mul_log_eq (n:=n)
    rw [divisors_eq_filtered (bounds n hn).1 (bounds n hn).2, sum_filter] at h
    change (∑ d∈range X, if d∣n then w d else 0) = -ArithmeticFunction.vonMangoldt n at h
    linarith
  rw [sum_congr rfl local_eq, sum_neg_distrib, sum_comm]
  congr 1
  apply sum_congr rfl
  intro d hd
  rw [← sum_filter]
  simp [w,mul_comm]

theorem finite_prime_upper (S : Finset ℕ) (Y : ℕ) (h : ∀ n∈S, Y ≤ n) (hY : 0<Y) :
    ((S.filter Nat.Prime).card:ℝ)*Real.log Y ≤ ∑ n∈S, ArithmeticFunction.vonMangoldt n := by
  classical
  calc
    _ = ∑ _n ∈ S.filter Nat.Prime, Real.log (Y:ℝ) := by simp
    _ ≤ ∑ n ∈ S.filter Nat.Prime, ArithmeticFunction.vonMangoldt n := by
      apply sum_le_sum
      intro n hn
      obtain ⟨hs,pr⟩ := mem_filter.mp hn
      rw [ArithmeticFunction.vonMangoldt_apply_prime pr]
      apply Real.log_le_log (by exact_mod_cast hY)
      exact_mod_cast h n hs
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)

private theorem pair_data {k a b : ℕ} (hk : 2 ≤ k) (pa : a.Prime) (pb : b.Prime)
    (ord : a ≤ b) (cube : 10^(k+1) < a^3) (lo : 10^k ≤ a*b)
    (hr : (reverse10 (a*b)).Prime) :
    (10^k ≤ reverse10 (a*b)) ∧ (reverse10 (a*b)).Coprime 10 ∧
    reverse10 (reverse10 (a*b)) = a*b ∧ (a*b).minFac=a ∧ ¬ (a*b).Prime := by
  have big : 10^(2+1) ≤ 10^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
  have large : 2<a := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have nodiv : ¬10 ∣ a*b := by
    intro h
    have two : 2 ∣ a*b := dvd_trans (by decide : 2 ∣ 10) h
    rcases Nat.prime_two.dvd_mul.mp two with h | h
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pa).mp h; omega
    · have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pb).mp h; omega
  have low : 10^k ≤ reverse10 (a*b) := by
    apply (Nat.lt_digits_length_iff (by decide) _).mp
    rw [digits_reverse nodiv,List.length_reverse]
    exact (Nat.lt_digits_length_iff (by decide) _).mpr lo
  have atLeast : 10^2 ≤ 10^k := Nat.pow_le_pow_right (by decide) hk
  have unit : (reverse10 (a*b)).Coprime 10 := by
    apply hr.coprime_iff_not_dvd.mpr
    intro h
    have := Nat.le_of_dvd (by decide : 0<10) h
    omega
  have least := smaller_prime_factor pa pb ord
  refine ⟨low,unit,reverse_involution nodiv,least,?_⟩
  intro p
  have eq := p.minFac_eq
  rw [least] at eq
  nlinarith [pa.two_le,pb.two_le,Nat.mul_le_mul_left a pb.two_le]

/-- Small divisors: a positive-level bilinear distribution estimate and the classical Möbius mean suffice. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10^(k+1)
    let D := 10^((k+1)/2000)
    let A := (Finset.Ico (10^k) X).filter fun r =>
      r.Coprime 10 ∧ r < Emirp.reverse10 r ∧ ¬ (Emirp.reverse10 r).Prime ∧
      X < (Emirp.reverse10 r).minFac^3
    let W := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d *
      ((A.filter (fun r => d ∣ r)).card : ℝ)
    show Prop from -(∑ d ∈ (Finset.range X).filter (fun d => d≤D), W d) ≤
      (27/50:ℝ) * ((X:ℝ) / (5*((k+1:ℕ):ℝ)^2)) * Real.log (10^k:ℕ)

/-- Large divisors: a one-sided signed Möbius correlation over oriented semiprime reversals. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let X := 10^(k+1)
    let D := 10^((k+1)/2000)
    let A := (Finset.Ico (10^k) X).filter fun r =>
      r.Coprime 10 ∧ r < Emirp.reverse10 r ∧ ¬ (Emirp.reverse10 r).Prime ∧
      X < (Emirp.reverse10 r).minFac^3
    let W := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d *
      ((A.filter (fun r => d ∣ r)).card : ℝ)
    show Prop from -(∑ d ∈ (Finset.range X).filter (fun d => ¬ d≤D), W d) ≤
      (23/50:ℝ) * ((X:ℝ) / (5*((k+1:ℕ):ℝ)^2)) * Real.log (10^k:ℕ)

theorem main : H1 → H2 → OMA.R_Emirp_infinitude_question_R1.H2 := by
  classical
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  refine ⟨max 2 (max K₁ K₂),?_⟩
  intro k hk
  have big : 2 ≤ k := (le_max_left _ _).trans hk
  have first := h₁ k ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
  have second := h₂ k ((le_max_right _ _).trans ((le_max_right _ _).trans hk))
  let X := 10^(k+1)
  let D := 10^((k+1)/2000)
  let A := (Finset.Ico (10^k) X).filter fun r =>
      r.Coprime 10 ∧ r < Emirp.reverse10 r ∧ ¬ (Emirp.reverse10 r).Prime ∧
      X < (Emirp.reverse10 r).minFac^3
  let W := fun d : ℕ => ((ArithmeticFunction.moebius d : ℤ) : ℝ) * Real.log d *
      ((A.filter (fun r => d ∣ r)).card : ℝ)
  let T := (((Finset.range X) ×ˢ (Finset.range X)).filter fun w : ℕ × ℕ =>
    let m := w.1 * w.2
    w.1.Prime ∧ w.2.Prime ∧ w.1 ≤ w.2 ∧ X < w.1^3 ∧
      10^k ≤ m ∧ m < X ∧ (Emirp.reverse10 m).Prime ∧ Emirp.reverse10 m < m)
  have info (a b : ℕ) (hm : (a,b) ∈ T) :
      reverse10 (a*b) ∈ A.filter Nat.Prime ∧ reverse10 (reverse10 (a*b))=a*b ∧
      (a*b).minFac=a ∧ a.Prime := by
    obtain ⟨_,pa,pb,ord,cube,low,hi,pr,orient⟩ := mem_filter.mp hm
    obtain ⟨block,unit,rev,least,comp⟩ := pair_data big pa pb ord cube low pr
    refine ⟨mem_filter.mpr ⟨?_,pr⟩,rev,least,pa⟩
    apply mem_filter.mpr
    refine ⟨mem_Ico.mpr ⟨block,orient.trans hi⟩,unit,?_⟩
    rw [rev,least]
    exact ⟨orient,comp,cube⟩
  have count : T.card ≤ (A.filter Nat.Prime).card := by
    apply card_le_card_of_injOn (fun w => reverse10 (w.1*w.2))
    · rintro ⟨a,b⟩ h; exact (info a b h).1
    · rintro ⟨a,b⟩ hab ⟨c,d⟩ hcd eq
      obtain ⟨_,rab,mab,pa⟩ := info a b hab
      obtain ⟨_,rcd,mcd,_⟩ := info c d hcd
      have rr := congrArg reverse10 eq
      change reverse10 (reverse10 (a*b)) = reverse10 (reverse10 (c*d)) at rr
      rw [rab,rcd] at rr
      have ac : a=c := mab.symm.trans ((congrArg Nat.minFac rr).trans mcd)
      subst c
      have := Nat.eq_of_mul_eq_mul_left pa.pos rr
      congr
  have ranges (r : ℕ) (hr : r∈A) : 10^k ≤ r ∧ r<X := mem_Ico.mp (mem_filter.mp hr).1
  have lowpos : 0 < 10^k := by positivity
  have hlog : 0 < Real.log (10^k:ℕ) := by
    apply Real.log_pos
    exact_mod_cast (show 1 < 10^k from Nat.one_lt_pow (by omega) (by decide))
  have vw := finite_divisor_identity A X (fun r hr => ⟨lowpos.trans_le (ranges r hr).1,(ranges r hr).2⟩)
  have pw := finite_prime_upper A (10^k) (fun r hr => (ranges r hr).1) lowpos
  let B : ℝ := ((X:ℝ) / (5*((k+1:ℕ):ℝ)^2)) * Real.log (10^k:ℕ)
  change -(∑ d ∈ (range X).filter (fun d => d≤D), W d) ≤ (27/50:ℝ)*_ * _ at first
  change -(∑ d ∈ (range X).filter (fun d => ¬ d≤D), W d) ≤ (23/50:ℝ)*_ * _ at second
  have mass : ∑ n∈A, ArithmeticFunction.vonMangoldt n ≤ B := by
    rw [vw]
    change -(∑ d∈range X,W d) ≤ B
    rw [← Finset.sum_filter_add_sum_filter_not (s:=range X) (fun d => d≤D)]
    dsimp [B]
    linarith only [first,second]
  have cardReal : (T.card:ℝ) * Real.log (10^k:ℕ) ≤ B :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast count) hlog.le).trans (pw.trans mass)
  have plain := (le_of_mul_le_mul_right cardReal hlog)
  change (T.card:ℝ) ≤ (X:ℝ)/(5*((k+1:ℕ):ℝ)^2) at plain
  have natBound : T.card*(5*(k+1)^2) ≤ X := by
    exact_mod_cast (le_div_iff₀ (show (0:ℝ) < 5*((k+1:ℕ):ℝ)^2 by positivity)).mp plain
  exact (Nat.le_div_iff_mul_le (by positivity)).mpr natBound

end OMA.R_Emirp_infinitude_question_R1_H2_R2
