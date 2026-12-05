import OMAStatements.S_oeis_a118372

namespace OMA.Granville
open Nat Finset ArithmeticFunction OMA.S_oeis_a118372

private lemma inS_of_le {n : ℕ} (hn : 0<n) (hl : sigma 1 n ≤ 2*n) : inS n = true := by
  cases n with
  | zero => omega
  | succ n =>
    cases n with
    | zero => simp [inS]
    | succ n =>
      rw [inS]
      apply decide_eq_true
      rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self] at hl
      have le := Finset.sum_le_sum (s:=(n+2).properDivisors.attach) (fun (d : {x // x∈(n+2).properDivisors}) _ => show (if inS d.val then d.val else 0)≤d.val by split <;> omega)
      rw [Finset.sum_attach (f:=fun x : ℕ => x)] at le
      change (∑ i ∈ (n+2).properDivisors, i) + (n+2) ≤ 2*(n+2) at hl
      omega

private lemma sigma_two (a : ℕ) : sigma 1 (2^a)+1=2^(a+1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  simpa using geom_sum_mul_add (1:ℕ) (a+1)

private lemma sigma_mixed {p : ℕ} (pp : p.Prime) (po : Odd p) (a : ℕ) :
    sigma 1 (2^a*p)+(p+1)=2^(a+1)*(p+1) := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (po.coprime_two_left.pow_left _)]
  have hp : sigma 1 p = p+1 := by
    simpa [Finset.sum_range_succ,add_comm] using (sigma_one_apply_prime_pow (i:=1) pp)
  rw [hp]
  have := sigma_two a
  nlinarith

private lemma pow2_in (i : ℕ) : inS (2^i) = true := by
  apply inS_of_le (by positivity)
  have := sigma_two i
  rw [pow_succ] at this
  omega

private lemma mixed_in {p i : ℕ} (pp : p.Prime) (po : Odd p) (hi : 2^(i+1)≤p+1) : inS (2^i*p)=true := by
  apply inS_of_le (Nat.mul_pos (by positivity) pp.pos)
  have e := sigma_mixed pp po i
  rw [pow_succ] at e hi
  nlinarith

/-- In an S-perfect number the excess of the divisor sum over twice its
    value is exactly the total of the omitted proper divisors. -/
private lemma missing_sum {n : ℕ} (h : IsSPerfect n) :
    (∑ d ∈ n.properDivisors, if inS d then 0 else d) + 2*n = sigma 1 n := by
  obtain ⟨_,s⟩ := h
  unfold sSum at s
  rw [sigma_one_apply,Nat.sum_divisors_eq_sum_properDivisors_add_self]
  have split : (∑ d ∈ n.properDivisors, if inS d then 0 else d) + (∑ d ∈ n.properDivisors, if inS d then d else 0) = ∑ d ∈ n.properDivisors, d := by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro d _
    split <;> simp [*]
  omega

theorem mersenne_necessary {a p : ℕ} (pp : p.Prime) (po : Odd p) (h : IsSPerfect (2^a*p)) :
    (∃ t : ℕ, 1<t ∧ p+1=2^t) ∧ p ∣ (2^(a+1)-1) := by
  let B := Nat.log 2 (p+1)
  have floor : 2^B≤p+1 := Nat.pow_log_le_self 2 (by omega)
  have ceiling : p+1<2^B*2 := by simpa [B,pow_succ] using (Nat.lt_pow_succ_log_self (by decide : 1<2) (p+1))
  let n := 2^a*p
  let M := ∑ d ∈ n.properDivisors, if inS d then 0 else d
  have bal : M+(p+1)=2^(a+1) := by
    have m := missing_sum h
    have sm := sigma_mixed pp po a
    change M + 2*(2^a*p) = _ at m
    rw [pow_succ] at sm ⊢
    nlinarith
  have obs (d : ℕ) (hd : d∈n.properDivisors) (bad : inS d ≠ true) : p∣d ∧ 2^B∣d := by
    obtain ⟨x,y,hx,hy,de⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.mem_properDivisors.mp hd).1
    obtain ⟨i,_,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hx
    rcases (Nat.dvd_prime pp).mp hy with h1|hp
    · simp [h1] at de
      exact (bad (de ▸ pow2_in i)).elim
    · subst y
      have bound : B ≤ i := by
        by_contra! low
        have v := (Nat.pow_le_pow_right (by decide : 0<2) (by omega : i+1≤B)).trans floor
        exact bad (de ▸ mixed_in pp po v)
      rw [de]
      exact ⟨dvd_mul_left _ _,dvd_mul_of_dvd_left (pow_dvd_pow _ bound) _⟩
  have pm : p∣M := Finset.dvd_sum (fun d hd => by split <;> rename_i hd'; exacts [dvd_zero _,(obs d hd hd').1])
  have bm : 2^B∣M := Finset.dvd_sum (fun d hd => by split <;> rename_i hd'; exacts [dvd_zero _,(obs d hd hd').2])
  have lim : B≤a+1 := (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (floor.trans (by omega))
  have bp : 2^B ∣ p+1 := (Nat.dvd_add_iff_right bm).mpr (bal ▸ pow_dvd_pow _ lim)
  have e : p+1=2^B := by
    obtain ⟨j,hj⟩ := bp
    rcases j with _|j
    · simp at hj
    · cases j with
      | zero => simpa using hj
      | succ j =>
        have pos : 0<2^B := by positivity
        nlinarith [Nat.zero_le (2^B*j)]
  have gt := pp.two_le
  have bt : 1<B := by by_contra! s; interval_cases B <;> norm_num at e <;> omega
  refine ⟨⟨B,bt,e⟩,?_⟩
  have d : p∣M+p := dvd_add pm (dvd_refl _)
  rwa [show 2^(a+1)-1=M+p by omega]


/-- A perfect factor coprime to its cofactor gives an explicit balanced
    partition by taking that factor times each divisor of the cofactor. -/
theorem balanced_multiple {b u : ℕ} (hb : Nat.Perfect b) (hu : 0<u) (cop : b.Coprime u) :
    IsZumkeller (b*u) := by
  have bp := hb.2
  let A := u.divisors.image (fun x => b*x)
  have sub : A ⊆ (b*u).divisors := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_left b (Nat.dvd_of_mem_divisors hd),(Nat.mul_pos bp hu).ne'⟩
  have sumA : ∑ x ∈ A,x = b * ∑ d ∈ u.divisors,d := by
    rw [Finset.mul_sum]
    dsimp [A]
    apply Finset.sum_image
    intro x hx y hy eq
    exact Nat.eq_of_mul_eq_mul_left bp eq
  have all := isMultiplicative_sigma (k:=1) |>.map_mul_of_coprime cop
  simp only [sigma_one_apply] at all
  rw [(Nat.perfect_iff_sum_divisors_eq_two_mul bp).mp hb] at all
  have split := Finset.sum_sdiff sub (f:=id)
  change (∑ x ∈ (b*u).divisors\A,x) + (∑ x ∈ A,x) = ∑ x ∈ (b*u).divisors,x at split
  refine ⟨Nat.mul_pos bp hu,A,sub,?_⟩
  rw [sumA] at split ⊢
  rw [all] at split
  nlinarith

theorem regular_case {a p : ℕ} (pp : p.Prime) (po : Odd p) (sp : IsSPerfect (2^a*p))
    (regular : ¬p^2∣2^(a+1)-1) : IsZumkeller ((∑ d ∈ (2^a*p).divisors,d)/2) := by
  obtain ⟨⟨t,ht,eq⟩,div⟩ := mersenne_necessary pp po sp
  obtain ⟨u,hu⟩ := div
  have pos : 0<2^(a+1) := by positivity
  have hmul : p*u+1=2^(a+1) := by omega
  have nt : ¬p∣u := by
    intro h
    exact regular (by rw [hu,pow_two]; exact Nat.mul_dvd_mul_left p h)
  have oddU : Odd u := by
    have o : Odd (p*u) := by
      obtain ⟨v,hv⟩ : Even (2^(a+1)) := (even_two.pow_of_ne_zero (by omega))
      exact Nat.odd_iff.mpr (by omega)
    exact (Nat.odd_mul.mp o).2
  let b := 2^(t-1)*p
  have bt : 2*2^(t-1)=p+1 := by rw [eq,←pow_succ',show (t-1).succ=t by omega]
  have cop : b.Coprime u := (oddU.coprime_two_left.pow_left _).mul_left (pp.coprime_iff_not_dvd.mpr nt)
  have bpos : 0<b := Nat.mul_pos (by positivity) pp.pos
  have perfect : Nat.Perfect b := by
    apply (Nat.perfect_iff_sum_divisors_eq_two_mul bpos).mpr
    rw [←sigma_one_apply]
    have sm := sigma_mixed pp po (t-1)
    rw [Nat.sub_add_cancel (by omega),←eq] at sm
    change sigma 1 (2^(t-1)*p)=2*(2^(t-1)*p)
    nlinarith
  have total : (∑ d ∈ (2^a*p).divisors,d) = 2*(b*u) := by
    rw [←sigma_one_apply]
    have sm := sigma_mixed pp po a
    rw [←hmul] at sm
    dsimp [b]
    nlinarith [congrArg (fun x => x*(p*u)) bt]
  rw [total,Nat.mul_div_cancel_left _ (by decide : 0<2)]
  exact balanced_multiple perfect (by obtain ⟨v,hv⟩ := oddU; omega) cop

end OMA.Granville

namespace OMA.Granville
open Nat Finset ArithmeticFunction OMA.S_oeis_a118372

private lemma binomial_two_terms (p s : ℕ) :
    ∃ w : ℕ, (p+1)^s = 1+p*s+p^2*w := by
  induction s with
  | zero => exact ⟨0, by simp⟩
  | succ s ih =>
    obtain ⟨w,hw⟩ := ih
    exact ⟨s+w*(p+1), by rw [pow_succ,hw]; ring⟩

/-- A repeated Mersenne factor forces the exponent to be a multiple of both
    the Mersenne exponent and the prime itself, including multiplicities. -/
theorem exceptional_exponent {p t n : ℕ} (pp : p.Prime) (eq : p+1=2^t)
    (repeated : p^2∣2^n-1) : t*p ∣ n := by
  have first : p∣2^n-1 := (show p∣p^2 by simp [pow_two]).trans repeated
  have ex : t∣n := by
    have hp : p=2^t-1 := by omega
    rw [hp] at first
    have e := Nat.gcd_eq_left first
    rw [Nat.pow_sub_one_gcd_pow_sub_one] at e
    have l : 0<2^(t.gcd n) := by positivity
    have r : 0<2^t := by positivity
    have ep : 2^(t.gcd n)=2^t := by omega
    exact Nat.gcd_eq_left_iff_dvd.mp ((Nat.pow_right_injective (by decide : 2≤2)) ep)
  obtain ⟨s,rfl⟩ := ex
  obtain ⟨w,hw⟩ := binomial_two_terms p s
  rw [pow_mul,←eq,hw,show 1+p*s+p^2*w-1=p*s+p^2*w by omega] at repeated
  have pd : p*p∣p*s := by
    have res := (Nat.dvd_add_iff_left (dvd_mul_right (p^2) w)).mpr repeated
    simpa [pow_two] using res
  exact Nat.mul_dvd_mul_left t (Nat.dvd_of_mul_dvd_mul_left pp.pos pd)

end OMA.Granville

namespace OMA.R_oeis_a118372_R1
open Nat Finset ArithmeticFunction OMA.S_oeis_a118372 OMA.Granville

/-- In the one-odd-prime case only multiples of t*p in the exponent remain.
    The target itself is the explicit product below. -/
def H1 : Prop := ∀ a t p : ℕ, p.Prime → Odd p → 1<t → p+1=2^t → t*p∣a+1 →
  IsSPerfect (2^a*p) → IsZumkeller (2^(t-1)*(2^(a+1)-1))

/-- All remaining inputs have no single odd prime of exponent one as their
    odd part, and the target has no perfect divisor coprime to its cofactor. -/
def H2 : Prop := ∀ k : ℕ, IsSPerfect k →
  (¬∃ a p : ℕ, p.Prime ∧ Odd p ∧ k=2^a*p) →
  (¬∃ b u : ℕ, b.Perfect ∧ 0<u ∧ b.Coprime u ∧ (sigma 1 k)/2=b*u) →
  IsZumkeller ((sigma 1 k)/2)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a118372.main := by
  intro one other k hk
  rw [←sigma_one_apply]
  by_cases shape : ∃ a p : ℕ, p.Prime ∧ Odd p ∧ k=2^a*p
  · obtain ⟨a,p,pp,po,rfl⟩ := shape
    by_cases sq : p^2 ∣ 2^(a+1)-1
    · obtain ⟨⟨t,ht,eq⟩,_⟩ := mersenne_necessary pp po hk
      have v := one a t p pp po ht eq (exceptional_exponent pp eq sq) hk
      have half : 2*2^(t-1)=p+1 := by rw [eq,←pow_succ',show (t-1).succ=t by omega]
      have e := sigma_mixed pp po a
      have pos : 0<2^(a+1) := by positivity
      have sub : 2^(a+1)-1+1=2^(a+1) := by omega
      have form : sigma 1 (2^a*p)=2*(2^(t-1)*(2^(a+1)-1)) := by
        calc
          _ = (p+1)*(2^(a+1)-1) := by nlinarith [congrArg (fun x => (p+1)*x) sub]
          _ = _ := by rw [←half]; ring
      simpa [form] using v
    · simpa [sigma_one_apply] using regular_case pp po hk sq
  · by_cases unitary : ∃ b u : ℕ, b.Perfect ∧ 0<u ∧ b.Coprime u ∧ (sigma 1 k)/2=b*u
    · obtain ⟨b,u,bp,up,bu,tgt⟩ := unitary
      rw [tgt]
      exact balanced_multiple bp up bu
    · exact other k hk shape unitary

end OMA.R_oeis_a118372_R1
