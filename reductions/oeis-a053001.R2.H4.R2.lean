import OMAReductions.R_oeis_a053001_R2
import Mathlib.NumberTheory.Harmonic.Bounds

/-! Reduction oeis-a053001.R2.H4.R2 of step oeis-a053001.R2.H4.
Credit: @Cameron-Lyons

Slice the interval between consecutive squares by the smaller factor. Freezing
the logarithmic weight costs at most 3 + 2 log N. Removing the cofactor sieve
gives ordinary Liouville sums, and partial summation reduces the remaining
bound to two unweighted prefix estimates split at the square root of N. -/
namespace OMA.R_oeis_a053001_R2_H4_R2
open Finset ArithmeticFunction
noncomputable section

/-- Unweighted prefixes over the small factors. -/
def H1 : Prop := ∀ N : ℕ, 10^12 ≤ N → ∀ A ≤ N,
  (∑ a ∈ range (A+1), if a ≤ N.sqrt then
    (if a.Coprime 30 then
      ∑ d ∈ (30 : ℕ).divisors, ∑ b ∈ Ioc (N^2/(a*d)) ((N^2+2*N)/(a*d)),
        (liouville b : ℝ)
    else 0) else 0) ≤ (N : ℝ)/(2*(1+Real.log N))

/-- Unweighted prefixes over the complementary factors. -/
def H2 : Prop := ∀ N : ℕ, 10^12 ≤ N → ∀ A ≤ N,
  (∑ a ∈ range (A+1), if N.sqrt < a then
    (if a.Coprime 30 then
      ∑ d ∈ (30 : ℕ).divisors, ∑ b ∈ Ioc (N^2/(a*d)) ((N^2+2*N)/(a*d)),
        (liouville b : ℝ)
    else 0) else 0) ≤ (N : ℝ)/(2*(1+Real.log N))

theorem main : H1 → H2 → OMA.R_oeis_a053001_R2.H4 := by
  classical
  let window (N : ℕ) := (Ioo (N^2) ((N+1)^2)).filter (fun k => k.Coprime 30)
  let small (N : ℕ) := (Icc 1 N).filter (fun a => a.Coprime 30)
  let slice (N a : ℕ) := (Ioc (N^2/a) ((N^2+2*N)/a)).filter (fun b => b.Coprime 30)
  let raw (N : ℕ) (w : ℕ → ℕ → ℝ) := ∑ k ∈ window N,
    ∑ p ∈ k.divisorsAntidiagonal.filter (fun p => p.1<p.2), w p.1 p.2

  have membership (N a b : ℕ) :
      a*b∈window N ∧ a<b ↔ a∈small N ∧ b∈slice N a := by
    simp only [window,small,slice,mem_filter,mem_Ioo,mem_Icc,mem_Ioc,Nat.coprime_mul_iff_left]
    constructor
    · rintro ⟨⟨⟨lo,hi⟩,ca,cb⟩,lt⟩
      have ha : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at lo)
      have aN : a≤N := by
        by_contra! h
        have big := Nat.mul_le_mul (show N+1≤a by omega) (show N+1≤b by omega)
        nlinarith
      refine ⟨⟨⟨ha,aN⟩,ca⟩,⟨(Nat.div_lt_iff_lt_mul ha).mpr (by simpa [Nat.mul_comm] using lo),
        (Nat.le_div_iff_mul_le ha).mpr ?_⟩,cb⟩
      rw [Nat.mul_comm b a]; nlinarith
    · rintro ⟨⟨⟨ha,aN⟩,ca⟩,⟨⟨lo,hi⟩,cb⟩⟩
      have L := (Nat.div_lt_iff_lt_mul ha).mp lo
      have H := (Nat.le_div_iff_mul_le ha).mp hi
      have ab : a<b := by
        by_contra! h
        have bad := Nat.mul_le_mul (h.trans aN) aN
        nlinarith
      exact ⟨⟨⟨by nlinarith,by nlinarith⟩,ca,cb⟩,ab⟩

  have reindex (N : ℕ) (w : ℕ → ℕ → ℝ) :
      raw N w = ∑ a∈small N,∑ b∈slice N a, w a b := by
    unfold raw
    rw [sum_sigma',sum_sigma']
    apply sum_bij (fun q _ => ⟨q.2.1,q.2.2⟩)
    · rintro ⟨k,a,b⟩ h
      rcases mem_sigma.mp h with ⟨hw,hp⟩
      rcases mem_filter.mp hp with ⟨hp,lt⟩
      have eq : a*b=k := (Nat.mem_divisorsAntidiagonal.mp hp).1
      subst k
      exact mem_sigma.mpr ((membership _ _ _).mp ⟨hw,lt⟩)
    · rintro ⟨k,a,b⟩ hk ⟨l,c,d⟩ hl e
      have p := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hk).2).1).1
      have q := (Nat.mem_divisorsAntidiagonal.mp (mem_filter.mp (mem_sigma.mp hl).2).1).1
      change (⟨a,b⟩ : Sigma (fun _ : ℕ => ℕ)) = ⟨c,d⟩ at e
      cases e; dsimp at p q; subst k; subst l; rfl
    · rintro ⟨a,b⟩ h
      obtain ⟨hw,lt⟩ := (membership N a b).mpr (mem_sigma.mp h)
      refine ⟨⟨a*b,(a,b)⟩,mem_sigma.mpr ⟨hw,mem_filter.mpr ⟨Nat.mem_divisorsAntidiagonal.mpr ⟨rfl,?_⟩,lt⟩⟩,rfl⟩
      exact ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioo.mp (mem_filter.mp hw).1).1)
    · intros; rfl

  have slice_size {N a : ℕ} (ha : 0<a) : ((slice N a).card : ℝ) ≤ 2*(N:ℝ)/a+1 := by
    have hcard := card_le_card (filter_subset (fun b : ℕ => b.Coprime 30)
      (Ioc (N^2/a) ((N^2+2*N)/a)))
    rw [Nat.card_Ioc] at hcard
    have le : N^2/a ≤ (N^2+2*N)/a := Nat.div_le_div_right (by omega)
    have hi := Nat.div_mul_le_self (N^2+2*N) a
    have lo := Nat.lt_mul_div_succ (N^2) ha
    have cnt : ((slice N a).card : ℝ) ≤ (((N^2+2*N)/a:ℕ):ℝ)-((N^2/a:ℕ):ℝ) := by
      rw [←Nat.cast_sub le]; exact_mod_cast hcard
    have up : (((N^2+2*N)/a:ℕ):ℝ)*(a:ℝ) ≤ (N:ℝ)^2+2*N := by exact_mod_cast hi
    have down : (N:ℝ)^2 < (a:ℝ)*(((N^2/a:ℕ):ℝ)+1) := by exact_mod_cast lo
    have ap : 0<(a:ℝ) := by exact_mod_cast ha
    apply cnt.trans
    rw [div_add_one ap.ne', le_div_iff₀ ap]; nlinarith

  have weight_error {N a b : ℕ} (h : a*b∈window N) :
      |(Real.log b-Real.log a)/2 - Real.log ((N:ℝ)/a)| ≤ 1/(N:ℝ) := by
    obtain ⟨lo,hi⟩ := mem_Ioo.mp (mem_filter.mp h).1
    have hn : 0<N := Nat.pos_of_ne_zero (by rintro rfl; norm_num at lo hi <;> omega)
    have ha : 0<a := Nat.pos_of_ne_zero (by rintro rfl; simp at lo)
    have hb : 0<b := Nat.pos_of_ne_zero (by rintro rfl; simp at lo)
    have n : 0<(N:ℝ) := by exact_mod_cast hn
    have A : 0<(a:ℝ) := by exact_mod_cast ha
    have B : 0<(b:ℝ) := by exact_mod_cast hb
    have l := Real.log_le_log (sq_pos_of_pos n) (by exact_mod_cast lo.le : (N:ℝ)^2 ≤ (a:ℝ)*b)
    have u := Real.log_le_log (mul_pos A B) (by exact_mod_cast hi.le : (a:ℝ)*b ≤ ((N:ℝ)+1)^2)
    rw [Real.log_pow,Real.log_mul A.ne' B.ne'] at l
    rw [Real.log_pow,Real.log_mul A.ne' B.ne'] at u
    have inc := Real.log_le_sub_one_of_pos (div_pos (show 0<(N:ℝ)+1 by positivity) n)
    rw [Real.log_div (by positivity) n.ne'] at inc
    rw [show ((N:ℝ)+1)/N-1=1/N by field_simp; ring] at inc
    rw [Real.log_div n.ne' A.ne',abs_of_nonneg (by push_cast at l; linarith)]
    push_cast at u; linarith

  let W (N : ℕ) := raw N (fun a b => (liouville b : ℝ) * ((Real.log b-Real.log a)/2))
  let signedSlice (N a : ℕ) := ∑ b∈slice N a, (liouville b:ℝ)
  let flat (N : ℕ) := ∑ a∈small N, Real.log ((N:ℝ)/a)*signedSlice N a

  have abs_lambda (b : ℕ) : |(liouville b:ℝ)| ≤ 1 := by
    by_cases z : b=0
    · simp [z]
    · rw [liouville_apply z]; push_cast; simp [abs_pow]

  /- The total error on removing the varying b-dependence from the logarithm
  is at most logarithmic, uniformly without any Liouville cancellation. -/
  have approximation (N : ℕ) (hn : 0<N) : |W N-flat N| ≤ 3+2*Real.log N := by
    let err (a b : ℕ) := (liouville b : ℝ)*((Real.log b-Real.log a)/2 - Real.log ((N:ℝ)/a))
    have n : 0<(N:ℝ) := by exact_mod_cast hn
    have e : W N-flat N = ∑ a∈small N, ∑ b∈slice N a, err a b := by
      unfold W flat
      rw [reindex N (fun a b => (liouville b : ℝ) * ((Real.log b-Real.log a)/2)),←sum_sub_distrib]
      apply sum_congr rfl; intro a _
      unfold signedSlice
      rw [mul_sum,←sum_sub_distrib]
      apply sum_congr rfl; intro b _; dsimp [err]; ring
    have f {a b : ℕ} (ha : a∈small N) (hb : b∈slice N a) : |err a b| ≤ 1/(N:ℝ) := by
      dsimp only [err]; rw [abs_mul]
      exact (mul_le_mul (abs_lambda b) (weight_error ((membership N a b).mpr ⟨ha,hb⟩).1)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    have row {a : ℕ} (ha : a∈small N) : |∑ b∈slice N a, err a b| ≤ (2*(N:ℝ)/a+1)/N := by
      apply (abs_sum_le_sum_abs ..).trans
      calc
        _ ≤ ∑ _b∈slice N a, (1/(N:ℝ)) := sum_le_sum (fun b hb => f ha hb)
        _ = ((slice N a).card:ℝ)/N := by simp [div_eq_mul_inv]
        _ ≤ _ := div_le_div_of_nonneg_right (slice_size (mem_Icc.mp (mem_filter.mp ha).1).1) n.le
    rw [e]
    apply (abs_sum_le_sum_abs ..).trans
    calc
      _ ≤ ∑ a∈small N, (2*(N:ℝ)/a+1)/N := sum_le_sum (fun _ ha => row ha)
      _ ≤ ∑ a∈Icc 1 N, (2*(N:ℝ)/a+1)/N :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun a _ _ => by positivity)
      _ = ∑ a∈Icc 1 N, (2*(a:ℝ)⁻¹+1/N) := by
        apply sum_congr rfl; intro a ha; have ap : 0<a := (mem_Icc.mp ha).1
        field_simp
      _ = 2*(harmonic N:ℝ)+1 := by
        rw [sum_add_distrib,←mul_sum,harmonic_eq_sum_Icc,Rat.cast_sum]
        simp only [Rat.cast_inv,Rat.cast_natCast,sum_const,nsmul_eq_mul,Nat.card_Icc]
        simp [n.ne']
      _ ≤ _ := by linarith [harmonic_le_one_add_log N]

  let rough (P lo hi : ℕ) : ℝ := ∑ b ∈ (Ioc lo hi).filter (fun b => b.Coprime P), (liouville b:ℝ)

  have multiples (p lo hi : ℕ) (hp : 0<p) (f : ℕ → ℝ) :
      ∑ b∈(Ioc lo hi).filter (fun b => p∣b), f b =
        ∑ t∈Ioc (lo/p) (hi/p), f (p*t) := by
    symm
    apply sum_bij (fun t _ => p*t)
    · intro t ht
      have ⟨L,H⟩ := mem_Ioc.mp ht
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by simpa [Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hp).mp L,
        by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le hp).mp H⟩,dvd_mul_right _ _⟩
    · intro t _ u _ e; exact Nat.eq_of_mul_eq_mul_left hp e
    · intro b hb
      obtain ⟨hm,⟨t,rfl⟩⟩ := mem_filter.mp hb
      obtain ⟨L,H⟩ := mem_Ioc.mp hm
      exact ⟨t,mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hp).mpr (by simpa [Nat.mul_comm] using L),
        (Nat.le_div_iff_mul_le hp).mpr (by simpa [Nat.mul_comm] using H)⟩,rfl⟩
    · intros; rfl

  let term (P b : ℕ) : ℝ := if b.Coprime P then (liouville b:ℝ) else 0
  have rough_sum (P lo hi : ℕ) : rough P lo hi = ∑ b∈Ioc lo hi, term P b := by
    unfold rough
    rw [sum_filter]

  have sieve_prime (p P lo hi : ℕ) (hp : p.Prime) (cop : p.Coprime P) :
      rough (P*p) lo hi = rough P lo hi + rough P (lo/p) (hi/p) := by
    have val : (liouville p : ℝ) = -1 := by
      rw [liouville_apply hp.ne_zero,cardFactors_apply_prime hp]; norm_num
    have fac (t : ℕ) : term P (p*t) = -term P t := by
      by_cases ct : t.Coprime P
      · have both : (p*t).Coprime P := Nat.coprime_mul_iff_left.mpr ⟨cop,ct⟩
        simp only [term,if_pos both,if_pos ct,liouville_apply_mul,Int.cast_mul,val,neg_one_mul]
      · have neither : ¬(p*t).Coprime P := fun h => ct (Nat.coprime_mul_iff_left.mp h).2
        simp only [term,if_neg neither,if_neg ct,neg_zero]
    have sub (b : ℕ) : term (P*p) b = term P b - (if p∣b then term P b else 0) := by
      have iff : b.Coprime p ↔ ¬p∣b := by rw [Nat.coprime_comm]; exact hp.coprime_iff_not_dvd
      simp only [term,Nat.coprime_mul_iff_right,iff]
      split_ifs <;> simp_all
    rw [rough_sum,rough_sum,rough_sum]
    simp_rw [sub,sum_sub_distrib,←sum_filter,multiples p lo hi hp.pos,fac,sum_neg_distrib,sub_neg_eq_add]

  let plain (lo hi d : ℕ) : ℝ := ∑ b∈Ioc (lo/d) (hi/d), (liouville b:ℝ)

  /- Removing the primes 2,3,5 leaves eight ordinary Liouville interval sums.
  Their signs are all positive by complete multiplicativity. -/
  have rough30 (lo hi : ℕ) : rough 30 lo hi = ∑ d∈(30:ℕ).divisors, plain lo hi d := by
    have a (l h : ℕ) : rough 1 l h = ∑ b∈Ioc l h, (liouville b:ℝ) := by simp [rough]
    have b (l h : ℕ) := sieve_prime 2 1 l h (by decide) (by decide)
    have c (l h : ℕ) := sieve_prime 3 2 l h (by decide) (by decide)
    have d := sieve_prime 5 6 lo hi (by decide) (by decide)
    norm_num only [Nat.reduceMul] at b c d
    rw [d,c,c]; simp_rw [b,a,Nat.div_div_eq_div_mul]
    have ds : (30:ℕ).divisors = {1,2,3,5,6,10,15,30} := by decide
    rw [ds]; norm_num [plain,Finset.sum_insert, Nat.div_one]
    <;> ring

  have signed_plain (N a : ℕ) : signedSlice N a =
      ∑ d∈(30:ℕ).divisors, plain (N^2) (N^2+2*N) (a*d) := by
    change rough 30 _ _ = _
    rw [rough30]
    simp only [plain,Nat.div_div_eq_div_mul]

  /- Ordinary Liouville sums over the eight rescaled cofactor intervals. -/
  let rowValue (N a : ℕ) : ℝ := if a.Coprime 30 then
    ∑ d∈(30:ℕ).divisors, plain (N^2) (N^2+2*N) (a*d) else 0

  let lowerRows (N a : ℕ) : ℝ := if a≤N.sqrt then rowValue N a else 0
  let upperRows (N a : ℕ) : ℝ := if N.sqrt<a then rowValue N a else 0

  let weight (N a : ℕ) := Real.log N - Real.log (max 1 a : ℕ)

  have flat_eq (N : ℕ) (hn : 0<N) :
      flat N = ∑ a∈range (N+1), weight N a * (lowerRows N a + upperRows N a) := by
    have part (a : ℕ) : lowerRows N a + upperRows N a = rowValue N a := by
      by_cases h : a≤N.sqrt <;> simp [lowerRows,upperRows,h, not_lt.mpr, Nat.lt_of_not_ge]
    simp_rw [part]
    have fin : small N = (range (N+1)).filter (fun a => a.Coprime 30) := by
      ext a; simp only [small,mem_filter,mem_Icc,mem_range]
      constructor
      · rintro ⟨⟨_,v⟩,c⟩; exact ⟨by omega,c⟩
      · rintro ⟨v,c⟩
        have ne : a≠0 := by rintro rfl; norm_num at c
        exact ⟨⟨by omega,by omega⟩,c⟩
    unfold flat
    calc
      _ = ∑ a∈small N, weight N a* (∑ d∈(30:ℕ).divisors, plain (N^2) (N^2+2*N) (a*d)) := by
        apply sum_congr rfl; intro a ha
        have p := (mem_Icc.mp (mem_filter.mp ha).1).1
        unfold weight
        rw [signed_plain,max_eq_right p,Real.log_div (by exact_mod_cast hn.ne') (by exact_mod_cast (Nat.ne_zero_of_lt p))]
      _ = _ := by
        rw [fin,sum_filter]
        apply sum_congr rfl; intro a _
        by_cases h : a.Coprime 30 <;> simp [rowValue,h]

  /- Abel's inequality for signed rows and decreasing nonnegative weights. -/
  have abel_upper (f w : ℕ → ℝ) (N : ℕ) (B : ℝ)
      (p : ∀ j≤N, ∑ i∈range (j+1), f i ≤ B)
      (dec : Antitone w) (endpos : 0≤w N) :
      ∑ i∈range (N+1), w i*f i ≤ w 0*B := by
    have z (k : ℕ) (hk : k≤N) :
        ∑ i∈range (k+1), w i*f i - w k*(∑ i∈range (k+1), f i) ≤ (w 0-w k)*B := by
      induction k with
      | zero => simp
      | succ k ih =>
        have prev := ih (by omega)
        have h := mul_le_mul_of_nonneg_left (p k (by omega))
          (sub_nonneg.mpr (dec (Nat.le_succ k)))
        simp only [sum_range_succ _ (k+1)]
        linarith
    have last := mul_le_mul_of_nonneg_left (p N le_rfl) endpos
    linarith [z N le_rfl]

  have room (N : ℕ) (hn : 10^12≤N) :
      (3+2*Real.log N)*(1+Real.log N) ≤ (N:ℝ) := by
    have n : (10^12:ℝ)≤N := by exact_mod_cast hn
    let r := Real.sqrt (Real.sqrt N)
    have h : 1000≤r := by
      have hx := Real.sqrt_le_sqrt (Real.sqrt_le_sqrt n)
      norm_num at hx; exact hx
    have sq : r^2=Real.sqrt N := Real.sq_sqrt (Real.sqrt_nonneg _)
    have n4 : r^2*r^2=(N:ℝ) := by rw [sq]; exact Real.mul_self_sqrt (Nat.cast_nonneg _)
    have pow : (N:ℝ)^(1/4:ℝ)=r := by
      dsimp [r]; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ←Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    have lg := Real.log_le_rpow_div (Nat.cast_nonneg N : (0:ℝ)≤N) (by norm_num : (0:ℝ)<1/4)
    rw [pow] at lg
    have non : 0≤Real.log (N:ℝ) := Real.log_nonneg (by linarith)
    calc
      _ ≤ (3+2*(4*r))*(1+4*r) := by gcongr <;> linarith
      _ ≤ _ := by
        have big : 100 ≤ r^2 := by nlinarith [sq_nonneg (r-10)]
        nlinarith [mul_nonneg (sub_nonneg.mpr big) (sq_nonneg r), sq_nonneg (r-2)]

  intro low high N hn
  have hp : 0<N := by omega
  have pos : (0:ℝ)<N := by exact_mod_cast hp
  have lg : 0≤Real.log (N:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1≤N by omega))
  have dec : Antitone (weight N) := by
    intro a b h; unfold weight
    apply sub_le_sub_left
    apply Real.log_le_log
    · exact_mod_cast (show 0 < max 1 a by omega)
    · exact_mod_cast max_le_max_left 1 h
  have endpos : 0≤weight N N := by unfold weight; rw [max_eq_right (show 1 ≤ N by omega),sub_self]
  have u := abel_upper _ _ _ _ (low N hn) dec endpos
  have v := abel_upper _ _ _ _ (high N hn) dec endpos
  have flatBound : flat N ≤ Real.log N * (N/(1+Real.log N)) := by
    rw [flat_eq N hp]; simp_rw [mul_add,sum_add_distrib]
    have zero : weight N 0 = Real.log N := by simp [weight]
    rw [zero] at u v
    have id : Real.log N * ((N:ℝ)/(1+Real.log N)) =
      Real.log N * (N/(2*(1+Real.log N))) + Real.log N * (N/(2*(1+Real.log N))) := by field_simp [show 1+Real.log (N:ℝ) ≠ 0 by linarith] <;> ring
    rw [id]; exact add_le_add u v
  have e := (abs_le.mp (approximation N hp)).2
  have den : 0<1+Real.log (N:ℝ) := by linarith
  have slack := (le_div_iff₀ den).mpr (room N hn)
  change W N ≤ _
  have identity : Real.log N*(N/(1+Real.log N)) + (N:ℝ)/(1+Real.log N) = N := by field_simp; ring
  linarith

end
end OMA.R_oeis_a053001_R2_H4_R2
