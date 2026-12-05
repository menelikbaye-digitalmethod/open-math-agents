import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Prime divisors of the binary component when 17 is the only repeated odd prime

If the exponent of 2 in a unitary perfect number is 6u, the binary component
is 4^(3u)+1. Its Gaussian cyclotomic factorization gives two nonunit factors
for each divisor of 3u other than 1 and 3. Those two indices contribute 5 and
13. Squarefreeness then gives at least 4τ(u)−2 distinct rational prime factors.

The splitting is the classical Aurifeuillean factorization. See Schinzel,
“On primitive prime factors of aⁿ−bⁿ” (1962), and Stevenhagen,
“On Aurifeuillian factorizations” (1987), Remark 2.5. The argument below
uses an elementary norm estimate at 1+i and its negative. The ambient
unitary-perfect branch is from @sarrazola's reduction in PR 78946.
-/

/- An elementary lower bound for cyclotomic values outside the disk of radius 4/3. -/
namespace GaussianMagnitude
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private noncomputable def fac (k : ℕ) : ℝ := if k=0 then 1 else 1-(3/4 : ℝ)^k

private theorem prod_fac (T : Finset ℕ) : (1/4 : ℝ)^7 ≤ T.prod fac := by
  have tail (m : ℕ) :
      1-4*(3/4 : ℝ)^7+4*(3/4 : ℝ)^(7+m) ≤ ∏ j ∈ range m, fac (7+j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [prod_range_succ, show 7+(m+1)=7+m+1 by omega, pow_succ (3/4 : ℝ) (7+m)]
      have hle : (3/4 : ℝ)^(7+m) ≤ (3/4 : ℝ)^7 := by
        apply pow_le_pow_of_le_one (by norm_num) (by norm_num); omega
      have hn : 0 ≤ (3/4 : ℝ)^(7+m) := by positivity
      have h1 : (3/4 : ℝ)^(7+m) ≤ 1 := hle.trans (by norm_num)
      have hf : fac (7+m) = 1-(3/4 : ℝ)^(7+m) := by simp [fac]
      rw [hf]
      exact le_trans (by nlinarith [mul_nonneg hn (sub_nonneg.mpr hle)])
        (mul_le_mul_of_nonneg_right ih (by linarith))
  obtain ⟨N, hN⟩ := exists_nat_subset_range T
  have sub : T ⊆ range (7+N) := fun k hk => mem_range.mpr (by have := mem_range.mp (hN hk); omega)
  have hfnon (k : ℕ) : 0 ≤ fac k := by
    by_cases h : k=0
    · simp [fac,h]
    · simp only [fac,if_neg h]
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num))
  have hfsmall (k : ℕ) : fac k ≤ 1 := by
    unfold fac
    split_ifs <;> first | rfl | linarith [show 0 ≤ (3/4 : ℝ)^k by positivity]
  have H := prod_le_prod_of_subset_of_le_one sub (fun k _ => hfnon k) (fun k _ _ => hfsmall k)
  apply le_trans _ H
  rw [prod_range_add]
  have head : (1/4 : ℝ)^6 ≤ ∏ k ∈ range 7, fac k := by
    norm_num [Finset.prod_range_succ,fac]
  have htail : (1/4 : ℝ) ≤ ∏ j ∈ range N, fac (7+j) := by
    have h := tail N
    linarith [show 0 ≤ (3/4 : ℝ)^(7+N) by positivity]
  rw [show (1/4 : ℝ)^7=(1/4)^6*(1/4) by ring]
  exact mul_le_mul head htail (by norm_num) (le_trans (by norm_num) head)

private theorem normalized_factor {w : ℂ} (hw : (4/3 : ℝ) ≤ ‖w‖) {k : ℕ} (hk : 0 < k)
    (e : ℤ) (he : |e| ≤ 1) : fac k ≤ ‖(1-(w⁻¹)^k)^e‖ := by
  have hw0 : 0 < ‖w‖ := by linarith
  have hsmall : ‖w⁻¹‖ ≤ (3/4 : ℝ) := by
    rw [norm_inv, inv_eq_one_div, div_le_iff₀ hw0]; linarith
  have hv : ‖(w⁻¹)^k‖ ≤ (3/4 : ℝ)^k := by
    rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hsmall k
  have hv1 : (3/4 : ℝ)^k < 1 := pow_lt_one₀ (by norm_num) (by norm_num) hk.ne'
  have hl0 := norm_sub_norm_le (1 : ℂ) ((w⁻¹)^k)
  rw [norm_one] at hl0
  have hu0 := norm_sub_le (1 : ℂ) ((w⁻¹)^k)
  rw [norm_one] at hu0
  have hp : 0 < ‖(1:ℂ)-(w⁻¹)^k‖ := by linarith
  obtain ⟨elm, eub⟩ := abs_le.mp he
  rw [fac,if_neg hk.ne']
  interval_cases e
  · rw [zpow_neg_one,norm_inv,inv_eq_one_div,le_div_iff₀ hp]
    nlinarith [mul_nonneg (sub_nonneg.mpr (le_of_lt hv1))
      (show 0 ≤ 1+(3/4 : ℝ)^k-‖(1:ℂ)-(w⁻¹)^k‖ by linarith), sq_nonneg ((3/4 : ℝ)^k)]
  · simp; positivity
  · simpa using (show 1-(3/4 : ℝ)^k ≤ ‖(1:ℂ)-(w⁻¹)^k‖ by linarith)

theorem cyclotomic_lower {w : ℂ} (hw : (4/3 : ℝ) ≤ ‖w‖) {d : ℕ} (hd : 0 < d) :
    ‖w‖^d.totient * (1/4 : ℝ)^7 ≤ ‖(cyclotomic d ℂ).eval w‖ := by
  let f (d : ℕ) := (cyclotomic d ℂ).eval w / w^d.totient
  let g (k : ℕ) := 1-(w⁻¹)^k
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; norm_num at hw
  have hg (k : ℕ) (hk : 0 < k) : g k ≠ 0 := by
    have h : (1:ℝ) < ‖w^k‖ := by rw [norm_pow]; exact one_lt_pow₀ (by linarith) hk.ne'
    intro z
    have h1 : (w^k)⁻¹ = 1 := by simpa [g,inv_pow] using (sub_eq_zero.mp z).symm
    have : w^k = 1 := inv_eq_one.mp h1
    simp [this] at h
  have hmul (n : ℕ) (hn : 0 < n) : ∏ k ∈ n.divisors, f k = g n := by
    unfold f g
    rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum, Nat.sum_totient]
    have eval_prod := congrArg (Polynomial.eval w) (prod_cyclotomic_eq_X_pow_sub_one hn ℂ)
    simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_one] at eval_prod
    rw [eval_prod,inv_pow]
    field_simp
  have hf (n : ℕ) (hn : 0 < n) : f n ≠ 0 := by
    intro h
    apply hg n hn
    rw [← hmul n hn]
    exact Finset.prod_eq_zero (Nat.mem_divisors.mpr ⟨dvd_refl _, hn.ne'⟩) h
  have mob := (prod_eq_iff_prod_pow_moebius_eq_of_nonzero hf hg).mp hmul d hd
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b ^ μ a)] at mob
  have hbound : (1/4 : ℝ)^7 ≤ ‖f d‖ := by
    rw [← mob, norm_prod]
    apply (prod_fac _).trans
    exact prod_le_prod (fun k hk => by
      have h := Nat.pos_of_mem_divisors hk
      simp only [fac,if_neg h.ne']
      exact sub_nonneg.mpr (pow_le_one₀ (by norm_num) (by norm_num)))
      (fun k hk => normalized_factor hw (Nat.pos_of_mem_divisors hk) _ abs_moebius_le_one)
  dsimp only [f] at hbound
  rw [norm_div,norm_pow,le_div_iff₀ (pow_pos (by linarith) _)] at hbound
  simpa [mul_comm] using hbound

theorem cyclotomic_norm_gt_one {w : ℂ} (hw : (4/3 : ℝ) ≤ ‖w‖) {d : ℕ}
    (hd : 0 < d) (hφ : 40 ≤ d.totient) : 1 < ‖(cyclotomic d ℂ).eval w‖ := by
  have hbase : (4/3 : ℝ)^40 ≤ ‖w‖^d.totient := calc
    (4/3 : ℝ)^40 ≤ (4/3 : ℝ)^d.totient := pow_le_pow_right₀ (by norm_num) hφ
    _ ≤ ‖w‖^d.totient := pow_le_pow_left₀ (by norm_num) hw _
  exact lt_of_lt_of_le (by norm_num : (1 : ℝ) < (4/3 : ℝ)^40 * (1/4 : ℝ)^7)
    ((mul_le_mul_of_nonneg_right hbase (by norm_num)).trans (cyclotomic_lower hw hd))

end GaussianMagnitude

namespace GaussianMagnitude
open Polynomial

theorem gaussian_cyclotomic_nonunit (x : GaussianInt) (hx : 2 ≤ x.norm.natAbs) {d : ℕ}
    (hd : 0 < d) (hφ : 40 ≤ d.totient) :
    1 < ((cyclotomic d GaussianInt).eval x).norm.natAbs := by
  have cast (v : GaussianInt) : (v.norm.natAbs : ℝ) = ‖(v : ℂ)‖^2 := by
    rw [GaussianInt.natCast_natAbs_norm,GaussianInt.intCast_real_norm,Complex.sq_norm]
  have hs : (2 : ℝ) ≤ (x.norm.natAbs : ℝ) := by exact_mod_cast hx
  rw [cast] at hs
  have wx : (4/3 : ℝ) ≤ ‖(x : ℂ)‖ := by nlinarith [norm_nonneg (x : ℂ)]
  have hg := cyclotomic_norm_gt_one wx hd hφ
  have ev := eval_map_apply (p := cyclotomic d GaussianInt) GaussianInt.toComplex x
  rw [map_cyclotomic] at ev
  change (cyclotomic d ℂ).eval (x : ℂ) = (((cyclotomic d GaussianInt).eval x : GaussianInt) : ℂ) at ev
  rw [ev] at hg
  exact_mod_cast (show (1:ℝ) < (((cyclotomic d GaussianInt).eval x).norm.natAbs : ℝ) by
    rw [cast]; nlinarith [sq_nonneg (‖(((cyclotomic d GaussianInt).eval x : GaussianInt) : ℂ)‖-1)])

end GaussianMagnitude

/- Distinct Aurifeuillean factors in the binary component. -/
namespace OMA.GaussianSeed
open Polynomial
private def z : GaussianInt := ⟨1,1⟩
private noncomputable def weight (x : GaussianInt) (d : ℕ) : ℕ :=
  ((cyclotomic d GaussianInt).eval x).norm.natAbs
private def absNorm : GaussianInt →* ℕ := Int.natAbsHom.toMonoidHom.comp Zsqrtd.normMonoidHom

lemma eval_product {m : ℕ} (hm : 0 < m) (x : GaussianInt) :
    ∏ d ∈ m.divisors, weight x d = absNorm (x^m-1) := by
  have h := congrArg (evalRingHom x) (prod_cyclotomic_eq_X_pow_sub_one hm GaussianInt)
  simp only [map_prod,map_sub,map_pow,map_one] at h
  change (∏ d ∈ m.divisors, (cyclotomic d GaussianInt).eval x) = ((eval x X)^m-1) at h
  rw [eval_X] at h
  change ∏ d ∈ m.divisors, absNorm ((cyclotomic d GaussianInt).eval x) = _
  rw [← map_prod, h]

lemma norm_imag (w : GaussianInt) (hw : star w = -w) :
    (1-w).norm = 1+w.norm := by
  apply (Int.cast_inj (α := GaussianInt)).mp
  rw [Int.cast_add,Int.cast_one,Zsqrtd.norm_eq_mul_conj,Zsqrtd.norm_eq_mul_conj,
    star_sub,star_one,hw]
  ring

theorem splitting {m : ℕ} (ho : Odd m) :
    ∏ d ∈ m.divisors, (weight z d * weight (-z) d) = 4^m+1 := by
  have hm : 0 < m := by obtain ⟨t,ht⟩ := ho; omega
  rw [Finset.prod_mul_distrib,eval_product hm,eval_product hm,←map_mul,ho.neg_pow]
  have identity : (z^m-1)*(-z^m-1) = 1-(z^2)^m := by rw [←pow_mul, Nat.mul_comm 2 m,pow_mul]; ring
  rw [identity]
  have hi : star ((z^2)^m) = -((z^2)^m) := by
    rw [star_pow,show star (z^2) = -(z^2) by decide,ho.neg_pow]
  change (1-(z^2)^m).norm.natAbs = _
  rw [norm_imag _ hi]
  have hn : ((z^2)^m).norm = (4:ℤ)^m := by
    change Zsqrtd.normMonoidHom _ = _
    rw [map_pow,show Zsqrtd.normMonoidHom (z^2) = 4 by decide]
  rw [hn]
  exact_mod_cast (show (1:ℕ)+4^m=4^m+1 by omega)

theorem first_factors : weight z 1=1 ∧ weight (-z) 1=5 ∧
    weight z 3=13 ∧ weight (-z) 3=1 := by
  norm_num [weight,cyclotomic_three,cyclotomic_one,z,Zsqrtd.norm_def]; decide

end OMA.GaussianSeed

namespace OMA.CountPieces
theorem count {ι : Type*} [DecidableEq ι] (s : Finset ι) (w : ι → ℕ)
    (sq : Squarefree (∏ i ∈ s, w i)) :
    (s.filter (fun i => 1 < w i)).card ≤ (∏ i ∈ s, w i).primeFactors.card := by
  classical
  let f (i : ι) := (w i).minFac
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    obtain ⟨his,hw⟩ := Finset.mem_filter.mp hi
    exact Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega),
      (Nat.minFac_dvd _).trans (Finset.dvd_prod_of_mem w his),sq.ne_zero⟩
  · intro i hi j hj eq
    by_contra h
    obtain ⟨his, hwi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hjs, hwj⟩ := Finset.mem_filter.mp hj
    have sub : ({i,j}:Finset ι) ⊆ s := Finset.insert_subset his (Finset.singleton_subset_iff.mpr hjs)
    have prod := Finset.prod_dvd_prod_of_subset _ _ w sub
    rw [Finset.prod_pair h] at prod
    have prim : (f i).Prime := Nat.minFac_prime (by omega)
    have cd : f i ∣ w j := eq ▸ Nat.minFac_dvd _
    exact (Nat.squarefree_iff_prime_squarefree.mp sq (f i) prim)
      ((Nat.mul_dvd_mul (Nat.minFac_dvd _) cd).trans prod)

end OMA.CountPieces

namespace OMA.GaussianSeed

theorem count_at_divisors {D : ℕ} (ho : Odd D) (square : Squarefree (4^D+1))
    (large : ∀ d ∈ D.divisors, d ≠ 1 → d ≠ 3 → 1 < weight z d ∧ 1 < weight (-z) d) :
    2*D.divisors.card ≤ (4^D+1).primeFactors.card+2 := by
  classical
  let idx := D.divisors ×ˢ ({true,false}:Finset Bool)
  let f (t : ℕ × Bool) := if t.2 then weight z t.1 else weight (-z) t.1
  have fact : ∏ t ∈ idx, f t = 4^D+1 := by
    unfold idx
    rw [Finset.prod_product]
    simpa [f] using splitting ho
  have size : idx.card = 2*D.divisors.card := by simp [idx, Nat.mul_comm]
  let good := idx.filter (fun t => 1 < f t)
  have maj : good.card ≤ (4^D+1).primeFactors.card := by
    have h := OMA.CountPieces.count idx f (fact ▸ square)
    simpa only [fact] using h
  have sub : idx ⊆ insert (1,true) (insert (3,false) good) := by
    rintro ⟨d,b⟩ hi
    have hd := (Finset.mem_product.mp hi).1
    have one := first_factors
    by_cases h1 : d=1
    · subst d
      cases b <;> simp_all [good,f]
    by_cases h3 : d=3
    · subst d
      cases b <;> simp_all [good,f]
    have ⟨l,r⟩ := large d hd h1 h3
    cases b <;> simp_all [good,f]
  have hle := Finset.card_le_card sub
  have h1 := Finset.card_insert_le (1,true) (insert (3,false) good)
  have h2 := Finset.card_insert_le (3,false) good
  omega

end OMA.GaussianSeed

/- Arithmetic facts for counting distinct prime factors in the Gaussian norm decomposition. -/
namespace OMA.SeedSetup

theorem seed_squarefree_dvd {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2 ∣ n ↔ p=17)
    (hu : Odd u) (ha : padicValNat 2 n = 6*u) :
    Squarefree (2^(6*u)+1 : ℕ) ∧ 2^(6*u)+1 ∣ n := by
  have v2 : n.factorization 2 = 6*u := by
    rwa [Nat.factorization_def n Nat.prime_two]
  have pos : 0 < 6*u := by obtain ⟨k,hk⟩ := hu; omega
  have two : 2 ∣ n := Nat.dvd_of_factorization_pos (v2 ▸ pos.ne')
  have powEven : 2 ∣ 2^(6*u) := dvd_pow_self _ pos.ne'
  have oddSeed : ¬2 ∣ 2^(6*u)+1 := by clear * - powEven; omega
  have seedDvd : 2^(6*u)+1 ∣ n := by
    apply (Nat.prime_two.coprime_iff_not_dvd.mpr oddSeed).symm.dvd_of_dvd_mul_left
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    have := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p)
      (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two,hn.2.ne'⟩)
    simpa only [v2, Nat.add_comm 1] using this
  have no17 : ¬17 ∣ 2^(6*u)+1 := by
    intro h
    have hz := (ZMod.natCast_eq_zero_iff _ 17).mpr h
    push_cast at hz
    have eq : (2 : ZMod 17)^(6*u) = -1 := by linear_combination hz
    have bad : ((2 : ZMod 17)^(6*u))^2 = -1 := calc
      _ = ((2 : ZMod 17)^12)^u := by rw [← pow_mul, ← pow_mul]; congr 1 <;> ring
      _ = -1 := by rw [show (2 : ZMod 17)^12 = -1 by decide, hu.neg_one_pow]
    rw [eq] at bad
    exact (by decide : ¬((-1 : ZMod 17)^2 = -1)) bad
  refine ⟨Nat.squarefree_iff_prime_squarefree.mpr ?_,seedDvd⟩
  intro p hp sq
  have pd : p ∣ 2^(6*u)+1 := (dvd_mul_right p p).trans sq
  have p2 : p ≠ 2 := by rintro rfl; exact oddSeed pd
  have p17 := (rep p).mp ⟨hp,p2,by simpa only [pow_two] using sq.trans seedDvd⟩
  exact no17 (p17 ▸ pd)

theorem rough_divisors {u : ℕ} (hu : 1 < u)
    (rough : ∀ r : ℕ, r.Prime → r ∣ u → 283 ≤ r) :
    Nat.Coprime 3 u ∧ (3*u).divisors.card = 2*u.divisors.card ∧
      ∀ d : ℕ, d ∣ 3*u → d ≠ 1 → d ≠ 3 → 282 ≤ d.totient := by
  have cop : Nat.Coprime 3 u := (show (3 : ℕ).Prime by decide).coprime_iff_not_dvd.mpr
    (fun h => (by decide : ¬283 ≤ (3 : ℕ)) (rough 3 (by decide) h))
  refine ⟨cop,?_,?_⟩
  · rw [cop.card_divisors_mul, show (3 : ℕ).divisors.card=2 by decide]
  · intro d hd d1 d3
    have dc : ¬ d.Coprime u := by
      intro dc
      exact ((Nat.dvd_prime (by decide : (3:ℕ).Prime)).mp (dc.dvd_mul_right.mp hd)).elim d1 d3
    obtain ⟨r,rp,rd,ru⟩ := Nat.Prime.not_coprime_iff_dvd.mp dc
    have dpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
    have tot := Nat.le_of_dvd (Nat.totient_pos.mpr dpos) (Nat.totient_dvd_of_dvd rd)
    rw [Nat.totient_prime rp] at tot
    have bound := rough r rp ru
    omega

end OMA.SeedSetup

/- The Gaussian factor count on the branch with unique repeated odd prime 17. -/
namespace OMA.GaussianSeed

theorem root_bound {n u : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) (hu : 1<u)
    (eq : padicValNat 2 n=6*u)
    (rough : ∀r : ℕ, r.Prime → r∣u → 283≤r ∧ (r%8=1 ∨ r%8=3)) :
    4*u.divisors.card ≤ (2^(6*u)+1).primeFactors.card+2 := by
  have odd : Odd u := by
    rcases Nat.even_or_odd u with ev|od
    · have h := (rough 2 Nat.prime_two (even_iff_two_dvd.mp ev)).1
      omega
    · exact od
  have H := OMA.SeedSetup.rough_divisors hu (fun r hp hd => (rough r hp hd).1)
  have bin := (OMA.SeedSetup.seed_squarefree_dvd hn rep odd eq).1
  have pw : (4:ℕ)^(3*u) = 2^(6*u) := by
    rw [show (4:ℕ)=2^2 by decide,←pow_mul]
    congr 1
    omega
  have large {d : ℕ} (hd : d∈(3*u).divisors) (h1 : d≠1) (h3 : d≠3) :
      1<weight z d ∧ 1<weight (-z) d := by
    have phi := H.2.2 d (Nat.dvd_of_mem_divisors hd) h1 h3
    have pos := Nat.pos_of_mem_divisors hd
    exact ⟨GaussianMagnitude.gaussian_cyclotomic_nonunit z (by decide) pos (by omega),
      GaussianMagnitude.gaussian_cyclotomic_nonunit (-z) (by decide) pos (by omega)⟩
  have count := count_at_divisors ((by decide : Odd 3).mul odd) (by rwa [pw]) (fun _ => large)
  rw [H.2.1,pw] at count
  omega

end OMA.GaussianSeed

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R2

/-- A prime exponent parameter gives at least six distinct binary-seed primes. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ([3,5,7,13,67,2311,4621] : List ℕ), c∣n) → (¬127∣n) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → ¬13∣p+1) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → p∉([3,5,7,13,67,2311,4621] : List ℕ) → 24937≤p) →
    (∀ q ∈ ([67,2311] : List ℕ), ∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ q∣p+1) →
    (∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ 4621∣p+1 ∧ 314227≤p) →
    ∀ u : ℕ, 1<u → padicValNat 2 n=6*u →
      (∀ r : ℕ, r.Prime → r∣u → 283≤r ∧ (r%8=1 ∨ r%8=3)) →
      u.Prime → 6 ≤ (2^(6*u)+1).primeFactors.card → padicValNat 2 n≤A

/-- A composite exponent parameter supplies two factors at each nonexceptional divisor. -/
def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=17) →
    256 ∣ n.factorization 17 → padicValNat 2 n % 4 = 2 →
    (∀ c ∈ ([3,5,7,13,67,2311,4621] : List ℕ), c∣n) → (¬127∣n) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → ¬13∣p+1) →
    (∀ p : ℕ, p.Prime → p≠2 → p≠17 → p∣n → p∉([3,5,7,13,67,2311,4621] : List ℕ) → 24937≤p) →
    (∀ q ∈ ([67,2311] : List ℕ), ∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ q∣p+1) →
    (∃! p : ℕ, p.Prime ∧ p≠2 ∧ p≠17 ∧ p∣n ∧ 4621∣p+1 ∧ 314227≤p) →
    ∀ u : ℕ, 1<u → padicValNat 2 n=6*u →
      (∀ r : ℕ, r.Prime → r∣u → 283≤r ∧ (r%8=1 ∨ r%8=3)) →
      ¬u.Prime → 4*u.divisors.card ≤ (2^(6*u)+1).primeFactors.card+2 → padicValNat 2 n≤A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1.H2 := by
  rintro ⟨A, prime_case⟩ ⟨B, composite_case⟩
  refine ⟨max A B, ?_⟩
  intro n hn rep exponent congruence core missing supplier13 gap suppliers supplier4621 u hu eq rough
  have roots := OMA.GaussianSeed.root_bound hn rep hu eq rough
  by_cases prime : u.Prime
  · have count : u.divisors.card = 2 := by simp [prime.divisors, prime.ne_one.symm]
    rw [count] at roots
    have six : 6 ≤ (2^(6*u)+1).primeFactors.card := by omega
    exact (prime_case n hn rep exponent congruence core missing supplier13 gap suppliers
      supplier4621 u hu eq rough prime six).trans (le_max_left _ _)
  · exact (composite_case n hn rep exponent congruence core missing supplier13 gap suppliers
      supplier4621 u hu eq rough prime roots).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R2_H1_R1_H2_R1_H1_R1_H2_R2
