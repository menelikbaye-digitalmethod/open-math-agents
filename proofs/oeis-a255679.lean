import OMAStatements.S_oeis_a255679
import Mathlib

/- A missing triple would force many primes to have a nearby prime.
The weighted density of those primes is small by Dirichlet equidistribution
in the reduced classes of a product of sufficiently many primes. -/

namespace A255679Finite

def Attained (n v : ℕ) : Prop := ∃ i, 0 < i ∧ Nat.primeCounting (i * n) = v

/-- An omitted count can only occur between primes whose difference is less than n. -/
theorem omitted_plateau_short {n p q r : ℕ} (hn : 0 < n) (hp : 0 < p)
    (hom : ¬ Attained n r)
    (hplateau : ∀ z, p ≤ z → z < q → Nat.primeCounting z = r) : q < p+n := by
  by_contra! h
  let k := (p-1)/n + 1
  have hm := Nat.mod_add_div (p-1) n
  have hr := Nat.mod_lt (p-1) hn
  have hk : k*n = n*((p-1)/n)+n := by dsimp [k]; ring
  apply hom
  refine ⟨k,Nat.succ_pos _,hplateau _ ?_ ?_⟩ <;> omega

end A255679Finite

namespace A255679Dirichlet
open Complex LSeries DirichletCharacter ArithmeticFunction.vonMangoldt

/-- A two-sided bounded error for each invertible class. Uses the regular part of the
Dirichlet L-series computed in Mathlib.NumberTheory.LSeries.PrimesInAP. -/
theorem uniform_error {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      |(∑' n, residueClass a n / (n : ℝ) ^ x) - (q.totient : ℝ)⁻¹ / (x - 1)| ≤ C := by
  let g (x : ℝ) := (LFunctionResidueClassAux a x).re
  have hg : ContinuousOn g (Set.Icc 1 2) := by
    apply continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ => trivial) |>.comp continuous_ofReal.continuousOn
    intro x hx
    exact hx.1
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hg.abs
  refine ⟨C,fun x hx => ?_⟩
  have hx' : 1 < x := hx.1
  have key : (∑' n, residueClass a n / (n : ℝ) ^ x) =
      g x + (q.totient : ℝ)⁻¹ / (x - 1) := by
    apply ofReal_injective
    simp only [g, ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx',
      eqOn_LFunctionResidueClassAux ha (Set.mem_ofPred.mpr (ofReal_re x ▸ hx')), sub_add_cancel,
      LSeries, term]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · simp [hn]
    · rfl
  rw [key, add_sub_cancel_right]
  exact hC (Set.mem_image_of_mem (fun u => |g u|) (Set.mem_Icc_of_Ioc hx))
theorem prime_uniform_error {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃ C : ℝ, ∀ x ∈ Set.Ioc (1 : ℝ) 2,
      |(∑' n : ℕ, (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x) -
        (q.totient : ℝ)⁻¹ / (x - 1)| ≤ C := by
  obtain ⟨C,hC⟩ := uniform_error ha
  let E (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n : ℝ)
  have hE : Summable E := summable_residueClass_non_primes_div a
  refine ⟨C + ∑' n, E n, fun x hx => ?_⟩
  let F (n : ℕ) := residueClass a n / (n : ℝ) ^ x
  let P (n : ℕ) := (if n.Prime then residueClass a n else 0) / (n : ℝ) ^ x
  let R (n : ℕ) := (if n.Prime then 0 else residueClass a n) / (n : ℝ) ^ x
  have hF : Summable F := summable_real_of_abscissaOfAbsConv_lt <|
    (abscissaOfAbsConv_residueClass_le_one a).trans_lt <| mod_cast hx.1
  have hp (n : ℕ) : 0 ≤ P n := by dsimp [P]; positivity [residueClass_nonneg a n]
  have hr (n : ℕ) : 0 ≤ R n := by dsimp [R]; positivity [residueClass_nonneg a n]
  have hs (n : ℕ) : P n + R n = F n := by
    by_cases h : n.Prime <;> simp [P,R,F,h]
  have hP := hF.of_nonneg_of_le hp (fun n => by linarith [hr n, hs n])
  have hR := hF.of_nonneg_of_le hr (fun n => by linarith [hp n, hs n])
  have hsum : (∑' n, P n) + (∑' n, R n) = ∑' n, F n := by
    rw [← hP.tsum_add hR]; exact tsum_congr hs
  have hRE (n : ℕ) : R n ≤ E n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [R,E]
    apply div_le_div_of_nonneg_left (by positivity [residueClass_nonneg a n]) (by exact_mod_cast hn)
    conv_lhs => rw [← Real.rpow_one n]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) hx.1.le
  have hb := hR.tsum_le_tsum hRE hE
  have hc := abs_le.mp (hC x hx)
  have hz : 0 ≤ ∑' n, R n := tsum_nonneg hr
  change |(∑' n, P n) - _| ≤ _
  change -C ≤ (∑' n, F n) - _ ∧ (∑' n, F n) - _ ≤ C at hc
  apply abs_le.mpr
  constructor <;> linarith
end A255679Dirichlet

namespace A255679Product

open scoped BigOperators

private theorem exists_prime_sum (n : ℕ) (M : ℝ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n + 1 < p) ∧ M < ∑ p ∈ P, (1 : ℝ) / p := by
  classical
  let f (k : ℕ) : ℝ := if k.Prime then 1 / k else 0
  have hf : ¬ Summable f := by
    have heq : f = {p : ℕ | p.Prime}.indicator (fun k : ℕ => (1 : ℝ) / k) := by
      funext p
      simp [f, Set.indicator_apply]
    rw [heq]
    exact not_summable_one_div_on_primes
  have ht : ¬ Summable (fun k : ℕ => f (k + (n + 2))) :=
    fun h => hf ((summable_nat_add_iff (n + 2)).mp h)
  have hlarge : ∃ s : Finset ℕ, M < ∑ k ∈ s, f (k + (n + 2)) := by
    by_contra! h
    apply ht
    apply summable_of_sum_le _ h
    intro k
    dsimp [f]
    split <;> positivity
  obtain ⟨s, hs⟩ := hlarge
  let S := s.image (fun k => k + (n + 2))
  refine ⟨S.filter Nat.Prime, ?_, ?_⟩
  · intro p hp
    obtain ⟨hm, hpr⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hm
    exact ⟨hpr, by omega⟩
  · rw [Finset.sum_filter]
    change M < ∑ p ∈ S, f p
    dsimp [S]
    rw [Finset.sum_image (by intro a ha b hb h; exact Nat.add_right_cancel h)]
    exact hs

private theorem sum_le_product (s : Finset ℕ) :
    1 + ∑ p ∈ s, (1 : ℝ) / p ≤ ∏ p ∈ s, (1 + (1 : ℝ) / p) := by
  induction s using Finset.induction with
  | empty => simp
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, Finset.prod_insert hp]
    have hsum : 0 ≤ ∑ q ∈ s, (1 : ℝ) / q := Finset.sum_nonneg fun _ _ => by positivity
    have hrec : 0 ≤ (1 : ℝ) / p := by positivity
    calc
      _ ≤ (1 + (1 : ℝ) / p) * (1 + ∑ q ∈ s, (1 : ℝ) / q) := by nlinarith [mul_nonneg hrec hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

theorem choose_primes (n : ℕ) (hn : 0 < n) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ n + 1 < p) ∧
      100 * n * (∏ p ∈ P, (p - 2)) < ∏ p ∈ P, (p - 1) := by
  obtain ⟨P, hP, hsum⟩ := exists_prime_sum n (100 * n)
  refine ⟨P, hP, ?_⟩
  have hfac (p : ℕ) (hp : p ∈ P) :
      1 + (1 : ℝ) / p ≤ ((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ) := by
    have h := (hP p hp).2
    have hp2 : 2 < p := by omega
    have hp' : (2 : ℝ) < p := by exact_mod_cast hp2
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast
    rw [le_div_iff₀ (by linarith)]
    field_simp
    nlinarith
  have hr : (100 * n : ℝ) < ∏ p ∈ P, ((p - 1 : ℕ) : ℝ) / ((p - 2 : ℕ) : ℝ) := calc
    _ < 1 + ∑ p ∈ P, (1 : ℝ) / p := by linarith
    _ ≤ _ := sum_le_product P
    _ ≤ _ := Finset.prod_le_prod (fun _ _ => by positivity) hfac
  rw [Finset.prod_div_distrib] at hr
  have hpos : 0 < ∏ p ∈ P, ((p - 2 : ℕ) : ℝ) := by
    apply Finset.prod_pos
    intro p hp
    have h := (hP p hp).2
    exact_mod_cast (show 0 < p - 2 by omega)
  exact_mod_cast (lt_div_iff₀ hpos).mp hr

end A255679Product

namespace A255679CRT

open scoped BigOperators

private theorem totient_prime_product (P : Finset ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q) :
    (∏ q ∈ P, q).totient = ∏ q ∈ P, (q - 1) := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert q P hq ih =>
    have hq' := hp q (Finset.mem_insert_self _ _)
    have hp' : ∀ r ∈ P, Nat.Prime r := fun r hr => hp r (Finset.mem_insert_of_mem hr)
    have hcop : Nat.Coprime q (∏ r ∈ P, r) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro r hr
      exact (Nat.coprime_primes hq' (hp' r hr)).mpr (fun e => hq (e ▸ hr))
    rw [Finset.prod_insert hq, Finset.prod_insert hq, Nat.totient_mul hcop,
      Nat.totient_prime hq', ih hp']

theorem sparse_of_product {n : ℕ} (P : Finset ℕ)
    (hp : ∀ q ∈ P, Nat.Prime q ∧ n + 1 < q)
    (hs : n * 100 * (∏ q ∈ P, (q - 2)) < ∏ q ∈ P, (q - 1)) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ good : Finset (ZMod Q)ˣ,
      100 * good.card < Q.totient ∧
      ∀ p h : ℕ, Nat.Prime p → Q < p → 0 < h → h ≤ n → Nat.Prime (p+h) →
        ∃ a ∈ good, (a : ZMod Q) = (p : ZMod Q) := by
  classical
  let Q := ∏ q : P, (q : ℕ)
  have hQ : 0 < Q := Finset.prod_pos fun q _ => (hp q q.property).1.pos
  have : NeZero Q := ⟨hQ.ne'⟩
  have (q : P) : NeZero (q : ℕ) := ⟨(hp q q.property).1.ne_zero⟩
  have pairwise : Pairwise (fun q r : P => Nat.Coprime (q : ℕ) (r : ℕ)) :=
    fun {q r} h => (Nat.coprime_primes (hp q q.property).1 (hp r r.property).1).mpr
      (fun e => h (Subtype.ext e))
  let crt := ZMod.prodEquivPi (fun q : P => (q : ℕ)) pairwise
  let allowed (h : ℕ) (q : P) : Finset (ZMod (q : ℕ)) :=
    (Finset.univ.erase 0).erase (-(h : ZMod (q : ℕ)))
  let choices (h : ℕ) := Fintype.piFinset (allowed h)
  let residues (h : ℕ) : Finset (ZMod Q)ˣ :=
    Finset.univ.filter (fun a => crt (a : ZMod Q) ∈ choices h)
  let good := (Finset.Icc 1 n).biUnion residues
  refine ⟨Q, hQ, good, ?_, ?_⟩
  · have cap {h : ℕ} (hh : h ∈ Finset.Icc 1 n) :
        (residues h).card ≤ ∏ q ∈ P, (q - 2) := by
      have hinj : Function.Injective (fun a : (ZMod Q)ˣ => crt (a : ZMod Q)) :=
        fun _ _ e => Units.ext (crt.injective e)
      have hc : (residues h).card ≤ (choices h).card :=
        Finset.card_le_card_of_injOn _ (fun _ ha => (Finset.mem_filter.mp ha).2) hinj.injOn
      have hal (q : P) : (allowed h q).card = (q : ℕ)-2 := by
        obtain ⟨hh₁, hh₂⟩ := Finset.mem_Icc.mp hh
        have hlt := (hp q q.property).2
        have hz : (h : ZMod (q : ℕ)) ≠ 0 :=
          fun e => (by omega : ¬ (q : ℕ) ≤ h)
            (Nat.le_of_dvd hh₁ ((ZMod.natCast_eq_zero_iff _ _).mp e))
        have hm : -(h : ZMod (q : ℕ)) ∈ Finset.univ.erase 0 := by simp [hz]
        simp [allowed, Finset.card_erase_of_mem hm, Finset.card_erase_of_mem,
          ZMod.card, Nat.sub_sub]
      rw [show (∏ q ∈ P, (q - 2)) = ∏ q : P, ((q : ℕ) - 2) from
        (Finset.prod_coe_sort (s := P) (f := fun q : ℕ => q - 2)).symm]
      simpa only [choices, Fintype.card_piFinset, hal] using hc
    have hgood : good.card ≤ n * (∏ q ∈ P, (q - 2)) := calc
      good.card ≤ ∑ h ∈ Finset.Icc 1 n, (residues h).card := Finset.card_biUnion_le
      _ ≤ ∑ _h ∈ Finset.Icc 1 n, (∏ q ∈ P, (q - 2)) := Finset.sum_le_sum fun _ hh => cap hh
      _ = _ := by simp
    have ht : Q.totient = ∏ q ∈ P, (q - 1) := by
      rw [show Q = ∏ q ∈ P, q from
        Finset.prod_coe_sort (s := P) (f := id)]
      exact totient_prime_product P fun q hq => (hp q hq).1
    rw [ht]
    exact (Nat.mul_le_mul_left 100 hgood).trans_lt (by simpa [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hs)
  · intro p h pp hpQ hh hn pph
    have hcop : Nat.Coprime p Q := pp.coprime_iff_not_dvd.mpr
      (fun hd => hpQ.not_ge (Nat.le_of_dvd hQ hd))
    let a := ZMod.unitOfCoprime p hcop
    have ha : (a : ZMod Q) = (p : ZMod Q) := ZMod.coe_unitOfCoprime _ _
    refine ⟨a, Finset.mem_biUnion.mpr ⟨h, Finset.mem_Icc.mpr ⟨hh,hn⟩, ?_⟩, ha⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr ?_⟩
    intro q
    have hdiv : (q : ℕ) ∣ Q := Finset.dvd_prod_of_mem _ (Finset.mem_univ q)
    have hqle := Nat.le_of_dvd hQ hdiv
    have nhit (k : ℕ) (hk : Nat.Prime k) (hk' : (q : ℕ) < k) :
        (k : ZMod (q : ℕ)) ≠ 0 := by
      intro e
      have hor := hk.eq_one_or_self_of_dvd _ ((ZMod.natCast_eq_zero_iff _ _).mp e)
      have h2 := (hp q q.property).1.two_le
      omega
    have h₀ := nhit p pp (by omega)
    have h₁ := nhit (p+h) pph (by omega)
    have hne : (p : ZMod (q : ℕ)) ≠ -(h : ZMod (q : ℕ)) := by
      intro e
      apply h₁
      rw [Nat.cast_add, e, neg_add_cancel]
    have hcrt : crt (a : ZMod Q) q = (p : ZMod (q : ℕ)) := by
      rw [ha, map_natCast]
      rfl
    apply Finset.mem_erase.mpr
    refine ⟨fun e => hne (hcrt.symm.trans e), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩⟩
    exact fun e => h₀ (hcrt.symm.trans e)

end A255679CRT

namespace A255679Gap
open A255679Finite
noncomputable section

def SmallGap (n p : ℕ) : Prop :=
  p.Prime ∧ ∃ h, 0 < h ∧ h ≤ n ∧ (p+h).Prime

def HasTriple (n : ℕ) : Prop :=
  ∃ i j k : ℕ, 0 < i ∧ i < j ∧ j < k ∧
    Nat.primeCounting (k*n)^2 = Nat.primeCounting (i*n)^2 + Nat.primeCounting (j*n)^2

def p (r : ℕ) := Nat.nth Nat.Prime (r-1)

theorem rank {r : ℕ} (hr : 0 < r) : (p r).primeCounting = r := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  simp only [p,Nat.add_one_sub_one,Nat.primeCounting_eq_primeCounting'_succ]
  have h := Nat.count_succ_eq_succ_count (p := Nat.Prime) (Nat.prime_nth_prime i)
  change (Nat.nth Nat.Prime i + 1).primeCounting' = (Nat.nth Nat.Prime i).primeCounting' + 1 at h
  simpa using h

theorem short_gap {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (hm : ¬ Attained n r) :
    SmallGap n (p r) := by
  have hbound := Nat.add_two_le_nth_prime (r-1)
  have hpq : p r < p (r+1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (by dsimp [p]; omega)
  have hplateau (z : ℕ) (hz : p r ≤ z) (hz' : z < p (r+1)) : z.primeCounting = r := by
    have h₁ := Nat.monotone_primeCounting hz
    rw [rank hr] at h₁
    have h₂ := Nat.monotone_primeCounting' (show z+1 ≤ p (r+1) by omega)
    change z.primeCounting ≤ (Nat.nth Nat.Prime r).primeCounting' at h₂
    simpa only [Nat.primeCounting'_nth_eq] using le_antisymm h₂ (by simpa using h₁)
  have h := omitted_plateau_short hn (p:=p r) (q:=p (r+1))
    (by dsimp [p]; omega) hm hplateau
  refine ⟨Nat.prime_nth_prime _,p (r+1)-p r,by omega,by omega,?_⟩
  rw [Nat.add_sub_of_le hpq.le]
  exact Nat.prime_nth_prime _

theorem missing_one {n t : ℕ} (ht : 0 < t) (h : ¬ HasTriple n) :
    ¬ Attained n (3*t) ∨ ¬ Attained n (4*t) ∨ ¬ Attained n (5*t) := by
  by_contra! H
  obtain ⟨⟨i,hi,h3⟩,⟨j,_,h4⟩,⟨k,_,h5⟩⟩ := H
  apply h
  refine ⟨i,j,k,hi,?_,?_,by rw [h3,h4,h5]; ring⟩
  · by_contra! hji
    have H := Nat.monotone_primeCounting (Nat.mul_le_mul_right n hji)
    omega
  · by_contra! hkj
    have H := Nat.monotone_primeCounting (Nat.mul_le_mul_right n hkj)
    omega

def weight (s : ℝ) (r : ℕ) : ℝ := Real.log r / (r : ℝ)^s

theorem antitone_weight {s : ℝ} (hs : 1 ≤ s) {a b : ℕ} (ha : 3 ≤ a) (hab : a ≤ b) :
    weight s b ≤ weight s a := by
  have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
  have hab' : (a:ℝ) ≤ b := by exact_mod_cast hab
  have hb0 : (0:ℝ) < b := by linarith
  have ha0 : (0:ℝ) < a := by linarith
  have hla : 1 ≤ Real.log a :=
    (Real.le_log_iff_exp_le ha0).mpr <| Real.exp_one_lt_three.le.trans ha'
  have hl := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hl
  have hmul := (le_div_iff₀ ha0).mp (show Real.log b - Real.log a + 1 ≤ b/a by linarith)
  have hlog : Real.log b / b ≤ Real.log a / a := by
    rw [div_le_div_iff₀ hb0 ha0]
    nlinarith [mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr hla)]
  have hpow : (b:ℝ)^(1-s) ≤ (a:ℝ)^(1-s) :=
    Real.rpow_le_rpow_of_nonpos ha0 hab' (by linarith)
  have heq {i : ℕ} (hi : (0 : ℝ) < i) :
      weight s i = (Real.log i / i) * (i:ℝ)^(1-s) := by
    rw [weight,Real.rpow_sub hi,Real.rpow_one]
    field_simp
  rw [heq hb0,heq ha0]
  exact mul_le_mul hlog hpow (Real.rpow_nonneg (by positivity) _)
    (div_nonneg (by linarith) ha0.le)
end
end A255679Gap

namespace A255679Lower
open A255679Gap ArithmeticFunction ArithmeticFunction.vonMangoldt LSeries
noncomputable section
open scoped BigOperators

def primeMass (s : ℝ) (i : ℕ) : ℝ := if i.Prime then weight s i else 0
def badMass (n : ℕ) (s : ℝ) (i : ℕ) : ℝ := by
  classical exact if SmallGap n i then weight s i else 0

lemma weight_nonneg (s : ℝ) (i : ℕ) : 0 ≤ weight s i := by
  rcases i.eq_zero_or_pos with rfl | hi
  · simp [weight]
  · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hi)) (by positivity)

lemma prime_nonneg (s : ℝ) (i : ℕ) : 0 ≤ primeMass s i := by
  simp only [primeMass]; split_ifs <;> simp [weight_nonneg]

lemma summable_primeMass {s : ℝ} (hs : 1 < s) : Summable (primeMass s) := by
  have hF : Summable fun i : ℕ => residueClass (0 : ZMod 1) i / (i:ℝ)^s :=
    summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one _).trans_lt <| mod_cast hs
  refine hF.of_nonneg_of_le (prime_nonneg s) fun i => ?_
  by_cases h : i.Prime
  · have huh : (i : ZMod 1) = 0 := Subsingleton.elim _ _
    simp [primeMass,weight,residueClass,huh,vonMangoldt_apply_prime,h]
  · simp [primeMass,h]
    positivity [residueClass_nonneg (0 : ZMod 1) i]

lemma bad_nonneg (n : ℕ) (s : ℝ) (i : ℕ) : 0 ≤ badMass n s i := by
  classical
  simp only [badMass]; split_ifs <;> simp [weight_nonneg]

lemma summable_badMass (n : ℕ) {s : ℝ} (hs : 1 < s) : Summable (badMass n s) := by
  classical
  refine (summable_primeMass hs).of_nonneg_of_le (bad_nonneg n s) fun i => ?_
  by_cases h : SmallGap n i
  · simp [badMass,h,primeMass,h.1]
  · simp [badMass,h,prime_nonneg]

private lemma kth_inj {d : ℕ} (hd : 0 < d) : Function.Injective fun t : ℕ => p (d*(t+1)) := by
  intro a b he
  have h₁ := Nat.nth_strictMono Nat.infinite_setOfPred_prime |>.injective he
  change d*(a+1)-1 = d*(b+1)-1 at h₁
  have ha : 0 < d*(a+1) := Nat.mul_pos hd (by omega)
  have hb : 0 < d*(b+1) := Nat.mul_pos hd (by omega)
  have hprod : d*(a+1) = d*(b+1) := by omega
  exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hd hprod)

private lemma one_of_three {n t : ℕ} (hn : 0 < n) (ht : 0 < t) (hyp : ¬ HasTriple n)
    {s : ℝ} (hs : 1 ≤ s) :
    weight s (p (5*t)) ≤ badMass n s (p (3*t)) + badMass n s (p (4*t)) + badMass n s (p (5*t)) := by
  classical
  have hit {d : ℕ} (hd : 3 ≤ d) (he : d ≤ 5) (hm : ¬ A255679Finite.Attained n (d*t)) :
      weight s (p (5*t)) ≤ badMass n s (p (d*t)) := by
    have hpos : 0 < d*t := Nat.mul_pos (by omega) ht
    rw [badMass,if_pos (short_gap hn hpos hm)]
    apply antitone_weight hs
    · dsimp [p]; have := Nat.add_two_le_nth_prime (d*t-1)
      have := Nat.mul_le_mul_right t hd
      omega
    · apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      exact Nat.sub_le_sub_right (Nat.mul_le_mul_right _ he) _
  have h3 := bad_nonneg n s (p (3*t))
  have h4 := bad_nonneg n s (p (4*t))
  have h5 := bad_nonneg n s (p (5*t))
  rcases missing_one ht hyp with hh|hh|hh
  · linarith [hit (by decide : 3 ≤ 3) (by decide) hh]
  · linarith [hit (by decide : 3 ≤ 4) (by decide) hh]
  · linarith [hit (by decide : 3 ≤ 5) (by decide) hh]

private lemma blocks (s : ℝ) (hs : 1 ≤ s) (T : ℕ) :
    ∑ i ∈ Finset.range (5*T), weight s (p (i+5)) ≤
      5 * ∑ t ∈ Finset.range T, weight s (p (5*(t+1))) := by
  induction T with
  | zero => simp
  | succ T ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,Finset.sum_range_succ (fun t => weight s (p (5*(t+1)))) T,mul_add]
    apply add_le_add ih
    calc
      _ ≤ ∑ _j ∈ Finset.range 5, weight s (p (5*(T+1))) := by
        apply Finset.sum_le_sum
        intro j hj
        apply antitone_weight hs
        · dsimp [p]; have := Nat.add_two_le_nth_prime (5*(T+1)-1); omega
        · apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
          omega
      _ = _ := by simp
private lemma tail_le (n : ℕ) (hn : 0 < n) (hyp : ¬ HasTriple n) {s : ℝ} (hs : 1 < s)
    (M : ℕ) : ∑ i ∈ Finset.range M, weight s (p (i+5)) ≤ 15 * ∑' i, badMass n s i := by
  classical
  have hb := summable_badMass n hs
  have hinj (d : ℕ) (hd : 0 < d) :
      ∑ t ∈ Finset.range M, badMass n s (p (d*(t+1))) ≤ ∑' i, badMass n s i := by
    have hu := hb.sum_le_tsum ((Finset.range M).image fun t => p (d*(t+1)))
      (fun i _ => bad_nonneg n s i)
    simpa only [Finset.sum_image (kth_inj hd).injOn] using hu
  have hsum :
      ∑ t ∈ Finset.range M, weight s (p (5*(t+1))) ≤
        (∑ t ∈ Finset.range M, badMass n s (p (3*(t+1)))) +
        (∑ t ∈ Finset.range M, badMass n s (p (4*(t+1)))) +
        ∑ t ∈ Finset.range M, badMass n s (p (5*(t+1))) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun t _ => one_of_three hn (Nat.succ_pos t) hyp hs.le)
  have h₀ :
      ∑ i ∈ Finset.range M, weight s (p (i+5)) ≤ ∑ i ∈ Finset.range (5*M), weight s (p (i+5)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) (fun i _ _ => weight_nonneg s _)
  linarith [blocks s hs.le M, hinj 3 (by decide), hinj 4 (by decide), hinj 5 (by decide)]

def initialMass : ℝ := ∑ i ∈ Finset.range 4, Real.log (p (i+1))

theorem lower_bound (n : ℕ) (hn : 0 < n) (hyp : ¬ HasTriple n) {s : ℝ} (hs : 1 < s) :
    (∑' i, primeMass s i) ≤ initialMass + 15 * ∑' i, badMass n s i := by
  have hinj := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective
  have hsum : Summable fun i => weight s (p (i+1)) := by
    simpa only [Function.comp_def,primeMass,Nat.prime_nth_prime,if_true,p,Nat.add_one_sub_one] using
      (summable_primeMass hs).comp_injective hinj
  have heq : (∑' i,weight s (p (i+1))) = ∑' i,primeMass s i := by
    have supp : Function.support (primeMass s) ⊆ Set.range (Nat.nth Nat.Prime) := by
      intro j hj
      apply Nat.subset_range_nth
      by_contra hh
      change ¬ j.Prime at hh
      apply hj
      simp [primeMass,hh]
    simpa only [primeMass,Nat.prime_nth_prime,if_true,p,Nat.add_one_sub_one] using hinj.tsum_eq supp
  have hpre : (∑ i ∈ Finset.range 4, weight s (p (i+1))) ≤ initialMass := by
    apply Finset.sum_le_sum
    intro i hi
    have h1 : (1:ℝ) ≤ p (i+1) := by
      exact_mod_cast (Nat.prime_nth_prime _).one_le
    exact div_le_self (Real.log_nonneg h1) (Real.one_le_rpow h1 (by linarith))
  have ht : Summable fun i => weight s (p (i+5)) := by
    simpa only [Nat.add_assoc] using (summable_nat_add_iff 4).2 hsum
  have htail := ht.tsum_le_of_sum_range_le (tail_le n hn hyp hs)
  have hh := hsum.sum_add_tsum_nat_add 4
  simp only [Nat.add_assoc] at hh
  rw [← heq,← hh]
  exact add_le_add hpre htail
end
end A255679Lower

namespace A255679Upper
open A255679Gap ArithmeticFunction ArithmeticFunction.vonMangoldt LSeries
noncomputable section

def gapWeight (n : ℕ) (s : ℝ) (p : ℕ) : ℝ := by
  classical
  exact if SmallGap n p then weight s p else 0

private def classWeight {Q : ℕ} (a : (ZMod Q)ˣ) (s : ℝ) (p : ℕ) : ℝ :=
  (if p.Prime then residueClass (a : ZMod Q) p else 0) / (p : ℝ) ^ s

private lemma class_nonneg {Q : ℕ} (a : (ZMod Q)ˣ) (s : ℝ) (p : ℕ) :
    0 ≤ classWeight a s p := by
  dsimp [classWeight]
  positivity [residueClass_nonneg (a : ZMod Q) p]

private lemma class_summable {Q : ℕ} [NeZero Q] (a : (ZMod Q)ˣ) {s : ℝ} (hs : 1 < s) :
    Summable (classWeight a s) := by
  have H : Summable fun p : ℕ => residueClass (a : ZMod Q) p / (p : ℝ)^s :=
    summable_real_of_abscissaOfAbsConv_lt <|
      (abscissaOfAbsConv_residueClass_le_one (a : ZMod Q)).trans_lt <| mod_cast hs
  apply H.of_nonneg_of_le (class_nonneg a s)
  intro p
  by_cases hp : p.Prime
  · simp [classWeight,hp]
  · simpa [classWeight,hp] using
      div_nonneg (residueClass_nonneg (a : ZMod Q) p) (Real.rpow_nonneg (Nat.cast_nonneg p) s)

theorem upper_bound {n Q : ℕ} (hQ : 0 < Q) (good : Finset (ZMod Q)ˣ)
    (hcover : ∀ p h : ℕ, Nat.Prime p → Q < p → 0 < h → h ≤ n → Nat.Prime (p+h) →
      ∃ a ∈ good, (a : ZMod Q) = (p : ZMod Q)) :
    ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2, (∑' p, gapWeight n s p) ≤
      C + (good.card : ℝ) / (Q.totient : ℝ) / (s - 1) := by
  classical
  let : NeZero Q := ⟨hQ.ne'⟩
  have H (a : (ZMod Q)ˣ) := A255679Dirichlet.prime_uniform_error a.isUnit
  choose C hC using H
  let E (p : ℕ) : ℝ := if p ≤ Q then Real.log p else 0
  have hE : Summable E :=
    summable_of_ne_finset_zero (s := Finset.range (Q+1)) fun p hp => by
      simp only [Finset.mem_range] at hp
      simp [E,show ¬ p ≤ Q by omega]
  refine ⟨(∑' p, E p) + ∑ a ∈ good, C a, fun s hs => ?_⟩
  let F (p : ℕ) := ∑ a ∈ good, classWeight a s p
  have hF : Summable F := summable_sum (fun a _ => class_summable a hs.1)
  have hF₀ (p : ℕ) : 0 ≤ F p := Finset.sum_nonneg fun a _ => class_nonneg a s p
  have hlog (p : ℕ) : 0 ≤ Real.log p := by
    rcases p.eq_zero_or_pos with rfl | hp
    · simp
    · exact Real.log_nonneg (by exact_mod_cast hp)
  have hE₀ (p : ℕ) : 0 ≤ E p := by
    dsimp [E]; split_ifs <;> simp [hlog]
  have hbound (p : ℕ) : gapWeight n s p ≤ E p + F p := by
    by_cases hgap : SmallGap n p
    · rw [gapWeight, if_pos hgap]
      obtain ⟨hp,h,hh,hn,hph⟩ := hgap
      by_cases hsmall : p ≤ Q
      · have h1 : (1:ℝ) ≤ (p : ℝ)^s :=
          Real.one_le_rpow (by exact_mod_cast hp.one_le) (by linarith [hs.1])
        have hw : weight s p ≤ Real.log p := div_le_self (hlog p) h1
        simpa [E,hsmall] using hw.trans (le_add_of_nonneg_right (hF₀ p))
      · obtain ⟨a,ha,hclass⟩ := hcover p h hp (lt_of_not_ge hsmall) hh hn hph
        have heq : classWeight a s p = weight s p := by
          simp [classWeight,weight,hp,residueClass,hclass,vonMangoldt_apply_prime]
        exact (heq ▸ Finset.single_le_sum (fun i _ => class_nonneg i s p) ha).trans
          (le_add_of_nonneg_left (hE₀ p))
    · rw [gapWeight,if_neg hgap]
      exact add_nonneg (hE₀ p) (hF₀ p)
  have hgap₀ (p : ℕ) : 0 ≤ gapWeight n s p := by
    dsimp [gapWeight]; split_ifs
    · exact div_nonneg (hlog p) (Real.rpow_nonneg (Nat.cast_nonneg p) s)
    · rfl
  have hsum := hE.add hF
  have hle := (hsum.of_nonneg_of_le hgap₀ hbound).tsum_le_tsum hbound hsum
  calc
    (∑' p, gapWeight n s p) ≤ (∑' p, E p) + ∑' p, F p := by
      simpa only [Pi.add_apply, hE.tsum_add hF] using hle
    _ = (∑' p, E p) + ∑ a ∈ good, ∑' p, classWeight a s p := by
      rw [show (∑' p, F p) = _ from Summable.tsum_finsetSum (fun a _ => class_summable a hs.1)]
    _ ≤ (∑' p, E p) + ∑ a ∈ good, (C a + (Q.totient : ℝ)⁻¹ / (s - 1)) := by
      apply add_le_add_right
      apply Finset.sum_le_sum
      intro a _
      exact sub_le_iff_le_add.mp (abs_le.mp (hC a s hs)).2
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
      ring
end
end A255679Upper

namespace A255679Pole

open ArithmeticFunction ArithmeticFunction.vonMangoldt

noncomputable def mass (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then A255679Gap.weight s p else 0

theorem total_lower :
    ∃ C : ℝ, ∀ s ∈ Set.Ioc (1 : ℝ) 2,
      1 / (s - 1) - C ≤ ∑' p : ℕ, mass s p := by
  obtain ⟨C, hC⟩ := A255679Dirichlet.prime_uniform_error (a := (1 : ZMod 1)) isUnit_one
  refine ⟨C, fun s hs => ?_⟩
  have hterm (p : ℕ) :
      (if p.Prime then residueClass (1 : ZMod 1) p else 0) / (p : ℝ) ^ s = mass s p := by
    by_cases hp : p.Prime
    · have hm : (p : ZMod 1) = 1 := Subsingleton.elim _ _
      simp [hp, mass, A255679Gap.weight, residueClass, hm,
        vonMangoldt_apply_prime hp]
    · simp [hp, mass]
  have h := (abs_le.mp (hC s hs)).1
  simp_rw [hterm] at h
  simp only [Nat.totient_one, Nat.cast_one, inv_one] at h
  linarith

theorem pole_contradiction {r H : ℝ} (hr : 100 * r < 1)
    (h : ∀ s ∈ Set.Ioc (1 : ℝ) 2, 1 / (s - 1) ≤ H + 15 * r / (s - 1)) : False := by
  let B : ℝ := 2 * |H| + 2
  have hB : 1 < B := by dsimp [B]; linarith [abs_nonneg H]
  have hB0 : 0 < B := by linarith
  have hu : 0 < 1 / B := by positivity
  have hu' : 1 / B ≤ 1 := by rw [div_le_iff₀ hB0]; linarith
  have hs : 1 + 1 / B ∈ Set.Ioc (1 : ℝ) 2 := ⟨by linarith, by linarith⟩
  have hh := h (1 + 1 / B) hs
  rw [add_sub_cancel_left] at hh
  simp only [one_div, div_inv_eq_mul] at hh
  have hlarge : H < B / 2 := by dsimp [B]; linarith [le_abs_self H]
  have hsmall : 15 * r < 1 / 2 := by linarith
  nlinarith [mul_pos (sub_pos.mpr hsmall) hB0]

end A255679Pole

namespace A255679Result

theorem triples (n : ℕ) (hn : 0 < n) : A255679Gap.HasTriple n := by
  classical
  by_contra hyp
  obtain ⟨P,hP,hsparse⟩ := A255679Product.choose_primes n hn
  obtain ⟨Q,hQ,good,hcard,hcover⟩ :=
    A255679CRT.sparse_of_product P hP (by simpa [Nat.mul_comm n 100] using hsparse)
  obtain ⟨C,hC⟩ := A255679Upper.upper_bound hQ good hcover
  obtain ⟨K,hK⟩ := A255679Pole.total_lower
  let r : ℝ := good.card / (Q.totient:ℝ)
  have hφ : (0 : ℝ) < Q.totient := by exact_mod_cast Nat.totient_pos.mpr hQ
  have hr : 100*r < 1 := by
    change 100*((good.card:ℝ)/Q.totient) < 1
    rw [← mul_div_assoc,div_lt_iff₀ hφ,one_mul]
    exact_mod_cast hcard
  apply A255679Pole.pole_contradiction (H := K + A255679Lower.initialMass + 15*C) hr
  intro s hs
  have hleft := hK s hs
  change 1/(s-1)-K ≤ ∑' i, A255679Lower.primeMass s i at hleft
  have hmid := A255679Lower.lower_bound n hn hyp hs.1
  have hright := hC s hs
  change (∑' i, A255679Lower.badMass n s i) ≤ C + r/(s-1) at hright
  rw [mul_div_assoc]
  linarith

end A255679Result

theorem OMA.solution : type_of% @OMA.S_oeis_a255679.main := by
  exact A255679Result.triples
