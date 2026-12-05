import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
The ten distinct prime-power components of a unitary perfect number would
have to pass the exhaustive search below. The unitary-divisor product
lemmas are reproduced from the merged Erdős 1052 R2 proof by
@adammcarter and @ubuwaits, since the present problem is on the R3 branch.
The search sorts the components by value, carries the reduced residual
ratio through each choice, and bounds the smallest remaining component
using the forced prime powers.
-/

namespace TenPrimeEulerProduct
-- The following unitary-divisor product formula and prime-power factorization
-- lemmas are from @adammcarter's accepted reduction R1 for this problem.
-- Membership in the set of all unitary divisors of n (n itself included).
theorem mem_udiv {n d : ℕ} :
    d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors ↔ d ∣ n ∧ n ≠ 0 ∧ d.Coprime (n / d) := by
  simp [and_assoc]

theorem self_mem_udiv {n : ℕ} (hn : n ≠ 0) :
    n ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  rw [mem_udiv, Nat.div_self (Nat.pos_of_ne_zero hn)]
  exact ⟨dvd_rfl, hn, Nat.coprime_one_right n⟩

theorem proper_eq_erase (n : ℕ) :
    Erdos1052.properUnitaryDivisors n = (Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors).erase n := by
  ext d
  simp only [Erdos1052.properUnitaryDivisors, Finset.mem_filter, Finset.mem_Ico, Finset.mem_erase,
    Nat.mem_divisors]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd, hc⟩
    exact ⟨h2.ne, ⟨hd, by omega⟩, hc⟩
  · rintro ⟨hne, ⟨hd, hn⟩, hc⟩
    have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
    exact ⟨⟨Nat.pos_of_ne_zero hd0,
      lt_of_le_of_ne (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) hne⟩, hd, hc⟩

theorem sum_udiv_eq_sum_proper_add {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  rw [proper_eq_erase, Finset.sum_erase_add _ _ (self_mem_udiv hn)]

-- A unitary perfect number is positive and its unitary divisor sum equals 2 * n.
theorem sum_udiv_of_isUnitaryPerfect {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n) :
    0 < n ∧ ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  refine ⟨hpos, ?_⟩
  rw [sum_udiv_eq_sum_proper_add hpos.ne', hs]
  ring

theorem factorization_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) (p : ℕ) :
    d.factorization p = if p ∈ d.primeFactors then n.factorization p else 0 := by
  obtain ⟨hd, hn, hc⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hq : n / d ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd) (Nat.pos_of_ne_zero hd0)).ne'
  have hmul : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  split_ifs with hp
  · have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hnd : ¬ p ∣ n / d := by
      intro h'
      have := Nat.dvd_gcd hpd h'
      rw [hc.gcd_eq_one] at this
      exact hpp.not_dvd_one this
    conv_rhs => rw [hmul]
    rw [Nat.factorization_mul hd0 hq, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd hnd, add_zero]
  · by_contra h'
    exact hp (Nat.support_factorization d ▸ Finsupp.mem_support_iff.mpr h')

theorem ppart_ne_zero {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    ∏ p ∈ S, p ^ n.factorization p ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun _p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero

theorem factorization_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) (q : ℕ) :
    (∏ p ∈ S, p ^ n.factorization p).factorization q = if q ∈ S then n.factorization q else 0 := by
  rw [Nat.factorization_prod (fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (hS hp)).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun p hp => by
    rw [(Nat.prime_of_mem_primeFactors (hS hp)).factorization_pow, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S q _

theorem primeFactors_ppart {n : ℕ} {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p).primeFactors = S := by
  ext q
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_ppart hS]
  split_ifs with h
  · simp only [h, iff_true]
    exact Finsupp.mem_support_iff.mp (by rw [Nat.support_factorization]; exact hS h)
  · simp [h]

theorem ppart_mem_udiv {n : ℕ} (hn : n ≠ 0) {S : Finset ℕ} (hS : S ⊆ n.primeFactors) :
    (∏ p ∈ S, p ^ n.factorization p) ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors := by
  have h0 := ppart_ne_zero hS
  have hdvd : (∏ p ∈ S, p ^ n.factorization p) ∣ n := by
    rw [← Nat.factorization_le_iff_dvd h0 hn]
    intro q
    rw [factorization_ppart hS]
    split_ifs <;> simp
  refine mem_udiv.mpr ⟨hdvd, hn, Nat.coprime_of_dvd fun p hp h1 h2 => ?_⟩
  have hq : n / (∏ p ∈ S, p ^ n.factorization p) ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) (Nat.pos_of_ne_zero h0)).ne'
  have e1 := (hp.dvd_iff_one_le_factorization h0).mp h1
  have e2 := (hp.dvd_iff_one_le_factorization hq).mp h2
  rw [factorization_ppart hS] at e1
  rw [Nat.factorization_div hdvd, Finsupp.tsub_apply, factorization_ppart hS] at e2
  split_ifs at e1 e2 <;> omega

theorem eq_ppart_of_mem_udiv {n d : ℕ}
    (h : d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors) :
    d = ∏ p ∈ d.primeFactors, p ^ n.factorization p := by
  obtain ⟨hd, hn, -⟩ := mem_udiv.mp h
  have hd0 : d ≠ 0 := by rintro rfl; exact hn (zero_dvd_iff.mp hd)
  have hsub := Nat.primeFactors_mono hd hn
  exact Nat.eq_of_factorization_eq hd0 (ppart_ne_zero hsub) fun q => by
    rw [factorization_of_mem_udiv h, factorization_ppart hsub]

-- Product formula: the unitary divisor sum of n is the product of (1 + p^a) over p^a || n.
theorem sum_udiv_eq_prod {n : ℕ} (hn : n ≠ 0) :
    ∑ d ∈ Finset.filter (fun d => Nat.Coprime d (n / d)) n.divisors, d =
      ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  exact Finset.sum_nbij' (fun d => d.primeFactors) (fun S => ∏ p ∈ S, p ^ n.factorization p)
    (fun d hd => Finset.mem_powerset.mpr (Nat.primeFactors_mono (mem_udiv.mp hd).1 hn))
    (fun S hS => ppart_mem_udiv hn (Finset.mem_powerset.mp hS))
    (fun d hd => (eq_ppart_of_mem_udiv hd).symm)
    (fun S hS => primeFactors_ppart (Finset.mem_powerset.mp hS))
    (fun d hd => eq_ppart_of_mem_udiv hd)

theorem prod_primeFactors_pow_self {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ n.factorization p = n :=
  (eq_ppart_of_mem_udiv (self_mem_udiv hn)).symm


end TenPrimeEulerProduct

section

namespace TenSearch

structure St where
  A : ℕ
  B : ℕ
  lo : ℕ
  used : ℕ
deriving DecidableEq, Repr

def next (s : St) (p y : ℕ) : St :=
  let a := s.A * (y+1)
  let b := s.B * y
  let g := a.gcd b
  ⟨a/g,b/g,y+1,s.used*p⟩

def forced (s : St) : Finset ℕ :=
  if 2 ∣ s.used then s.A.primeFactors else insert 2 s.A.primeFactors

def blocked (k : ℕ) (s : St) : Bool :=
  decide (s.B ≤ s.A ∨ s.A.gcd s.used ≠ 1 ∨ k < (forced s).card ∨
    (2 ∣ s.used ∧ ¬ 2 ^ k ∣ s.B))

end TenSearch

end

section

namespace TenSearch

abbrev val (v : ℕ × ℕ) : ℕ := v.1 ^ v.2

structure Possible (s : St) (xs : List (ℕ × ℕ)) : Prop where
  posA : 0 < s.A
  posB : 0 < s.B
  cop : s.A.Coprime s.B
  entries : ∀ u ∈ xs, u.1.Prime ∧ 0 < u.2 ∧ (u.1 = 2 → 8 ≤ u.2)
  sorted : xs.Pairwise (fun u v => val u < val v)
  nodup : (xs.map Prod.fst).Nodup
  lower : ∀ u ∈ xs, s.lo ≤ val u
  unused : ∀ u ∈ xs, ¬ u.1 ∣ s.used
  binary : ¬ 2 ∣ s.used → 2 ∈ xs.map Prod.fst
  balance : s.A * (xs.map (fun u => val u + 1)).prod = s.B * (xs.map val).prod

end TenSearch

end

section

namespace TenSearch

theorem possible_next {s : St} {p e : ℕ} {xs : List (ℕ × ℕ)}
    (h : Possible s ((p,e)::xs)) : Possible (next s p (p^e)) xs := by
  let a := s.A * (p^e + 1)
  let b := s.B * p^e
  let g := a.gcd b
  have pp := (h.entries (p,e) (by simp)).1
  have pv : 0 < p^e := pow_pos pp.pos e
  have hA : 0 < a := Nat.mul_pos h.posA (Nat.zero_lt_succ _)
  have hB : 0 < b := Nat.mul_pos h.posB pv
  have hg : 0 < g := Nat.gcd_pos_of_pos_left b hA
  have ha : a/g*g=a := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
  have hb : b/g*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_right a b)
  have hm := List.pairwise_cons.mp h.sorted
  have hn := List.nodup_cons.mp h.nodup
  constructor
  · change 0 < a/g
    exact Nat.div_pos (Nat.le_of_dvd hA (Nat.gcd_dvd_left a b)) hg
  · change 0 < b/g
    exact Nat.div_pos (Nat.le_of_dvd hB (Nat.gcd_dvd_right a b)) hg
  · change (a/g).Coprime (b/g)
    exact Nat.coprime_div_gcd_div_gcd hg
  · intro u hu
    exact h.entries u (List.mem_cons_of_mem _ hu)
  · exact hm.2
  · exact hn.2
  · intro u hu
    exact hm.1 u hu
  · intro u hu hd
    change u.1 ∣ s.used*p at hd
    have qpr := (h.entries u (List.mem_cons_of_mem _ hu)).1
    rcases qpr.dvd_mul.mp hd with hq | hq
    · exact h.unused u (List.mem_cons_of_mem _ hu) hq
    · have eq := (Nat.prime_dvd_prime_iff_eq qpr pp).mp hq
      exact hn.1 (eq ▸ List.mem_map_of_mem (f := Prod.fst) hu)
  · intro hnone
    change ¬ 2 ∣ s.used * p at hnone
    have noOld : ¬2 ∣ s.used := fun hd => hnone (dvd_mul_of_dvd_left hd _)
    have hmemb := h.binary noOld
    simp only [List.map_cons, List.mem_cons] at hmemb
    rcases hmemb with eq | hmemb
    · exact False.elim (hnone (dvd_mul_of_dvd_right (show 2 ∣ p by rw [← eq]) _))
    · exact hmemb
  · change (a/g) * (xs.map (fun u => val u+1)).prod = (b/g) * (xs.map val).prod
    apply Nat.eq_of_mul_eq_mul_right hg
    have eq := h.balance
    simp only [List.map_cons,List.prod_cons] at eq
    calc
      a / g * (xs.map (fun u => val u+1)).prod * g = a * (xs.map (fun u => val u+1)).prod := by rw [Nat.mul_right_comm,ha]
      _ = b * (xs.map val).prod := by simpa only [a,b,val,Nat.mul_assoc] using eq
      _ = b / g * (xs.map val).prod * g := by rw [Nat.mul_right_comm (b / g) _ g,hb]

theorem excludes {check guard : ℕ → St → Bool} {choices : ℕ → St → List (ℕ × ℕ)}
    (zero : ∀ s, check 0 s = true → s.A ≠ s.B)
    (step : ∀ k s, check (k+1) s = true → blocked (k+1) s = false →
       ∀ py ∈ choices (k+1) s, check k (next s py.1 py.2) = true)
    (guarded : ∀ k s, check (k+1) s = true → blocked (k+1) s = false → guard (k+1) s = true)
    (live : ∀ {k s xs}, Possible s xs → xs.length = k+1 → blocked (k+1) s = false)
    (cover : ∀ {k s p e xs}, Possible s ((p,e)::xs) → xs.length=k →
       blocked (k+1) s = false → guard (k+1) s = true → (p,p^e) ∈ choices (k+1) s)
    {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) (hn : check xs.length s = true) : False := by
  induction xs generalizing s with
  | nil =>
    exact zero s hn (by simpa using h.balance)
  | cons row xs ih =>
    obtain ⟨p,e⟩ := row
    have hb := live h (k:=xs.length) rfl
    have hm := cover h (k:=xs.length) rfl hb (guarded xs.length s hn hb)
    exact ih (possible_next h) (step xs.length s hn hb (p,p^e) hm)

end TenSearch

end

section

namespace TenSearch

def admissible (s : St) (p y : ℕ) : Bool :=
  decide (s.lo ≤ y ∧ 2 ≤ y ∧ ¬ p ∣ s.used ∧ (p ≠ 2 ∨ 256 ≤ y))

def candidateAt (s : St) (y : ℕ) : List (ℕ × ℕ) :=
  let p := y.minFac
  if admissible s p y && p ^ Nat.log p y == y then [(p,y)] else []

def forcedPowers (s : St) (hi : ℕ) (p : ℕ) : List (ℕ × ℕ) :=
  ((List.range (Nat.log p hi + 1)).filterMap fun e =>
    let y := p ^ e
    if admissible s p y && y ≤ hi then some (p,y) else none)

def enumerate (smooth : List ℕ → ℕ → List ℕ) (k hi : ℕ) (s : St) : List (ℕ × ℕ) :=
  let f := forced s
  let ps := f.sort (· ≤ ·)
  let fixed := ps.flatMap (forcedPowers s hi)
  if k ≤ f.card then fixed
  else if k = f.card+1 then
    let sup := (f ∪ s.B.primeFactors).sort (· ≤ ·)
    fixed ++ (smooth sup (hi+1)).flatMap (fun z => candidateAt s (z-1))
  else
    (List.range' s.lo (hi+1-s.lo)).flatMap (candidateAt s)

end TenSearch

end

section

namespace USmooth

def products : List ℕ → ℕ → List ℕ
  | [], _ => [1]
  | p :: ps, b => (List.range (Nat.log p b + 1)).flatMap fun e =>
      let a := p^e
      (products ps (b/a)).map (a * ·)

theorem mem_products {ps : List ℕ} {b z : ℕ} (hz : 0 < z) (hb : z ≤ b)
    (hp : ∀ p ∈ ps, Nat.Prime p) (hs : ∀ q : ℕ, q.Prime → q ∣ z → q ∈ ps) :
    z ∈ products ps b := by
  induction ps generalizing z b with
  | nil =>
    have he : z = 1 := by
      by_contra hn
      obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd hn
      simpa using hs q hq hd
    simp [he, products]
  | cons p ps ih =>
    have hprime : p.Prime := hp p (by simp)
    let a := p ^ z.factorization p
    let r := z / a
    have ha : 0 < a := pow_pos hprime.pos _
    have hprod : a * r = z := Nat.ordProj_mul_ordCompl_eq_self z p
    have hr : 0 < r := Nat.ordCompl_pos p hz.ne'
    have hra : r ≤ b / a := (Nat.le_div_iff_mul_le ha).mpr (by simpa [Nat.mul_comm r a, hprod] using hb)
    have hrem : r ∈ products ps (b/a) := by
      apply ih hr hra (fun q hq => hp q (by simp [hq]))
      intro q hq hd
      have hdz : q ∣ z := hd.trans (Nat.ordCompl_dvd z p)
      rcases List.mem_cons.mp (hs q hq hdz) with he | ht
      · subst q
        exact ((Nat.not_dvd_ordCompl hprime hz.ne') hd).elim
      · exact ht
    have he : z.factorization p < Nat.log p b + 1 := by
      apply Nat.lt_succ_of_le
      apply Nat.le_log_of_pow_le hprime.one_lt
      exact (Nat.le_of_dvd hz (Nat.ordProj_dvd z p)).trans hb
    apply List.mem_flatMap.mpr
    exact ⟨z.factorization p, List.mem_range.mpr he, List.mem_map.mpr ⟨r,hrem,hprod⟩⟩

end USmooth

end

section

namespace TenSearch

def floorVal (p e lo : ℕ) := p ^ max e (Nat.clog p lo)

def upperVals (req : List (ℕ × ℕ)) (free lo : ℕ) :=
  req.map (fun v => floorVal v.1 v.2 lo) ++ List.replicate free lo

end TenSearch

end

section

namespace TenSearch

def req (s : St) := ((forced s).sort (· ≤ ·)).map (fun p =>
  (p, max (if p = 2 then 8 else 1) (s.A.factorization p)))

def boundAllows (f : List (ℕ × ℕ)) (free x : ℕ) (s : St) : Bool :=
  let vs := upperVals f free x
  decide (s.B * vs.prod ≤ s.A * (vs.map (·+1)).prod)

def upperOK (k hi : ℕ) (s : St) : Bool :=
  !boundAllows (req s) (k-(req s).length) (hi+1) s

def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | fuel+1, lo, hi =>
    if hi ≤ lo then hi
    else
      let m := (lo+hi+1)/2
      if test m then bisect test fuel m hi else bisect test fuel lo (m-1)

def upper (k : ℕ) (s : St) : ℕ :=
  let f := req s
  let test := fun x => boundAllows f (k-f.length) x s
  if !test s.lo then s.lo-1
  else
    let cap := max s.lo ((2^k-1)*s.A/(s.B-s.A)+1)
    bisect test (Nat.log2 cap+2) s.lo cap

end TenSearch

end

section

namespace TenSearch

def choices (k : ℕ) (s : St) : List (ℕ × ℕ) :=
  if k = 1 then candidateAt s (s.A/(s.B-s.A))
  else enumerate USmooth.products k (upper k s) s

def guard (k : ℕ) (s : St) : Bool := k == 1 || upperOK k (upper k s) s

def run : ℕ → St → Bool
  | 0,s => s.A != s.B
  | k+1,s => blocked (k+1) s || (guard (k+1) s &&
      (choices (k+1) s).all (fun py => run k (next s py.1 py.2)))

def initial : St := ⟨1,2,2,1⟩

end TenSearch

end

section

namespace TenSearch

theorem run_excludes
    (live : ∀ {k s xs}, Possible s xs → xs.length = k+1 → blocked (k+1) s = false)
    (cover : ∀ {k s p e xs}, Possible s ((p,e)::xs) → xs.length = k →
       blocked (k+1) s = false → guard (k+1) s = true → (p,p^e) ∈ choices (k+1) s)
    {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) (hr : run xs.length s = true) : False := by
  apply excludes (check := run) (guard := guard) (choices := choices) ?_ ?_ ?_ live cover h hr
  · intro s hz
    simpa [run] using hz
  · intro k s hz hb py hpy
    simp only [run, hb, Bool.false_or, Bool.and_eq_true, List.all_eq_true] at hz
    exact hz.2 py hpy
  · intro k s hz hb
    simp only [run, hb, Bool.false_or, Bool.and_eq_true] at hz
    exact hz.1

end TenSearch

end

section

namespace TenResidual

def plusProd (ys : List ℕ) : ℕ := (ys.map (· + 1)).prod

theorem ratio_bound {xs ys : List ℕ} (h : List.Forall₂ (· ≤ ·) xs ys) :
    plusProd ys * xs.prod ≤ plusProd xs * ys.prod := by
  induction h with
  | nil => simp [plusProd]
  | @cons x y xs ys hxy _ ih =>
    have hc : (y+1)*x ≤ (x+1)*y := by nlinarith
    simpa only [plusProd, List.map_cons, List.prod_cons, Nat.mul_assoc,
      Nat.mul_comm, Nat.mul_left_comm] using Nat.mul_le_mul hc ih

theorem prod_pos {ys : List ℕ} (h : ∀ y ∈ ys, 0 < y) : 0 < ys.prod := by
  induction ys with
  | nil => decide
  | cons y ys ih =>
    exact Nat.mul_pos (h y (by simp)) (ih fun z hz => h z (by simp [hz]))

theorem lower_bounds {A B : ℕ} {xs ys : List ℕ}
    (h : List.Forall₂ (· ≤ ·) xs ys) (hy : ∀ z ∈ ys, 0 < z)
    (balance : A * plusProd ys = B * ys.prod) : B * xs.prod ≤ A * plusProd xs := by
  have hb := Nat.mul_le_mul_left A (ratio_bound h)
  apply Nat.le_of_mul_le_mul_right _ (prod_pos hy)
  calc
    B * xs.prod * ys.prod = (B * ys.prod) * xs.prod := by ring
    _ = (A * plusProd ys) * xs.prod := by rw [balance]
    _ ≤ (A * plusProd xs) * ys.prod := by simpa only [Nat.mul_assoc] using hb

theorem uniform_bound {A B y : ℕ} {ys : List ℕ}
    (lo : ∀ z ∈ ys, y ≤ z) (hy : ∀ z ∈ ys, 0 < z)
    (balance : A * plusProd ys = B * ys.prod) :
    B * y^ys.length ≤ A * (y+1)^ys.length := by
  have h : List.Forall₂ (· ≤ ·) (List.replicate ys.length y) ys := by
    clear balance hy
    induction ys with
    | nil => exact .nil
    | cons z zs ih =>
      simp only [List.length_cons, List.replicate_succ]
      exact .cons (lo z (by simp)) (ih (fun t ht => lo t (by simp [ht])))
  simpa [plusProd] using lower_bounds h hy balance

theorem numerator_dvd {A B : ℕ} {ys : List ℕ} (cop : A.Coprime B)
    (balance : A * plusProd ys = B * ys.prod) : A ∣ ys.prod := by
  apply cop.dvd_of_dvd_mul_left
  rw [← balance]
  exact dvd_mul_right ..  

theorem denominator_dvd {A B : ℕ} {ys : List ℕ} (cop : A.Coprime B)
    (balance : A * plusProd ys = B * ys.prod) : B ∣ plusProd ys := by
  apply cop.symm.dvd_of_dvd_mul_left
  rw [balance]
  exact dvd_mul_right ..

theorem singleton_exact {A B y : ℕ} (lt : A < B) (eq : A * (y+1) = B*y) :
    (B-A) ∣ A ∧ y = A/(B-A) := by
  have hs : B = A + (B-A) := by omega
  have he : A = (B-A)*y := by
    calc
      A = (A*(y+1) - A*y) := by rw [Nat.mul_add]; omega
      _ = B*y - A*y := by rw [eq]
      _ = (B-A)*y := by rw [Nat.sub_mul]
  refine ⟨⟨y, he⟩, ?_⟩
  conv_rhs => arg 1; rw [he]
  exact (Nat.mul_div_cancel_left y (by omega : 0 < B-A)).symm

def value (v : ℕ × ℕ) : ℕ := v.1^v.2

theorem absent_coprime (p : ℕ) (pr : p.Prime) (xs : List (ℕ × ℕ))
    (allp : ∀ x ∈ xs, x.1.Prime) (absent : p ∉ xs.map Prod.fst) :
    p.Coprime (xs.map value).prod := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    simp only [List.map_cons, List.prod_cons]
    apply Nat.Coprime.mul_right
    · exact ((Nat.coprime_primes pr (allp x (by simp))).2 absent.1).pow_right x.2
    · exact ih (fun v hv => allp v (by simp [hv])) absent.2

theorem forced_exponent {p k : ℕ} (pr : p.Prime) (hk : 0 < k) (xs : List (ℕ × ℕ))
    (allp : ∀ x ∈ xs, x.1.Prime) (nodup : (xs.map Prod.fst).Nodup)
    (dvd : p^k ∣ (xs.map value).prod) : ∃ e, (p,e) ∈ xs ∧ k ≤ e := by
  induction xs with
  | nil =>
    exfalso
    exact pr.not_dvd_one ((dvd_pow_self p hk.ne').trans dvd)
  | cons a xs ih =>
    obtain ⟨q,e⟩ := a
    simp only [List.map_cons, List.nodup_cons] at nodup
    have htail := fun v (hv : v ∈ xs) => allp v (by simp [hv])
    change p^k ∣ q^e * (xs.map value).prod at dvd
    by_cases eq : p = q
    · subst q
      have cop := (absent_coprime p pr xs htail nodup.1).pow_left k
      exact ⟨e, by simp, (Nat.pow_dvd_pow_iff_le_right pr.one_lt).mp
        (cop.dvd_of_dvd_mul_right dvd)⟩
    · have cop := ((Nat.coprime_primes pr (allp (q,e) (by simp))).2 eq).pow k e
      obtain ⟨v, mem, bound⟩ := ih htail nodup.2 (cop.dvd_of_dvd_mul_left dvd)
      exact ⟨v, by simp [mem], bound⟩

end TenResidual

namespace TenResidual

theorem one_free {A B y : ℕ} {ys : List ℕ}
    (balance : A * plusProd (y::ys) = B*(y::ys).prod) : y+1 ∣ B*ys.prod := by
  apply (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left y)).dvd_of_dvd_mul_left
  have h : y+1 ∣ A*plusProd (y::ys) := by
    change y+1 ∣ A*((y+1)*plusProd ys)
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (dvd_mul_left ..) _
  simpa only [List.prod_cons, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using
    balance ▸ h

theorem one_free_smooth {A B y hi : ℕ} {xs : List (ℕ × ℕ)} (F : Finset ℕ)
    (allp : ∀ x ∈ xs, x.1.Prime) (bases : ∀ q ∈ xs.map Prod.fst, q ∈ F)
    (upper : y ≤ hi) (balance : A*plusProd (y::xs.map value) = B * (y::xs.map value).prod) :
    y+1 ∣ B * ∏ q ∈ F, q^(Nat.log q (hi+1)) := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hpk
  by_cases hf : p ∈ F
  · have hlog := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) hpk).trans
      (by omega : y+1 ≤ hi+1))
    exact dvd_mul_of_dvd_right ((pow_dvd_pow p hlog).trans
      (Finset.dvd_prod_of_mem (fun q => q^(Nat.log q (hi+1))) hf)) _
  · have cop := (absent_coprime p hp xs allp (fun h => hf (bases _ h))).pow_left k
    exact dvd_mul_of_dvd_left (cop.dvd_of_dvd_mul_right (hpk.trans (one_free balance))) _

theorem step_balance {A B y : ℕ} {ys : List ℕ}
    (balance : A * plusProd (y::ys) = B*(y::ys).prod) :
    (A*(y+1))*plusProd ys = (B*y)*ys.prod := by
  simpa [plusProd, Nat.mul_assoc] using balance

theorem normalize_balance {A B : ℕ} {ys : List ℕ} (pos : 0 < A)
    (balance : A * plusProd ys = B * ys.prod) :
    (A / A.gcd B) * plusProd ys = (B / A.gcd B) * ys.prod := by
  apply Nat.eq_of_mul_eq_mul_right (Nat.gcd_pos_of_pos_left B pos)
  calc
    A / A.gcd B * plusProd ys * A.gcd B = A / A.gcd B * A.gcd B * plusProd ys := by ring
    _ = B * ys.prod := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..), balance]
    _ = B / A.gcd B * ys.prod * A.gcd B := by
      rw [Nat.mul_right_comm (B / A.gcd B), Nat.div_mul_cancel (Nat.gcd_dvd_right ..)]

theorem prod_le_plus (ys : List ℕ) : ys.prod ≤ plusProd ys := by
  induction ys with
  | nil => decide
  | cons y ys ih => exact Nat.mul_le_mul (by omega : y ≤ y+1) ih

theorem res_lt {A B y : ℕ} {ys : List ℕ} (pos : 0 < A) (hy : ∀ z ∈ ys, 0 < z)
    (balance : A * plusProd (y::ys) = B * (y::ys).prod) : A < B := by
  by_contra! hn
  have hn' : B * (y::ys).prod ≤ A * (y::ys).prod := Nat.mul_le_mul_right _ hn
  have big : (y::ys).prod < plusProd (y::ys) := by
    change y * ys.prod < (y+1) * plusProd ys
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : y < y+1) (prod_pos hy))
      (Nat.mul_le_mul_left _ (prod_le_plus ys))
  exact (Nat.mul_lt_mul_of_pos_left big pos).not_ge (balance ▸ hn')

end TenResidual

namespace TenResidual

/-- A version with independently chosen caps, allowing overlap in the source supports. -/
theorem one_free_caps {A B y hi C : ℕ} {xs : List (ℕ × ℕ)} (F : Finset ℕ)
    (allp : ∀ x ∈ xs, x.1.Prime) (bases : ∀ q ∈ xs.map Prod.fst, q ∈ F)
    (hF : ∀ p ∈ F, p.Prime → p^(Nat.log p (hi+1)) ∣ C)
    (hB : ∀ p k : ℕ, p.Prime → p ∉ F → p^k ∣ B → p^k ∣ C)
    (upper : y ≤ hi) (balance : A*plusProd (y::xs.map value) = B * (y::xs.map value).prod) :
    y+1 ∣ C := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd ..).mpr
  intro p k hp hpk
  by_cases hf : p ∈ F
  · have hlog := Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) hpk).trans
      (by omega : y+1 ≤ hi+1))
    exact (pow_dvd_pow p hlog).trans (hF p hf hp)
  · have cop := (absent_coprime p hp xs allp (fun h => hf (bases _ h))).pow_left k
    exact hB p k hp hf (cop.dvd_of_dvd_mul_right (hpk.trans (one_free balance)))

theorem one_free_support {A B y p : ℕ} {xs : List (ℕ × ℕ)} (hp : p.Prime)
    (allp : ∀ x ∈ xs, x.1.Prime) (div : p ∣ y+1)
    (balance : A*plusProd (y::xs.map value) = B * (y::xs.map value).prod) :
    p ∣ B ∨ p ∈ xs.map Prod.fst := by
  by_cases h : p ∈ xs.map Prod.fst
  · exact Or.inr h
  · exact Or.inl ((absent_coprime p hp xs allp h).dvd_of_dvd_mul_right (div.trans (one_free balance)))

end TenResidual

end

section

namespace TenSearch

theorem Possible.res_balance {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    s.A * TenResidual.plusProd (xs.map val) = s.B * (xs.map val).prod := by
  simpa [TenResidual.plusProd,List.map_map, Function.comp_def] using h.balance

theorem Possible.primes_subset {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    s.A.primeFactors ⊆ (xs.map Prod.fst).toFinset := by
  intro p hp
  have pr := Nat.prime_of_mem_primeFactors hp
  have divides := (Nat.dvd_of_mem_primeFactors hp).trans
    (TenResidual.numerator_dvd h.cop h.res_balance)
  apply List.mem_toFinset.mpr
  by_contra absent
  have cop := TenResidual.absent_coprime p pr xs (fun u hu => (h.entries u hu).1) absent
  exact pr.coprime_iff_not_dvd.mp cop divides

theorem Possible.forced_subset {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    forced s ⊆ (xs.map Prod.fst).toFinset := by
  by_cases even : 2 ∣ s.used
  · simpa [forced, even] using h.primes_subset
  · rw [forced, if_neg even, Finset.insert_subset_iff]
    exact ⟨List.mem_toFinset.mpr (h.binary even), h.primes_subset⟩

theorem Possible.used_coprime {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) :
    s.A.Coprime s.used := by
  by_contra hbad
  obtain ⟨p,pr,ha,hu⟩ := (Nat.Prime.not_coprime_iff_dvd).mp hbad
  have hp := h.primes_subset (Nat.mem_primeFactors.mpr ⟨pr, ha, h.posA.ne'⟩)
  obtain ⟨v,hv,hp'⟩ := List.mem_map.mp (List.mem_toFinset.mp hp)
  exact h.unused v hv (hp' ▸ hu)

end TenSearch

end

section

/- Binary valuations for a residual unitary-divisor product. -/
namespace TenComponents

theorem odd_weights {ys : List ℕ} (odd : ∀ y ∈ ys, Odd y) :
    Odd ys.prod ∧ 0 < (ys.map (·+1)).prod ∧
      ys.length ≤ (ys.map (·+1)).prod.factorization 2 := by
  induction ys with
  | nil => simp
  | cons y ys ih =>
    obtain ⟨ho,hpos,hval⟩ := ih (fun z hz => odd z (List.mem_cons_of_mem _ hz))
    have yo := odd y (by simp)
    have hy : 1 ≤ (y+1).factorization 2 := by
      apply Nat.prime_two.factorization_pos_of_dvd (by omega)
      obtain ⟨s,hs⟩ := yo
      exact ⟨s+1,by omega⟩
    simp only [List.prod_cons,List.map_cons,List.length_cons]
    refine ⟨yo.mul ho,by positivity,?_⟩
    rw [Nat.factorization_mul (by omega) hpos.ne',Finsupp.add_apply]
    omega

theorem odd_tail {ys : List ℕ} {A B : ℕ} (ha : 0<A) (hb : 0<B)
    (odd : ∀ y ∈ ys, Odd y) (bal : A*(ys.map (·+1)).prod=B*ys.prod) :
    ys.length+A.factorization 2 ≤ B.factorization 2 := by
  obtain ⟨ho,hpos,hval⟩ := odd_weights odd
  have vz : ys.prod.factorization 2=0 :=
    Nat.factorization_eq_zero_of_not_dvd (fun h => ho.not_two_dvd_nat h)
  have eq := congrArg (fun x:ℕ => x.factorization 2) bal
  simp only [Nat.factorization_mul ha.ne' hpos.ne',
    Nat.factorization_mul hb.ne' ho.pos.ne',Finsupp.add_apply,vz,add_zero] at eq
  omega

theorem binary_head {ys : List ℕ} {A B a : ℕ} (ha : 0<A) (hb : 0<B) (ea : 0<a)
    (odd : ∀ y ∈ ys, Odd y)
    (bal : A*((2^a+1)*(ys.map (·+1)).prod)=B*(2^a*ys.prod)) :
    ys.length+A.factorization 2 ≤ a+B.factorization 2 := by
  have eq : (A*(2^a+1))*(ys.map (·+1)).prod=(B*2^a)*ys.prod := by simpa only [mul_assoc] using bal
  have bound := odd_tail (A:=A*(2^a+1)) (B:=B*2^a) (by positivity) (by positivity) odd eq
  have h2 : 2∣2^a := dvd_pow_self _ ea.ne'
  have hz : (2^a+1).factorization 2=0 := Nat.factorization_eq_zero_of_not_dvd (by omega)
  rw [Nat.factorization_mul ha.ne' (by positivity),Nat.factorization_mul hb.ne' (by positivity),
    Finsupp.add_apply,Finsupp.add_apply,hz,Nat.prime_two.factorization_pow,
    Finsupp.single_eq_same] at bound
  omega

end TenComponents

end

section

namespace TenSearch

theorem Possible.two_pow_dvd {s : St} {xs : List (ℕ×ℕ)} (h : Possible s xs)
    (hu : 2 ∣ s.used) : 2 ^ xs.length ∣ s.B := by
  have odd : ∀ y ∈ xs.map val, Odd y := by
    intro y hy
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hy
    have h2 : u.1 ≠ 2 := fun he => h.unused u hu' (he ▸ hu)
    exact ((h.entries u hu').1.odd_of_ne_two h2).pow
  have bal : s.A*((xs.map val).map (·+1)).prod=s.B*(xs.map val).prod := by
    simpa only [List.map_map,Function.comp_def] using h.balance
  have le := TenComponents.odd_tail h.posA h.posB odd bal
  simp only [List.length_map] at le
  exact (Nat.prime_two.pow_dvd_iff_le_factorization h.posB.ne').mpr (by omega)

theorem Possible.binary_head_bound {s : St} {xs : List (ℕ×ℕ)} {a : ℕ}
    (h : Possible s ((2,a)::xs)) : xs.length + s.A.factorization 2 ≤ a + s.B.factorization 2 := by
  have ea := (h.entries (2,a) (by simp)).2.1
  have nodup := h.nodup
  simp only [List.map_cons,List.nodup_cons] at nodup
  have odd : ∀ y ∈ xs.map val, Odd y := by
    intro y hy
    obtain ⟨u,hu',rfl⟩ := List.mem_map.mp hy
    have hn : u.1 ≠ 2 := fun he => nodup.1 (List.mem_map.mpr ⟨u,hu',he⟩)
    exact ((h.entries u (List.mem_cons_of_mem _ hu')).1.odd_of_ne_two hn).pow
  have bal : s.A*((2^a+1)*((xs.map val).map (·+1)).prod)=s.B*(2^a*(xs.map val).prod) := by
    simpa only [List.map_map,Function.comp_def,List.map_cons,List.prod_cons,val] using h.balance
  simpa only [List.length_map] using TenComponents.binary_head h.posA h.posB ea odd bal

end TenSearch

end

section

namespace TenSearch

theorem blocked_sound {k : ℕ} {s : St} {xs : List (ℕ × ℕ)}
    (h : Possible s xs) (len : xs.length = k+1) : blocked (k+1) s = false := by
  have hab : s.A < s.B := by
    cases xs with
    | nil => simp at len
    | cons u us =>
      apply TenResidual.res_lt (y := val u) (ys := us.map val) h.posA _ h.res_balance
      intro z hz
      obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
      exact pow_pos (h.entries v (List.mem_cons_of_mem _ hv)).1.pos _
  have hcard : (forced s).card ≤ k+1 := by
    calc
      _ ≤ (xs.map Prod.fst).toFinset.card := Finset.card_le_card h.forced_subset
      _ ≤ (xs.map Prod.fst).length := List.toFinset_card_le _
      _ = k+1 := by simpa using len
  have hpow (hu : 2 ∣ s.used) : 2 ^ (k+1) ∣ s.B := len ▸ h.two_pow_dvd hu
  simpa [blocked, Nat.not_le_of_lt hab, h.used_coprime.gcd_eq_one,
    Nat.not_lt_of_ge hcard] using hpow

end TenSearch

end

section

namespace TenSearch

theorem candidate_exp_le {p e hi : ℕ} (hp : p.Prime) (upper : p ^ e ≤ hi) :
    e ≤ hi.log2 := by
  rw [Nat.log2_eq_log_two]
  exact Nat.le_log_of_pow_le (by decide) ((Nat.pow_le_pow_left hp.two_le _).trans upper)

theorem candidate_minFac {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p ^ e).minFac = p := by
  rw [Nat.pow_minFac he.ne', hp.minFac_eq]

theorem candidate_pow_test {p e : ℕ} (hp : p.Prime) (he : 0 < e) :
    (p ^ e).minFac ^ Nat.log (p ^ e).minFac (p ^ e) = p ^ e := by
  rw [candidate_minFac hp he,Nat.log_pow hp.one_lt]

theorem forced_tail_subset {F : Finset ℕ} {p : ℕ} {bs : List ℕ}
    (h : F ⊆ (p :: bs).toFinset) (out : p ∉ F) : F ⊆ bs.toFinset := by
  intro q hq
  have hh : q ∈ p :: bs := List.mem_toFinset.mp (h hq)
  rcases List.mem_cons.mp hh with rfl | ht
  · exact False.elim (out hq)
  · exact List.mem_toFinset.mpr ht

theorem forced_tail_count {F : Finset ℕ} {p : ℕ} {bs : List ℕ}
    (h : F ⊆ (p :: bs).toFinset) (out : p ∉ F) : F.card ≤ bs.length :=
  (Finset.card_le_card (forced_tail_subset h out)).trans (List.toFinset_card_le _)

theorem forced_tail_covers {F : Finset ℕ} {p : ℕ} {bs : List ℕ}
    (h : F ⊆ (p :: bs).toFinset) (out : p ∉ F) (count : bs.length ≤ F.card) :
    ∀ q ∈ bs, q ∈ F := by
  have eq : F = bs.toFinset := Finset.eq_of_subset_of_card_le (forced_tail_subset h out)
    ((List.toFinset_card_le _).trans count)
  intro q hq
  rw [eq]
  exact List.mem_toFinset.mpr hq

end TenSearch

end

section

namespace TenSearch

theorem admissible_of_possible {s : St} {xs : List (ℕ×ℕ)} (h : Possible s xs)
    {p e : ℕ} (mem : (p,e) ∈ xs) : admissible s p (p^e) = true := by
  obtain ⟨hp,he,hbinary⟩ := h.entries (p,e) mem
  have hpow : 2 ≤ p ^ e := by
    calc
      2 ≤ p := hp.two_le
      _ = p^1 := (pow_one p).symm
      _ ≤ p^e := Nat.pow_le_pow_right hp.pos (by omega)
  have hb : p ≠ 2 ∨ 256 ≤ p^e := by
    by_cases h2 : p = 2
    · subst p
      right
      exact Nat.pow_le_pow_right (by decide : 0 < 2) (hbinary rfl)
    · exact Or.inl h2
  simpa [admissible] using And.intro (h.lower (p,e) mem)
    (And.intro hpow (And.intro (h.unused (p,e) mem) hb))

theorem candidateAt_mem {s : St} {p e : ℕ} (hp : p.Prime) (he : 0 < e)
    (ad : admissible s p (p^e) = true) : (p,p^e) ∈ candidateAt s (p^e) := by
  simp [candidateAt, candidate_minFac hp he, ad, Nat.log_pow hp.one_lt]

theorem forcedPowers_mem {s : St} {p e hi : ℕ} (hp : p.Prime)
    (ad : admissible s p (p^e) = true) (hhi : p^e ≤ hi) :
    (p,p^e) ∈ forcedPowers s hi p := by
  apply List.mem_filterMap.mpr
  refine ⟨e,List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_log_of_pow_le hp.one_lt hhi)),?_⟩
  simp [ad,hhi]

theorem enumerate_head {smooth : List ℕ → ℕ → List ℕ} {s : St} {p e hi : ℕ}
    {tail : List (ℕ×ℕ)} (h : Possible s ((p,e)::tail))
    (forced_in : forced s ⊆ (((p,e)::tail).map Prod.fst).toFinset)
    (hhi : p ^ e ≤ hi)
    (one_free : (∀ q ∈ tail.map Prod.fst, q ∈ forced s) →
      p^e+1 ∈ smooth ((forced s ∪ s.B.primeFactors).sort (· ≤ ·)) (hi+1)) :
    (p,p^e) ∈ enumerate smooth (tail.length + 1) hi s := by
  obtain ⟨hp,he,_⟩ := h.entries (p,e) (by simp)
  have ad := admissible_of_possible h (show (p,e) ∈ (p,e)::tail by simp)
  have hit := candidateAt_mem hp he ad
  have fl : ∀ hpf : p ∈ forced s, (p,p^e) ∈ ((forced s).sort (· ≤ ·)).flatMap (forcedPowers s hi) := by
    intro hpf
    exact List.mem_flatMap.mpr ⟨p,by simpa using hpf,forcedPowers_mem hp ad hhi⟩
  have fs : forced s ⊆ (p::tail.map Prod.fst).toFinset := forced_in
  unfold enumerate
  dsimp only
  split
  · rename_i small
    apply fl
    by_contra no
    have ht := forced_tail_count fs no
    simp only [List.length_map] at ht
    omega
  · split
    · rename_i exactSize
      by_cases hpF : p ∈ forced s
      · exact List.mem_append_left _ (fl hpF)
      · apply List.mem_append_right
        apply List.mem_flatMap.mpr
        have hall := forced_tail_covers fs hpF (by simp; omega)
        exact ⟨p^e+1,one_free hall,by simpa using hit⟩
    · apply List.mem_flatMap.mpr
      have lo : s.lo ≤ p^e := h.lower (p,e) (by simp)
      exact ⟨p^e,List.mem_range'_1.mpr ⟨lo,by omega⟩,hit⟩

end TenSearch

end

section

namespace TenSearch

theorem forced_all_prime {s : St} {q : ℕ} (mem : q ∈ forced s) : q.Prime := by
  unfold forced at mem
  split at mem
  · exact (Nat.mem_primeFactors.mp mem).1
  · rcases Finset.mem_insert.mp mem with rfl | mem
    · exact Nat.prime_two
    · exact (Nat.mem_primeFactors.mp mem).1

theorem allforced_smooth_successor {s : St} {p e hi : ℕ} {tail : List (ℕ × ℕ)}
    (h : Possible s ((p,e)::tail)) (hhi : p^e ≤ hi)
    (all : ∀ q ∈ tail.map Prod.fst, q ∈ forced s) :
    p^e+1 ∈ USmooth.products ((forced s ∪ s.B.primeFactors).sort (· ≤ ·)) (hi+1) := by
  apply USmooth.mem_products (by omega) (by omega)
  · intro q mem
    have hq : q ∈ forced s ∪ s.B.primeFactors := by simpa using mem
    rcases Finset.mem_union.mp hq with hf | hb
    · exact forced_all_prime hf
    · exact (Nat.mem_primeFactors.mp hb).1
  · intro q prime dvd
    have allp (x : ℕ × ℕ) (hx : x ∈ tail) : x.1.Prime :=
      (h.entries x (List.mem_cons_of_mem _ hx)).1
    have bal : s.A * TenResidual.plusProd (p^e :: tail.map TenResidual.value) =
        s.B * (p^e :: tail.map TenResidual.value).prod := by
      have heq : (val : ℕ × ℕ → ℕ) = TenResidual.value := rfl
      simpa [TenResidual.plusProd, heq, Function.comp_def, TenResidual.value] using h.balance
    have hd := TenResidual.one_free_support prime allp dvd bal
    have hf : q ∈ forced s ∪ s.B.primeFactors := by
      rcases hd with hB | ht
      · exact Finset.mem_union_right _ (prime.mem_primeFactors hB h.posB.ne')
      · exact Finset.mem_union_left _ (all q ht)
    simpa using hf

theorem enumerate_cover {s : St} {p e hi k : ℕ} {tail : List (ℕ×ℕ)}
    (h : Possible s ((p,e)::tail)) (hlen : tail.length = k) (hhi : p^e ≤ hi) :
    (p,p^e) ∈ enumerate USmooth.products (k+1) hi s := by
  subst k
  exact enumerate_head h h.forced_subset hhi (allforced_smooth_successor h hhi)

end TenSearch

end

section

open Finset
namespace TenLedger
open TenPrimeEulerProduct

abbrev ones (n : ℕ) := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
abbrev odds (n : ℕ) := n.primeFactors.erase 2
abbrev reps (n : ℕ) := odds n \ ones n
abbrev weight (n t p : ℕ) := (1+p^n.factorization p).factorization t

lemma balance {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p^n.factorization p) = 2*n := by
  rw [← sum_udiv_eq_prod hn.2.ne']
  exact (sum_udiv_of_isUnitaryPerfect hn).2

lemma val_sum {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (t : ℕ) :
    ∑ p ∈ n.primeFactors, weight n t p = (2:ℕ).factorization t + n.factorization t := by
  have h := congrArg (fun x : ℕ => x.factorization t) (balance hn)
  simpa only [Nat.factorization_prod (fun p (_ : p ∈ n.primeFactors) => by positivity :
    ∀ p ∈ n.primeFactors, 1 + p ^ n.factorization p ≠ 0), Finsupp.finsetSum_apply,
      Nat.factorization_mul two_ne_zero hn.2.ne',Finsupp.add_apply] using h

lemma odd_entry {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ odds n) :
    p.Prime ∧ 3 ≤ p ∧ 1 ≤ n.factorization p := by
  obtain ⟨hne,hm⟩ := mem_erase.mp hp
  have pp := Nat.prime_of_mem_primeFactors hm
  have := pp.two_le
  exact ⟨pp,by omega, pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hm)⟩

lemma ones_subset (n : ℕ) : ones n ⊆ odds n := fun _ hp =>
  mem_erase.mpr ⟨(mem_filter.mp hp).2.1,(mem_filter.mp hp).1⟩

lemma weight_pos {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : p ∈ odds n) :
    1 ≤ weight n 2 p := by
  obtain ⟨pp,p3,_⟩ := odd_entry hn hp
  apply Nat.prime_two.factorization_pos_of_dvd (by positivity)
  obtain ⟨s,h⟩ := (pp.odd_of_ne_two (by omega)).pow (n:=n.factorization p)
  exact ⟨s+1,by omega⟩

lemma ten_general {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ht : n.primeFactors.card=10) :
    8 ≤ n.factorization 2 ∧ (reps n).card + (ones n).card=9 := by
  have hge : 9 ≤ (odds n).card := by
    by_cases h : 2 ∈ n.primeFactors
    · simp [odds,card_erase_of_mem h,ht]
    · simp [odds,erase_eq_of_notMem h,ht]
  have v := val_sum hn 2
  rw [Nat.prime_two.factorization_self] at v
  have lb := Finset.sum_le_sum (s:=odds n) (f:=fun _ => 1) (g:=weight n 2) fun q hq => weight_pos hn hq
  simp only [sum_const,smul_eq_mul,mul_one] at lb
  have ub : (∑ q ∈ odds n,weight n 2 q) ≤ ∑q ∈ n.primeFactors,weight n 2 q :=
    Finset.sum_le_sum_of_subset (Finset.erase_subset ..)
  have ha : 8 ≤ n.factorization 2 := by omega
  have h2 : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have h9 : (odds n).card=9 := by simp [odds,card_erase_of_mem h2,ht]
  exact ⟨ha,(card_sdiff_add_card_eq_card (ones_subset n)).trans h9⟩

end TenLedger

namespace TenComponents
open TenPrimeEulerProduct

theorem sorted_components {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hten : n.primeFactors.card = 10) :
    ∃ xs : List (ℕ × ℕ), xs.length = 10 ∧
      xs.Pairwise (fun u v => u.1^u.2 < v.1^v.2) ∧
      (xs.map Prod.fst).Nodup ∧
      (∀ u ∈ xs, u.1.Prime ∧ 0 < u.2 ∧ (u.1 = 2 → 8 ≤ u.2)) ∧
      2 ∈ xs.map Prod.fst ∧ (xs.map (fun v => v.1^v.2 + 1)).prod =
        2 * (xs.map (fun v => v.1^v.2)).prod := by
  classical
  let c (p : ℕ) := p ^ n.factorization p
  let B := n.primeFactors.image c
  let ys := B.sort (· ≤ ·)
  let pair (y : ℕ) := (y.minFac,n.factorization y.minFac)
  let xs := ys.map pair
  have he {p : ℕ} (hp : p ∈ n.primeFactors) : 0 < n.factorization p :=
    (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  have fac {p : ℕ} (hp : p ∈ n.primeFactors) : (c p).minFac = p :=
    (Nat.prime_of_mem_primeFactors hp).pow_minFac (he hp).ne'
  have hcinj : Set.InjOn c (n.primeFactors : Set ℕ) := by
    intro p hp q hq h
    exact (fac hp).symm.trans ((congrArg Nat.minFac h).trans (fac hq))
  have source {y : ℕ} (hy : y ∈ ys) : ∃ p ∈ n.primeFactors, c p = y := by
    exact mem_image.mp ((B.mem_sort _).mp hy)
  have restore {y : ℕ} (hy : y ∈ ys) : (pair y).1 ^ (pair y).2 = y := by
    obtain ⟨p,hp,rfl⟩ := source hy
    simp [pair,fac hp,c]
  have unmap : xs.map (fun u => u.1^u.2) = ys := by
    change (ys.map pair).map _ = ys
    rw [List.map_map]
    exact (List.map_congr_left (g:=id) (fun _ hy => restore hy)).trans (List.map_id ys)
  have hlen : xs.length = 10 := by simp [xs,ys,B,card_image_of_injOn hcinj,hten]
  have hmono : xs.Pairwise (fun u v => u.1 ^ u.2 < v.1 ^ v.2) := by
    have h : (xs.map (fun u => u.1^u.2)).Pairwise (· < ·) := by
      rw [unmap]
      exact B.sortedLT_sort.pairwise
    exact List.pairwise_map.mp h
  have hbase {u : ℕ × ℕ} (hu : u ∈ xs) : u.1 ∈ n.primeFactors ∧ n.factorization u.1=u.2 := by
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
    obtain ⟨p,hp,rfl⟩ := source hy
    simpa [pair, fac hp] using hp
  have hnodup : (xs.map Prod.fst).Nodup := by
    change (xs.map Prod.fst).Pairwise (· ≠ ·)
    apply List.pairwise_map.mpr
    apply hmono.imp_of_mem
    intro u v hu hv h refusal
    obtain ⟨_,eu⟩ := hbase hu
    obtain ⟨_,ev⟩ := hbase hv
    change u.1=v.1 at refusal
    rw [← eu,← ev,refusal] at h
    exact (lt_irrefl _ h)
  have a8 := (TenLedger.ten_general hn hten).1
  have two : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization,Finsupp.mem_support_iff]; omega
  have two_pair : pair (c 2) ∈ xs :=
    List.mem_map.mpr ⟨c 2,(B.mem_sort _).mpr (mem_image_of_mem _ two),rfl⟩
  refine ⟨xs,hlen,hmono,hnodup,?_,?_,?_⟩
  · intro u hu
    obtain ⟨hp,eu⟩ := hbase hu
    exact ⟨Nat.prime_of_mem_primeFactors hp,eu ▸ he hp,fun two' => by
      rw [← eu,two']; exact a8⟩
  · exact List.mem_map.mpr ⟨_,two_pair,show (c 2).minFac=2 from fac two⟩
  · have hs (g : ℕ → ℕ) : (ys.map g).prod = ∏p∈n.primeFactors,g (c p) := by
      rw [← List.prod_toFinset g (B.sort_nodup _)]
      simp only [sort_toFinset]
      exact prod_image hcinj
    have hplus : xs.map (fun v => v.1^v.2+1) = ys.map (fun y => y+1) := by
      exact (List.map_map (f:=fun u : ℕ × ℕ => u.1^u.2) (g:=fun y => y+1)).symm.trans (congrArg (List.map (fun y => y+1)) unmap)
    rw [hplus,unmap,hs]
    have hp : ys.prod = n := by
      have hh := hs id
      simpa [c,prod_primeFactors_pow_self hn.2.ne'] using hh
    rw [hp]
    simpa [c,add_comm] using TenLedger.balance hn

end TenComponents

namespace TenSearch

theorem root_possible {n:ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hten : n.primeFactors.card=10) :
    ∃ xs : List (ℕ×ℕ), xs.length=10 ∧ Possible ⟨1,2,2,1⟩ xs := by
  obtain ⟨xs,len,sorted,nodup,entries,two,bal⟩ := TenComponents.sorted_components hn hten
  refine ⟨xs,len,⟨by decide,by decide,by decide,entries,sorted,nodup,?_,?_,fun _ => two,?_⟩⟩
  · intro u hu
    obtain ⟨pp,ep,_⟩ := entries u hu
    exact (pp.two_le.trans (Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self u.1 ep.ne')))
  · intro u hu
    exact (entries u hu).1.not_dvd_one
  · simpa only [one_mul] using bal

end TenSearch

end

section

/- Soundness of the search branches and reduction of the ten-prime case to the initial search. -/

namespace TenSearch

theorem run_sound_of_bounds
    (last : ∀ {s p e}, Possible s [(p,e)] → (p,p^e) ∈ candidateAt s (s.A/(s.B-s.A)))
    (upper_sound : ∀ {s p e hi xs}, Possible s ((p,e)::xs) →
       upperOK (xs.length+1) hi s = true → p^e ≤ hi)
    {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs) (hr : run xs.length s = true) : False := by
  apply run_excludes blocked_sound ?_ h hr
  intro k s p e xs hyp hlen _hblock hg
  subst k
  cases xs with
  | nil => simpa [choices] using last hyp
  | cons u us =>
    have hk : (u::us).length + 1 ≠ 1 := by simp
    have good : upperOK ((u::us).length+1) (upper ((u::us).length+1) s) s = true := by
      simp only [guard, Bool.or_eq_true, beq_iff_eq] at hg
      exact hg.resolve_left hk
    simpa only [choices,if_neg hk] using enumerate_cover hyp rfl (upper_sound hyp good)

theorem ten_prime_of_run
    (sound : ∀ {s xs}, Possible s xs → run xs.length s = true → False)
    (certificate : run 10 initial = true)
    {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) : n.primeFactors.card ≠ 10 := by
  intro hten
  obtain ⟨xs,hlen,hp⟩ := root_possible hn hten
  exact sound hp (by simpa only [hlen,initial] using certificate)

end TenSearch

end

section

namespace TenSearch

theorem floorVal_le {p e f lo : ℕ} (pr : p.Prime) (he : e ≤ f) (hv : lo ≤ p^f) :
    floorVal p e lo ≤ p^f :=
  Nat.pow_le_pow_right pr.pos (max_le he (Nat.clog_le_of_le_pow hv))

theorem align_floors {req xs : List (ℕ × ℕ)} {free lo : ℕ}
    (unique : (req.map Prod.fst).Nodup)
    (witness : ∀ u ∈ req, ∃ f, (u.1,f) ∈ xs ∧ u.2 ≤ f)
    (low : ∀ u ∈ xs, lo ≤ val u) (pr : ∀ u ∈ xs, u.1.Prime)
    (size : xs.length = req.length + free) :
    ∃ ys, xs.Perm ys ∧ List.Forall₂ (· ≤ ·) (upperVals req free lo) (ys.map val) := by
  induction req generalizing xs with
  | nil =>
    refine ⟨xs, .refl _, ?_⟩
    simp only [List.length_nil, zero_add] at size
    simp only [upperVals, List.map_nil, List.nil_append, ← size]
    clear pr witness unique size
    induction xs with
    | nil => exact .nil
    | cons a xs ih => exact .cons (low a (by simp)) (ih fun v hv => low v (by simp [hv]))
  | cons a req ih =>
    obtain ⟨p,e⟩ := a
    obtain ⟨f, hf, hef⟩ := witness (p,e) (by simp)
    have nod := List.nodup_cons.mp unique
    have other (v : ℕ × ℕ) (hv : v ∈ req) : v.1 ≠ p := by
      intro eq
      exact nod.1 (List.mem_map.mpr ⟨v,hv,eq⟩)
    have hw (u : ℕ × ℕ) (hu : u ∈ req) : ∃ g, (u.1,g) ∈ xs.erase (p,f) ∧ u.2 ≤ g := by
      obtain ⟨g,hg,hle⟩ := witness u (List.mem_cons_of_mem _ hu)
      have hne : (u.1,g) ≠ (p,f) := fun eq => other u hu (congrArg Prod.fst eq)
      exact ⟨g,(List.mem_erase_of_ne hne).mpr hg,hle⟩
    have hsize : (xs.erase (p,f)).length = req.length + free := by
      rw [List.length_erase_of_mem hf]
      simp only [List.length_cons] at size
      omega
    obtain ⟨ys,perm,rel⟩ := ih nod.2 hw (fun u hu => low u (List.mem_of_mem_erase hu))
      (fun u hu => pr u (List.mem_of_mem_erase hu)) hsize
    refine ⟨(p,f)::ys, (List.perm_cons_erase hf).trans (perm.cons _), ?_⟩
    exact .cons (floorVal_le (p := p) (e := e) (f := f) (pr (p,f) hf) hef (low (p,f) hf)) rel

theorem forced_floor_upper {A B : ℕ} {req xs : List (ℕ × ℕ)} {free lo : ℕ}
    (unique : (req.map Prod.fst).Nodup)
    (witness : ∀ u ∈ req, ∃ f, (u.1,f) ∈ xs ∧ u.2 ≤ f)
    (low : ∀ u ∈ xs, lo ≤ val u) (pr : ∀ u ∈ xs, u.1.Prime)
    (size : xs.length = req.length + free)
    (balance : A * TenResidual.plusProd (xs.map val) = B * (xs.map val).prod) :
    B * (upperVals req free lo).prod ≤ A * TenResidual.plusProd (upperVals req free lo) := by
  obtain ⟨ys,perm,rel⟩ := align_floors unique witness low pr size
  have vp := perm.map val
  have pp := (vp.map (·+1)).prod_eq
  have bal : A * TenResidual.plusProd (ys.map val) = B * (ys.map val).prod := by
    simpa only [TenResidual.plusProd, ← vp.prod_eq, ← pp] using balance
  apply TenResidual.lower_bounds rel _ bal
  intro z hz
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hz
  exact pow_pos (pr v (perm.mem_iff.mpr hv)).pos _

theorem Possible.req_witness {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs)
    {p : ℕ} (mem : p ∈ forced s) :
    ∃ f, (p,f) ∈ xs ∧ max (if p=2 then 8 else 1) (s.A.factorization p) ≤ f := by
  have src : p ∈ s.A.primeFactors ∨ p = 2 ∧ ¬2 ∣ s.used := by
    unfold forced at mem
    split at mem
    · exact Or.inl mem
    · rcases Finset.mem_insert.mp mem with eq | hd
      · exact Or.inr ⟨eq,by assumption⟩
      · exact Or.inl hd
  rcases src with ha | ⟨rfl,hu⟩
  · obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp ha
    have bal : s.A * TenResidual.plusProd (xs.map TenResidual.value) = s.B *
        (xs.map TenResidual.value).prod := by
      change s.A * TenResidual.plusProd (xs.map val) = s.B * (xs.map val).prod
      simpa only [TenResidual.plusProd, List.map_map, Function.comp_def] using h.balance
    have hv := pr.factorization_pos_of_dvd h.posA.ne' hd
    have d := (Nat.ordProj_dvd s.A p).trans (TenResidual.numerator_dvd h.cop bal)
    obtain ⟨f,hf,hle⟩ := TenResidual.forced_exponent pr hv xs (fun v hmem => (h.entries v hmem).1) h.nodup d
    have ent := (h.entries (p,f) hf).2
    refine ⟨f,hf,max_le ?_ hle⟩
    split
    · exact ent.2 (by assumption)
    · exact ent.1
  · obtain ⟨v,hv,hp⟩ := List.mem_map.mp (h.binary hu)
    obtain ⟨p,f⟩ := v
    change p = 2 at hp
    subst p
    by_cases ha : 2 ∣ s.A
    · have bal : s.A * TenResidual.plusProd (xs.map TenResidual.value) = s.B *
          (xs.map TenResidual.value).prod := by
        change s.A * TenResidual.plusProd (xs.map val) = s.B * (xs.map val).prod
        simpa only [TenResidual.plusProd, List.map_map, Function.comp_def] using h.balance
      have hpos := Nat.prime_two.factorization_pos_of_dvd h.posA.ne' ha
      have d := (Nat.ordProj_dvd s.A 2).trans (TenResidual.numerator_dvd h.cop bal)
      obtain ⟨g,hg,hle⟩ := TenResidual.forced_exponent Nat.prime_two hpos xs (fun v hm => (h.entries v hm).1) h.nodup d
      exact ⟨g,hg,max_le (by simpa using (h.entries _ hg).2.2 rfl) hle⟩
    · exact ⟨f,hv,by simpa [Nat.factorization_eq_zero_of_not_dvd ha] using (h.entries _ hv).2.2 rfl⟩

end TenSearch

namespace TenSearch

theorem Possible.bound_allows {s : St} {xs : List (ℕ × ℕ)} (h : Possible s xs)
    {lo : ℕ} (hlo : ∀ u ∈ xs, lo ≤ val u) :
    boundAllows (req s) (xs.length - (req s).length) lo s = true := by
  have hsub : forced s ⊆ (xs.map Prod.fst).toFinset := by
    intro p hp
    obtain ⟨f,mem,_⟩ := h.req_witness hp
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(p,f),mem,rfl⟩)
  have hlen : (req s).length ≤ xs.length := by
    simpa [req] using (Finset.card_le_card hsub).trans (List.toFinset_card_le (xs.map Prod.fst))
  have hnod : ((req s).map Prod.fst).Nodup := by
    simpa [req, List.map_map, Function.comp_def] using (forced s).sort_nodup (· ≤ ·)
  have hw (u : ℕ × ℕ) (hu : u ∈ req s) : ∃ f, (u.1,f) ∈ xs ∧ u.2 ≤ f := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    exact h.req_witness ((forced s).mem_sort (· ≤ ·) |>.mp hp)
  have bal : s.A*TenResidual.plusProd (xs.map val) = s.B*(xs.map val).prod := by
    simpa only [TenResidual.plusProd,List.map_map,Function.comp_def] using h.balance
  exact decide_eq_true (forced_floor_upper hnod hw hlo (fun u hu => (h.entries _ hu).1) (by omega) bal)

theorem Possible.upperOK_le {s : St} {xs : List (ℕ × ℕ)} {p e hi : ℕ}
    (h : Possible s ((p,e)::xs)) (guard : upperOK (xs.length+1) hi s = true) : p^e ≤ hi := by
  by_contra! above
  have hl : ∀ u ∈ (p,e)::xs, hi+1 ≤ val u := by
    intro u hu
    rcases List.mem_cons.mp hu with rfl | hu
    · exact above
    · have h' := (List.pairwise_cons.mp h.sorted).1 u hu
      change p^e < val u at h'
      omega
  have positive := h.bound_allows hl
  simp only [List.length_cons] at positive
  simp [upperOK, positive] at guard

end TenSearch

end

section

namespace TenSearch

theorem terminal_mem {s : St} {p e : ℕ} (h : Possible s [(p,e)]) :
    (p,p^e) ∈ candidateAt s (s.A/(s.B-s.A)) := by
  have m : (p,e) ∈ [(p,e)] := by simp
  obtain ⟨hp,he,_⟩ := h.entries (p,e) m
  have balance : s.A*(p^e+1) = s.B*(p^e) := by simpa [val] using h.balance
  have lt : s.A < s.B := by
    by_contra! hle
    have hmul := Nat.mul_le_mul_right (p^e) hle
    rw [Nat.mul_add, Nat.mul_one] at balance
    have hpos := h.posA
    omega
  have div := (TenResidual.singleton_exact lt balance).2
  rw [← div]
  exact candidateAt_mem hp he (admissible_of_possible h m)

end TenSearch

end

section

/- Exhaustiveness of the recursive search and its application at the initial state. -/

namespace TenSearch

theorem run_sound {s : St} {xs : List (ℕ × ℕ)}
    (h : Possible s xs) (hr : run xs.length s = true) : False :=
  run_sound_of_bounds terminal_mem Possible.upperOK_le h hr

theorem ten_prime (certificate : run 10 initial = true) {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) : n.primeFactors.card ≠ 10 :=
  ten_prime_of_run run_sound certificate hn

end TenSearch

end

section

namespace TenSearch

structure Numerics where
  minFac : ℕ → ℕ
  factors : ℕ → List ℕ
  sort : List ℕ → List ℕ

structure Numerics.Valid (c : Numerics) : Prop where
  mf : ∀ n, c.minFac n = n.minFac
  fac : ∀ n, c.factors n = n.primeFactorsList
  sorted : ∀ xs, c.sort xs = xs.toFinset.sort (· ≤ ·)

namespace Numerics

def forcedList (c : Numerics) (s : St) : List ℕ :=
  c.sort (if 2 ∣ s.used then c.factors s.A else 2 :: c.factors s.A)

def blocked (f : List ℕ) (k : ℕ) (s : St) : Bool :=
  decide (s.B ≤ s.A ∨ s.A.gcd s.used ≠ 1 ∨ k < f.length ∨
    (2 ∣ s.used ∧ ¬ 2^k ∣ s.B))

def candidateAt (c : Numerics) (s : St) (y : ℕ) : List (ℕ × ℕ) :=
  let p := c.minFac y
  if admissible s p y && p ^ Nat.log p y == y then [(p,y)] else []

def enumerate (c : Numerics) (f : List ℕ) (k hi : ℕ) (s : St) : List (ℕ × ℕ) :=
  let fixed := f.flatMap (forcedPowers s hi)
  if k ≤ f.length then fixed
  else if k = f.length+1 then
    let sup := c.sort (f ++ c.factors s.B)
    fixed ++ (USmooth.products sup (hi+1)).flatMap (fun z => c.candidateAt s (z-1))
  else
    (List.range' s.lo (hi+1-s.lo)).flatMap (c.candidateAt s)

def req (c : Numerics) (f : List ℕ) (s : St) : List (ℕ × ℕ) :=
  f.map (fun p => (p, max (if p = 2 then 8 else 1) ((c.factors s.A).count p)))

def upper (f : List (ℕ × ℕ)) (k : ℕ) (s : St) : ℕ :=
  let test := fun x => boundAllows f (k-f.length) x s
  if !test s.lo then s.lo-1
  else
    let cap := max s.lo ((2^k-1)*s.A/(s.B-s.A)+1)
    bisect test (Nat.log2 cap+2) s.lo cap

def run (c : Numerics) : ℕ → St → Bool
  | 0,s => s.A != s.B
  | k+1,s =>
    let f := c.forcedList s
    blocked f (k+1) s ||
      (if k = 0 then (c.candidateAt s (s.A/(s.B-s.A))).all (fun py => c.run k (next s py.1 py.2))
       else
         let r := c.req f s
         let hi := upper r (k+1) s
         !boundAllows r (k+1-r.length) (hi+1) s &&
           (c.enumerate f (k+1) hi s).all (fun py => c.run k (next s py.1 py.2)))

end Numerics
end TenSearch

end

section

namespace TenSearch
namespace Numerics

variable {c : Numerics} (hc : c.Valid)
include hc

theorem forcedList_eq (s : St) : c.forcedList s = (forced s).sort (·≤·) := by
  simp only [forcedList, hc.sorted, hc.fac, forced]
  split <;> simp only [List.toFinset_cons, Nat.primeFactors]

theorem blocked_eq (s : St) (k : ℕ) : blocked (c.forcedList s) k s = TenSearch.blocked k s := by
  simp only [Numerics.blocked, TenSearch.blocked, forcedList_eq hc, Finset.length_sort]

theorem candidateAt_eq (s : St) : c.candidateAt s = TenSearch.candidateAt s := by
  funext y
  simp [candidateAt, TenSearch.candidateAt, hc.mf]

theorem enumerate_eq (s : St) (k hi : ℕ) :
    c.enumerate (c.forcedList s) k hi s = TenSearch.enumerate USmooth.products k hi s := by
  simp only [enumerate, TenSearch.enumerate, forcedList_eq hc, Finset.length_sort,
    hc.sorted,hc.fac,candidateAt_eq hc, List.toFinset_append, Finset.sort_toFinset, Nat.primeFactors]

theorem req_eq (s : St) : c.req (c.forcedList s) s = TenSearch.req s := by
  simp only [req, TenSearch.req, forcedList_eq hc, hc.fac, Nat.primeFactorsList_count_eq]

theorem run_eq (k : ℕ) (s : St) : c.run k s = TenSearch.run k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    simp only [run, TenSearch.run, ih, blocked_eq hc, candidateAt_eq hc, enumerate_eq hc, req_eq hc]
    by_cases h : k = 0
    · subst k
      simp [TenSearch.guard, choices]
    · have h' : k+1 ≠ 1 := by omega
      have hb : (k+1 == 1) = false := beq_eq_false_iff_ne.mpr h'
      simp only [h, if_false, TenSearch.guard, hb, h', Bool.false_or, choices]
      rfl

end Numerics

end TenSearch

end

section

namespace TenSearch.Fast

def minFacAux (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | fuel+1, k =>
    if n < k*k then n
    else if n % k = 0 then k
    else minFacAux n fuel (k+2)

def minFac (n : ℕ) : ℕ :=
  if n % 2 = 0 then 2 else minFacAux n n 3

theorem minFacAux_eq (n fuel k : ℕ) (bound : n < k+fuel) :
    minFacAux n fuel k = n.minFacAux k := by
  induction fuel generalizing k with
  | zero =>
    have hk : 0 < k := by omega
    have hn : n < k*k := lt_of_lt_of_le (by omega : n < k) (Nat.le_mul_of_pos_right _ hk)
    rw [Nat.minFacAux]
    simp [minFacAux,hn]
  | succ fuel ih =>
    rw [Nat.minFacAux]
    simp only [minFacAux, ← Nat.dvd_iff_mod_eq_zero]
    split
    · rfl
    · split
      · rfl
      · exact ih (k+2) (by omega)

@[simp] theorem minFac_eq (n : ℕ) : minFac n = n.minFac := by
  rw [minFac,Nat.minFac_eq]
  simp only [← Nat.dvd_iff_mod_eq_zero]
  split
  · rfl
  · exact minFacAux_eq n n 3 (by omega)

end TenSearch.Fast

end

section

namespace TenSearch.Fast

/-- Structural fuel avoids executing the well-founded recursion in primeFactorsList. -/
def factorLoop (smallest : ℕ → ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, n =>
    if n < 2 then [] else
      let p := smallest n
      p :: factorLoop smallest k (n / p)

theorem factorLoop_eq (smallest : ℕ → ℕ) (correct : ∀ n, smallest n = n.minFac)
    (fuel n : ℕ) (enough : n ≤ fuel) :
    factorLoop smallest fuel n = n.primeFactorsList := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := by omega
    simp [hn, factorLoop]
  | succ k ih =>
    rcases n with _ | (_ | n)
    · simp [factorLoop]
    · simp [factorLoop]
    · have hp : 1 < (n+2).minFac := (Nat.minFac_prime (by omega : n+2 ≠ 1)).one_lt
      have dec : (n+2)/(n+2).minFac < n+2 := Nat.div_lt_self (by omega) hp
      change n+2 ≤ k+1 at enough
      have hk : (n+2)/(n+2).minFac ≤ k := by omega
      rw [factorLoop, if_neg (by omega), correct, Nat.primeFactorsList_add_two]
      exact congrArg (List.cons _) (ih _ hk)

end TenSearch.Fast

end

section

namespace TenSearch.Fast

def factors (n : ℕ) : List ℕ := factorLoop minFac n n

@[simp] theorem factors_eq (n : ℕ) : factors n = n.primeFactorsList :=
  factorLoop_eq minFac minFac_eq n n (Nat.le_refl _)

def exponent (n p : ℕ) : ℕ := (factors n).count p

@[simp] theorem exponent_eq (n p : ℕ) : exponent n p = n.factorization p := by
  rw [exponent, factors_eq, Nat.primeFactorsList_count_eq]

end TenSearch.Fast

end

section

namespace TenSearch.Fast

def sorted (xs : List ℕ) : List ℕ := xs.dedup.insertionSort (· ≤ ·)

theorem sorted_eq (xs : List ℕ) : sorted xs = xs.toFinset.sort (· ≤ ·) := by
  have perm : xs.dedup.Perm (xs.toFinset.sort (· ≤ ·)) := by
    apply (List.perm_ext_iff_of_nodup (List.nodup_dedup _) (Finset.sort_nodup ..)).mpr
    intro x
    simp
  exact ((List.perm_insertionSort (· ≤ ·) xs.dedup).trans perm).eq_of_pairwise'
    (List.pairwise_insertionSort ..) (Finset.pairwise_sort ..)

end TenSearch.Fast

end

section

namespace TenSearch
def fast : Numerics := ⟨Fast.minFac,Fast.factors,Fast.sorted⟩
theorem fast_valid : fast.Valid := ⟨Fast.minFac_eq,Fast.factors_eq,Fast.sorted_eq⟩
end TenSearch

end

section

namespace TenSearch

theorem root_checked (h : fast.run 10 initial = true) : run 10 initial = true := by
  rw [← Numerics.run_eq fast_valid]
  exact h

end TenSearch

end

section

/- Separate selected expensive children of a search state into independent proof obligations. -/

namespace TenSearch.Numerics

def runRemaining (c : Numerics) (k : ℕ) (s : St) (heavy : List (ℕ × ℕ)) : Bool :=
  let visit := fun py : ℕ × ℕ =>
    if py ∈ heavy then true else c.run k (next s py.1 py.2)
  let f := c.forcedList s
  blocked f (k+1) s ||
    (if k = 0 then (c.candidateAt s (s.A/(s.B-s.A))).all visit
     else
       let r := c.req f s
       let hi := upper r (k+1) s
       !boundAllows r (k+1-r.length) (hi+1) s &&
         (c.enumerate f (k+1) hi s).all visit)

theorem run_split (c : Numerics) {k : ℕ} {s : St} {heavy : List (ℕ × ℕ)}
    (cheap : c.runRemaining k s heavy = true)
    (large : ∀ py ∈ heavy, c.run k (next s py.1 py.2) = true) :
    c.run (k+1) s = true := by
  have eq (py : ℕ × ℕ) :
      (if py ∈ heavy then true else c.run k (next s py.1 py.2)) =
      c.run k (next s py.1 py.2) := by
    by_cases h : py ∈ heavy
    · simp [h, large py h]
    · simp [h]
  simpa only [runRemaining, eq, run] using cheap

end TenSearch.Numerics

end

section

namespace TenSearch
namespace SplitCertificate

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch1 : Numerics.run fast 3 ⟨6341525504, 6341526215, 11384, 1731236656695⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch2 : Numerics.run fast 3 ⟨6374948864, 6374952515, 11444, 1740362036595⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch3 : Numerics.run fast 3 ⟨6408372224, 6408378815, 11504, 1749487416495⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch4 : Numerics.run fast 3 ⟨6435110912, 6435119855, 11552, 1756787720415⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch5 : Numerics.run fast 3 ⟨6405029888, 6405036185, 11498, 1748574878505⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch6 : Numerics.run fast 3 ⟨6455164928, 6455175635, 11588, 1762262948355⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch7 : Numerics.run fast 3 ⟨1305739264, 1305742699, 11720, 1782338784135⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch8 : Numerics.run fast 4 ⟨557056, 557105, 1664, 152089665⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(11383,11383), (11443,11443), (11503,11503), (11551,11551), (11497,11497), (11587,11587), (11719,11719)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h
    · subst py
      exact branch1
    · subst py
      exact branch2
    · subst py
      exact branch3
    · subst py
      exact branch4
    · subst py
      exact branch5
    · subst py
      exact branch6
    · subst py
      exact branch7

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch9 : Numerics.run fast 3 ⟨75846656, 75846665, 8714, 1387311349515⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch10 : Numerics.run fast 3 ⟨15179776, 15179779, 8720, 1388266688445⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch11 : Numerics.run fast 3 ⟨76055552, 76055585, 8738, 1391132705235⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch12 : Numerics.run fast 3 ⟨15284224, 15284239, 8780, 1397820077745⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch13 : Numerics.run fast 3 ⟨77152256, 77152415, 8864, 1411194822765⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch14 : Numerics.run fast 4 ⟨8704, 8705, 1742, 159223155⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(8713,8713), (8719,8719), (8737,8737), (8779,8779), (8863,8863)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    · subst py
      exact branch9
    · subst py
      exact branch10
    · subst py
      exact branch11
    · subst py
      exact branch12
    · subst py
      exact branch13

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch15 : Numerics.run fast 3 ⟨125894656, 125894821, 4520, 885670065735⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch16 : Numerics.run fast 3 ⟨142606336, 142610221, 5120, 1003262904735⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch17 : Numerics.run fast 3 ⟨636157952, 636160265, 4568, 895077492855⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch18 : Numerics.run fast 3 ⟨635322368, 635324495, 4562, 893901564465⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch19 : Numerics.run fast 3 ⟨648691712, 648696815, 4658, 912716418705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch20 : Numerics.run fast 4 ⟨139264, 139295, 2144, 195988065⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(4519,4519), (5119,5119), (4567,4567), (4561,4561), (4657,4657)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    · subst py
      exact branch15
    · subst py
      exact branch16
    · subst py
      exact branch17
    · subst py
      exact branch18
    · subst py
      exact branch19

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch21 : Numerics.run fast 3 ⟨626200576, 626200693, 4232, 18186466935⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch22 : Numerics.run fast 3 ⟨627976192, 627976729, 4244, 18238047555⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch23 : Numerics.run fast 3 ⟨630639616, 630640783, 4262, 18315418485⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch24 : Numerics.run fast 3 ⟨632415232, 632416819, 4274, 18366999105⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch25 : Numerics.run fast 3 ⟨640405504, 640408981, 4328, 18599111895⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch26 : Numerics.run fast 4 ⟨147968, 148003, 2210, 4298385⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(4231,4231), (4243,4243), (4261,4261), (4273,4273), (4327,4327)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    · subst py
      exact branch21
    · subst py
      exact branch22
    · subst py
      exact branch23
    · subst py
      exact branch24
    · subst py
      exact branch25

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch27 : Numerics.run fast 3 ⟨20123648, 20124455, 4622, 976659925605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch28 : Numerics.run fast 3 ⟨643956736, 643967083, 4160, 879015068295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch29 : Numerics.run fast 3 ⟨39321608192, 39321630335, 3908, 825754237035⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch30 : Numerics.run fast 3 ⟨39683833856, 39683948915, 3944, 833362927215⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch31 : Numerics.run fast 3 ⟨39563091968, 39563176055, 3932, 830826697155⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch32 : Numerics.run fast 3 ⟨10303307776, 10303937839, 5120, 1081913473095⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch33 : Numerics.run fast 3 ⟨39925317632, 39925494635, 3968, 838435387335⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch34 : Numerics.run fast 3 ⟨40468656128, 40468972505, 4022, 849848422605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch35 : Numerics.run fast 3 ⟨80494592, 80503685, 6968, 1472492902335⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch36 : Numerics.run fast 4 ⟨10061824, 10064405, 2312, 211352505⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(4621,4621), (4159,4159), (3907,3907), (3943,3943), (3931,3931), (5119,5119), (3967,3967), (4021,4021), (6967,6967)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h
    · subst py
      exact branch27
    · subst py
      exact branch28
    · subst py
      exact branch29
    · subst py
      exact branch30
    · subst py
      exact branch31
    · subst py
      exact branch32
    · subst py
      exact branch33
    · subst py
      exact branch34
    · subst py
      exact branch35

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch37 : Numerics.run fast 3 ⟨7547551744, 7547609563, 3188, 792499004115⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch38 : Numerics.run fast 3 ⟨601341952, 601353073, 3302, 820846944645⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch39 : Numerics.run fast 4 ⟨2367488, 2368249, 2720, 248666145⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(3187,3187), (3301,3301)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch37
    · subst py
      exact branch38

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch40 : Numerics.run fast 4 ⟨278528, 278653, 4160, 380361345⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch41 : Numerics.run fast 4 ⟨69649, 69680, 4097, 182910⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch42 : Numerics.run fast 4 ⟨6327808, 6327815, 1454, 132884115⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch43 : Numerics.run fast 4 ⟨6406144, 6406205, 1472, 134530305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch44 : Numerics.run fast 4 ⟨7320064, 7320755, 1682, 3749655⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch45 : Numerics.run fast 4 ⟨6954496, 6954935, 1598, 146053635⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch46 : Numerics.run fast 4 ⟨1270784, 1270789, 1460, 133432845⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch47 : Numerics.run fast 4 ⟨6667264, 6667505, 1532, 140017605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch48 : Numerics.run fast 4 ⟨6719488, 6719765, 1544, 141115065⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch49 : Numerics.run fast 4 ⟨7058944, 7059455, 1622, 148248555⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch50 : Numerics.run fast 4 ⟨7842304, 7843355, 1802, 164710455⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch51 : Numerics.run fast 4 ⟨7215616, 7216235, 1658, 151540935⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch52 : Numerics.run fast 4 ⟨7763968, 7764965, 1784, 163064265⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch53 : Numerics.run fast 4 ⟨1375232, 1375309, 1580, 144407445⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch54 : Numerics.run fast 4 ⟨7972864, 7974005, 1832, 167454105⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch55 : Numerics.run fast 4 ⟨8495104, 8496605, 1952, 178428705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch56 : Numerics.run fast 4 ⟨1296896, 1296919, 1490, 136176495⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch57 : Numerics.run fast 4 ⟨7633408, 7634315, 1754, 160320615⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch58 : Numerics.run fast 4 ⟨9069568, 9071465, 2084, 190500765⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch59 : Numerics.run fast 4 ⟨7502848, 7503665, 1724, 157576965⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch60 : Numerics.run fast 4 ⟨1531904, 1532089, 1760, 160869345⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch61 : Numerics.run fast 4 ⟨8129536, 8130785, 1868, 170746485⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch62 : Numerics.run fast 4 ⟨1897472, 1897909, 2180, 199280445⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch63 : Numerics.run fast 4 ⟨8155648, 8156915, 1874, 171295215⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch64 : Numerics.run fast 4 ⟨687616, 687755, 2054, 187757115⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch65 : Numerics.run fast 4 ⟨1453568, 1453699, 1670, 152638395⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch66 : Numerics.run fast 4 ⟨9800704, 9803105, 2252, 205865205⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch67 : Numerics.run fast 4 ⟨765952, 766145, 2288, 209157585⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch68 : Numerics.run fast 4 ⟨12568576, 12572885, 2888, 264030585⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch69 : Numerics.run fast 4 ⟨8677888, 8679515, 1994, 182269815⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch70 : Numerics.run fast 4 ⟨8756224, 8757905, 2012, 183916005⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch71 : Numerics.run fast 4 ⟨8782336, 8784035, 2018, 184464735⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch72 : Numerics.run fast 4 ⟨8416768, 8418215, 1934, 176782515⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch73 : Numerics.run fast 4 ⟨713728, 713885, 2132, 194890605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch74 : Numerics.run fast 4 ⟨1558016, 1558219, 1790, 163612995⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch75 : Numerics.run fast 4 ⟨844288, 844535, 2522, 230558055⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch76 : Numerics.run fast 4 ⟨2080256, 2080819, 2390, 218485995⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch77 : Numerics.run fast 4 ⟨9304576, 9306635, 2138, 195439335⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch78 : Numerics.run fast 4 ⟨10192384, 10195055, 2342, 214096155⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch79 : Numerics.run fast 4 ⟨10218496, 10221185, 2348, 214644885⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch80 : Numerics.run fast 4 ⟨1636352, 1636609, 1880, 171843945⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch81 : Numerics.run fast 4 ⟨10375168, 10377965, 2384, 217937265⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch82 : Numerics.run fast 4 ⟨10322944, 10325705, 2372, 216839805⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch83 : Numerics.run fast 4 ⟨1975808, 1976299, 2270, 207511395⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch84 : Numerics.run fast 4 ⟨11132416, 11135735, 2558, 233850435⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch85 : Numerics.run fast 4 ⟨948736, 949055, 2834, 259092015⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch86 : Numerics.run fast 4 ⟨10740736, 10743785, 2468, 225619485⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch87 : Numerics.run fast 4 ⟨896512, 896795, 2678, 244825035⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch88 : Numerics.run fast 4 ⟨10766848, 10769915, 2474, 226168215⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch89 : Numerics.run fast 4 ⟨2210816, 2211469, 2540, 232204245⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch90 : Numerics.run fast 4 ⟨11289088, 11292515, 2594, 237142815⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch91 : Numerics.run fast 4 ⟨10897408, 10900565, 2504, 228911865⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch92 : Numerics.run fast 4 ⟨11524096, 11527685, 2648, 242081385⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch93 : Numerics.run fast 4 ⟨11628544, 11632205, 2672, 244276305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch94 : Numerics.run fast 4 ⟨11785216, 11788985, 2708, 247568685⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch95 : Numerics.run fast 4 ⟨12046336, 12050285, 2768, 253055985⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch96 : Numerics.run fast 4 ⟨2445824, 2446639, 2810, 4847115⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch97 : Numerics.run fast 4 ⟨14944768, 14950715, 3434, 313965015⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch98 : Numerics.run fast 4 ⟨2811392, 2812459, 3230, 295308195⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch99 : Numerics.run fast 5 ⟨4352, 4355, 68, 91455⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(1663,1663), (1741,1741), (2143,2143), (47,2209), (2311,2311), (2719,2719), (4159,4159), (2,4096), (1453,1453), (1471,1471), (41,1681), (1597,1597), (1459,1459), (1531,1531), (1543,1543), (1621,1621), (1801,1801), (1657,1657), (1783,1783), (1579,1579), (1831,1831), (1951,1951), (1489,1489), (1753,1753), (2083,2083), (1723,1723), (1759,1759), (1867,1867), (2179,2179), (1873,1873), (2053,2053), (1669,1669), (2251,2251), (2287,2287), (2887,2887), (1993,1993), (2011,2011), (2017,2017), (1933,1933), (2131,2131), (1789,1789), (2521,2521), (2389,2389), (2137,2137), (2341,2341), (2347,2347), (1879,1879), (2383,2383), (2371,2371), (2269,2269), (2557,2557), (2833,2833), (2467,2467), (2677,2677), (2473,2473), (2539,2539), (2593,2593), (2503,2503), (2647,2647), (2671,2671), (2707,2707), (2767,2767), (53,2809), (3433,3433), (3229,3229)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch8
    · subst py
      exact branch14
    · subst py
      exact branch20
    · subst py
      exact branch26
    · subst py
      exact branch36
    · subst py
      exact branch39
    · subst py
      exact branch40
    · subst py
      exact branch41
    · subst py
      exact branch42
    · subst py
      exact branch43
    · subst py
      exact branch44
    · subst py
      exact branch45
    · subst py
      exact branch46
    · subst py
      exact branch47
    · subst py
      exact branch48
    · subst py
      exact branch49
    · subst py
      exact branch50
    · subst py
      exact branch51
    · subst py
      exact branch52
    · subst py
      exact branch53
    · subst py
      exact branch54
    · subst py
      exact branch55
    · subst py
      exact branch56
    · subst py
      exact branch57
    · subst py
      exact branch58
    · subst py
      exact branch59
    · subst py
      exact branch60
    · subst py
      exact branch61
    · subst py
      exact branch62
    · subst py
      exact branch63
    · subst py
      exact branch64
    · subst py
      exact branch65
    · subst py
      exact branch66
    · subst py
      exact branch67
    · subst py
      exact branch68
    · subst py
      exact branch69
    · subst py
      exact branch70
    · subst py
      exact branch71
    · subst py
      exact branch72
    · subst py
      exact branch73
    · subst py
      exact branch74
    · subst py
      exact branch75
    · subst py
      exact branch76
    · subst py
      exact branch77
    · subst py
      exact branch78
    · subst py
      exact branch79
    · subst py
      exact branch80
    · subst py
      exact branch81
    · subst py
      exact branch82
    · subst py
      exact branch83
    · subst py
      exact branch84
    · subst py
      exact branch85
    · subst py
      exact branch86
    · subst py
      exact branch87
    · subst py
      exact branch88
    · subst py
      exact branch89
    · subst py
      exact branch90
    · subst py
      exact branch91
    · subst py
      exact branch92
    · subst py
      exact branch93
    · subst py
      exact branch94
    · subst py
      exact branch95
    · subst py
      exact branch96
    · subst py
      exact branch97
    · subst py
      exact branch98

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch100 : Numerics.run fast 3 ⟨3036676096, 3036788677, 8192, 16782253215⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch101 : Numerics.run fast 3 ⟨180895744, 180896017, 6344, 12995950695⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch102 : Numerics.run fast 3 ⟨2360541184, 2360546149, 6368, 13045123455⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch103 : Numerics.run fast 3 ⟨2349420544, 2349423739, 6338, 12983657505⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch104 : Numerics.run fast 3 ⟨2358317056, 2358321667, 6362, 13032830265⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch105 : Numerics.run fast 4 ⟨370688, 370747, 362, 2048865⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(8191,8191), (6343,6343), (6367,6367), (6337,6337), (6361,6361)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h
    · subst py
      exact branch100
    · subst py
      exact branch101
    · subst py
      exact branch102
    · subst py
      exact branch103
    · subst py
      exact branch104

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch106 : Numerics.run fast 3 ⟨1847984128, 1847984827, 4904, 194038406835⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch107 : Numerics.run fast 3 ⟨1859289088, 1859292097, 4934, 195225670185⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch108 : Numerics.run fast 3 ⟨1866072064, 1866076459, 4952, 195938028195⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch109 : Numerics.run fast 3 ⟨1893203968, 1893213907, 5024, 198787460235⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch110 : Numerics.run fast 4 ⟨376832, 376909, 368, 39575445⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(4903,4903), (4933,4933), (4951,4951), (5023,5023)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h
    · subst py
      exact branch106
    · subst py
      exact branch107
    · subst py
      exact branch108
    · subst py
      exact branch109

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch111 : Numerics.run fast 3 ⟨1005838336, 1005842773, 2468, 105613491165⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch112 : Numerics.run fast 4 ⟨407552, 407719, 398, 42810495⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(2467,2467)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch111

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch113 : Numerics.run fast 3 ⟨791658496, 791663977, 1832, 83124717585⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch114 : Numerics.run fast 4 ⟨432128, 432367, 422, 45398535⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(1831,1831)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch113

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch115 : Numerics.run fast 3 ⟨859193344, 859359709, 1832, 90232769445⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch116 : Numerics.run fast 3 ⟨60030976, 60039289, 1664, 81953629485⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch117 : Numerics.run fast 4 ⟨468992, 469339, 458, 49280595⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(1831,1831), (1663,1663)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch115
    · subst py
      exact branch116

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch118 : Numerics.run fast 3 ⟨576667648, 576671797, 1154, 60550538685⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch119 : Numerics.run fast 3 ⟨585662464, 585674479, 1172, 61495820295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch120 : Numerics.run fast 4 ⟨499712, 500149, 488, 52515645⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(1153,1153), (1171,1171)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch118
    · subst py
      exact branch119

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch121 : Numerics.run fast 3 ⟨1048576, 1049353, 1664, 113156980755⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch122 : Numerics.run fast 4 ⟨8192, 8203, 632, 68043885⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(1663,1663)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch121

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch123 : Numerics.run fast 3 ⟨619577344, 619577803, 1304, 65055669315⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch124 : Numerics.run fast 3 ⟨799178752, 799317181, 1682, 2047031805⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch125 : Numerics.run fast 3 ⟨628129792, 628136821, 1322, 65954366205⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch126 : Numerics.run fast 4 ⟨475136, 475501, 464, 49927605⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(1303,1303), (41,1681), (1321,1321)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · subst py
      exact branch123
    · subst py
      exact branch124
    · subst py
      exact branch125

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch127 : Numerics.run fast 4 ⟨591872, 592579, 578, 62220795⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch128 : Numerics.run fast 4 ⟨536576, 537121, 524, 56397705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch129 : Numerics.run fast 4 ⟨561152, 561769, 548, 58985745⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch130 : Numerics.run fast 4 ⟨555008, 555607, 542, 58338735⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch131 : Numerics.run fast 4 ⟨45056, 45109, 572, 61573785⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch132 : Numerics.run fast 4 ⟨628736, 629551, 614, 66102855⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch133 : Numerics.run fast 4 ⟨677888, 678847, 662, 71278935⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch134 : Numerics.run fast 4 ⟨690176, 691171, 674, 72572955⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch135 : Numerics.run fast 4 ⟨622592, 623389, 608, 65455845⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch136 : Numerics.run fast 4 ⟨751616, 752791, 734, 79043055⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch137 : Numerics.run fast 4 ⟨770048, 771277, 752, 80984085⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch138 : Numerics.run fast 4 ⟨776192, 777439, 758, 81631095⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch139 : Numerics.run fast 4 ⟨708608, 709657, 692, 74513985⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch140 : Numerics.run fast 4 ⟨862208, 863707, 842, 3127215⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch141 : Numerics.run fast 4 ⟨88064, 88243, 1118, 120451695⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch142 : Numerics.run fast 4 ⟨899072, 900679, 878, 94571295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch143 : Numerics.run fast 4 ⟨806912, 808249, 788, 84866145⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch144 : Numerics.run fast 4 ⟨69632, 69757, 884, 95218305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch145 : Numerics.run fast 4 ⟨843776, 845221, 824, 88748205⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch146 : Numerics.run fast 4 ⟨75776, 75919, 962, 3342885⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch147 : Numerics.run fast 4 ⟨1021952, 1023919, 998, 107511495⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch148 : Numerics.run fast 4 ⟨929792, 931489, 908, 97806345⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch149 : Numerics.run fast 4 ⟨991232, 993109, 968, 104276445⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch150 : Numerics.run fast 5 ⟨1024, 1027, 80, 107835⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(19,361), (367,367), (397,397), (421,421), (457,457), (487,487), (631,631), (463,463), (577,577), (523,523), (547,547), (541,541), (571,571), (613,613), (661,661), (673,673), (607,607), (733,733), (751,751), (757,757), (691,691), (29,841), (1117,1117), (877,877), (787,787), (883,883), (823,823), (31,961), (997,997), (907,907), (967,967)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch105
    · subst py
      exact branch110
    · subst py
      exact branch112
    · subst py
      exact branch114
    · subst py
      exact branch117
    · subst py
      exact branch120
    · subst py
      exact branch122
    · subst py
      exact branch126
    · subst py
      exact branch127
    · subst py
      exact branch128
    · subst py
      exact branch129
    · subst py
      exact branch130
    · subst py
      exact branch131
    · subst py
      exact branch132
    · subst py
      exact branch133
    · subst py
      exact branch134
    · subst py
      exact branch135
    · subst py
      exact branch136
    · subst py
      exact branch137
    · subst py
      exact branch138
    · subst py
      exact branch139
    · subst py
      exact branch140
    · subst py
      exact branch141
    · subst py
      exact branch142
    · subst py
      exact branch143
    · subst py
      exact branch144
    · subst py
      exact branch145
    · subst py
      exact branch146
    · subst py
      exact branch147
    · subst py
      exact branch148
    · subst py
      exact branch149

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch151 : Numerics.run fast 3 ⟨794624, 794645, 1544, 41869050405⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch152 : Numerics.run fast 3 ⟨29599744, 29599831, 1490, 40403769315⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch153 : Numerics.run fast 4 ⟨99328, 99395, 194, 27134835⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(1543,1543), (1489,1489)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch151
    · subst py
      exact branch152

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch154 : Numerics.run fast 3 ⟨98557952, 98559155, 908, 26906649315⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch155 : Numerics.run fast 3 ⟨19972096, 19972627, 920, 27262635855⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch156 : Numerics.run fast 4 ⟨108544, 108665, 212, 29665545⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(907,907), (919,919)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch154
    · subst py
      exact branch155

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch157 : Numerics.run fast 4 ⟨23552, 23587, 230, 32196255⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch158 : Numerics.run fast 4 ⟨123904, 124115, 242, 33883395⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch159 : Numerics.run fast 4 ⟨145408, 145745, 284, 39788385⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch160 : Numerics.run fast 4 ⟨139264, 139565, 272, 38101245⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch161 : Numerics.run fast 4 ⟨142336, 142655, 278, 38944815⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch162 : Numerics.run fast 4 ⟨29696, 29767, 290, 2390115⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch163 : Numerics.run fast 4 ⟨160768, 161195, 314, 44006235⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch164 : Numerics.run fast 4 ⟨169984, 170465, 332, 46536945⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch165 : Numerics.run fast 4 ⟨185344, 185915, 362, 2671305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch166 : Numerics.run fast 4 ⟨41984, 42127, 410, 57503355⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch167 : Numerics.run fast 4 ⟨203776, 204455, 398, 55816215⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch168 : Numerics.run fast 4 ⟨188416, 189005, 368, 51598365⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch169 : Numerics.run fast 4 ⟨38912, 39037, 380, 53285505⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch170 : Numerics.run fast 4 ⟨216064, 216815, 422, 59190495⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch171 : Numerics.run fast 4 ⟨237568, 238445, 464, 65095485⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch172 : Numerics.run fast 5 ⟨512, 515, 104, 140595⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(193,193), (211,211), (229,229), (241,241), (283,283), (271,271), (277,277), (17,289), (313,313), (331,331), (19,361), (409,409), (397,397), (367,367), (379,379), (421,421), (463,463)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch153
    · subst py
      exact branch156
    · subst py
      exact branch157
    · subst py
      exact branch158
    · subst py
      exact branch159
    · subst py
      exact branch160
    · subst py
      exact branch161
    · subst py
      exact branch162
    · subst py
      exact branch163
    · subst py
      exact branch164
    · subst py
      exact branch165
    · subst py
      exact branch166
    · subst py
      exact branch167
    · subst py
      exact branch168
    · subst py
      exact branch169
    · subst py
      exact branch170
    · subst py
      exact branch171

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch173 : Numerics.run fast 3 ⟨1284100096, 1284100441, 1832, 134830546305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch174 : Numerics.run fast 3 ⟨1309333504, 1309347637, 1868, 137481501885⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch175 : Numerics.run fast 4 ⟨700928, 701311, 740, 73637655⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(1831,1831), (1867,1867)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch173
    · subst py
      exact branch174

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch176 : Numerics.run fast 3 ⟨70144, 70153, 1370, 114292815⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch177 : Numerics.run fast 3 ⟨89718784, 89725687, 1280, 3950824605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch178 : Numerics.run fast 3 ⟨1401856, 1402099, 1460, 4506843705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch179 : Numerics.run fast 3 ⟨410743808, 410745815, 1172, 3617213145⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch180 : Numerics.run fast 4 ⟨350464, 350765, 962, 3088995⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(37,1369), (1279,1279), (1459,1459), (1171,1171)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h
    · subst py
      exact branch176
    · subst py
      exact branch177
    · subst py
      exact branch178
    · subst py
      exact branch179

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch181 : Numerics.run fast 4 ⟨75776, 75847, 1040, 103531155⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch182 : Numerics.run fast 4 ⟨35072, 35113, 1370, 3686865⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch183 : Numerics.run fast 4 ⟨18944, 18967, 1460, 145382055⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch184 : Numerics.run fast 4 ⟨1212416, 1213771, 1280, 127445955⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch185 : Numerics.run fast 4 ⟨2595328, 2595515, 548, 54505815⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch186 : Numerics.run fast 4 ⟨2566912, 2567045, 542, 53907945⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch187 : Numerics.run fast 4 ⟨2737408, 2737865, 578, 57495165⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch188 : Numerics.run fast 4 ⟨208384, 208415, 572, 56897295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch189 : Numerics.run fast 4 ⟨502016, 502021, 530, 2291835⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch190 : Numerics.run fast 4 ⟨2879488, 2880215, 608, 60484515⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch191 : Numerics.run fast 4 ⟨2907904, 2908685, 614, 61082385⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch192 : Numerics.run fast 4 ⟨587264, 587431, 620, 61680255⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch193 : Numerics.run fast 4 ⟨4584448, 4588415, 968, 96356715⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch194 : Numerics.run fast 4 ⟨2993152, 2994095, 632, 62875995⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch195 : Numerics.run fast 4 ⟨4300288, 4303715, 908, 90378015⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch196 : Numerics.run fast 4 ⟨3135232, 3136445, 662, 65865345⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch197 : Numerics.run fast 4 ⟨322048, 322295, 884, 87986535⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch198 : Numerics.run fast 4 ⟨4158208, 4161365, 878, 87388665⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch199 : Numerics.run fast 4 ⟨3561472, 3563495, 752, 74833395⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch200 : Numerics.run fast 4 ⟨3987712, 3990545, 842, 2889705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch201 : Numerics.run fast 4 ⟨3277312, 3278795, 692, 68854695⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch202 : Numerics.run fast 4 ⟨3731968, 3734315, 788, 78420615⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch203 : Numerics.run fast 4 ⟨4726528, 4730765, 998, 99346065⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch204 : Numerics.run fast 4 ⟨3902464, 3905135, 824, 82007835⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch205 : Numerics.run fast 4 ⟨3192064, 3193385, 674, 67061085⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch206 : Numerics.run fast 4 ⟨407296, 407705, 1118, 111303465⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch207 : Numerics.run fast 4 ⟨786176, 786721, 830, 82605705⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch208 : Numerics.run fast 4 ⟨672512, 672841, 710, 70648305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch209 : Numerics.run fast 4 ⟨4982272, 4986995, 1052, 104726895⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch210 : Numerics.run fast 4 ⟨3476224, 3478085, 734, 73039785⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch211 : Numerics.run fast 5 ⟨4736, 4745, 74, 99645⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(739,739), (31,961), (1039,1039), (37,1369), (1459,1459), (1279,1279), (547,547), (541,541), (577,577), (571,571), (23,529), (607,607), (613,613), (619,619), (967,967), (631,631), (907,907), (661,661), (883,883), (877,877), (751,751), (29,841), (691,691), (787,787), (997,997), (823,823), (673,673), (1117,1117), (829,829), (709,709), (1051,1051), (733,733)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch175
    · subst py
      exact branch180
    · subst py
      exact branch181
    · subst py
      exact branch182
    · subst py
      exact branch183
    · subst py
      exact branch184
    · subst py
      exact branch185
    · subst py
      exact branch186
    · subst py
      exact branch187
    · subst py
      exact branch188
    · subst py
      exact branch189
    · subst py
      exact branch190
    · subst py
      exact branch191
    · subst py
      exact branch192
    · subst py
      exact branch193
    · subst py
      exact branch194
    · subst py
      exact branch195
    · subst py
      exact branch196
    · subst py
      exact branch197
    · subst py
      exact branch198
    · subst py
      exact branch199
    · subst py
      exact branch200
    · subst py
      exact branch201
    · subst py
      exact branch202
    · subst py
      exact branch203
    · subst py
      exact branch204
    · subst py
      exact branch205
    · subst py
      exact branch206
    · subst py
      exact branch207
    · subst py
      exact branch208
    · subst py
      exact branch209
    · subst py
      exact branch210

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch212 : Numerics.run fast 4 ⟨1245184, 1246505, 152, 26176605⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch213 : Numerics.run fast 4 ⟨1294336, 1296035, 158, 27216735⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch214 : Numerics.run fast 4 ⟨1343488, 1345565, 164, 28256865⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch215 : Numerics.run fast 4 ⟨1589248, 1593215, 194, 33457515⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch216 : Numerics.run fast 4 ⟨1736704, 1741805, 212, 36577905⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch217 : Numerics.run fast 4 ⟨1982464, 1989455, 242, 41778555⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch218 : Numerics.run fast 4 ⟨376832, 378079, 230, 39698295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch219 : Numerics.run fast 5 ⟨8192, 8255, 128, 173355⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(151,151), (157,157), (163,163), (193,193), (211,211), (241,241), (229,229)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h
    · subst py
      exact branch212
    · subst py
      exact branch213
    · subst py
      exact branch214
    · subst py
      exact branch215
    · subst py
      exact branch216
    · subst py
      exact branch217
    · subst py
      exact branch218

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch220 : Numerics.run fast 4 ⟨340736, 341497, 242, 35857185⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch221 : Numerics.run fast 5 ⟨1408, 1417, 110, 148785⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(241,241)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch220

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch222 : Numerics.run fast 4 ⟨15616, 15665, 242, 3618615⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch223 : Numerics.run fast 5 ⟨7808, 7865, 122, 15015⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(241,241)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch222

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch224 : Numerics.run fast 5 ⟨10112, 10205, 158, 214305⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch225 : Numerics.run fast 6 ⟨64, 65, 14, 1365⟩ = true := by
  apply Numerics.run_split fast (k := 5) (heavy := [(67,67), (79,79), (103,103), (73,73), (127,127), (109,109), (11,121), (157,157)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h
    · subst py
      exact branch99
    · subst py
      exact branch150
    · subst py
      exact branch172
    · subst py
      exact branch211
    · subst py
      exact branch219
    · subst py
      exact branch221
    · subst py
      exact branch223
    · subst py
      exact branch224

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch226 : Numerics.run fast 3 ⟨20709376, 20709829, 5024, 48771647295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch227 : Numerics.run fast 3 ⟨51134464, 51137569, 6242, 767063535⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch228 : Numerics.run fast 3 ⟨156614656, 156615193, 4598, 44635330005⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch229 : Numerics.run fast 3 ⟨2952380416, 2952385471, 4562, 44285782065⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch230 : Numerics.run fast 3 ⟨2956263424, 2956269337, 4568, 44344040055⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch231 : Numerics.run fast 3 ⟨424542208, 424543543, 4592, 44577072015⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch232 : Numerics.run fast 3 ⟨2979561472, 2979572533, 4604, 44693587995⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch233 : Numerics.run fast 4 ⟨647168, 647311, 158, 9709665⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(5023,5023), (79,6241), (4597,4597), (4561,4561), (4567,4567), (4591,4591), (4603,4603)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h
    · subst py
      exact branch226
    · subst py
      exact branch227
    · subst py
      exact branch228
    · subst py
      exact branch229
    · subst py
      exact branch230
    · subst py
      exact branch231
    · subst py
      exact branch232

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch234 : Numerics.run fast 3 ⟨4194304, 4196191, 608, 8371401045⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch235 : Numerics.run fast 3 ⟨4194304, 4198867, 992, 13667312085⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch236 : Numerics.run fast 4 ⟨131072, 131347, 224, 13791435⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(607,607), (991,991)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch234
    · subst py
      exact branch235

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch237 : Numerics.run fast 3 ⟨1343488, 1343509, 2282, 22994156535⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch238 : Numerics.run fast 3 ⟨77922304, 77922313, 2204, 22207859205⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch239 : Numerics.run fast 3 ⟨2258403328, 2258756689, 3362, 33881350335⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch240 : Numerics.run fast 4 ⟨671744, 672049, 164, 10080735⟩ = true := by
  apply Numerics.run_split fast (k := 3) (heavy := [(2281,2281), (2203,2203), (3361,3361)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h
    · subst py
      exact branch237
    · subst py
      exact branch238
    · subst py
      exact branch239

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch241 : Numerics.run fast 4 ⟨106496, 106609, 182, 11193945⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch242 : Numerics.run fast 4 ⟨794624, 795739, 194, 11936085⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch243 : Numerics.run fast 4 ⟨868352, 869953, 212, 13049295⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch244 : Numerics.run fast 4 ⟨991232, 993643, 242, 14904645⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch245 : Numerics.run fast 4 ⟨180224, 180823, 308, 18986415⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch246 : Numerics.run fast 4 ⟨1114112, 1117333, 272, 16759995⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch247 : Numerics.run fast 4 ⟨1138688, 1142071, 278, 17131065⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch248 : Numerics.run fast 4 ⟨1163264, 1166809, 284, 17502135⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch249 : Numerics.run fast 4 ⟨8192, 8227, 434, 26778885⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch250 : Numerics.run fast 5 ⟨4096, 4123, 32, 61845⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(157,157), (223,223), (163,163), (181,181), (193,193), (211,211), (241,241), (307,307), (271,271), (277,277), (283,283), (433,433)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h | h | h | h | h | h | h | h | h
    · subst py
      exact branch233
    · subst py
      exact branch236
    · subst py
      exact branch240
    · subst py
      exact branch241
    · subst py
      exact branch242
    · subst py
      exact branch243
    · subst py
      exact branch244
    · subst py
      exact branch245
    · subst py
      exact branch246
    · subst py
      exact branch247
    · subst py
      exact branch248
    · subst py
      exact branch249

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch251 : Numerics.run fast 4 ⟨26624, 26677, 104, 7602945⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch252 : Numerics.run fast 4 ⟨32768, 32893, 128, 9374505⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch253 : Numerics.run fast 4 ⟨31232, 31339, 122, 811965⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch254 : Numerics.run fast 4 ⟨41984, 42217, 164, 12031845⟩ = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch255 : Numerics.run fast 5 ⟨256, 259, 38, 73815⟩ = true := by
  apply Numerics.run_split fast (k := 4) (heavy := [(103,103), (127,127), (11,121), (163,163)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h | h | h
    · subst py
      exact branch251
    · subst py
      exact branch252
    · subst py
      exact branch253
    · subst py
      exact branch254

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch256 : Numerics.run fast 6 ⟨128, 133, 20, 1995⟩ = true := by
  apply Numerics.run_split fast (k := 5) (heavy := [(31,31), (37,37)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch250
    · subst py
      exact branch255

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch257 : Numerics.run fast 7 ⟨32, 35, 8, 105⟩ = true := by
  apply Numerics.run_split fast (k := 6) (heavy := [(13,13), (19,19)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with h | h
    · subst py
      exact branch225
    · subst py
      exact branch256

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch258 : Numerics.run fast 8 ⟨4, 5, 6, 15⟩ = true := by
  apply Numerics.run_split fast (k := 7) (heavy := [(7,7)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch257

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch259 : Numerics.run fast 9 ⟨2, 3, 4, 3⟩ = true := by
  apply Numerics.run_split fast (k := 8) (heavy := [(5,5)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch258

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem branch260 : Numerics.run fast 10 ⟨1, 2, 2, 1⟩ = true := by
  apply Numerics.run_split fast (k := 9) (heavy := [(3,3)])
  · decide +kernel
  · intro py hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    subst py
    exact branch259

theorem checked : Numerics.run fast 10 ⟨1, 2, 2, 1⟩ = true := branch260
end SplitCertificate
end TenSearch

end

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn
  exact TenSearch.ten_prime (TenSearch.root_checked TenSearch.SplitCertificate.checked) hn
