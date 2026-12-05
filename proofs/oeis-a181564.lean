import OMAStatements.S_oeis_a181564
import Mathlib

/-!
# Semiprime idoneal numbers

For large semiprimes, reduction of integral binary quadratic forms bounds the
number of split primes under the idoneality hypothesis. A derivative determinant
then forces a larger split-prime sum. The range below `10 ^ 8` is verified by
congruence witnesses and a finite check of the exceptions.
-/

namespace SemiprimeIdoneal

open OMA.S_oeis_a181564

private def listed : Finset ℕ :=
  {4, 6, 9, 10, 15, 21, 22, 25, 33, 57, 58, 85, 93, 133, 177, 253}

private def Represented (n : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + a * c

private def represented (n : ℕ) : Bool :=
  (List.range (n.sqrt + 1)).any fun a =>
    (List.range (n.sqrt + 1)).any fun b =>
      let c := (n - a * b) / (a + b)
      decide (0 < a ∧ a < b ∧ b < c ∧ n = a * b + b * c + a * c)

/-- The factor list gives the two primes, with multiplicity as in `proofs/oeis-a001358.lean`. -/
private theorem exists_prime_mul {n : ℕ} (hn : 0 < n) (hlen : n.primeFactorsList.length = 2) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≤ q ∧ n = p * q := by
  obtain ⟨p, q, hlist⟩ := List.length_eq_two.mp hlen
  refine ⟨p, q, Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist]),
    Nat.prime_of_mem_primeFactorsList (n := n) (by simp [hlist]), ?_, ?_⟩
  · simpa [hlist] using (Nat.primeFactorsList_sorted n).pairwise
  · simpa [hlist] using (Nat.prod_primeFactorsList hn.ne').symm

/-- If `a < b < c` represent `n`, then `b² ≤ n`, and `a` and `b` determine `c`. -/
private theorem represented_iff (n : ℕ) : represented n = true ↔ Represented n := by
  simp only [represented, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨a, _, b, _, h⟩
    exact ⟨a, b, _, h⟩
  · rintro ⟨a, b, c, ha, hab, hbc, hn⟩
    have hb : b ≤ n.sqrt := Nat.le_sqrt.mpr (by
      have := Nat.mul_le_mul_left b hbc.le
      omega)
    have hsum : a * b + (a + b) * c = n := by rw [hn]; ring
    have hc : (n - a * b) / (a + b) = c := by
      rw [← hsum, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by omega)]
    exact ⟨a, by omega, b, by omega, by simpa only [hc] using And.intro ha ⟨hab, hbc, hn⟩⟩

private theorem listed_idoneal {n : ℕ} (hn : n ∈ listed) :
    IsIdoneal n ∧ n.primeFactorsList.length = 2 := by
  have h : ∀ m ∈ listed, (0 < m ∧ represented m = false) ∧ m.primeFactorsList.length = 2 := by
    decide +kernel
  have hre : represented n = false ↔ ¬ Represented n := by
    rw [← represented_iff, Bool.not_eq_true]
  simpa only [hre, IsIdoneal, Represented] using h n hn

/-! The finite sieve is adapted from `proofs/Idoneal.idoneal_numbers_completeness.R1.H2.lean` by @steveDOTdigital. -/
namespace Sieve

open Finset

-- Each residue mask marks residues without a usable square root of minus n.
private structure Row where
  q : ℕ
  mask : ℕ
  depth : ℕ
  deriving DecidableEq

private def rows : List Row := [
  ⟨3,3,15⟩,
  ⟨5,13,14⟩,
  ⟨7,23,14⟩,
  ⟨11,571,13⟩,
  ⟨13,2533,13⟩,
  ⟨17,23785,12⟩,
  ⟨19,199411,12⟩,
  ⟨23,340831,12⟩,
  ⟨29,204397837,12⟩,
  ⟨31,303908791,12⟩,
  ⟨37,41370444133,11⟩,
  ⟨41,328519579849,11⟩,
  ⟨43,3678700564051,11⟩,
  ⟨47,4626135339999,11⟩,
  ⟨53,3697175711994157,11⟩,
  ⟨59,156326468341437115,11⟩,
  ⟨61,642916798280633797,11⟩,
  ⟨67,61808106872519771731,10⟩,
  ⟨71,20052041432995567487,10⟩,
  ⟨73,384875580742593342625,10⟩,
  ⟨79,89932533647391829339959,10⟩,
  ⟨83,2911111237809585785085595,10⟩,
  ⟨89,92163013807473543562719433,10⟩,
  ⟨97,6380052750319376475725948065,10⟩,
  ⟨101,984868415575749434490170416525,10⟩,
  ⟨103,1760368345969468176824550810519,10⟩,
  ⟨107,50079290986288516948354744811035,10⟩,
  ⟨109,176014145500707040523653282164037,10⟩,
  ⟨113,1797644397492755318821822240789609,10⟩,
  ⟨127,30790515292689894969866990722818747159,10⟩,
  ⟨131,736595995152387833549853625256200223419,9⟩,
  ⟨137,30179077125861480759279369339831925617769,9⟩,
  ⟨139,264983527547230301571683161851591864167155,9⟩,
  ⟨149,271771707175801987860979625893642796133580045,9⟩,
  ⟨151,425021430996567349671854096638566139059703607,9⟩,
  ⟨157,56382897303629494179631795089211348116942651877,9⟩]

private def tile (q m : ℕ) : ℕ → ℕ
  | 0 => m
  | d+1 => let v := tile q m d; v ||| (v <<< (q*2^d))

private def width := 65536

private def rowBits (r : Row) (b : ℕ) : ℕ :=
  ((tile r.q r.mask r.depth) >>> ((b*width)%r.q)) |||
    (if b = 0 then 2^(r.q*r.q+1)-1 else 0)

private def survivors (b : ℕ) : ℕ :=
  rows.foldl (fun w r => w &&& rowBits r b) (2^width-1)

-- n+a²=qv and 2a<q<v give (a,b,c)=(a,q-a,v-a).
private lemma factor {n a q : ℕ} (ha : 0 < a) (h : 2*a < q)
    (divide : q ∣ n+a*a) (large : q*q < n) : Represented n := by
  obtain ⟨v,hv⟩ := divide
  have gt : q < v := by
    by_contra! no
    have := Nat.mul_le_mul_left q no
    omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ q by omega)
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le (show a ≤ v by omega)
  exact ⟨a,b,c,ha,by omega,by omega,by nlinarith only [hv]⟩

private def Valid (r : Row) : Prop :=
  0<r.q ∧ r.q*r.q < width ∧ width+r.q ≤ r.q*2^r.depth ∧
  ∀ i : Fin r.q, r.mask.testBit i.val = false →
    ∃ a : Fin r.q, 0<a.val ∧ 2*a.val<r.q ∧ (i.val + a.val*a.val)%r.q=0

private instance (r : Row) : Decidable (Valid r) := by unfold Valid; infer_instance

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1500000 in
private lemma rowsChecked : rows.all (fun r => decide (Valid r)) = true := by decide +kernel

private lemma tile_true (q m d i : ℕ) (bound : i < q*2^d) (h : m.testBit (i%q) = true) :
    (tile q m d).testBit i = true := by
  induction d generalizing i with
  | zero =>
    simp only [pow_zero,Nat.mul_one] at bound
    simpa [tile,Nat.mod_eq_of_lt bound] using h
  | succ d ih =>
    rw [tile,Nat.testBit_or,Bool.or_eq_true]
    by_cases low : i < q*2^d
    · exact Or.inl (ih _ low h)
    · right
      have ge := Nat.le_of_not_gt low
      rw [Nat.testBit_shiftLeft,decide_eq_true ge,Bool.true_and]
      have large : i < q*2^d + q*2^d := by simpa [pow_succ,Nat.mul_assoc,Nat.mul_two,Nat.mul_add] using bound
      apply ih _ (by omega)
      have e : (i - q*2^d)%q = i%q := by
        calc
          _ = (i - q*2^d + q*2^d)%q := (Nat.add_mul_mod_self_left _ _ _).symm
          _ = _ := by rw [Nat.sub_add_cancel ge]
      rwa [e]

private lemma row_true (r : Row) (vr : Valid r) (b j : ℕ) (small : j < width)
    (no : ¬Represented (b*width+j)) : (rowBits r b).testBit j = true := by
  obtain ⟨qp,qw,deep,mask⟩ := vr
  rw [rowBits,Nat.testBit_or,Bool.or_eq_true]
  by_cases large : r.q*r.q < b*width+j
  · left
    rw [Nat.testBit_shiftRight]
    have rem := Nat.mod_lt (b*width) qp
    apply tile_true _ _ _ _ (by omega)
    have e : ((b*width)%r.q+j)%r.q = (b*width+j)%r.q := Nat.mod_add_mod _ _ _
    rw [e]
    by_contra! bad
    have bit : r.mask.testBit ((b*width+j)%r.q) = false := by cases h : r.mask.testBit ((b*width+j)%r.q) <;> simp_all
    obtain ⟨a,ha,lt,eq⟩ := mask ⟨(b*width+j)%r.q,Nat.mod_lt _ qp⟩ bit
    apply no (factor ha lt ?_ large)
    apply Nat.dvd_of_mod_eq_zero
    exact (Nat.mod_add_mod _ _ _).symm.trans eq
  · right
    have z : b=0 := by
      by_contra! pos
      have := Nat.mul_le_mul_right width (show 1 ≤ b by omega)
      simp only [Nat.one_mul] at this
      omega
    subst b
    simp only [if_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    simp only [Nat.zero_mul,Nat.zero_add] at large
    omega

private lemma survive (b j : ℕ) (hj : j<width) (no : ¬Represented (b*width+j)) :
    (survivors b).testBit j = true := by
  have all (r : Row) (hr : r ∈ rows) := row_true r (of_decide_eq_true (List.all_eq_true.mp rowsChecked r hr)) b j hj no
  have fold (rs : List Row) (sub : ∀ r ∈ rs, r ∈ rows) (w : ℕ) (hw : w.testBit j = true) :
      (rs.foldl (fun v r => v &&& rowBits r b) w).testBit j = true := by
    induction rs generalizing w with
    | nil => exact hw
    | cons r rs ih =>
      change (rs.foldl _ (w &&& rowBits r b)).testBit j = true
      apply ih (fun t ht => sub t (List.mem_cons_of_mem _ ht))
      simp [hw,all r (sub r List.mem_cons_self)]
  exact fold rows (fun _ h => h) _ (by simp [hj])
set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
private theorem positiveCheck : (List.range 1525).all (fun j => survivors (j+1) == 0) = true := by
  decide +kernel

private def known : List ℕ := [1,2,3,4,5,6,7,8,9,10,12,13,15,16,18,21,22,24,25,28,30,33,37,40,42,45,48,57,58,60,70,72,78,85,88,93,102,105,112,120,130,133,165,168,177,190,210,232,240,253,273,280,312,330,345,357,385,408,462,520,760,840,1320,1365,1848]
private def triples : List (ℕ × ℕ × ℕ) := [
  (1,3,4),
  (1,3,6),
  (1,3,10),
  (1,3,15),
  (1,3,16),
  (2,6,11),
  (1,3,33),
  (1,3,36),
  (2,6,17),
  (1,3,40),
  (1,3,61),
  (1,3,66),
  (2,6,32),
  (3,6,35),
  (3,6,56),
  (2,6,80),
  (2,6,87),
  (4,12,55),
  (1,3,366)]
private def value (w : ℕ × ℕ × ℕ) := w.1*w.2.1 + w.2.1*w.2.2 + w.1*w.2.2
private def mark : List ℕ → ℕ
  | [] => 0
  | x::xs => 2^x ||| mark xs

private lemma marked (xs : List ℕ) (n : ℕ) (h : (mark xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [mark] at h
  | cons x xs ih =>
    simp only [mark,Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at h
    exact h.elim (fun e => e ▸ List.mem_cons_self) (fun hx => List.mem_cons_of_mem _ (ih hx))

set_option maxRecDepth 8000 in
private lemma firstCheck : survivors 0 = mark (0 :: known ++ triples.map value) := by decide +kernel

private lemma small_case (n : ℕ) (hn : 0<n) (nk : n ∉ known)
    (h : (survivors 0).testBit n = true) : Represented n := by
  have ta : triples.all (fun w => decide (0<w.1 ∧ w.1<w.2.1 ∧ w.2.1<w.2.2)) = true := by decide +kernel
  rw [firstCheck] at h
  have mem := marked _ _ h
  simp only [List.mem_cons,List.mem_append,List.mem_map] at mem
  rcases mem with (e|hk)|⟨t,ht,eq⟩
  · omega
  · exact (nk hk).elim
  · have ord := of_decide_eq_true (List.all_eq_true.mp ta t ht)
    exact ⟨t.1,t.2.1,t.2.2,ord.1,ord.2.1,ord.2.2,eq.symm⟩

private theorem finite_check (n : ℕ) (hn : 0 < n) (bound : n < 10^8) (nk : n ∉ known) : Represented n := by
  by_contra no
  let b := n / width
  let j := n % width
  have eq : b*width+j=n := by simpa [b,j,Nat.mul_comm,Nat.add_comm] using Nat.mod_add_div n width
  have hj : j < width := Nat.mod_lt _ (by decide)
  have h := survive b j hj (fun rep => no (eq ▸ rep))
  by_cases zero : b=0
  · rw [zero,Nat.zero_mul,Nat.zero_add] at eq
    rw [zero,eq] at h
    exact no (small_case n hn nk h)
  · obtain ⟨i,hi⟩ : ∃ i, b=i+1 := Nat.exists_eq_add_one_of_ne_zero zero
    have lim : b < 1526 := (Nat.div_lt_iff_lt_mul (show 0 < width by decide)).mpr
      (lt_of_lt_of_le bound (by decide))
    have cap : i < 1525 := by omega
    have z := of_decide_eq_true (show decide (survivors (i+1)=0) = true by
      simpa using List.all_eq_true.mp positiveCheck i (List.mem_range.mpr cap))
    rw [hi,z] at h
    simp at h

end Sieve

private theorem mem_listed_of_known {n : ℕ} (hn : n ∈ Sieve.known)
    (hlen : n.primeFactorsList.length = 2) : n ∈ listed := by
  have h : Sieve.known.all (fun m => decide (m.primeFactorsList.length = 2 → m ∈ listed)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h n hn) hlen

end SemiprimeIdoneal

/-!
The derivative-determinant argument adapts the proof in
`proofs/ClassNumberProblem.class_number_problem.variants.imaginary.lean`.
That proof adapts the `ELEM` modules of DrMurphyIsIn and contributors,
`tenth-discriminant` at commit `9078b2bbf205e494b659035465b73e3451738463`
(Apache-2.0), which formalize the Green and van Dijk determinant argument.
Here the quadratic algebra has generator satisfying `ω² = -q`.
-/
section
open QuadraticAlgebra
namespace SemiprimeDeterminant
abbrev OK (c : ℕ) : Type := QuadraticAlgebra ℤ (-(c : ℤ)) 0
abbrev Fp2 (c p : ℕ) : Type := QuadraticAlgebra (ZMod p) (-(c : ZMod p)) 0
def IsInert (c p : ℕ) : Prop := ∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p)
instance instFactField {c p : ℕ} [h : Fact (IsInert c p)] :
    Fact (∀ r : ZMod p, r ^ 2 ≠ -(c : ZMod p) + 0 * r) :=
  ⟨fun r => by simpa using h.out r⟩

open scoped Classical in
noncomputable def Iinert (q R : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesLE R).filter (IsInert q), Real.log p / p
def Sof (R : ℕ) : ℕ := R / 12
def Jof (R : ℕ) : ℕ := (R + 47) / 48
noncomputable def A0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R * Real.sqrt q)⌉₊
noncomputable def B0 (q R : ℕ) : ℕ := ⌈Real.sqrt (R / Real.sqrt q)⌉₊
abbrev Row (R : ℕ) : Type := Fin R × Fin (Sof R)
abbrev Node (q R : ℕ) : Type := Fin (2 * A0 q R + 1) × Fin (2 * B0 q R + 1)
abbrev Col (q R : ℕ) : Type := Node q R × Fin (Jof R)
noncomputable def node (q R : ℕ) (n : Node q R) : OK q :=
  ⟨(n.1 : ℤ) - A0 q R, (n.2 : ℤ) - B0 q R⟩
noncomputable def M (q R : ℕ) : Matrix (Row R) (Col q R) (OK q) :=
  fun rs zk =>
    ((rs.1 : ℕ).descFactorial (zk.2 : ℕ) : OK q) * node q R zk.1 ^ ((rs.1 : ℕ) - zk.2) *
      star (node q R zk.1) ^ (rs.2 : ℕ)
noncomputable def minor (q R : ℕ) (f : Row R → Col q R) : OK q :=
  ((M q R).submatrix id f).det
noncomputable def Delta (q R : ℕ) (f : Row R → Col q R) : ℝ :=
  ((QuadraticAlgebra.norm (minor q R f) : ℤ) : ℝ)
end SemiprimeDeterminant
end


namespace SemiprimeDeterminant

def Nonvanishing : Prop :=
  ∀ q R : ℕ, 32768 ≤ q → R.Prime → IsInert q R → q ^ 4 < R →
    ∃ f : Row R → Col q R, minor q R f ≠ 0

def SizeBound : Prop :=
  ∀ q R : ℕ, 32768 ≤ q → q ^ 4 < R →
    ∀ f : Row R → Col q R,
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) ≤
        9 / 16 * Real.log R + 25 / 96 * Real.log q + 25 / 24 * Real.log 2 + 6 * Real.log R / R

def DivisibilityBound : Prop :=
  ∀ q R : ℕ, 32768 ≤ q → q ^ 4 < R →
    ∀ f : Row R → Col q R, minor q R f ≠ 0 →
      Iinert q R - Iinert q R / (2 * Sof R) - 79 / 18 ≤
        Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R)

end SemiprimeDeterminant

section
namespace SemiprimeDeterminant.Primes
open Real
theorem log_four_eq : log 4 = 2 * log 2 := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
  norm_num
theorem log_four_lt_three_halves : log 4 < 3 / 2 := by
  rw [log_four_eq]
  linarith [log_two_lt_d9]
theorem log_three_lt : log 3 < 5 / 3 * log 2 := by
  have h : log ((3 : ℝ) ^ 3) < log ((2 : ℝ) ^ 5) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith
theorem log_five_lt : log 5 < 7 / 3 * log 2 := by
  have h : log ((5 : ℝ) ^ 3) < log ((2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  linarith
theorem three_halves_lt_log_seven : 3 / 2 < log 7 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h3 : exp 3 < 49 := by
    have he : exp 3 = exp 1 ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [he]
    have h1 := exp_one_lt_d9
    have h0 := (exp_pos 1).le
    calc exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by gcongr
      _ < 49 := by norm_num
  have hsq : exp (3 / 2) ^ 2 = exp 3 := by
    rw [← Real.exp_nat_mul]
    norm_num
  nlinarith [exp_pos (3 / 2)]
end SemiprimeDeterminant.Primes
end

section
namespace SemiprimeDeterminant.Primes
open Real Finset
theorem theta_lt_three_halves_mul {x : ℝ} (hx : 0 < x) : Chebyshev.theta x < 3 / 2 * x :=
  (Chebyshev.theta_le_log4_mul_x hx.le).trans_lt
    (mul_lt_mul_of_pos_right log_four_lt_three_halves hx)
theorem sum_log_le_theta {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n) :
    ∑ p ∈ s, log (p : ℝ) ≤ Chebyshev.theta n := by
  rw [Chebyshev.theta_eq_sum_primesLE_log]
  exact sum_le_sum_of_subset_of_nonneg hs fun p _ _ => log_natCast_nonneg p
theorem sum_log_lt_three_halves_mul {s : Finset ℕ} {n : ℕ} (hs : s ⊆ Nat.primesLE n)
    (hn : 0 < n) : ∑ p ∈ s, log (p : ℝ) < 3 / 2 * n :=
  (sum_log_le_theta hs).trans_lt (theta_lt_three_halves_mul (by exact_mod_cast hn))
end SemiprimeDeterminant.Primes
end

section
namespace SemiprimeDeterminant.Primes
open Real Finset
noncomputable def sumLogDivSqBound : ℝ :=
  log 2 / 4 + log 3 / 9 + log 5 / 25 + (log 5 + 1) / 10
theorem sumLogDivSqBound_lt : sumLogDivSqBound < 2 / 3 := by
  unfold sumLogDivSqBound
  linarith [log_three_lt, log_five_lt, log_two_lt_d9]
theorem two_mul_log_div_sq_le {n : ℝ} (hn : 7 ≤ n) :
    2 * (log n / n ^ 2) ≤ (log (n - 2) + 1) / (n - 2) - (log n + 1) / n := by
  have ha : 0 < n - 2 := by linarith
  have hn0 : 0 < n := by linarith
  have h1 : (n - 2) * log n - 2 ≤ (n - 2) * log (n - 2) := by
    have h := Real.log_le_sub_one_of_pos (div_pos hn0 ha)
    rw [Real.log_div hn0.ne' ha.ne'] at h
    have h' : n / (n - 2) - 1 = 2 / (n - 2) := by field_simp; ring
    rw [h'] at h
    have h'' := mul_le_mul_of_nonneg_left h ha.le
    rw [mul_div_cancel₀ _ ha.ne'] at h''
    nlinarith
  have hl : 3 / 2 ≤ log n :=
    (three_halves_lt_log_seven.trans_le (Real.log_le_log (by norm_num) hn)).le
  have h2 : n ≤ (n - 2) * log n := by nlinarith
  have key : (n - 2) * ((n - 2) * (2 * log n + (log n + 1) * n)) ≤
      (n - 2) * ((log (n - 2) + 1) * n ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg n)]
  have key' : (n - 2) * (2 * log n + (log n + 1) * n) ≤ (log (n - 2) + 1) * n ^ 2 :=
    le_of_mul_le_mul_left key ha
  have hq : (2 * log n + (log n + 1) * n) / n ^ 2 ≤ (log (n - 2) + 1) / (n - 2) := by
    rw [div_le_div_iff₀ (by positivity) ha]
    linarith
  have he : (2 * log n + (log n + 1) * n) / n ^ 2 = 2 * (log n / n ^ 2) + (log n + 1) / n := by
    field_simp
  linarith
theorem sum_odd_tail_le (K : ℕ) :
    ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 ≤
      (log 5 + 1) / 10 := by
  set G : ℕ → ℝ := fun k => (log ((2 * k + 5 : ℕ) : ℝ) + 1) / ((2 * k + 5 : ℕ) : ℝ) with hG
  have hstep : ∀ k, 2 * (log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2) ≤
      G k - G (k + 1) := by
    intro k
    have h7 : (7 : ℝ) ≤ ((2 * k + 7 : ℕ) : ℝ) := by push_cast; linarith [k.cast_nonneg (α := ℝ)]
    have h := two_mul_log_div_sq_le h7
    have e1 : ((2 * k + 7 : ℕ) : ℝ) - 2 = ((2 * k + 5 : ℕ) : ℝ) := by push_cast; ring
    have e2 : ((2 * (k + 1) + 5 : ℕ) : ℝ) = ((2 * k + 7 : ℕ) : ℝ) := by push_cast; ring
    rw [e1] at h
    simp only [hG, e2]
    exact h
  have htel := Finset.sum_range_sub' G K
  have hGK : 0 ≤ G K := by
    simp only [hG]
    have : (1 : ℝ) ≤ ((2 * K + 5 : ℕ) : ℝ) := by push_cast; linarith [K.cast_nonneg (α := ℝ)]
    exact div_nonneg (by linarith [Real.log_nonneg this]) (by linarith)
  have hG0 : G 0 = (log 5 + 1) / 5 := by norm_num [hG]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ range K) => hstep k
  rw [← Finset.mul_sum, htel, hG0] at hsum
  linarith
theorem sum_log_div_sq_le {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 ≤ sumLogDivSqBound := by
  set f : ℕ → ℝ := fun p => log (p : ℝ) / (p : ℝ) ^ 2 with hf
  have hf0 : ∀ p, 0 ≤ f p := fun p => div_nonneg (log_natCast_nonneg p) (sq_nonneg _)
  set K := s.sup id + 1
  set img := (range K).image (fun k => 2 * k + 7)
  have hsub : s ⊆ {2, 3, 5} ∪ img := by
    intro p hp
    have hpp := hs p hp
    have hle : p ≤ s.sup id := Finset.le_sup (f := id) hp
    rcases hpp.eq_two_or_odd' with h2 | hodd
    · simp [h2]
    · by_cases h35 : p = 3 ∨ p = 5
      · rcases h35 with h | h <;> simp [h]
      · have h7 : 7 ≤ p := by
          have h2le := hpp.two_le
          obtain ⟨j, hj⟩ := hodd
          push Not at h35
          have h4 : p ≠ 4 := by omega
          have h6 : p ≠ 6 := by omega
          omega
        apply Finset.mem_union_right
        simp only [img, Finset.mem_image, Finset.mem_range]
        obtain ⟨j, hj⟩ := hodd
        refine ⟨(p - 7) / 2, by omega, by omega⟩
  have hdisj : Disjoint ({2, 3, 5} : Finset ℕ) img := by
    rw [Finset.disjoint_left]
    intro a ha hb
    simp only [img, Finset.mem_image] at hb
    obtain ⟨k, _, rfl⟩ := hb
    simp at ha
  have hinj : Set.InjOn (fun k => 2 * k + 7) (range K : Set ℕ) := by
    intro a _ b _ h
    simp only at h
    omega
  calc ∑ p ∈ s, f p ≤ ∑ p ∈ {2, 3, 5} ∪ img, f p :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf0 p
    _ = ∑ p ∈ ({2, 3, 5} : Finset ℕ), f p + ∑ p ∈ img, f p := sum_union hdisj
    _ = (log 2 / 4 + log 3 / 9 + log 5 / 25) +
          ∑ k ∈ range K, log ((2 * k + 7 : ℕ) : ℝ) / ((2 * k + 7 : ℕ) : ℝ) ^ 2 := by
        rw [sum_image hinj]
        simp only [hf]
        norm_num
        ring
    _ ≤ (log 2 / 4 + log 3 / 9 + log 5 / 25) + (log 5 + 1) / 10 := by
        linarith [sum_odd_tail_le K]
    _ = sumLogDivSqBound := by unfold sumLogDivSqBound; ring
theorem sum_log_div_sq_lt_two_thirds {s : Finset ℕ} (hs : ∀ p ∈ s, p.Prime) :
    ∑ p ∈ s, log (p : ℝ) / (p : ℝ) ^ 2 < 2 / 3 :=
  (sum_log_div_sq_le hs).trans_lt sumLogDivSqBound_lt
end SemiprimeDeterminant.Primes
end

section
namespace SemiprimeDeterminant.Primes
open Nat hiding log
open Real Finset
theorem log_factorial_eq_sum (m : ℕ) :
    log ((m ! : ℕ) : ℝ) = ∑ p ∈ primesLE m, ((m !).factorization p : ℝ) * log (p : ℝ) := by
  rw [Real.log_nat_eq_sum_factorization]
  refine Finsupp.sum_of_support_subset _ ?_ _ (fun p _ => by simp)
  intro p hp
  rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
  exact mem_primesLE.mpr ⟨(Nat.Prime.dvd_factorial hp.1).mp hp.2.1, hp.1⟩
theorem factorization_factorial_mul_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    (p - 1) * (m !).factorization p ≤ m := by
  have := Fact.mk hp
  rw [Nat.factorization_def _ hp, sub_one_mul_padicValNat_factorial]
  exact Nat.sub_le _ _
theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m / p ≤ (m !).factorization p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hb : Nat.log p m < m + 1 := Nat.lt_succ_of_lt (Nat.log_lt_self p hm.ne')
  rw [Nat.factorization_factorial hp hb]
  have h1 : 1 ∈ Ico 1 (m + 1) := by simp; omega
  have := Finset.single_le_sum (f := fun i => m / p ^ i) (fun _ _ => Nat.zero_le _) h1
  simpa using this
theorem factorization_factorial_mul_log_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ((m !).factorization p : ℝ) * log (p : ℝ) ≤
      m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hv : ((p : ℝ) - 1) * ((m !).factorization p : ℝ) ≤ m := by
    have := (Nat.cast_le (α := ℝ)).mpr (factorization_factorial_mul_le hp m)
    rwa [Nat.cast_mul, Nat.cast_sub hp.one_le, Nat.cast_one] at this
  have hdiv : ((m !).factorization p : ℝ) ≤ m / ((p : ℝ) - 1) := by
    rw [le_div_iff₀ hp1]; linarith
  have hfrac : (m : ℝ) / ((p : ℝ) - 1) ≤ m / p + 2 * m / (p : ℝ) ^ 2 := by
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    have hp0 : (0 : ℝ) < p := by linarith
    rw [div_add_div _ _ hp0.ne' (by positivity), div_le_div_iff₀ hp1 (by positivity)]
    nlinarith [mul_nonneg hm (sub_nonneg.mpr hp2), mul_nonneg (mul_nonneg hm hp0.le)
      (sub_nonneg.mpr hp2)]
  calc ((m !).factorization p : ℝ) * log (p : ℝ) ≤ (m / p + 2 * m / (p : ℝ) ^ 2) * log p :=
        mul_le_mul_of_nonneg_right (hdiv.trans hfrac) hl
    _ = m * (log (p : ℝ) / p) + 2 * m * (log (p : ℝ) / (p : ℝ) ^ 2) := by ring
theorem mul_log_div_sub_le {p : ℕ} (hp : p.Prime) (m : ℕ) :
    m * (log (p : ℝ) / p) - log (p : ℝ) ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hl : 0 ≤ log (p : ℝ) := log_natCast_nonneg p
  have hfl : (m : ℝ) / p - 1 ≤ ((m / p : ℕ) : ℝ) := by
    rw [← Nat.floor_div_eq_div (K := ℝ)]
    exact (Nat.sub_one_lt_floor _).le
  have hv : (m : ℝ) / p - 1 ≤ ((m !).factorization p : ℝ) :=
    hfl.trans (by exact_mod_cast div_le_factorization_factorial hp m)
  calc m * (log (p : ℝ) / p) - log (p : ℝ) = ((m : ℝ) / p - 1) * log p := by ring
    _ ≤ ((m !).factorization p : ℝ) * log (p : ℝ) := mul_le_mul_of_nonneg_right hv hl
theorem mul_log_sub_le_log_factorial (m : ℕ) :
    (m : ℝ) * log m - m ≤ log ((m ! : ℕ) : ℝ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h := Real.pow_div_factorial_le_exp (m : ℝ) hm0.le m
  have h' := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div (by positivity) hf0.ne', Real.log_pow] at h'
  linarith
theorem log_factorial_le_mul_log (m : ℕ) : log ((m ! : ℕ) : ℝ) ≤ m * log m := by
  have hf0 : (0 : ℝ) < (m ! : ℕ) := by exact_mod_cast m.factorial_pos
  have h : ((m ! : ℕ) : ℝ) ≤ (m : ℝ) ^ m := by exact_mod_cast Nat.factorial_le_pow m
  have := Real.log_le_log hf0 h
  rwa [Real.log_pow] at this
theorem log_sub_lt_sum_log_div {m : ℕ} (hm : 1 ≤ m) :
    log (m : ℝ) - 7 / 3 < ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hB := sum_log_div_sq_lt_two_thirds (s := primesLE m) fun p hp => prime_of_mem_primesLE hp
  have hsum : log ((m ! : ℕ) : ℝ) ≤
      m * ∑ p ∈ primesLE m, log (p : ℝ) / p +
        2 * m * ∑ p ∈ primesLE m, log (p : ℝ) / (p : ℝ) ^ 2 := by
    rw [log_factorial_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun p hp =>
      factorization_factorial_mul_log_le (prime_of_mem_primesLE hp) m
  have hlow := mul_log_sub_le_log_factorial m
  have : (m : ℝ) * (log m - 7 / 3) < m * ∑ p ∈ primesLE m, log (p : ℝ) / p := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
theorem sum_log_div_lt_log_add {m : ℕ} (hm : 1 ≤ m) :
    ∑ p ∈ primesLE m, log (p : ℝ) / p < log (m : ℝ) + 3 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hθ := sum_log_lt_three_halves_mul (s := primesLE m) (n := m) (subset_refl _) hm
  have hsum : m * ∑ p ∈ primesLE m, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) ≤
      log ((m ! : ℕ) : ℝ) := by
    rw [log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun p hp => mul_log_div_sub_le (prime_of_mem_primesLE hp) m
  have hup := log_factorial_le_mul_log m
  have : (m : ℝ) * ∑ p ∈ primesLE m, log (p : ℝ) / p < m * (log m + 3 / 2) := by
    nlinarith
  exact lt_of_mul_lt_mul_left this hm0.le
theorem sum_Ioc_eq_sub {m n : ℕ} (hmn : m ≤ n) :
    ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p =
      ∑ p ∈ primesLE n, log (p : ℝ) / p - ∑ p ∈ primesLE m, log (p : ℝ) / p := by
  rw [eq_sub_iff_add_eq, ← Finset.sum_filter_add_sum_filter_not (primesLE n) (fun p => m < p)]
  congr 2
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_Ioc, mem_primesLE, hp, and_true,
      and_false, false_and]
    omega
  · ext p
    by_cases hp : p.Prime <;> simp only [mem_filter, mem_primesLE, not_lt, hp, and_true,
      and_false, false_and]
    omega
theorem log_sub_log_sub_lt_sum_Ioc {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    log (n : ℝ) - log (m : ℝ) - 23 / 6 < ∑ p ∈ (Ioc m n).filter Nat.Prime, log (p : ℝ) / p := by
  rw [sum_Ioc_eq_sub hmn]
  linarith [log_sub_lt_sum_log_div (hm.trans hmn), sum_log_div_lt_log_add hm]
end SemiprimeDeterminant.Primes
end
section
open QuadraticAlgebra Polynomial
namespace SemiprimeDeterminant
variable {c p : ℕ}
def redHom (c p : ℕ) : OK c →+* Fp2 c p where
  toFun z := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  map_one' := by ext <;> simp
  map_mul' z w := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' z w := by ext <;> simp
theorem redHom_re (z : OK c) : (redHom c p z).re = (z.re : ZMod p) := rfl
theorem redHom_im (z : OK c) : (redHom c p z).im = (z.im : ZMod p) := rfl
theorem redHom_star (z : OK c) : redHom c p (star z) = star (redHom c p z) := by
  ext <;> simp [redHom_re, redHom_im]
theorem natCast_dvd_of_redHom_eq_zero {w : OK c} (h : redHom c p w = 0) : (p : OK c) ∣ w := by
  have hre : (w.re : ZMod p) = 0 := by simpa [redHom_re, redHom_im] using congrArg QuadraticAlgebra.re h
  have him : (w.im : ZMod p) = 0 := by simpa [redHom_re, redHom_im] using congrArg QuadraticAlgebra.im h
  rw [show (p : OK c) = algebraMap ℤ (OK c) (p : ℤ) by simp, algebraMap_dvd_iff]
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hre,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp him⟩
section field
variable [hp : Fact p.Prime] [hi : Fact (IsInert c p)]
instance : CharP (Fp2 c p) p := charP_of_injective_algebraMap algebraMap_injective p
omit hi in
theorem star_omega_eq : star (ω : Fp2 c p) = -ω := by
  ext <;> simp
theorem omega_sq_eq : (ω : Fp2 c p) ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
  ext <;> simp [pow_two]
theorem omega_pow_ne_omega : (ω : Fp2 c p) ^ p ≠ ω := by
  intro h
  have : NeZero p := ⟨hp.out.ne_zero⟩
  set F := Fp2 c p
  set ι := algebraMap (ZMod p) F
  have hP : (X ^ p - X : F[X]) ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero F hp.out.one_lt
  have hnot : (ω : F) ∉ Finset.univ.image ι := by
    simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro x hx
    have := congrArg QuadraticAlgebra.im hx
    rw [show (ι x).im = 0 from rfl, omega_im] at this
    exact zero_ne_one this
  set Z : Finset F := insert ω (Finset.univ.image ι)
  have hcard : Z.card = p + 1 := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ algebraMap_injective,
      Finset.card_univ, ZMod.card]
  have hsub : Z.val ⊆ (X ^ p - X : F[X]).roots := by
    intro z hz
    rw [mem_roots hP, IsRoot.def, eval_sub, eval_pow, eval_X, sub_eq_zero]
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact h
    · obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hz
      rw [← map_pow, ZMod.pow_card]
  have := card_le_degree_of_subset_roots hsub
  rw [hcard, FiniteField.X_pow_card_sub_X_natDegree_eq F hp.out.one_lt] at this
  omega
theorem omega_pow_eq_star : (ω : Fp2 c p) ^ p = star ω := by
  set u := (ω : Fp2 c p) ^ p with hu
  have hu2 : u ^ 2 = algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p)) := by
    calc u ^ 2 = ((ω : Fp2 c p) ^ 2) ^ p := by rw [hu, ← pow_mul, ← pow_mul, mul_comm]
      _ = (algebraMap (ZMod p) (Fp2 c p) (-(c : ZMod p))) ^ p := by rw [omega_sq_eq]
      _ = _ := by rw [← map_pow, ZMod.pow_card]
  have hprod : (u - ω) * (u - star ω) = 0 := by
    rw [star_omega_eq]
    linear_combination hu2 - omega_sq_eq (c := c) (p := p)
  rcases mul_eq_zero.mp hprod with h | h
  · exact absurd (sub_eq_zero.mp h) omega_pow_ne_omega
  · exact sub_eq_zero.mp h
theorem pow_char_eq_star (w : Fp2 c p) : w ^ p = star w := by
  have hw : w = algebraMap (ZMod p) (Fp2 c p) w.re + algebraMap (ZMod p) (Fp2 c p) w.im * ω := by
    ext <;> simp
  rw [hw, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card,
    omega_pow_eq_star]
  ext <;> simp
end field
theorem frobenius_dvd (hp : p.Prime) (hi : IsInert c p) (z : OK c) :
    (p : OK c) ∣ z ^ p - star z := by
  have := Fact.mk hp
  have := Fact.mk hi
  apply natCast_dvd_of_redHom_eq_zero
  rw [map_sub, map_pow, redHom_star, pow_char_eq_star, sub_self]
end SemiprimeDeterminant
end

section
namespace SemiprimeDeterminant
open Matrix Module
theorem exists_det_submatrix_ne_zero {K : Type*} [Field K] {m n : Type*} [Fintype m]
    [DecidableEq m] [Fintype n] (A : Matrix m n K) (hA : LinearIndependent K A.row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  classical
  obtain ⟨κ, a, ha, hspan, hli⟩ := exists_linearIndependent' K A.col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card m = Fintype.card κ := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp hli, Set.finrank, hspan,
      ← rank_eq_finrank_span_cols, hA.rank_matrix]
  let e : m ≃ κ := Fintype.equivOfCardEq hcard
  refine ⟨a ∘ e, ha.comp e.injective, ?_⟩
  have hcol : (A.submatrix id (a ∘ e)).col = A.col ∘ a ∘ e := by
    ext j i; rfl
  have hli' : LinearIndependent K (A.submatrix id (a ∘ e)).col := by
    rw [hcol]; exact hli.comp e e.injective
  exact ((isUnit_iff_isUnit_det _).mp (linearIndependent_cols_iff_isUnit.mp hli')).ne_zero
theorem det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [CommRing F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] (A : Matrix m n S) (f : m → n)
    (h : ((A.map φ).submatrix id f).det ≠ 0) : (A.submatrix id f).det ≠ 0 := by
  intro h0
  apply h
  rw [submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, h0, map_zero]
theorem exists_det_submatrix_ne_zero_of_map {S F : Type*} [CommRing S] [Field F] (φ : S →+* F)
    {m n : Type*} [Fintype m] [DecidableEq m] [Fintype n] (A : Matrix m n S)
    (hA : LinearIndependent F (A.map φ).row) :
    ∃ f : m → n, Function.Injective f ∧ (A.submatrix id f).det ≠ 0 := by
  obtain ⟨f, hf, hdet⟩ := exists_det_submatrix_ne_zero (A.map φ) hA
  exact ⟨f, hf, det_submatrix_ne_zero_of_map φ A f hdet⟩
end SemiprimeDeterminant
end

section
namespace SemiprimeDeterminant
open Polynomial
theorem le_rootMultiplicity_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) {t : K} {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ k < J, (derivative^[k] G).eval t = 0) : J ≤ G.rootMultiplicity t := by
  rcases J with _ | n
  · exact Nat.zero_le _
  · refine Nat.succ_le_of_lt
      (lt_rootMultiplicity_of_isRoot_iterate_derivative_of_mem_nonZeroDivisors' hG
        (fun m hm => hvan m (Nat.lt_succ_of_le hm)) ?_)
    intro m hm hm0
    exact mem_nonZeroDivisors_of_ne_zero (hJ m (Nat.lt_succ_of_le hm) hm0)
theorem card_mul_le_natDegree_of_iterate_derivative {K : Type*} [Field K] {G : K[X]}
    (hG : G ≠ 0) (Z : Finset K) {J : ℕ} (hJ : ∀ m, m < J → m ≠ 0 → (m : K) ≠ 0)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) :
    Z.card * J ≤ G.natDegree := by
  classical
  have hle : J • Z.val ≤ G.roots := by
    rw [Multiset.le_iff_count]
    intro a
    rw [Multiset.count_nsmul, count_roots]
    by_cases ha : a ∈ Z
    · rw [Multiset.count_eq_one_of_mem Z.nodup ha, mul_one]
      exact le_rootMultiplicity_of_iterate_derivative hG hJ (hvan a ha)
    · rw [Multiset.count_eq_zero_of_notMem ha, mul_zero]
      exact Nat.zero_le _
  calc Z.card * J = Multiset.card (J • Z.val) := by
        rw [Multiset.card_nsmul, mul_comm]; rfl
    _ ≤ Multiset.card G.roots := Multiset.card_le_card hle
    _ ≤ G.natDegree := card_roots' G
theorem eq_zero_of_iterate_derivative_charP {K : Type*} [Field K] (p : ℕ) [CharP K p]
    {G : K[X]} (Z : Finset K) {J : ℕ} (hJp : J ≤ p) (hdeg : G.natDegree < Z.card * J)
    (hvan : ∀ z ∈ Z, ∀ k < J, (derivative^[k] G).eval z = 0) : G = 0 := by
  by_contra hG
  refine absurd (card_mul_le_natDegree_of_iterate_derivative hG Z ?_ hvan) (not_le.mpr hdeg)
  intro m hm hm0 h
  rw [CharP.cast_eq_zero_iff K p] at h
  have := Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h
  omega
theorem descFactorial_add_mul_cast {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) : (((r + R * s).descFactorial k : ℕ) : K) = ((r.descFactorial k : ℕ) : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, ih]
    by_cases hk : k ≤ r
    · rw [show r + R * s - k = (r - k) + R * s by omega, Nat.cast_add, Nat.cast_mul,
        CharP.cast_eq_zero K R, zero_mul, add_zero]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega), Nat.cast_zero, mul_zero, mul_zero]
theorem eval_iterate_derivative_X_pow_add_mul {K : Type*} [CommRing K] (R : ℕ) [CharP K R]
    (r s k : ℕ) (x : K) :
    (derivative^[k] (X ^ (r + R * s) : K[X])).eval x
      = ((r.descFactorial k : ℕ) : K) * x ^ (r - k) * (x ^ R) ^ s := by
  rw [iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_natCast, eval_pow, eval_X,
    descFactorial_add_mul_cast R]
  by_cases hk : k ≤ r
  · rw [show r + R * s - k = (r - k) + R * s by omega, pow_add, pow_mul, mul_assoc]
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
def derivMatrix {K : Type*} [CommRing K] {ι : Type*} (R S J : ℕ) (x w : ι → K) :
    Matrix (Fin R × Fin S) (ι × Fin J) K :=
  fun p c => (((p.1 : ℕ).descFactorial c.2 : ℕ) : K) * x c.1 ^ ((p.1 : ℕ) - c.2)
    * w c.1 ^ (p.2 : ℕ)
theorem add_mul_injective {R S : ℕ} {p q : Fin R × Fin S}
    (h : (p.1 : ℕ) + R * p.2 = q.1 + R * q.2) : p = q := by
  have hR : 0 < R := p.1.pos
  have h1 : (p.1 : ℕ) = q.1 := by
    have := congrArg (· % R) h
    simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.1.isLt, Nat.mod_eq_of_lt q.1.isLt]
      using this
  have h2 : (p.2 : ℕ) = q.2 := by
    have := congrArg (· / R) h
    simpa [Nat.add_mul_div_left _ _ hR, Nat.div_eq_of_lt p.1.isLt, Nat.div_eq_of_lt q.1.isLt]
      using this
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)
theorem derivMatrix_rows_linearIndependent {K : Type*} [Field K] (R : ℕ) [CharP K R]
    {S J : ℕ} {ι : Type*} [Fintype ι] (hJR : J ≤ R) (hRS : R * S ≤ Fintype.card ι * J)
    (x : ι → K) (hx : Function.Injective x) :
    LinearIndependent K (derivMatrix R S J x (fun i => x i ^ R)).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg p
  have hRS0 : 0 < R * S := Nat.mul_pos p.1.pos p.2.pos
  let G : K[X] := ∑ q : Fin R × Fin S, C (g q) * X ^ ((q.1 : ℕ) + R * q.2)
  have hval : ∀ i : ι, ∀ k : Fin J, (derivative^[k] G).eval (x i) = 0 := by
    intro i k
    have h1 := congrFun hg (i, k)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1
    rw [← h1, iterate_derivative_sum, eval_finsetSum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [iterate_derivative_C_mul, eval_mul, eval_C, eval_iterate_derivative_X_pow_add_mul R]
    simp only [Matrix.row, derivMatrix, mul_assoc]
  have hdeg : G.natDegree < (Finset.univ.image x).card * J := by
    rw [Finset.card_image_of_injective _ hx, Finset.card_univ]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ (n := R * S - 1) ?_)
      (by omega)
    intro q _
    refine (natDegree_C_mul_X_pow_le _ _).trans ?_
    have hq1 := q.1.isLt
    have hq2 := q.2.isLt
    have : R * (q.2 : ℕ) + R ≤ R * S := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hq2
    omega
  have hG : G = 0 := by
    refine eq_zero_of_iterate_derivative_charP R _ hJR hdeg ?_
    intro z hz k hk
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hz
    exact hval i ⟨k, hk⟩
  have hcoeff := congrArg (fun P : K[X] => P.coeff ((p.1 : ℕ) + R * p.2)) hG
  simp only [G, finsetSum_coeff, coeff_C_mul, coeff_X_pow, coeff_zero] at hcoeff
  rw [Finset.sum_eq_single p] at hcoeff
  · simpa using hcoeff
  · intro q _ hqp
    split_ifs with h
    · exact absurd (add_mul_injective h).symm hqp
    · exact mul_zero _
  · intro hp; exact absurd (Finset.mem_univ p) hp
end SemiprimeDeterminant
end

section
open QuadraticAlgebra
namespace SemiprimeDeterminant
theorem Jof_le {R : ℕ} (hR : 1 ≤ R) : Jof R ≤ R := by
  unfold Jof; omega
theorem le_A0_mul_B0 {q : ℕ} (R : ℕ) (hq : 0 < q) : R ≤ A0 q R * B0 q R := by
  have hsq : 0 < √(q : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hq)
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have key : (R : ℝ) ≤ (A0 q R : ℝ) * B0 q R := by
    calc (R : ℝ) = √((R : ℝ) * √q) * √((R : ℝ) / √q) := by
          rw [← Real.sqrt_mul (by positivity),
            show (R : ℝ) * √q * (R / √q) = R * R by field_simp, Real.sqrt_mul_self hR0]
      _ ≤ A0 q R * B0 q R :=
          mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (Real.sqrt_nonneg _) (Nat.cast_nonneg _)
  exact_mod_cast key
theorem four_mul_le_card_node {q : ℕ} (R : ℕ) (hq : 0 < q) :
    4 * R ≤ Fintype.card (Node q R) := by
  have h := le_A0_mul_B0 R hq
  simp only [Node, Fintype.card_prod, Fintype.card_fin]
  nlinarith
theorem R_mul_Sof_le {q : ℕ} (R : ℕ) (hq : 0 < q) :
    R * Sof R ≤ Fintype.card (Node q R) * Jof R := by
  have hn := four_mul_le_card_node R hq
  have h12 : 12 * Sof R ≤ R := by unfold Sof; omega
  have h48 : R ≤ 48 * Jof R := by unfold Jof; omega
  refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 48 by norm_num)
  calc 48 * (R * Sof R) = 4 * R * (12 * Sof R) := by ring
    _ ≤ 4 * R * R := Nat.mul_le_mul_left _ h12
    _ ≤ Fintype.card (Node q R) * (48 * Jof R) := Nat.mul_le_mul hn h48
    _ = 48 * (Fintype.card (Node q R) * Jof R) := by ring
theorem two_ceil_sqrt_add_one_le {x : ℝ} {R : ℕ} (hx : 16 * x ≤ (R : ℝ) ^ 2)
    (hR : 6 ≤ R) : 2 * ⌈√x⌉₊ + 1 ≤ R := by
  have hR6 : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : √x ≤ (R : ℝ) / 4 := by
    rw [Real.sqrt_le_left (by positivity)]
    have : ((R : ℝ) / 4) ^ 2 = (R : ℝ) ^ 2 / 16 := by ring
    rw [this]; linarith
  have hc : (⌈√x⌉₊ : ℝ) < √x + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have : ((2 * ⌈√x⌉₊ + 1 : ℕ) : ℝ) < R := by push_cast; linarith
  exact (by exact_mod_cast this : 2 * ⌈√x⌉₊ + 1 < R).le
theorem sixteen_mul_lt {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 16 * q < R ∧ 16 ≤ R := by
  have h9 : 9 ≤ q * q := Nat.mul_le_mul hq hq
  have h27 : 27 ≤ q * q * q := Nat.mul_le_mul h9 hq
  have h4 : q ^ 4 = q * q * q * q := by ring
  have : 16 * q ≤ q * q * q * q := Nat.mul_le_mul_right q (by omega)
  constructor <;> nlinarith
theorem two_A0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * A0 q R + 1 ≤ R := by
  obtain ⟨h16q, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have hsq : √(q : ℝ) ≤ q :=
    Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ q by omega)))
  have h16q' : (16 : ℝ) * q < R := by exact_mod_cast h16q
  have hmain : 16 * ((R : ℝ) * √q) ≤ (R : ℝ) ^ 2 := by
    have : 16 * √(q : ℝ) ≤ R := by linarith
    nlinarith [mul_le_mul_of_nonneg_left this hR0]
  exact two_ceil_sqrt_add_one_le hmain (by omega)
theorem two_B0_add_one_le {q R : ℕ} (hq : 3 ≤ q) (hR : q ^ 4 < R) : 2 * B0 q R + 1 ≤ R := by
  obtain ⟨-, h16⟩ := sixteen_mul_lt hq hR
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  have h16' : (16 : ℝ) ≤ R := by exact_mod_cast h16
  have h1 : (1 : ℝ) ≤ √(q : ℝ) := by
    rw [Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)]
    rw [one_pow]; exact_mod_cast (show 1 ≤ q by omega)
  have hdiv : (R : ℝ) / √q ≤ R := div_le_self hR0 h1
  have hmain : 16 * ((R : ℝ) / √q) ≤ (R : ℝ) ^ 2 := by nlinarith
  exact two_ceil_sqrt_add_one_le hmain (by omega)
theorem redHom_node_injective {q R : ℕ} (hA : 2 * A0 q R + 1 ≤ R) (hB : 2 * B0 q R + 1 ≤ R) :
    Function.Injective (fun n : Node q R => redHom q R (node q R n)) := by
  intro n n' h
  have hre := congrArg QuadraticAlgebra.re h
  have him := congrArg QuadraticAlgebra.im h
  simp only [redHom_re, redHom_im, node] at hre him
  push_cast at hre him
  rw [sub_left_inj] at hre him
  have h1 := n.1.isLt
  have h1' := n'.1.isLt
  have h2 := n.2.isLt
  have h2' := n'.2.isLt
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    at hre him
  exact Prod.ext (Fin.ext hre) (Fin.ext him)
end SemiprimeDeterminant
end

section
open QuadraticAlgebra
namespace SemiprimeDeterminant
theorem map_redHom_M (q R : ℕ) [Fact R.Prime] [Fact (IsInert q R)] :
    (M q R).map (redHom q R) =
      derivMatrix R (Sof R) (Jof R) (fun n => redHom q R (node q R n))
        (fun n => redHom q R (node q R n) ^ R) := by
  refine Matrix.ext fun rs zk => ?_
  simp only [Matrix.map_apply, M, derivMatrix, map_mul, map_pow, map_natCast, redHom_star,
    pow_char_eq_star]
theorem nonvanishing : Nonvanishing := by
  intro q R hq hR hi h4
  have := Fact.mk hR
  have := Fact.mk hi
  have hq3 : 3 ≤ q := le_trans (by norm_num) hq
  have hLI : LinearIndependent (Fp2 q R) ((M q R).map (redHom q R)).row := by
    rw [map_redHom_M]
    exact derivMatrix_rows_linearIndependent R (Jof_le hR.one_lt.le)
      (R_mul_Sof_le R (by omega)) _
      (redHom_node_injective (two_A0_add_one_le hq3 h4) (two_B0_add_one_le hq3 h4))
  obtain ⟨f, -, hf⟩ := exists_det_submatrix_ne_zero_of_map (redHom q R) (M q R) hLI
  exact ⟨f, hf⟩
end SemiprimeDeterminant
end

section
open Matrix Equiv Finset
namespace SemiprimeDeterminant.Size
theorem norm_det_le_factorial_mul_prod {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (b : n → ℝ) (hb : ∀ i j, ‖A i j‖ ≤ b i) :
    ‖A.det‖ ≤ ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
  calc ‖A.det‖ = ‖∑ σ : Perm n, Perm.sign σ • ∏ i, A (σ i) i‖ := by rw [det_apply]
    _ ≤ ∑ σ : Perm n, ‖Perm.sign σ • ∏ i, A (σ i) i‖ := norm_sum_le _ _
    _ = ∑ σ : Perm n, ∏ i, ‖A (σ i) i‖ := by
        refine sum_congr rfl fun σ _ => ?_
        rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;> simp [h, norm_prod]
    _ ≤ ∑ σ : Perm n, ∏ i, b (σ i) := by
        gcongr with σ _ i _
        exact hb (σ i) i
    _ = ∑ _σ : Perm n, ∏ i, b i := by
        refine sum_congr rfl fun σ _ => ?_
        exact Equiv.prod_comp σ b
    _ = ((Fintype.card n).factorial : ℝ) * ∏ i, b i := by
        simp [Fintype.card_perm]
end SemiprimeDeterminant.Size
end

section
open QuadraticAlgebra
namespace SemiprimeDeterminant.Size
noncomputable def psi (c : ℕ) : ℂ := ⟨0, Real.sqrt c⟩
theorem psi_mul_psi (c : ℕ) :
    psi c * psi c = (-(c : ℤ)) • (1 : ℂ) + (0 : ℤ) • psi c := by
  apply Complex.ext
  · simp [psi, zsmul_eq_mul, Real.mul_self_sqrt]
  · simp [psi, zsmul_eq_mul]
noncomputable def emb (c : ℕ) : OK c →ₐ[ℤ] ℂ :=
  QuadraticAlgebra.lift ⟨psi c, psi_mul_psi c⟩
theorem emb_apply (c : ℕ) (z : OK c) :
    emb c z = (z.re : ℂ) + (z.im : ℂ) * psi c := by
  simp [emb, zsmul_eq_mul]
theorem normSq_emb {c : ℕ} (z : OK c) :
    Complex.normSq (emb c z) = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  have hs : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt (Nat.cast_nonneg _)
  rw [emb_apply, Complex.normSq_apply, QuadraticAlgebra.norm_def]
  simp only [psi, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.intCast_re, Complex.intCast_im]
  push_cast
  linear_combination ((z.im : ℝ) ^ 2) * hs
theorem norm_emb_sq {c : ℕ} (z : OK c) :
    ‖emb c z‖ ^ 2 = ((QuadraticAlgebra.norm z : ℤ) : ℝ) := by
  rw [← normSq_emb z, Complex.normSq_eq_norm_sq]
theorem norm_emb_star {c : ℕ} (z : OK c) :
    ‖emb c (star z)‖ = ‖emb c z‖ := by
  have h : ‖emb c (star z)‖ ^ 2 = ‖emb c z‖ ^ 2 := by
    rw [norm_emb_sq, norm_emb_sq, QuadraticAlgebra.norm_star]
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h
end SemiprimeDeterminant.Size
end

section
open QuadraticAlgebra Finset
namespace SemiprimeDeterminant.Size
theorem two_mul_sum_le (R S : ℕ) :
    2 * ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) ≤ R * S * (R + S) := by
  have hR := Finset.sum_range_id_mul_two R
  have hS := Finset.sum_range_id_mul_two S
  have eR : ∑ i : Fin R, (i : ℕ) = ∑ i ∈ range R, i := Fin.sum_univ_eq_sum_range (fun i => i) R
  have eS : ∑ i : Fin S, (i : ℕ) = ∑ i ∈ range S, i := Fin.sum_univ_eq_sum_range (fun i => i) S
  have hsum : ∑ i : Fin R × Fin S, ((i.1 : ℕ) + (i.2 : ℕ)) =
      S * ∑ i : Fin R, (i : ℕ) + R * ∑ i : Fin S, (i : ℕ) := by
    rw [Fintype.sum_prod_type]
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Finset.mul_sum]
  rw [hsum, eR, eS]
  have h1 : R * (R - 1) ≤ R * R := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have h2 : S * (S - 1) ≤ S * S := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  nlinarith
noncomputable def Tof (q R : ℕ) : ℝ := 2 * Real.sqrt (R * Real.sqrt q)
theorem params {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    181 ≤ Real.sqrt q ∧ 100 ≤ Real.sqrt (R / Real.sqrt q) ∧
      Real.sqrt (R * Real.sqrt q) = Real.sqrt (R / Real.sqrt q) * Real.sqrt q ∧
      10000 * Real.sqrt q ≤ R := by
  have hqR : (32768 : ℝ) ≤ q := by exact_mod_cast hq
  have hq4R : (q : ℝ) ^ 4 < R := by exact_mod_cast hq4
  set u : ℝ := Real.sqrt q with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = q := Real.sq_sqrt (by positivity)
  have hu181 : 181 ≤ u := by nlinarith
  have huq : u ≤ q := by nlinarith
  have hq3 : (10000 : ℝ) ≤ (q : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num) hqR 3
    norm_num at this; linarith
  have hRu : 10000 * u ≤ R := by
    have : 10000 * (q : ℝ) ≤ (q : ℝ) ^ 4 := by nlinarith
    linarith
  have ht0 : 0 ≤ Real.sqrt (R / u) := Real.sqrt_nonneg _
  have ht2 : Real.sqrt (R / u) ^ 2 = R / u := Real.sq_sqrt (by positivity)
  refine ⟨hu181, ?_, ?_, hRu⟩
  · have h : (10000 : ℝ) ≤ R / u := by rw [le_div_iff₀ (by linarith)]; linarith
    nlinarith
  · have h : (Real.sqrt (R / u) * u) ^ 2 = R * u := by
      rw [mul_pow, ht2]; field_simp
    rw [← h, Real.sqrt_sq (mul_nonneg ht0 hu0)]
theorem one_le_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : 1 ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  unfold Tof; rw [hst]; nlinarith
theorem Tof_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) : Tof q R ≤ R := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hs0 : 0 ≤ Real.sqrt (R * Real.sqrt q) := Real.sqrt_nonneg _
  have hs2 : Real.sqrt (R * Real.sqrt q) ^ 2 = R * Real.sqrt q :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _))
  have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
  unfold Tof
  nlinarith
theorem log_Tof {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) :
    Real.log (Tof q R) = Real.log 2 + Real.log R / 2 + Real.log q / 4 := by
  obtain ⟨hu, -, -, hRu⟩ := params hq hq4
  have hR : (0 : ℝ) < R := by linarith
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hs : 0 < Real.sqrt (R * Real.sqrt q) := Real.sqrt_pos.mpr (by positivity)
  unfold Tof
  rw [Real.log_mul (by norm_num) hs.ne', Real.log_sqrt (by positivity),
    Real.log_mul hR.ne' (by positivity), Real.log_sqrt hq0.le]
  ring
theorem node_sq_le {u t a b : ℝ} (hu : 181 ≤ u) (ht : 100 ≤ t)
    (ha : a ^ 2 ≤ (t * u + 1) ^ 2) (hb : b ^ 2 ≤ (t + 1) ^ 2) :
    a * a + u ^ 2 * b * b ≤ (2 * (t * u)) ^ 2 := by
  have htu : 3 ≤ t * u := by nlinarith
  have hu0 : 0 ≤ u := by linarith
  have hb' : (t + 1) ^ 2 ≤ (4 / 3 * t) ^ 2 := by nlinarith
  have hb'' := mul_le_mul_of_nonneg_left (hb.trans hb') (sq_nonneg u)
  have ha' : (t * u + 1) ^ 2 ≤ (4 / 3 * (t * u)) ^ 2 := by nlinarith
  nlinarith [ha.trans ha', sq_nonneg (t * u)]
theorem sq_sub_le {x A s : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 2 * A) (hA : A < s + 1) :
    (x - A) ^ 2 ≤ (s + 1) ^ 2 := by
  have h1 : (x - A) ^ 2 ≤ A ^ 2 := by nlinarith
  nlinarith
theorem norm_node_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R)
    (n : Node q R) : ‖emb q (node q R n)‖ ≤ Tof q R := by
  obtain ⟨hu, ht, hst, -⟩ := params hq hq4
  have hu2 : Real.sqrt q ^ 2 = q := Real.sq_sqrt (Nat.cast_nonneg _)
  have hi : ((n.1 : ℕ) : ℝ) ≤ 2 * (A0 q R : ℝ) := by
    have := n.1.isLt; exact_mod_cast (by omega : (n.1 : ℕ) ≤ 2 * A0 q R)
  have hj : ((n.2 : ℕ) : ℝ) ≤ 2 * (B0 q R : ℝ) := by
    have := n.2.isLt; exact_mod_cast (by omega : (n.2 : ℕ) ≤ 2 * B0 q R)
  have hA0 : (A0 q R : ℝ) < Real.sqrt (R * Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have hB0 : (B0 q R : ℝ) < Real.sqrt (R / Real.sqrt q) + 1 :=
    Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [hst] at hA0
  have ha := sq_sub_le (Nat.cast_nonneg _) hi hA0
  have hb := sq_sub_le (Nat.cast_nonneg _) hj hB0
  have key : ((QuadraticAlgebra.norm (node q R n) : ℤ) : ℝ) ≤ Tof q R ^ 2 := by
    rw [QuadraticAlgebra.norm_def]
    unfold Tof
    rw [hst]
    simp only [node]
    push_cast
    rw [← hu2]
    simpa using node_sq_le hu ht ha hb
  rw [← norm_emb_sq] at key
  have hT0 : 0 ≤ Tof q R := by unfold Tof; positivity
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hT0 two_ne_zero).mp key
noncomputable def rowBound (q R : ℕ) (i : Row R) : ℝ :=
  Tof q R ^ ((i.1 : ℕ) + (i.2 : ℕ)) * ((R : ℝ) / Tof q R) ^ Jof R
theorem entry_real_le {R T e : ℝ} {r s k J Rn : ℕ} (hRn : (Rn : ℝ) = R) (hT1 : 1 ≤ T)
    (hRT : 1 ≤ R / T) (he0 : 0 ≤ e) (he : e ≤ T) (hr : r < Rn) (hk : k ≤ J) :
    ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s ≤ T ^ (r + s) * (R / T) ^ J := by
  have hT0 : 0 < T := by linarith
  have hR0 : 0 ≤ R := by
    have := (le_div_iff₀ hT0).mp hRT
    linarith
  by_cases hkr : k ≤ r
  · have hd : ((r.descFactorial k : ℕ) : ℝ) ≤ R ^ k := by
      have h1 : r.descFactorial k ≤ r ^ k := Nat.descFactorial_le_pow r k
      have h2 : r ^ k ≤ Rn ^ k := Nat.pow_le_pow_left hr.le k
      rw [← hRn]; exact_mod_cast h1.trans h2
    have hRk : R ^ k = (R / T) ^ k * T ^ k := by
      rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ hT0.ne')]
    have hpow : T ^ (r - k) * T ^ k = T ^ r := by
      rw [← pow_add, Nat.sub_add_cancel hkr]
    calc ((r.descFactorial k : ℕ) : ℝ) * e ^ (r - k) * e ^ s
        ≤ R ^ k * T ^ (r - k) * T ^ s := by
          have h1 := pow_le_pow_left₀ he0 he (r - k)
          have h2 := pow_le_pow_left₀ he0 he s
          have h3 : 0 ≤ R ^ k := pow_nonneg hR0 k
          have h4 : 0 ≤ T ^ (r - k) := by positivity
          exact mul_le_mul (mul_le_mul hd h1 (by positivity) h3) h2 (by positivity)
            (mul_nonneg h3 h4)
      _ = (R / T) ^ k * (T ^ (r - k) * T ^ k) * T ^ s := by rw [hRk]; ring
      _ = (R / T) ^ k * T ^ (r + s) := by rw [hpow, pow_add]; ring
      _ ≤ (R / T) ^ J * T ^ (r + s) := by
          gcongr
      _ = T ^ (r + s) * (R / T) ^ J := by ring
  · have hd : r.descFactorial k = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    rw [hd]
    have : 0 ≤ T ^ (r + s) * (R / T) ^ J := by positivity
    simpa using this
theorem norm_entry_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (i j : Row R) :
    ‖emb q (M q R i (f j))‖ ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  have he := norm_node_le hq hq4 (f j).1
  unfold M rowBound
  rw [map_mul, map_mul, map_pow, map_pow, map_natCast, norm_mul, norm_mul, norm_pow, norm_pow,
    norm_emb_star, Complex.norm_natCast]
  exact entry_real_le rfl hT1 hRT (norm_nonneg _) he i.1.isLt ((f j).2.isLt).le
theorem norm_minor_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    ‖emb q (minor q R f)‖ ≤
      ((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i := by
  have h := norm_det_le_factorial_mul_prod
    ((emb q : OK q →+* ℂ).mapMatrix ((M q R).submatrix id f)) (rowBound q R)
    (fun i j => norm_entry_le hq hq4 f i j)
  have hcard : Fintype.card (Row R) = R * Sof R := by simp [Row]
  rw [hcard, ← RingHom.map_det] at h
  exact h
theorem log_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    Real.log (rowBound q R i) = (((i.1 : ℕ) + (i.2 : ℕ) : ℕ) : ℝ) * Real.log (Tof q R) +
      (Jof R : ℝ) * (Real.log R - Real.log (Tof q R)) := by
  have hT0 : 0 < Tof q R := by linarith [one_le_Tof hq hq4]
  have hR0 : (0 : ℝ) < R := by linarith [Tof_le hq hq4]
  unfold rowBound
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_div hR0.ne' hT0.ne']
theorem one_le_rowBound {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R) (i : Row R) :
    1 ≤ rowBound q R i := by
  have hT1 := one_le_Tof hq hq4
  have hTR := Tof_le hq hq4
  have hRT : 1 ≤ (R : ℝ) / Tof q R := by rw [le_div_iff₀ (by linarith)]; linarith
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hT1) (one_le_pow₀ hRT)
theorem log_Delta_le {q R : ℕ} (hq : 32768 ≤ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) :
    Real.log (Delta q R f) ≤
      2 * (Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i)) := by
  have hD := norm_minor_le hq hq4 f
  have hb1 := one_le_rowBound hq hq4
  have hprod1 : 1 ≤ ∏ i, rowBound q R i := by
    exact Finset.one_le_prod (fun i _ => hb1 i)
  have hfac1 : (1 : ℝ) ≤ ((R * Sof R).factorial : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hP1 := one_le_mul_of_one_le_of_one_le hfac1 hprod1
  have hlogP : Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) =
      Real.log ((R * Sof R).factorial : ℝ) + ∑ i, Real.log (rowBound q R i) := by
    rw [Real.log_mul (by positivity) (by linarith),
      Real.log_prod (fun i _ => (by linarith [hb1 i] : rowBound q R i ≠ 0))]
  rw [← hlogP]
  have hDelta : Delta q R f = ‖emb q (minor q R f)‖ ^ 2 := by
    rw [norm_emb_sq]; rfl
  have hle : Delta q R f ≤ (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2 := by
    rw [hDelta]; exact pow_le_pow_left₀ (norm_nonneg _) hD 2
  rcases (show (0 : ℝ) ≤ Delta q R f by rw [hDelta]; positivity).eq_or_lt with h0 | h0
  · rw [← h0, Real.log_zero]
    have := Real.log_nonneg hP1
    linarith
  · calc Real.log (Delta q R f)
        ≤ Real.log ((((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) ^ 2) :=
          Real.log_le_log h0 hle
      _ = 2 * Real.log (((R * Sof R).factorial : ℝ) * ∏ i, rowBound q R i) := by
          rw [Real.log_pow]; norm_num
theorem final_arith {R S J lR lT lN sm lF lB Y l2 lq : ℝ} (hR : 0 < R) (hS : 0 < S)
    (hS12 : S * 12 ≤ R) (hJ48 : J * 48 ≤ R + 47) (hlT0 : 0 ≤ lT) (hlTR : lT ≤ lR)
    (hlN : lN ≤ 2 * lR) (hsm : 2 * sm ≤ R * S * (R + S)) (hlF : lF ≤ R * S * lN)
    (hlB : lB = sm * lT + R * S * (J * (lR - lT)))
    (hY : Y ≤ 2 * (lF + lB)) (hlT : lT = l2 + lR / 2 + lq / 4) :
    Y / (R ^ 2 * S) ≤ 9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R := by
  rw [div_le_iff₀ (by positivity)]
  have hRS0 : 0 ≤ R * S := by positivity
  have pa : 2 * lF ≤ 4 * (R * S * lR) := by nlinarith
  have pb : 2 * sm * lT ≤ 13 / 12 * (R ^ 2 * S * lT) := by
    have h1 := mul_le_mul_of_nonneg_right hsm hlT0
    have h2 : R * S * (R + S) ≤ 13 / 12 * (R ^ 2 * S) := by nlinarith
    have h3 := mul_le_mul_of_nonneg_right h2 hlT0
    linarith
  have pc : 2 * (R * S * (J * (lR - lT))) ≤ R ^ 2 * S * (lR - lT) / 24 + 2 * (R * S * lR) := by
    have hd : 0 ≤ lR - lT := by linarith
    have h1 : J ≤ R / 48 + 1 := by linarith
    have h2 : 0 ≤ R * S * (lR - lT) := mul_nonneg hRS0 hd
    have h3 : 0 ≤ R * S * lT := mul_nonneg hRS0 hlT0
    have h4 := mul_le_mul_of_nonneg_left h1 h2
    nlinarith
  have hrhs : (9 / 16 * lR + 25 / 96 * lq + 25 / 24 * l2 + 6 * lR / R) * (R ^ 2 * S) =
      R ^ 2 * S * (25 / 24 * lT + lR / 24) + 6 * (R * S * lR) := by
    rw [hlT]; field_simp; ring
  rw [hrhs, hlB] at *
  nlinarith
theorem sizeBound : SemiprimeDeterminant.SizeBound := by
  intro q R hq hq4 f
  have hq0 := hq
  have hT1 := one_le_Tof hq0 hq4
  have hTR := Tof_le hq0 hq4
  have hR0 : (0 : ℝ) < R := by linarith
  have hS1 : 1 ≤ Sof R := by
    have h : (12 : ℝ) ≤ R := by
      obtain ⟨hu, -, -, hRu⟩ := params hq0 hq4
      linarith
    have : 12 ≤ R := by exact_mod_cast h
    unfold Sof; omega
  have hSpos : (0 : ℝ) < Sof R := by exact_mod_cast hS1
  have hS12 : (Sof R : ℝ) * 12 ≤ R := by exact_mod_cast Nat.div_mul_le_self R 12
  have hJ48 : (Jof R : ℝ) * 48 ≤ R + 47 := by
    have : (R + 47) / 48 * 48 ≤ R + 47 := Nat.div_mul_le_self _ _
    exact_mod_cast this
  have hNR : ((R * Sof R : ℕ) : ℝ) = R * Sof R := by push_cast; ring
  have hNpos : (0 : ℝ) < ((R * Sof R : ℕ) : ℝ) := by rw [hNR]; positivity
  have hlogfac : Real.log ((R * Sof R).factorial : ℝ) ≤
      (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
    have h : ((R * Sof R).factorial : ℝ) ≤ ((R * Sof R : ℕ) : ℝ) ^ (R * Sof R) := by
      exact_mod_cast Nat.factorial_le_pow _
    calc Real.log ((R * Sof R).factorial : ℝ)
        ≤ Real.log (((R * Sof R : ℕ) : ℝ) ^ (R * Sof R)) := Real.log_le_log (by positivity) h
      _ = (R : ℝ) * Sof R * Real.log ((R * Sof R : ℕ) : ℝ) := by
          rw [Real.log_pow, hNR]
  have hlN : Real.log ((R * Sof R : ℕ) : ℝ) ≤ 2 * Real.log R := by
    have h : ((R * Sof R : ℕ) : ℝ) ≤ (R : ℝ) ^ 2 := by
      rw [hNR]
      have : (Sof R : ℝ) ≤ R := by linarith
      nlinarith
    calc Real.log ((R * Sof R : ℕ) : ℝ) ≤ Real.log ((R : ℝ) ^ 2) := Real.log_le_log hNpos h
      _ = 2 * Real.log R := by rw [Real.log_pow]; norm_num
  have hsumb : ∑ i : Row R, Real.log (rowBound q R i) =
      ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) * Real.log (Tof q R) +
        (R : ℝ) * Sof R * ((Jof R : ℝ) * (Real.log R - Real.log (Tof q R))) := by
    simp only [log_rowBound hq0 hq4, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    simp [Row, Finset.sum_add_distrib]
    ring
  have hsum2 : 2 * ((∑ i : Row R, ((i.1 : ℕ) + (i.2 : ℕ)) : ℕ) : ℝ) ≤
      (R : ℝ) * Sof R * (R + Sof R) := by
    exact_mod_cast two_mul_sum_le R (Sof R)
  exact final_arith hR0 hSpos hS12 hJ48 (Real.log_nonneg hT1)
    (Real.log_le_log (by linarith) hTR) hlN hsum2 hlogfac hsumb (log_Delta_le hq0 hq4 f)
    (log_Tof hq0 hq4)
end SemiprimeDeterminant.Size
end

section
open Matrix
namespace SemiprimeDeterminant.Divisibility
theorem det_eq_one_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0) : U.det = 1 := by
  classical
  let e : Fin R × Fin S ≃ Lex (Fin R × Fin S) := toLex
  rw [← det_reindex_self e U]
  have htri : (reindex e e U).IsLowerTriangular := by
    intro i j hij
    have hij' : i < j := hij
    simp only [reindex_apply, submatrix_apply]
    apply hlow
    · intro h
      exact (ne_of_lt hij') (e.symm.injective h)
    · intro h
      have h1 : (ofLex j).1 < (ofLex i).1 := h
      rcases Prod.Lex.lt_iff.mp hij' with h2 | ⟨h2, -⟩
      · exact absurd (h1.trans h2) (lt_irrefl _)
      · exact absurd (h2 ▸ h1) (lt_irrefl _)
  rw [det_of_isLowerTriangular _ htri]
  refine Finset.prod_eq_one fun i _ => ?_
  simp only [reindex_apply, submatrix_apply]
  exact hdiag _
theorem det_submatrix_mul_of_fst_unitriangular {K : Type*} [CommRing K] {R S : ℕ} {ι : Type*}
    (U : Matrix (Fin R × Fin S) (Fin R × Fin S) K) (hdiag : ∀ i, U i i = 1)
    (hlow : ∀ i j, i ≠ j → ¬ (j.1 < i.1) → U i j = 0)
    (M : Matrix (Fin R × Fin S) ι K) (f : Fin R × Fin S → ι) :
    ((U * M).submatrix id f).det = (M.submatrix id f).det := by
  have h : (U * M).submatrix id f = U * M.submatrix id f := by
    ext i j
    simp [Matrix.mul_apply]
  rw [h, det_mul, det_eq_one_of_fst_unitriangular U hdiag hlow, one_mul]
theorem pow_sum_dvd_det {K : Type*} [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m K) (x : K) (e : m → ℕ) (h : ∀ i j, x ^ e i ∣ A i j) :
    x ^ (∑ i, e i) ∣ A.det := by
  rw [det_apply]
  refine Finset.dvd_sum fun σ _ => ?_
  rw [Units.smul_def, zsmul_eq_mul]
  apply Dvd.dvd.mul_left
  rw [← Equiv.sum_comp σ e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => h (σ i) i
end SemiprimeDeterminant.Divisibility
end

section
open Polynomial QuadraticAlgebra Finset
namespace SemiprimeDeterminant.Divisibility
section poly
variable {K : Type*} [CommRing K]
theorem iterate_derivative_add' (k : ℕ) (a b : K[X]) :
    derivative^[k] (a + b) = derivative^[k] a + derivative^[k] b := by
  simp_rw [← Module.End.pow_apply, map_add]
theorem pow_dvd_eval_iterate_derivative (p : ℕ) {z t : K} (hz : (p : K) ∣ z ^ p - t) :
    ∀ (h k : ℕ) (G : K[X]), (p : K) ^ h ∣ (derivative^[k] (G * (X ^ p - C t) ^ h)).eval z := by
  intro h
  induction h with
  | zero => intro k G; simp
  | succ h ih =>
    intro k
    induction k with
    | zero =>
      intro G
      simp only [Function.iterate_zero, id_eq, eval_mul, eval_pow, eval_sub, eval_X, eval_C]
      exact Dvd.dvd.mul_left (pow_dvd_pow_of_dvd hz _) _
    | succ k ihk =>
      intro G
      have hd : derivative (G * (X ^ p - C t) ^ (h + 1)) =
          derivative G * (X ^ p - C t) ^ (h + 1) +
            C (p : K) * ((G * C ((h + 1 : ℕ) : K) * X ^ (p - 1)) * (X ^ p - C t) ^ h) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X_pow, derivative_C,
          Nat.add_one_sub_one]
        ring
      rw [Function.iterate_succ_apply, hd, iterate_derivative_add', iterate_derivative_C_mul,
        eval_add, eval_mul, eval_C]
      exact dvd_add (ihk _) (by rw [pow_succ']; exact mul_dvd_mul_left _ (ih k _))
theorem expand_row (p r s h : ℕ) (hph : p * h ≤ r) (t : K) :
    C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h =
      ∑ i ∈ range (h + 1), C ((-1) ^ i * (h.choose i : K) * t ^ (s + i)) * X ^ (r - p * i) := by
  rw [show (X ^ p - C t : K[X]) = -C t + X ^ p by ring, add_pow, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have hih : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hpi : p * i ≤ p * h := Nat.mul_le_mul_left p hih
  have hsplit : r - p * i = (r - p * h) + p * (h - i) := by
    rw [Nat.mul_sub]
    generalize p * i = a at *
    generalize p * h = b at *
    omega
  rw [hsplit]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, pow_add, pow_mul]
  ring
theorem eval_iterate_derivative_row (p r s h k : ℕ) (hph : p * h ≤ r) (z t : K) :
    (derivative^[k] (C (t ^ s) * X ^ (r - p * h) * (X ^ p - C t) ^ h)).eval z =
      ∑ i ∈ range (h + 1), (-1) ^ i * (h.choose i : K) *
        (((r - p * i).descFactorial k : ℕ) * z ^ (r - p * i - k) * t ^ (s + i)) := by
  rw [expand_row p r s h hph, iterate_derivative_sum, eval_finsetSum]
  refine sum_congr rfl fun i _ => ?_
  rw [iterate_derivative_C_mul, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_C,
    eval_mul, eval_natCast, eval_pow, eval_X]
  ring
end poly
def hgt (p S r s : ℕ) : ℕ := min (r / p) (S - 1 - s)
theorem mul_hgt_le (p S r s : ℕ) : p * hgt p S r s ≤ r :=
  (Nat.mul_le_mul_left p (min_le_left _ _)).trans (Nat.mul_div_le r p)
def Umat (K : Type*) [CommRing K] (R S p : ℕ) : Matrix (Fin R × Fin S) (Fin R × Fin S) K :=
  fun a b =>
    if (a.2 : ℕ) ≤ b.2 ∧ (b.2 : ℕ) - a.2 ≤ hgt p S a.1 a.2 ∧ (b.1 : ℕ) + p * ((b.2 : ℕ) - a.2) = a.1
    then (-1) ^ ((b.2 : ℕ) - a.2) * ((hgt p S a.1 a.2).choose ((b.2 : ℕ) - a.2) : K) else 0
theorem Umat_diag (K : Type*) [CommRing K] (R S p : ℕ) (a : Fin R × Fin S) :
    Umat K R S p a a = 1 := by
  simp [Umat]
theorem Umat_low (K : Type*) [CommRing K] (R S p : ℕ) (hp : 0 < p) (a b : Fin R × Fin S)
    (hab : a ≠ b) (hlt : ¬ (b.1 < a.1)) : Umat K R S p a b = 0 := by
  unfold Umat
  rw [if_neg]
  rintro ⟨h1, -, h3⟩
  rcases Nat.eq_zero_or_pos ((b.2 : ℕ) - a.2) with h0 | h0
  · apply hab
    rw [h0, mul_zero, add_zero] at h3
    exact Prod.ext (Fin.ext h3.symm) (Fin.ext (by omega))
  · apply hlt
    have : 0 < p * ((b.2 : ℕ) - a.2) := Nat.mul_pos hp h0
    show (b.1 : ℕ) < a.1
    omega
variable (q R : ℕ)
noncomputable def Mtil (p : ℕ) : Matrix (Row R) (Col q R) (OK q) := fun rs zk =>
  (derivative^[zk.2] (C (star (node q R zk.1) ^ (rs.2 : ℕ)) *
      X ^ ((rs.1 : ℕ) - p * hgt p (Sof R) rs.1 rs.2) *
      (X ^ p - C (star (node q R zk.1))) ^ hgt p (Sof R) rs.1 rs.2)).eval (node q R zk.1)
theorem sum_fst_Umat_mul (p : ℕ) (rs : Row R) (zk : Col q R) (y : Fin (Sof R)) :
    ∑ x : Fin R, Umat (OK q) R (Sof R) p rs (x, y) * M q R (x, y) zk =
      if (rs.2 : ℕ) ≤ y ∧ (y : ℕ) - rs.2 ≤ hgt p (Sof R) rs.1 rs.2 then
        (-1) ^ ((y : ℕ) - rs.2) * ((hgt p (Sof R) rs.1 rs.2).choose ((y : ℕ) - rs.2) : OK q) *
          ((((rs.1 : ℕ) - p * ((y : ℕ) - rs.2)).descFactorial zk.2 : ℕ) *
            node q R zk.1 ^ ((rs.1 : ℕ) - p * ((y : ℕ) - rs.2) - zk.2) *
            star (node q R zk.1) ^ (y : ℕ))
      else 0 := by
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s
  split_ifs with hc
  · have hle : p * ((y : ℕ) - s) ≤ r :=
      (Nat.mul_le_mul_left p hc.2).trans (mul_hgt_le p (Sof R) r s)
    have hlt : (r : ℕ) - p * ((y : ℕ) - s) < R := by omega
    rw [sum_eq_single ⟨(r : ℕ) - p * ((y : ℕ) - s), hlt⟩]
    · rw [Umat, if_pos ⟨hc.1, hc.2, by simp only; omega⟩]
      rfl
    · intro x _ hx
      rw [Umat, if_neg, zero_mul]
      rintro ⟨-, -, h3⟩
      apply hx
      ext
      simp only at h3 ⊢
      omega
    · simp
  · refine sum_eq_zero fun x _ => ?_
    rw [Umat, if_neg (fun h' => hc ⟨h'.1, h'.2.1⟩), zero_mul]
theorem Umat_mul_M (p : ℕ) : Umat (OK q) R (Sof R) p * M q R = Mtil q R p := by
  refine Matrix.ext fun rs zk => ?_
  obtain ⟨r, s⟩ := rs
  set h := hgt p (Sof R) r s with hh
  rw [Matrix.mul_apply, Fintype.sum_prod_type, sum_comm]
  simp_rw [sum_fst_Umat_mul q R p (r, s) zk]
  rw [Mtil, eval_iterate_derivative_row p r s h zk.2 (mul_hgt_le p (Sof R) r s)]
  set F : ℕ → OK q := fun y =>
    if (s : ℕ) ≤ y ∧ y - s ≤ h then
      (-1) ^ (y - s) * (h.choose (y - s) : OK q) *
        ((((r : ℕ) - p * (y - s)).descFactorial zk.2 : ℕ) *
          node q R zk.1 ^ ((r : ℕ) - p * (y - s) - zk.2) * star (node q R zk.1) ^ y)
    else 0 with hF
  have hS : (s : ℕ) + (h + 1) ≤ Sof R := by
    have : h ≤ Sof R - 1 - s := min_le_right _ _
    have := s.isLt
    omega
  refine (Fin.sum_univ_eq_sum_range F (Sof R)).trans ?_
  have hsub : Ico (s : ℕ) (s + (h + 1)) ⊆ range (Sof R) := by
    intro y hy
    simp only [mem_Ico] at hy
    simp only [mem_range]
    omega
  rw [← sum_subset hsub]
  · rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ h := Nat.lt_succ_iff.mp (mem_range.mp hi)
    rw [hF]
    simp only [Nat.add_sub_cancel_left, le_add_iff_nonneg_right, zero_le, true_and, hi', if_true]
  · intro y _ hy
    simp only [mem_Ico, not_and, not_lt] at hy
    rw [hF]
    simp only
    rw [if_neg]
    rintro ⟨h1, h2⟩
    have := hy h1
    omega
theorem minor_eq_det_Mtil {p : ℕ} (hp : 0 < p) (f : Row R → Col q R) :
    minor q R f = ((Mtil q R p).submatrix id f).det := by
  rw [minor, ← Umat_mul_M q R p, det_submatrix_mul_of_fst_unitriangular _ (Umat_diag _ _ _ p)
    (Umat_low _ _ _ p hp)]
theorem pow_dvd_minor {p : ℕ} (hp : p.Prime) (hi : IsInert q p) (f : Row R → Col q R) :
    (p : OK q) ^ (∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ minor q R f := by
  classical
  rw [minor_eq_det_Mtil q R hp.pos]
  refine pow_sum_dvd_det _ _ (fun i : Row R => hgt p (Sof R) i.1 i.2) fun i j => ?_
  exact pow_dvd_eval_iterate_derivative p (frobenius_dvd hp hi _) _ _ _
theorem pow_two_mul_dvd_norm_minor {p : ℕ} (hp : p.Prime) (hi : IsInert q p)
    (f : Row R → Col q R) :
    (p : ℤ) ^ (2 * ∑ i : Row R, hgt p (Sof R) i.1 i.2) ∣ QuadraticAlgebra.norm (minor q R f) := by
  obtain ⟨y, hy⟩ := pow_dvd_minor q R hp hi f
  rw [hy, map_mul, map_pow, QuadraticAlgebra.norm_natCast, ← pow_mul]
  exact dvd_mul_right _ _
end SemiprimeDeterminant.Divisibility
end

section
open Finset
namespace SemiprimeDeterminant.Divisibility
theorem two_mul_sum_range_id_real (n : ℕ) : 2 * ∑ j ∈ range n, (j : ℝ) = n * ((n : ℝ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring
theorem two_mul_sum_min_ge (k S : ℕ) :
    2 * (S : ℝ) * k - (k : ℝ) ^ 2 - k ≤ 2 * ∑ j ∈ range S, ((min k j : ℕ) : ℝ) := by
  rcases le_total S k with hSk | hkS
  · have : ∑ j ∈ range S, ((min k j : ℕ) : ℝ) = ∑ j ∈ range S, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    rw [this, two_mul_sum_range_id_real]
    have : (S : ℝ) ≤ k := by exact_mod_cast hSk
    nlinarith
  · rw [← sum_range_add_sum_Ico _ hkS]
    have h1 : ∑ j ∈ range k, ((min k j : ℕ) : ℝ) = ∑ j ∈ range k, (j : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_right (by have := mem_range.mp hj; omega)]
    have h2 : ∑ j ∈ Ico k S, ((min k j : ℕ) : ℝ) = ∑ j ∈ Ico k S, (k : ℝ) :=
      sum_congr rfl fun j hj => by
        rw [min_eq_left (mem_Ico.mp hj).1]
    rw [h1, h2, mul_add, two_mul_sum_range_id_real, sum_const, Nat.card_Ico, nsmul_eq_mul,
      Nat.cast_sub hkS]
    ring_nf
    exact le_refl _
theorem floor_sum_ge (p : ℕ) (hp : 0 < p) (R : ℕ) :
    (R : ℝ) * ((R : ℝ) - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
  induction R using Nat.strong_induction_on with
  | _ R ih =>
    rcases lt_or_ge R p with hRp | hRp
    · have h0 : 0 ≤ ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := sum_nonneg fun _ _ => Nat.cast_nonneg _
      have : ((R : ℝ) - p) < 0 := by
        have : (R : ℝ) < p := by exact_mod_cast hRp
        linarith
      have hR0 : (0 : ℝ) ≤ R := Nat.cast_nonneg _
      have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
      nlinarith
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hRp
      have hm : m < p + m := by omega
      have ihm := ih m hm
      rw [sum_range_add]
      have hzero : ∑ x ∈ range p, ((x / p : ℕ) : ℝ) = 0 :=
        sum_eq_zero fun x hx => by rw [Nat.div_eq_of_lt (mem_range.mp hx), Nat.cast_zero]
      have hstep : ∀ x : ℕ, (((p + x) / p : ℕ) : ℝ) = ((x / p : ℕ) : ℝ) + 1 := fun x => by
        rw [add_comm p x, Nat.add_div_right x hp, Nat.cast_add, Nat.cast_one]
      rw [hzero, sum_congr rfl fun x _ => hstep x, sum_add_distrib, sum_const, card_range,
        nsmul_eq_mul, mul_one, Nat.cast_add]
      nlinarith
theorem sum_range_sq_le (R : ℕ) : ∑ r ∈ range R, ((r : ℝ)) ^ 2 ≤ (R : ℝ) ^ 3 / 3 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
theorem sum_range_le (R : ℕ) : ∑ r ∈ range R, (r : ℝ) ≤ (R : ℝ) ^ 2 / 2 := by
  induction R with
  | zero => simp
  | succ R ih =>
    rw [sum_range_succ]
    push_cast
    have : (0 : ℝ) ≤ R := Nat.cast_nonneg _
    nlinarith
theorem two_mul_sum_hgt_ge (p R S : ℕ) (hp : 0 < p) :
    (S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p) ≤
      2 * ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hrow : ∀ r : Fin R, ∑ s : Fin S, (hgt p S r s : ℝ) =
      ((∑ j ∈ range S, min ((r : ℕ) / p) j : ℕ) : ℝ) := by
    intro r
    rw [← Nat.cast_sum]
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun s => hgt p S r s) S]
    exact sum_range_reflect (fun j => min ((r : ℕ) / p) j) S
  have hper : ∀ r : ℕ, 2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p ≤
      2 * ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ) := by
    intro r
    have hk0 : (0 : ℝ) ≤ ((r / p : ℕ) : ℝ) := Nat.cast_nonneg _
    have hk : ((r / p : ℕ) : ℝ) ≤ (r : ℝ) / p := Nat.cast_div_le
    generalize r / p = k at hk hk0 ⊢
    have h1 := two_mul_sum_min_ge k S
    rw [Nat.cast_sum]
    nlinarith
  rw [Fintype.sum_prod_type]
  simp_rw [hrow]
  rw [Fin.sum_univ_eq_sum_range (fun r => ((∑ j ∈ range S, min (r / p) j : ℕ) : ℝ)) R]
  have hfl : (R : ℝ) * (R - p) ≤ 2 * p * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) :=
    floor_sum_ge p hp R
  have hsum := sum_le_sum fun r (_ : r ∈ range R) => hper r
  rw [← mul_sum] at hsum
  have e1 : ∑ r ∈ range R, (2 * (S : ℝ) * ((r / p : ℕ) : ℝ) - ((r : ℝ) / p) ^ 2 - (r : ℝ) / p) =
      2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) - (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 -
        (∑ r ∈ range R, (r : ℝ)) / p := by
    rw [sum_sub_distrib, sum_sub_distrib, ← mul_sum, sum_div, sum_div]
    simp only [div_pow]
  rw [e1] at hsum
  have a1 : (S : ℝ) * R * (R - p) / p ≤ 2 * S * ∑ r ∈ range R, ((r / p : ℕ) : ℝ) := by
    rw [div_le_iff₀ hp']
    have : (0 : ℝ) ≤ S := Nat.cast_nonneg _
    nlinarith
  have a2 : (∑ r ∈ range R, (r : ℝ) ^ 2) / p ^ 2 ≤ (R : ℝ) ^ 3 / (3 * p ^ 2) := by
    rw [show (R : ℝ) ^ 3 / (3 * p ^ 2) = (R : ℝ) ^ 3 / 3 / p ^ 2 by ring]
    exact div_le_div_of_nonneg_right (sum_range_sq_le R) (by positivity)
  have a3 : (∑ r ∈ range R, (r : ℝ)) / p ≤ (R : ℝ) ^ 2 / (2 * p) := by
    rw [show (R : ℝ) ^ 2 / (2 * p) = (R : ℝ) ^ 2 / 2 / p by ring]
    exact div_le_div_of_nonneg_right (sum_range_le R) hp'.le
  linarith
end SemiprimeDeterminant.Divisibility
end

section
open Finset Real
namespace SemiprimeDeterminant.Divisibility
theorem norm_pos_of_ne_zero {c : ℕ} (hc : 1 ≤ c) {z : OK c} (hz : z ≠ 0) :
    0 < QuadraticAlgebra.norm z := by
  rw [QuadraticAlgebra.norm_def]
  have hc' : (1 : ℤ) ≤ c := by exact_mod_cast hc
  rcases eq_or_ne z.im 0 with him | him
  · have hre : z.re ≠ 0 := by
      intro hre
      exact hz (QuadraticAlgebra.ext hre him)
    rw [him]
    simp only [mul_zero, sub_zero, add_zero]
    exact mul_self_pos.mpr hre
  · have h1 : 0 < z.im * z.im := mul_self_pos.mpr him
    nlinarith [sq_nonneg z.re, mul_pos (by omega : (0 : ℤ) < c) h1]
variable (q R : ℕ)
theorem divisibility_of_subset (hq : 32768 ≤ q) (hq4 : q ^ 4 < R)
    (f : Row R → Col q R) (hf : minor q R f ≠ 0) (P : Finset ℕ) (hPR : P ⊆ Nat.primesLE R)
    (hPi : ∀ p ∈ P, IsInert q p) :
    (∑ p ∈ P, Real.log p / p) - (∑ p ∈ P, Real.log p / p) / (2 * Sof R) - 79 / 18 ≤
      Real.log (Delta q R f) / ((R : ℝ) ^ 2 * Sof R) := by
  classical
  have hPp : ∀ p ∈ P, p.Prime := fun p hp => Nat.prime_of_mem_primesLE (hPR hp)
  have hR : 144 ≤ R := by
    have h1 : 32768 ≤ q := hq
    have : 144 ≤ q ^ 4 := le_trans (by norm_num) (Nat.pow_le_pow_left h1 4)
    omega
  have hS0 : 0 < Sof R := by unfold Sof; omega
  have hS13 : R ≤ 13 * Sof R := by unfold Sof; omega
  set S := Sof R with hSdef
  set H : ℕ → ℕ := fun p => ∑ i : Row R, hgt p (Sof R) i.1 i.2 with hH
  set N := QuadraticAlgebra.norm (minor q R f) with hN
  have hc : 1 ≤ q := by omega
  have hNpos : 0 < N := norm_pos_of_ne_zero hc hf
  have hdvd : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ∣ N := by
    refine Finset.prod_dvd_of_coprime ?_ fun p hp => pow_two_mul_dvd_norm_minor q R (hPp p hp)
      (hPi p hp) f
    intro p hp p' hp' hne
    exact (Nat.isCoprime_iff_coprime.mpr ((Nat.coprime_primes (hPp p hp) (hPp p' hp')).mpr hne)).pow
  have hle : ∏ p ∈ P, (p : ℤ) ^ (2 * H p) ≤ N := Int.le_of_dvd hNpos hdvd
  have hpow : ∀ p ∈ P, (0 : ℝ) < (p : ℝ) ^ (2 * H p) := fun p hp =>
    pow_pos (by exact_mod_cast (hPp p hp).pos) _
  have hlog : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p ≤ Real.log (Delta q R f) := by
    have e : ∑ p ∈ P, 2 * (H p : ℝ) * Real.log p = Real.log (∏ p ∈ P, (p : ℝ) ^ (2 * H p)) := by
      rw [Real.log_prod (fun p hp => (hpow p hp).ne')]
      refine sum_congr rfl fun p _ => ?_
      rw [Real.log_pow]
      push_cast
      ring
    rw [e, Delta]
    refine Real.log_le_log (prod_pos hpow) ?_
    rw [← hN]
    exact_mod_cast hle
  have hR0 : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hSr : (0 : ℝ) < S := by exact_mod_cast hS0
  have hterm : ∀ p ∈ P,
      (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p - (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2)
        - (R : ℝ) ^ 2 / 2 * (Real.log p / p) ≤ 2 * (H p : ℝ) * Real.log p := by
    intro p hp
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hPp p hp).pos
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)
    have h13 := two_mul_sum_hgt_ge p R S (hPp p hp).pos
    have hHc : (H p : ℝ) = ∑ i : Fin R × Fin S, (hgt p S i.1 i.2 : ℝ) := by
      rw [hH]
      push_cast
      rfl
    rw [← hHc] at h13
    have e : (S : ℝ) * R ^ 2 * (Real.log p / p) - S * R * Real.log p -
        (R : ℝ) ^ 3 / 3 * (Real.log p / p ^ 2) - (R : ℝ) ^ 2 / 2 * (Real.log p / p) =
        ((S : ℝ) * R * (R - p) / p - (R : ℝ) ^ 3 / (3 * p ^ 2) - (R : ℝ) ^ 2 / (2 * p)) *
          Real.log p := by
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right h13 hlogp
  have hsum := sum_le_sum hterm
  rw [sum_sub_distrib, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum,
    ← mul_sum] at hsum
  have hθ : ∑ p ∈ P, Real.log p < 3 / 2 * R :=
    SemiprimeDeterminant.Primes.sum_log_lt_three_halves_mul hPR (by omega)
  have hB : ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2 < 2 / 3 :=
    SemiprimeDeterminant.Primes.sum_log_div_sq_lt_two_thirds hPp
  have hI : 0 ≤ ∑ p ∈ P, Real.log p / p := sum_nonneg fun p hp =>
    div_nonneg (Real.log_nonneg (by exact_mod_cast (hPp p hp).one_lt.le)) (Nat.cast_nonneg _)
  set I := ∑ p ∈ P, Real.log p / p
  set θ := ∑ p ∈ P, Real.log p
  set B := ∑ p ∈ P, Real.log p / (p : ℝ) ^ 2
  have t1 : (S : ℝ) * R * θ ≤ S * R * (3 / 2 * R) :=
    mul_le_mul_of_nonneg_left hθ.le (by positivity)
  have t2 : (R : ℝ) ^ 3 / 3 * B ≤ (R : ℝ) ^ 3 / 3 * (2 / 3) :=
    mul_le_mul_of_nonneg_left hB.le (by positivity)
  have t3 : (R : ℝ) ^ 3 ≤ (R : ℝ) ^ 2 * (13 * S) := by
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS13) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  have e : (I - I / (2 * S) - 79 / 18) * ((R : ℝ) ^ 2 * S) =
      S * R ^ 2 * I - (R : ℝ) ^ 2 / 2 * I - 79 / 18 * R ^ 2 * S := by
    field_simp
  rw [e]
  nlinarith
end SemiprimeDeterminant.Divisibility
namespace SemiprimeDeterminant
theorem divisibilityBound : DivisibilityBound := by
  classical
  intro q R hq hq4 f hf
  unfold Iinert
  exact Divisibility.divisibility_of_subset q R hq hq4 f hf _ (filter_subset _ _)
    fun p hp => (mem_filter.mp hp).2
end SemiprimeDeterminant
end

namespace SemiprimeIdoneal

open OMA.S_oeis_a181564

/-- The middle coefficient of this integral binary quadratic form is `2 * B`. -/
private def form (A B C x y : ℤ) : ℤ := A * x ^ 2 + 2 * B * x * y + C * y ^ 2

/-- Reduce the leading coefficient by shifts and swaps, keeping a vector of the same value. -/
private theorem reduce_form (n : ℕ) (A B C x y : ℤ) (hA : 0 < A) (hn : 0 < n)
    (hdet : A * C - B ^ 2 = n) :
    ∃ a b c u v : ℤ, 0 < a ∧ 0 ≤ b ∧ 2 * b ≤ a ∧ a ≤ c ∧
      a * c - b ^ 2 = n ∧ form a b c u v = form A B C x y := by
  let k := (B + A / 2) / A
  let b := B - A * k
  let c := C - 2 * B * k + A * k ^ 2
  have hk : (B + A / 2) % A = b + A / 2 := by
    have := Int.emod_add_mul_ediv (B + A / 2) A
    dsimp [b, k]
    omega
  have hb : -A ≤ 2 * b ∧ 2 * b ≤ A := by
    have h₁ := Int.emod_nonneg (B + A / 2) hA.ne'
    have h₂ := Int.emod_lt_of_pos (B + A / 2) hA
    omega
  have he : A * c - b ^ 2 = n := by
    dsimp [c, b]
    linear_combination hdet
  have hc : 0 < c := by
    have hn' : 0 < (n : ℤ) := by exact_mod_cast hn
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hA.le h, sq_nonneg b]
  have hv : form A b c (x + k * y) y = form A B C x y := by simp only [form, b, c]; ring
  by_cases hs : c < A
  · obtain ⟨a', b', c', u, v, h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      reduce_form n c b A y (x + k * y) hc hn (by rwa [mul_comm c A])
    refine ⟨a', b', c', u, v, h₁, h₂, h₃, h₄, h₅, h₆.trans ?_⟩
    rw [← hv]
    simp only [form]
    ring
  · by_cases h : 0 ≤ b
    · exact ⟨A, b, c, x + k * y, y, hA, h, hb.2, by omega, he, hv⟩
    · refine ⟨A, -b, c, -(x + k * y), y, hA, by omega, by omega, by omega, ?_, ?_⟩
      · simpa only [neg_sq] using he
      · rw [← hv]
        simp only [form]
        ring
termination_by A.toNat
decreasing_by exact (Int.toNat_lt_toNat hA).mpr hs

private theorem abs_sq_cast (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by
  rw [Int.natCast_natAbs, sq_abs]

private theorem first_coord_pos {r d k l x y : ℕ}
    (hr : r.Prime) (hd : 0 < d) (hdr : d < r) (hrn : ¬r ∣ k * l)
    (h : d * r = k * x ^ 2 + l * y ^ 2) : 0 < x := by
  by_contra! hx
  have hx0 : x = 0 := by omega
  simp [hx0] at h
  have hy : r ∣ y := by
    have hv : r ∣ l * y ^ 2 := h ▸ dvd_mul_left r d
    rcases hr.dvd_mul.mp hv with hrl | hry
    · exact (hrn (dvd_mul_of_dvd_right hrl k)).elim
    · exact hr.dvd_of_dvd_pow hry
  have hsq : r ^ 2 ∣ d * r := h ▸ dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hy 2) l
  rw [pow_two] at hsq
  exact (not_le_of_gt hdr) (Nat.le_of_dvd hd (Nat.dvd_of_mul_dvd_mul_right hr.pos hsq))

private theorem positive_diagonal {n r d : ℕ} (hr : r.Prime) (hd : 0 < d) (hdr : d < r)
    (hrn : ¬r ∣ n) (k l x y : ℤ) (hk : 0 < k) (hl : 0 < l)
    (hkl : k ≤ l) (hprod : k * l = n) (h : (d : ℤ) * r = k * x ^ 2 + l * y ^ 2) :
    ∃ k l x y : ℕ, 0 < k ∧ k ≤ l ∧ k * l = n ∧ 0 < x ∧ 0 < y ∧
      d * r = k * x ^ 2 + l * y ^ 2 := by
  have hk' : (k.natAbs : ℤ) = k := by rw [Int.natCast_natAbs, abs_of_nonneg hk.le]
  have hl' : (l.natAbs : ℤ) = l := by rw [Int.natCast_natAbs, abs_of_nonneg hl.le]
  have hprod' : k.natAbs * l.natAbs = n := by exact_mod_cast (by rwa [hk', hl'] :
    (k.natAbs : ℤ) * (l.natAbs : ℤ) = n)
  have h' : d * r = k.natAbs * x.natAbs ^ 2 + l.natAbs * y.natAbs ^ 2 := by
    exact_mod_cast (by rwa [hk', hl', abs_sq_cast, abs_sq_cast] :
      (d : ℤ) * r = (k.natAbs : ℤ) * (x.natAbs : ℤ) ^ 2 + (l.natAbs : ℤ) * (y.natAbs : ℤ) ^ 2)
  have hpr : ¬r ∣ k.natAbs * l.natAbs := hprod' ▸ hrn
  refine ⟨k.natAbs, l.natAbs, x.natAbs, y.natAbs, ?_, ?_, hprod',
    first_coord_pos hr hd hdr hpr h',
    first_coord_pos (k := l.natAbs) (l := k.natAbs) (y := x.natAbs) hr hd hdr ?_ ?_, h'⟩
  · exact_mod_cast (by rwa [hk'] : 0 < (k.natAbs : ℤ))
  · exact_mod_cast (by rwa [hk', hl'] : (k.natAbs : ℤ) ≤ l.natAbs)
  · simpa only [mul_comm] using hpr
  · simpa only [add_comm] using h'

/-- Every odd prime with a nonzero square root of `−n` modulo it is represented
by a diagonal form of determinant `n`, after multiplying the prime by at most two. -/
private theorem diagonal_of_root {n r : ℕ} (hi : IsIdoneal n) (hr : r.Prime) (hr2 : 2 < r)
    (hrn : ¬r ∣ n) (hroot : ∃ t : ZMod r, t ^ 2 = -(n : ZMod r)) :
    ∃ d k l x y : ℕ, (d = 1 ∨ d = 2) ∧ 0 < k ∧ k ≤ l ∧ k * l = n ∧ 0 < x ∧ 0 < y ∧
      d * r = k * x ^ 2 + l * y ^ 2 := by
  let : NeZero r := ⟨hr.ne_zero⟩
  obtain ⟨z, hz⟩ := hroot
  let t : ℤ := z.val
  have htz : (t : ZMod r) = z := by dsimp [t]; norm_cast; exact ZMod.natCast_zmod_val z
  have hdvd : (r : ℤ) ∣ (n : ℤ) + t ^ 2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [htz, hz, add_neg_cancel]
  obtain ⟨C, hC⟩ := hdvd
  have hdet : (r : ℤ) * C - t ^ 2 = n := by linarith
  obtain ⟨a, b, c, u, v, ha, hb, hab, hac, he, hv⟩ :=
    reduce_form n r t C 1 0 (by exact_mod_cast hr.pos) hi.1 hdet
  simp [form] at hv
  have out {d : ℕ} (hd : d = 1 ∨ d = 2) (k l x y : ℤ) (hk : 0 < k) (hl : 0 < l)
      (hkl : k ≤ l) (hp : k * l = n) (h : (d : ℤ) * r = k * x ^ 2 + l * y ^ 2) :
      ∃ d k l x y : ℕ, (d = 1 ∨ d = 2) ∧ 0 < k ∧ k ≤ l ∧ k * l = n ∧ 0 < x ∧ 0 < y ∧
        d * r = k * x ^ 2 + l * y ^ 2 := by
    obtain ⟨k', l', x', y', hk', hkl', hp', hx', hy', he'⟩ :=
      positive_diagonal hr (by omega) (by omega) hrn k l x y hk hl hkl hp h
    exact ⟨d, k', l', x', y', hd, hk', hkl', hp', hx', hy', he'⟩
  by_cases hb0 : b = 0
  · subst b
    apply out (Or.inl rfl) a c u v ha (by omega) hac (by simpa using he)
    simpa using hv.symm
  by_cases hab' : 2 * b = a
  · subst a
    exact out (d := 2) (Or.inr rfl) b (2 * c - b) (2 * u + v) v
      (by omega) (by omega) (by omega) (by linear_combination he) (by linear_combination -2 * hv)
  by_cases hac' : a = c
  · subst c
    exact out (d := 2) (Or.inr rfl) (a - b) (a + b) (u - v) (u + v)
      (by omega) (by omega) (by omega) (by linear_combination he) (by linear_combination -2 * hv)
  · exfalso
    apply hi.2
    have htriple : (n : ℤ) = b * (a - b) + (a - b) * (c - b) + b * (c - b) := by
      linear_combination -he
    have hb' : (b.toNat : ℤ) = b := Int.toNat_of_nonneg hb
    have ha' : ((a - b).toNat : ℤ) = a - b := Int.toNat_of_nonneg (by omega)
    have hc' : ((c - b).toNat : ℤ) = c - b := Int.toNat_of_nonneg (by omega)
    refine ⟨b.toNat, (a - b).toNat, (c - b).toNat, by omega, by omega, by omega, ?_⟩
    exact_mod_cast (by rwa [hb', ha', hc'] : (n : ℤ) =
      (b.toNat : ℤ) * ((a - b).toNat : ℤ) + ((a - b).toNat : ℤ) * ((c - b).toNat : ℤ) +
        (b.toNat : ℤ) * ((c - b).toNat : ℤ))

private theorem factor_pair {p q k l : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hkl : k ≤ l) (h : k * l = p * q) :
    (k = 1 ∧ l = p * q) ∨ (k = p ∧ l = q) := by
  have h₁ {k l : ℕ} (h : k * l = p * q) (hk : p ∣ k) :
      (k = p ∧ l = q) ∨ (k = p * q ∧ l = 1) := by
    obtain ⟨t, rfl⟩ := hk
    rw [mul_assoc, Nat.mul_left_cancel_iff hp.pos] at h
    have ht : t ∣ q := ⟨l, h.symm⟩
    rcases (Nat.dvd_prime hq).mp ht with ht | ht
    · subst t
      simp_all
    · subst t
      exact Or.inr ⟨rfl, Nat.mul_left_cancel hq.pos (h.trans (mul_one q).symm)⟩
  have hdvd : p ∣ k * l := h ▸ dvd_mul_right p q
  have hlt : 4 ≤ p * q := Nat.mul_le_mul hp.two_le hq.two_le
  rcases hp.dvd_mul.mp hdvd with hk | hl
  · rcases h₁ h hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · omega
  · rcases h₁ (k := l) (l := k) ((mul_comm l k).trans h) hl with ⟨hlp, hkq⟩ | ⟨hlpq, hk1⟩
    · have heq : p = q := by omega
      exact Or.inr ⟨hkq.trans heq.symm, hlp.trans heq⟩
    · exact Or.inl ⟨hk1, hlpq⟩

end SemiprimeIdoneal

namespace SemiprimeIdoneal

open Finset Real MeasureTheory
open OMA.S_oeis_a181564 SemiprimeDeterminant

private def rectangle (m k l : ℕ) : Finset (ℕ × ℕ) :=
  Icc 1 (m / k).sqrt ×ˢ Icc 1 (m / l).sqrt

private def values (d m k l : ℕ) : Finset ℕ :=
  (rectangle (d * m) k l).image fun (x, y) => (k * x ^ 2 + l * y ^ 2) / d

private theorem mem_values {r d m k l x y : ℕ} (hr : r ≤ m) (hd : 0 < d)
    (hk : 0 < k) (hl : 0 < l) (hx : 0 < x) (hy : 0 < y)
    (h : d * r = k * x ^ 2 + l * y ^ 2) : r ∈ values d m k l := by
  have hdm := Nat.mul_le_mul_left d hr
  rw [values, mem_image]
  refine ⟨(x, y), ?_, ?_⟩
  · simp only [rectangle, mem_product, mem_Icc]
    refine ⟨⟨hx, Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hk).mpr ?_)⟩,
      ⟨hy, Nat.le_sqrt'.mpr ((Nat.le_div_iff_mul_le hl).mpr ?_)⟩⟩
    · rw [mul_comm]
      omega
    · rw [mul_comm]
      omega
  · dsimp
    rw [← h, Nat.mul_div_cancel_left _ hd]

private theorem card_values (d m : ℕ) {k l : ℕ} (hk : 0 < k) (hl : 0 < l) :
    ((values d m k l).card : ℝ) ≤ (d * m : ℝ) / √((k * l : ℕ) : ℝ) := by
  have hr {a : ℕ} (ha : 0 < a) : ((Nat.sqrt (d * m / a) : ℕ) : ℝ) ≤ √((d * m : ℝ) / a) := by
    have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    rw [le_div_iff₀ ha']
    exact_mod_cast Nat.mul_le_of_le_div _ _ _ (Nat.sqrt_le' (d * m / a))
  calc
    ((values d m k l).card : ℝ) ≤ ((rectangle (d * m) k l).card : ℝ) := by
      exact_mod_cast card_image_le
    _ = ((Nat.sqrt (d * m / k) : ℕ) : ℝ) * ((Nat.sqrt (d * m / l) : ℕ) : ℝ) := by
      simp [rectangle, Nat.card_Icc]
    _ ≤ √((d * m : ℝ) / k) * √((d * m : ℝ) / l) := by gcongr <;> first | exact hr hk | exact hr hl
    _ = (d * m : ℝ) / √((k * l : ℕ) : ℝ) := by
      rw [← Real.sqrt_mul (by positivity), div_mul_div_comm, Real.sqrt_div (by positivity), ← pow_two,
        Real.sqrt_sq (by positivity)]
      push_cast
      rfl

private def splitPrime (n r : ℕ) : Prop :=
  r.Prime ∧ 2 < r ∧ ¬ r ∣ n ∧ ¬ IsInert n r

open scoped Classical in
private theorem card_split_le {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hi : IsIdoneal (p * q)) (m : ℕ) :
    (((Icc 0 m).filter (splitPrime (p * q))).card : ℝ) ≤ (6 / √((p * q : ℕ) : ℝ)) * m := by
  classical
  let n := p * q
  have hsub : (Icc 0 m).filter (splitPrime n) ⊆
      (values 1 m 1 n ∪ values 1 m p q) ∪ (values 2 m 1 n ∪ values 2 m p q) := by
    intro r hr
    obtain ⟨hrm, hrp, hr2, hrn, hri⟩ := mem_filter.mp hr
    have hrm' := (mem_Icc.mp hrm).2
    have hroot : ∃ t : ZMod r, t ^ 2 = -(n : ZMod r) := by
      simpa only [IsInert, not_forall, not_not] using hri
    obtain ⟨d, k, l, x, y, hd, hk, hkl, hprod, hx, hy, hv⟩ :=
      diagonal_of_root hi hrp hr2 hrn hroot
    have hm := mem_values hrm' (by omega : 0 < d) hk (by omega) hx hy hv
    rcases hd with rfl | rfl <;>
      rcases factor_pair hp hq hpq hkl hprod with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_union_left _ (mem_union_left _ hm)
    · exact mem_union_left _ (mem_union_right _ hm)
    · exact mem_union_right _ (mem_union_left _ hm)
    · exact mem_union_right _ (mem_union_right _ hm)
  have hcard : ((Icc 0 m).filter (splitPrime n)).card ≤
      (values 1 m 1 n).card + (values 1 m p q).card +
        ((values 2 m 1 n).card + (values 2 m p q).card) :=
    (card_le_card hsub).trans (card_union_le _ _ |>.trans
      (Nat.add_le_add (card_union_le _ _) (card_union_le _ _)))
  have hc : (((Icc 0 m).filter (splitPrime n)).card : ℝ) ≤
      ((values 1 m 1 n).card : ℝ) + ((values 1 m p q).card : ℝ) +
        (((values 2 m 1 n).card : ℝ) + ((values 2 m p q).card : ℝ)) := by exact_mod_cast hcard
  have h₁ := card_values 1 m Nat.zero_lt_one (Nat.mul_pos hp.pos hq.pos)
  have h₂ := card_values 1 m hp.pos hq.pos
  have h₃ := card_values 2 m Nat.zero_lt_one (Nat.mul_pos hp.pos hq.pos)
  have h₄ := card_values 2 m hp.pos hq.pos
  simp only [Nat.cast_one, one_mul] at h₁ h₂ h₃ h₄
  rw [div_mul_eq_mul_div]
  linear_combination hc + h₁ + h₂ + h₃ + h₄

private noncomputable def splitWeight (P : ℕ → Prop) (R : ℕ) : ℝ :=
  open scoped Classical in ∑ r ∈ (Icc 0 R).filter P, log r / r

private theorem hasDerivAt_log_div {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun x : ℝ => log x / x) ((1 - log t) / t ^ 2) t := by
  convert (Real.hasDerivAt_log ht.ne').div (hasDerivAt_id' t) ht.ne' using 1 <;> try rfl
  field_simp

open scoped Classical in
/-- Partial summation turns a linear counting bound into a bound for the weighted prime sum. -/
private theorem weighted_count (P : ℕ → Prop) (K : ℝ) (hK : 0 ≤ K)
    (hP : ∀ t ≤ 2, ¬ P t)
    (hcount : ∀ m : ℕ, (((Icc 0 m).filter P).card : ℝ) ≤ K * m)
    (R : ℕ) (hR : 3 ≤ R) : splitWeight P R ≤ K / 2 * (log R ^ 2 + 1) := by
  classical
  let a := exp 1
  have ha0 : 0 < a := exp_pos 1
  have ha1 : log a = 1 := log_exp 1
  have ha2 : ⌊a⌋₊ = 2 := by
    apply (Nat.floor_eq_iff ha0.le).mpr
    norm_num
    exact ⟨by linarith [exp_one_gt_d9], by linarith [exp_one_lt_d9]⟩
  have hab : a ≤ (R : ℝ) := by
    have : (3 : ℝ) ≤ R := by exact_mod_cast hR
    linarith [exp_one_lt_d9]
  let f : ℝ → ℝ := fun x => log x / x
  let F : ℝ → ℝ := fun x => K * (log x - log x ^ 2 / 2)
  let w : ℕ → ℝ := fun t => if P t then 1 else 0
  let N : ℝ → ℝ := fun t => ∑ j ∈ Icc 0 ⌊t⌋₊, w j
  have hderiv {t : ℝ} (ht : 0 < t) : deriv f t = (1 - log t) / t ^ 2 :=
    (hasDerivAt_log_div ht).deriv
  have hN {t : ℝ} (ht : 0 ≤ t) : N t ≤ K * t := by
    dsimp [N, w]
    rw [← sum_filter]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    exact (hcount ⌊t⌋₊).trans (mul_le_mul_of_nonneg_left (Nat.floor_le ht) hK)
  have hNzero : N a = 0 := by
    dsimp [N]
    rw [ha2]
    apply sum_eq_zero
    intro t ht
    simp [w, hP t (mem_Icc.mp ht).2]
  have hpos : ∀ t ∈ Set.Icc a (R : ℝ), 0 < t := fun _ h => ha0.trans_le h.1
  have hdiff : ∀ t ∈ Set.Icc a (R : ℝ), DifferentiableAt ℝ f t :=
    fun t ht => (hasDerivAt_log_div (hpos t ht)).differentiableAt
  have hcont : ContinuousOn (fun t => (1 - log t) / t ^ 2) (Set.Icc a (R : ℝ)) := by
    refine ContinuousOn.div (continuousOn_const.sub (Real.continuousOn_log.mono fun t ht => ?_))
      (continuousOn_pow 2) fun t ht => (pow_pos (hpos t ht) 2).ne'
    exact (hpos t ht).ne'
  have hf_int : IntegrableOn (deriv f) (Set.Icc a (R : ℝ)) :=
    (hcont.integrableOn_Icc).congr_fun (fun t ht => (hderiv (hpos t ht)).symm) measurableSet_Icc
  have habel := sum_mul_eq_sub_sub_integral_mul w ha0.le hab hdiff hf_int
  have heq : splitWeight P R = ∑ t ∈ Ioc ⌊a⌋₊ ⌊(R : ℝ)⌋₊, f t * w t := by
    rw [ha2, Nat.floor_natCast, splitWeight, sum_filter]
    have hw : (∑ t ∈ Icc 0 R, if P t then log (t : ℝ) / t else 0) =
        ∑ t ∈ Icc 0 R, f t * w t := by
      refine sum_congr rfl fun t _ => ?_
      simp only [f, w]
      split_ifs <;> simp
    rw [hw]
    symm
    apply sum_subset
    · intro t ht
      exact mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp ht).2⟩
    · intro t ht hno
      have hsmall : t ≤ 2 := by
        by_contra! hbig
        exact hno (mem_Ioc.mpr ⟨hbig, (mem_Icc.mp ht).2⟩)
      simp [w, hP t hsmall]
  rw [heq, habel]
  change _ - _ - (∫ t in Set.Ioc a (R : ℝ), deriv f t * N t) ≤ _
  change f R * N R - f a * N a - _ ≤ _
  rw [hNzero, mul_zero, sub_zero]
  have hint_G : IntegrableOn (fun t => deriv f t * (K * t)) (Set.Icc a (R : ℝ)) :=
    hf_int.mul_continuousOn (by fun_prop) isCompact_Icc
  have hint_N : IntegrableOn (fun t => deriv f t * N t) (Set.Icc a (R : ℝ)) :=
    integrableOn_mul_sum_Icc w ha0.le hf_int
  have hmono : (∫ t in Set.Ioc a (R : ℝ), deriv f t * (K * t)) ≤
      ∫ t in Set.Ioc a (R : ℝ), deriv f t * N t := by
    refine setIntegral_mono_on (hint_G.mono_set Set.Ioc_subset_Icc_self)
      (hint_N.mono_set Set.Ioc_subset_Icc_self) measurableSet_Ioc fun t ht => ?_
    have ht0 : 0 < t := ha0.trans ht.1
    have hd : deriv f t ≤ 0 := by
      rw [hderiv ht0]
      apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg t)
      linarith [log_le_log ha0 ht.1.le]
    exact mul_le_mul_of_nonpos_left (hN ht0.le) hd
  have hfund : (∫ t in Set.Ioc a (R : ℝ), deriv f t * (K * t)) = F R - F a := by
    rw [← intervalIntegral.integral_of_le hab]
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hab] at ht
      have ht0 := hpos t ht
      rw [hderiv ht0]
      have h := Real.hasDerivAt_log ht0.ne'
      unfold F
      convert (h.sub ((h.pow 2).div_const 2)).const_mul K using 1 <;> try rfl
      field_simp
      ring
    · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hint_G
  have hfR : 0 ≤ f R := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hNR := mul_le_mul_of_nonneg_left (hN (Nat.cast_nonneg R)) hfR
  have hr0 : (R : ℝ) ≠ 0 := by positivity
  have hfRK : f R * (K * R) = K * log R := by dsimp [f]; field_simp
  rw [hfRK] at hNR
  rw [hfund] at hmono
  dsimp [F] at hmono
  rw [ha1] at hmono
  nlinarith only [hNR, hmono]

end SemiprimeIdoneal

namespace SemiprimeIdoneal

open Finset Real
open OMA.S_oeis_a181564 SemiprimeDeterminant

private theorem log_div_sqrt_le {x₀ x : ℝ} (hx₀ : 0 < x₀) (h2 : 2 ≤ log x₀) (hx : x₀ ≤ x) :
    log x / √x ≤ log x₀ / √x₀ := by
  have hx0 : 0 < x := hx₀.trans_le hx
  have hr : 0 < x / x₀ := div_pos hx0 hx₀
  set s := √(x / x₀) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hr
  have hs1 : 1 ≤ s := by rw [hs, Real.one_le_sqrt]; exact (one_le_div hx₀).mpr hx
  have hsx : √x = √x₀ * s := by
    rw [hs, ← Real.sqrt_mul hx₀.le, mul_div_cancel₀ _ hx₀.ne']
  have hlog : log x = log x₀ + 2 * log s := by
    have : x = x₀ * s ^ 2 := by rw [hs, Real.sq_sqrt hr.le]; field_simp
    rw [this, log_mul hx₀.ne' (pow_pos hs0 2).ne', log_pow]; push_cast; ring
  have hls : log s ≤ s - 1 := log_le_sub_one_of_pos hs0
  have hsq0 : 0 < √x₀ := Real.sqrt_pos.mpr hx₀
  rw [div_le_div_iff₀ (Real.sqrt_pos.mpr hx0) hsq0, hsx, hlog]
  have : log x₀ + 2 * log s ≤ s * log x₀ := by nlinarith
  nlinarith

private theorem log_large {n : ℕ} (h : 10 ^ 8 ≤ n) : 15 ≤ log (n : ℝ) := by
  have hn : (2 : ℝ) ^ 24 ≤ n := by exact_mod_cast (show 2 ^ 24 ≤ n by omega)
  have hl := Real.log_le_log (by positivity) hn
  rw [log_pow] at hl
  norm_num at hl
  linarith [Real.log_two_gt_d9]

private theorem sqrt_large {n : ℕ} (h : 10 ^ 8 ≤ n) : (10000 : ℝ) ≤ √(n : ℝ) := by
  have hn : (10 : ℝ) ^ 8 ≤ n := by exact_mod_cast h
  exact (Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith)

private theorem log_le_sqrt_div {n : ℕ} (hn : 10 ^ 8 ≤ n) : log (n : ℝ) ≤ √(n : ℝ) / 400 := by
  have h0 := log_large (n := 10 ^ 8) le_rfl
  have h1 : (10 : ℝ) ^ 8 ≤ n := by exact_mod_cast hn
  have h2 : (2 : ℝ) ≤ log ((10 : ℝ) ^ 8) := by
    norm_num at h0 ⊢
    linarith
  have hle := log_div_sqrt_le (by norm_num) h2 h1
  have hsqrt : √((10 : ℝ) ^ 8) = 10000 := by
    rw [show (10 : ℝ) ^ 8 = 10000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlog10 : log (10 : ℝ) ≤ 4 * log 2 := by
    have := Real.log_le_log (by norm_num : (0 : ℝ) < 10) (show (10 : ℝ) ≤ 2 ^ 4 by norm_num)
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  rw [hsqrt, log_pow, Nat.cast_ofNat] at hle
  have hsq := sqrt_large hn
  have hh : log (n : ℝ) / √(n : ℝ) ≤ 1 / 400 := by
    linarith [Real.log_two_lt_d9]
  rwa [div_le_iff₀ (by linarith : 0 < √(n : ℝ)), one_div, mul_comm, ← div_eq_mul_inv] at hh

private theorem log_le_of_power_bound {n R : ℕ} (hR : 0 < R) (h : R ≤ n ^ 5) :
    log (R : ℝ) ≤ 5 * log (n : ℝ) := by
  have h' : (R : ℝ) ≤ (n : ℝ) ^ 5 := by exact_mod_cast h
  have := Real.log_le_log (by exact_mod_cast hR) h'
  rwa [Real.log_pow, Nat.cast_ofNat] at this

private theorem split_weight_small {p q R : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hi : IsIdoneal (p * q)) (hn : 10 ^ 8 ≤ p * q) (hR : 3 ≤ R) (hR5 : R ≤ (p * q) ^ 5) :
    splitWeight (splitPrime (p * q)) R ≤ log (R : ℝ) / 20 := by
  have hsq := sqrt_large hn
  have hs0 : 0 < √((p * q : ℕ) : ℝ) := by linarith
  have hlog := log_le_sqrt_div hn
  have hlogR := log_le_of_power_bound (by omega) hR5
  have hw := weighted_count (splitPrime (p * q)) (6 / √((p * q : ℕ) : ℝ)) (by positivity)
    (fun t ht h => (not_lt_of_ge ht) h.2.1) (card_split_le hp hq hpq hi) R hR
  refine hw.trans ?_
  have hL : 1 ≤ log (R : ℝ) := by
    have hR' : (3 : ℝ) ≤ R := by exact_mod_cast hR
    have hle : exp 1 ≤ R := by linarith [exp_one_lt_d9]
    simpa only [log_exp] using log_le_log (exp_pos 1) hle
  have hbig : log (R : ℝ) ≤ √((p * q : ℕ) : ℝ) / 80 := by linarith
  have hprod := mul_le_mul_of_nonneg_right hbig (by linarith : 0 ≤ log (R : ℝ))
  have hconst := mul_le_mul_of_nonneg_right hL hs0.le
  rw [show 6 / √((p * q : ℕ) : ℝ) / 2 * (log (R : ℝ) ^ 2 + 1) =
      (3 * (log (R : ℝ) ^ 2 + 1)) / √((p * q : ℕ) : ℝ) by ring, div_le_iff₀ hs0]
  nlinarith only [hprod, hconst, hsq]

/-- The weighted prime sum on `(n⁴,n⁵]` cannot be accounted for by split primes. -/
private theorem exists_aux_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hi : IsIdoneal (p * q)) (hn : 10 ^ 8 ≤ p * q) :
    ∃ R : ℕ, R.Prime ∧ IsInert (p * q) R ∧ (p * q) ^ 4 < R ∧ R ≤ (p * q) ^ 5 := by
  classical
  by_contra! hno
  let n := p * q
  have h4 : n ≤ n ^ 4 := Nat.le_self_pow (by decide) _
  have h45 : n ^ 4 ≤ n ^ 5 := Nat.pow_le_pow_right (by omega) (by decide)
  have hsub : (Ioc (n ^ 4) (n ^ 5)).filter Nat.Prime ⊆ (Icc 0 (n ^ 5)).filter (splitPrime n) := by
    intro R hR
    obtain ⟨hRint, hRp⟩ := mem_filter.mp hR
    obtain ⟨hRa, hRb⟩ := mem_Ioc.mp hRint
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le R, hRb⟩, hRp, by omega, ?_, ?_⟩
    · intro hd
      have := Nat.le_of_dvd (show 0 < n by omega) hd
      omega
    · intro hI
      exact (not_lt_of_ge hRb) (hno R hRp hI hRa)
  have hsum : (∑ R ∈ (Ioc (n ^ 4) (n ^ 5)).filter Nat.Prime, log (R : ℝ) / R) ≤
      splitWeight (splitPrime n) (n ^ 5) :=
    sum_le_sum_of_subset_of_nonneg hsub fun R _ _ =>
      div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hl := Primes.log_sub_log_sub_lt_sum_Ioc (show 1 ≤ n ^ 4 by omega) h45
  have hu := split_weight_small hp hq hpq hi hn (show 3 ≤ n ^ 5 by omega) (le_refl (n ^ 5))
  change splitWeight (splitPrime n) (n ^ 5) ≤ log ((n ^ 5 : ℕ) : ℝ) / 20 at hu
  push_cast at hl hu
  rw [log_pow, log_pow] at hl
  rw [log_pow] at hu
  norm_num at hl hu
  have hnlog : 15 ≤ log (n : ℝ) := log_large hn
  linarith

private theorem inert_weight_bounds (p q R : ℕ) (hp : p.Prime) (hq : q.Prime) (hR : 0 < R) :
    log (R : ℝ) - 7 / 3 - splitWeight (splitPrime (p * q)) R - 3 < Iinert (p * q) R ∧
      Iinert (p * q) R < log (R : ℝ) + 3 / 2 := by
  classical
  let w : ℕ → ℝ := fun r => log (r : ℝ) / r
  let U := Nat.primesLE R
  let I := U.filter (IsInert (p * q))
  let S := (Icc 0 R).filter (splitPrime (p * q))
  let E : Finset ℕ := {2, p, q}
  have hw (r : ℕ) : 0 ≤ w r := div_nonneg (log_natCast_nonneg _) (Nat.cast_nonneg _)
  have hex : (∑ r ∈ E, w r) ≤ 3 := by
    have hc : E.card ≤ 3 := Finset.card_le_three
    calc (∑ r ∈ E, w r) ≤ ∑ _ ∈ E, (1 : ℝ) := by
          apply sum_le_sum
          intro r hr
          have hr0 : (0 : ℝ) < r := by
            have hr' : r = 2 ∨ r = p ∨ r = q := by simpa [E] using hr
            rcases hr' with hr' | hr' | hr'
            · rw [hr']; norm_num
            · rw [hr']; exact_mod_cast hp.pos
            · rw [hr']; exact_mod_cast hq.pos
          apply (div_le_iff₀ hr0).mpr
          linarith [Real.log_le_sub_one_of_pos hr0]
      _ ≤ 3 := by simp; exact_mod_cast hc
  have hsub : U ⊆ I ∪ S ∪ E := by
    intro r hr
    obtain ⟨hrR, hrp⟩ := Nat.mem_primesLE.mp hr
    by_cases hI : IsInert (p * q) r
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hr, hI⟩))
    by_cases h2 : r = 2
    · exact mem_union_right _ (by simp [E, h2])
    by_cases hdiv : r ∣ p * q
    · rcases hrp.dvd_mul.mp hdiv with h | h
      · have := (Nat.prime_dvd_prime_iff_eq hrp hp).mp h
        exact mem_union_right _ (by simp [E, this])
      · have := (Nat.prime_dvd_prime_iff_eq hrp hq).mp h
        exact mem_union_right _ (by simp [E, this])
    exact mem_union_left _ (mem_union_right _ (mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.zero_le _, hrR⟩, hrp, by have := hrp.two_le; omega, hdiv, hI⟩))
  have hsum (A B : Finset ℕ) : (∑ r ∈ A ∪ B, w r) ≤ (∑ r ∈ A, w r) + ∑ r ∈ B, w r := by
    have hnon := sum_nonneg (s := A ∩ B) fun r _ => hw r
    linarith [Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := w)]
  have hU : (∑ r ∈ U, w r) ≤ (∑ r ∈ I, w r) + (∑ r ∈ S, w r) + 3 := by
    calc (∑ r ∈ U, w r) ≤ ∑ r ∈ I ∪ S ∪ E, w r :=
          sum_le_sum_of_subset_of_nonneg hsub fun r _ _ => hw r
      _ ≤ (∑ r ∈ I, w r) + (∑ r ∈ S, w r) + 3 := by
          linarith [hsum I S, hsum (I ∪ S) E, hex]
  have hI : (∑ r ∈ I, w r) ≤ ∑ r ∈ U, w r :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun r _ _ => hw r
  have hl := Primes.log_sub_lt_sum_log_div hR
  have hu := Primes.sum_log_div_lt_log_add hR
  constructor
  · change log (R : ℝ) - 7 / 3 - (∑ r ∈ S, w r) - 3 < (∑ r ∈ I, w r)
    change log (R : ℝ) - 7 / 3 < ∑ r ∈ U, w r at hl
    linarith
  · change (∑ r ∈ I, w r) < log (R : ℝ) + 3 / 2
    change (∑ r ∈ U, w r) < log (R : ℝ) + 3 / 2 at hu
    linarith

private theorem no_large_semiprime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≤ q)
    (hn : 10 ^ 8 ≤ p * q) (hi : IsIdoneal (p * q)) : False := by
  let n := p * q
  have hn0 : 0 < n := Nat.mul_pos hp.pos hq.pos
  have hn32 : 32768 ≤ n := le_trans (by decide) hn
  obtain ⟨R, hRp, hRi, hR4, hR5⟩ := exists_aux_prime hp hq hpq hi hn
  change n ^ 4 < R at hR4
  change R ≤ n ^ 5 at hR5
  have h4 : n ≤ n ^ 4 := Nat.le_self_pow (by decide) _
  have hR144 : 144 ≤ R := by omega
  obtain ⟨f, hf⟩ := nonvanishing n R hn32 hRp hRi hR4
  have hsize := Size.sizeBound n R hn32 hR4 f
  have hdiv := divisibilityBound n R hn32 hR4 f hf
  have hw := split_weight_small hp hq hpq hi hn (by omega) hR5
  obtain ⟨hI, hI'⟩ := inert_weight_bounds p q R hp hq hRp.pos
  have hL4 : 4 * log (n : ℝ) < log (R : ℝ) := by
    have h : (n : ℝ) ^ 4 < R := by exact_mod_cast hR4
    have := Real.log_lt_log (by positivity) h
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hL5 := log_le_of_power_bound hRp.pos hR5
  have hln : 15 ≤ log (n : ℝ) := log_large hn
  have hRr : (144 : ℝ) ≤ R := by exact_mod_cast hR144
  have hRn : (n : ℝ) ≤ R := by exact_mod_cast (show n ≤ R by omega)
  have hS : (R : ℝ) ≤ 13 * Sof R := by
    exact_mod_cast (show R ≤ 13 * Sof R by unfold Sof; omega)
  have hsqrt : √(n : ℝ) ≤ n := Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast (show 1 ≤ n by omega)))
  have hLn := log_le_sqrt_div hn
  have hLR : log (R : ℝ) ≤ R / 80 := by linarith
  have hRs : 6 * log (R : ℝ) / R ≤ 1 := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < R)]
    linarith
  change log (R : ℝ) - 7 / 3 - splitWeight (splitPrime n) R - 3 < Iinert n R at hI
  change Iinert n R < log (R : ℝ) + 3 / 2 at hI'
  change splitWeight (splitPrime n) R ≤ log (R : ℝ) / 20 at hw
  have hIs : Iinert n R / (2 * Sof R) ≤ 1 := by
    rw [div_le_iff₀ (by linarith : 0 < 2 * (Sof R : ℝ))]
    linarith
  linarith [Real.log_two_lt_d9]

end SemiprimeIdoneal

open SemiprimeIdoneal OMA.S_oeis_a181564 in
theorem OMA.solution : type_of% @OMA.S_oeis_a181564.main := by
  intro n
  change (IsIdoneal n ∧ n.primeFactorsList.length = 2) ↔ n ∈ listed
  refine ⟨?_, fun hm => listed_idoneal hm⟩
  rintro ⟨hi, hlen⟩
  by_cases hbound : n < 10 ^ 8
  · by_contra hmissing
    have hknown : n ∉ Sieve.known := fun hn => hmissing (mem_listed_of_known hn hlen)
    exact hi.2 (Sieve.finite_check n hi.1 hbound hknown)
  · obtain ⟨p, q, hp, hq, hpq, rfl⟩ := exists_prime_mul hi.1 hlen
    exact (no_large_semiprime hp hq hpq (by omega) hi).elim
