import OMAReductions.R_mo_479618_R2
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Algebra.BigOperators.ModEq

/-!
# The second binary digit of the randomized Pascal triangle

Independent signs are seeded below runs of odd parents. They propagate with
binomial multiplicities inside even triangles. Lucas's theorem controls their
mixing rate, and a recursive partition covers every prefix. For each 0<p<1
the expected frequency of every prescribed word of even residues on a finite
set T of offsets tends to 2⁻|T|. The quantitative bound is uniform in the
span of the offsets.

Source https://mathoverflow.net/questions/479618
Credit @Oceanswave
-/

section
open OMA.S_mo_479618 Finset
namespace PascalParityWindow

def entry (c : ℕ × ℕ → Bool) (n j : ℕ) := (row c n).getD j 0

theorem row_length (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).length = n+1 := by
  cases n <;> simp [row]

theorem left_edge (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD 0 0 = 1 := by
  cases n <;> simp [row,List.getD_eq_getElem?_getD,List.getElem?_ofFn]

theorem right_edge (c : ℕ × ℕ → Bool) (n : ℕ) : (row c n).getD n 0 = 1 := by
  cases n with
  | zero => rfl
  | succ n =>
    rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
    simp only [row,List.getElem_ofFn,or_true,ite_true]

theorem entry_inner (c : ℕ × ℕ → Bool) {n j : ℕ} (hj : j<n) :
    entry c (n+1) (j+1) = combine (c (n+1,j+1)) (entry c n j) (entry c n (j+1)) := by
  unfold entry
  rw [List.getD_eq_getElem _ _ (by rw [row_length]; omega)]
  simp only [row,List.getElem_ofFn,show ¬(j+1=0 ∨ j+1=n+1) by omega,if_false,Nat.add_one_sub_one]

theorem combine_mod (h : Bool) (a b : ℕ) : combine h a b % 2 = (a+b)%2 := by
  cases h <;> simp [combine,Nat.dist] <;> omega

theorem entry_parity (c : ℕ × ℕ → Bool) (n j : ℕ) (hj : j≤n) :
    entry c n j % 2 = n.choose j % 2 := by
  induction n generalizing j with
  | zero => simp [show j=0 by omega,entry,row]
  | succ n ih =>
    cases j with
    | zero => simp only [entry,left_edge,Nat.choose_zero_right]
    | succ j =>
      by_cases eq : j=n
      · subst j
        simp only [entry,right_edge,Nat.choose_self]
      · have lt : j<n := by omega
        rw [entry_inner c lt,combine_mod,Nat.choose_succ_succ']
        have a := ih j lt.le
        have b := ih (j+1) lt
        omega

/-- The sign of the second binary digit. -/
def flag (n : ℕ) : ℝ := if n%4 < 2 then 1 else -1

theorem abs_flag (n : ℕ) : |flag n| = 1 := by unfold flag; split <;> norm_num
theorem flag_sq (n : ℕ) : flag n ^ 2 = 1 := by unfold flag; split <;> norm_num

theorem even_step (h : Bool) {a b : ℕ} (ha : a%2=0) (hb : b%2=0) :
    combine h a b%2=0 ∧ flag (combine h a b)=flag a*flag b := by
  refine ⟨by rw [combine_mod]; omega,?_⟩
  cases h <;> simp only [combine, Bool.false_eq_true,if_false,if_true,Nat.dist,flag]
  all_goals split_ifs <;> first | rfl | (exfalso; omega) | norm_num

theorem odd_seed (h : Bool) {a b : ℕ} (ha : a%2=1) (hb : b%2=1) :
    combine h a b%2=0 ∧ flag (combine h a b)=flag (Nat.dist a b)*(if h then -1 else 1) := by
  refine ⟨by rw [combine_mod]; omega,?_⟩
  cases h with
  | false => simp [combine]
  | true =>
    simp only [combine,if_true,mul_neg_one]
    unfold flag Nat.dist
    split_ifs <;> first | (exfalso; omega) | norm_num

def window (op : ℕ → ℕ → Bool) (z : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, j => z j
  | r+1, j => combine (op r j) (window op z r j) (window op z r (j+1))

private theorem convolution (g : ℕ → ℝ) (r j : ℕ) :
    (∏ k ∈ range (r+1), g (j+k) ^ r.choose k) *
    (∏ k ∈ range (r+1), g (j+1+k) ^ r.choose k) =
    ∏ k ∈ range (r+2), g (j+k) ^ (r+1).choose k := by
  conv_lhs => lhs; rw [prod_range_succ']
  conv_rhs => rw [prod_range_succ']
  simp only [Nat.choose_zero_right,pow_one,Nat.add_zero,Nat.add_assoc,Nat.add_comm 1,
    Nat.choose_succ_succ',pow_add,prod_mul_distrib]
  rw [prod_range_succ (fun k => g (j+(k+1)) ^ r.choose (k+1)) r]
  simp [Nat.choose_eq_zero_of_lt (by omega : r<r+1)]
  ring

/-- In an even triangle, all future coins disappear from the second binary
digit. The initial signs occur with Pascal multiplicities. -/
theorem window_flag (op : ℕ → ℕ → Bool) (z : ℕ → ℕ) (r j : ℕ)
    (even : ∀ k ≤ r, z (j+k)%2=0) :
    window op z r j%2=0 ∧ flag (window op z r j) =
      ∏ k ∈ range (r+1), flag (z (j+k)) ^ r.choose k := by
  induction r generalizing j with
  | zero => simpa [window] using even 0 le_rfl
  | succ r ih =>
    obtain ⟨e,l⟩ := ih j (fun k hk => even k (by omega))
    obtain ⟨f,h⟩ := ih (j+1) (fun k hk => by
      simpa only [Nat.add_assoc,Nat.add_comm 1] using even (k+1) (by omega))
    obtain ⟨ee,ef⟩ := even_step (op r j) e f
    exact ⟨ee,ef.trans ((congrArg₂ (·*·) l h).trans (convolution (fun i => flag (z i)) r j))⟩

end PascalParityWindow
end

section
open Finset
namespace PascalCoinSpectrum

def law (p : ℝ) (b : Bool) : ℝ := if b then p else 1-p
def flip (b : Bool) : ℝ := if b then -1 else 1

theorem coin_product {J : Type} [Fintype J] [DecidableEq J] (p : ℝ)
    (offset : J → ℝ) (mult : J → ℕ) :
    (∑ e : J → Bool, (∏ i, law p (e i)) * ∏ i, (offset i * flip (e i))^(mult i)) =
      (∏ i, (offset i)^(mult i)) *
        (1-2*p) ^ ((univ : Finset J).filter (fun i => Odd (mult i))).card := by
  classical
  have one (i : J) : (∑ b : Bool, law p b * (offset i * flip b)^(mult i)) =
      (offset i)^mult i * (if Odd (mult i) then (1-2*p) else 1) := by
    rw [Fintype.sum_bool]
    rcases Nat.even_or_odd (mult i) with h|h
    · have no : ¬ Odd (mult i) := Nat.not_odd_iff_even.mpr h
      have pow : (-1:ℝ)^(mult i) = 1 := h.neg_one_pow
      simp only [law,flip,Bool.false_eq_true,if_false,if_true,mul_pow,one_pow,pow,if_neg no,mul_one]
      ring
    · have pow : (-1:ℝ)^(mult i) = -1 := h.neg_one_pow
      simp only [law,flip,Bool.false_eq_true,if_false,if_true,mul_pow,one_pow,pow,if_pos h,mul_one]
      ring
  calc
    _ = ∑ e : J → Bool, ∏ i, law p (e i)*(offset i*flip (e i))^(mult i) := by
      apply sum_congr rfl; intro e _; exact (prod_mul_distrib).symm
    _ = ∏ i, ∑ b : Bool, law p b * (offset i*flip b)^(mult i) := (Fintype.prod_sum (fun (i : J) (b : Bool) => law p b * (offset i * flip b) ^ mult i)).symm
    _ = _ := by
      simp_rw [one]
      rw [prod_mul_distrib]
      congr 1
      rw [← prod_filter]
      simp

theorem abs_coin_product {J : Type} [Fintype J] [DecidableEq J] (p : ℝ)
    (offset : J → ℝ) (unit : ∀ i, |offset i| = 1) (mult : J → ℕ) :
    |∑ e : J → Bool, (∏ i, law p (e i)) * ∏ i, (offset i * flip (e i))^(mult i)| =
      |1-2*p| ^ ((univ : Finset J).filter (fun i => Odd (mult i))).card := by
  rw [coin_product,abs_mul,Finset.abs_prod,abs_pow]
  simp [abs_pow,unit]

end PascalCoinSpectrum
end

section
open MeasureTheory ProbabilityTheory Finset OMA.S_mo_479618
open PascalFiniteLaw (row_agrees finite_coin_formula)
open PascalParityWindow PascalCoinSpectrum
namespace PascalWindowBias

def count (r : ℕ) : ℕ := (univ.filter (fun i : Fin (r+1) => Odd (r.choose i))).card

private theorem realize (c : ℕ × ℕ → Bool) (m b r j : ℕ) (hw : b+j+r+1 ≤ m) :
    let x (i : ℕ) := entry c m (b+i)
    let z (i : ℕ) := combine (c (m+1,b+i+1)) (x i) (x (i+1))
    let op (u i : ℕ) := c (m+1+u+1,b+i+u+2)
    window op z r j = entry c (m+1+r) (b+j+r+1) := by
  induction r generalizing j with
  | zero =>
    simp only [Nat.add_zero,window]
    rw [entry_inner _ (by omega : b+j < m)]
    simp [Nat.add_assoc]
  | succ r ih =>
    dsimp only [window]
    rw [ih j (by omega),ih (j+1) (by omega)]
    rw [show m+1+(r+1)=m+1+r+1 by omega,show b+j+(r+1)+1=(b+j+r+1)+1 by omega,
      entry_inner _ (by omega : b+j+r+1 < m+1+r)]
    simp only [Nat.add_assoc,Nat.add_comm 1]

private theorem entry_factor (c : ℕ × ℕ → Bool) (m b r : ℕ) (hw : b+r+1 ≤ m)
    (odd : ∀ k  ≤  r+1, m.choose (b+k)%2=1) :
    flag (entry c (m+1+r) (b+r+1)) =
      ∏ i : Fin (r+1), (flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) *
        flip (c (m+1,b+i+1))) ^ (r.choose i) := by
  let x (i : ℕ) := entry c m (b+i)
  let z (i : ℕ) := combine (c (m+1,b+i+1)) (x i) (x (i+1))
  let op (u i : ℕ) := c (m+1+u+1,b+i+u+2)
  have odds (i : ℕ) (hi : i ≤ r+1) : x i % 2 = 1 :=
    (entry_parity c m (b+i) (by omega)).trans (odd i hi)
  have seed (i : ℕ) (hi : i ≤ r) := odd_seed (c (m+1,b+i+1)) (odds i (by omega)) (odds (i+1) (by omega))
  have actual : window op z r 0 = entry c (m+1+r) (b+r+1) := by
    simpa only [Nat.add_zero] using realize c m b r 0 (by omega)
  rw [← actual,(window_flag op z r 0 (by intro k hk;simpa only [Nat.zero_add] using (seed k hk).1)).2]
  rw [Fin.prod_univ_eq_prod_range (fun i => (flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) *
    flip (c (m+1,b+i+1))) ^ (r.choose i))]
  apply prod_congr rfl
  intro i hi
  have h := (seed i (by have := mem_range.mp hi; omega)).2
  simpa only [Nat.zero_add,z,x,PascalCoinSpectrum.flip,Nat.add_assoc] using congrArg (fun v : ℝ => v^(r.choose i)) h

private theorem mixed_sum {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (p : ℝ) (f : (J → Bool) → (K → Bool) → ℝ) :
    (∑ e : (J ⊕ K) → Bool, (∏ i, law p (e i))*f (fun j => e (.inl j)) (fun k => e (.inr k))) =
    ∑ a : J → Bool, (∏ j,law p (a j)) * ∑ b : K → Bool, (∏ k,law p (b k))*f a b := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow J K Bool).symm,Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change ((∏ j,law p (a j))*(∏ k,law p (b k)))*f a b=_
  ring

/-- An odd run in any Pascal row seeds its entire inverted triangle. This bound
uses the actual independent coin law, without assumptions on the earlier entries. -/
theorem window_bias {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0  ≤  p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (m b r : ℕ) (hw : b+r+1 ≤ m) (odd : ∀ k  ≤  r+1, m.choose (b+k)%2=1) :
    |∫ ω, flag (entry (fun i => C i ω) (m+1+r) (b+r+1)) ∂μ|  ≤  |1-2*p|^count r := by
  classical
  let J := Fin (m+1) × Fin (m+1)
  let K := Fin (r+1)
  let idx : J ⊕ K → ℕ × ℕ := Sum.elim (fun x : J => (x.1.val,x.2.val))
    (fun i : K => (m+1,b+i.val+1))
  have inj : Function.Injective idx := by
    rintro (a|a) (t|t) eq
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
    · have e : a.1.val=m+1 := congrArg Prod.fst eq
      have := a.1.isLt
      omega
    · have e : m+1=t.1.val := congrArg Prod.fst eq
      have := t.1.isLt
      omega
    · have e : b+a.val+1=b+t.val+1 := congrArg Prod.snd eq
      exact congrArg Sum.inr (Fin.ext (by omega))
  let ext (a : J → Bool) (x : ℕ × ℕ) := if hx : x.1 < m+1 ∧ x.2 < m+1 then
    a (⟨x.1,hx.1⟩,⟨x.2,hx.2⟩) else false
  let offset (a : J → Bool) (i : K) := flag (Nat.dist (entry (ext a) m (b+i)) (entry (ext a) m (b+i+1)))
  let f (a : J → Bool) (v : K → Bool) := ∏ i, (offset a i*flip (v i))^(r.choose i)
  have rep (ω : Ω) : flag (entry (fun i => C i ω) (m+1+r) (b+r+1)) =
      f (fun j => C (idx (.inl j)) ω) (fun k => C (idx (.inr k)) ω) := by
    rw [entry_factor _ _ _ _ hw odd]
    have eqrow : row (ext (fun j => C (idx (.inl j)) ω)) m = row (fun i => C i ω) m :=
      row_agrees (fun i j le _ lt => by simp [ext,idx,le,show j ≤ m by omega])
    simp only [f,offset,entry,eqrow,idx,Sum.elim_inr]
    rfl
  simp_rw [rep]
  rw [finite_coin_formula μ p hp hp' (fun j => C (idx j)) (fun _ => hm _) (hi.precomp inj)
    (fun _ => h _) (fun e => f (fun j => e (.inl j)) (fun k => e (.inr k)))]
  change |∑ e : (J ⊕ K) → Bool, (∏ i, law p (e i))*f (fun j => e (.inl j)) (fun k => e (.inr k))|  ≤  _
  rw [mixed_sum]
  let wt (a : J → Bool) := ∏ j, law p (a j)
  have non (a : J → Bool) : 0  ≤  wt a := prod_nonneg (fun i _ => by cases e : a i <;> simp [law] <;> linarith)
  have total : (∑ a, wt a)=1 := by
    dsimp [wt]
    rw [← Fintype.prod_sum (fun (_ : J) (v : Bool) => law p v)]
    simp [Fintype.sum_bool,law]
  calc
    _  ≤  ∑ a : J → Bool, |wt a * ∑ v : K → Bool, (∏ i,law p (v i))*f a v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : J → Bool, wt a * |1-2*p| ^ count r := by
      apply sum_congr rfl
      intro a _
      rw [abs_mul,abs_of_nonneg (non a)]
      exact congrArg (wt a * ·) (abs_coin_product p (offset a) (fun _ => abs_flag _) (fun i : K => r.choose i))
    _ = _ := by rw [← sum_mul,total,one_mul]

end PascalWindowBias
end

section
open Finset
namespace PascalBinary

theorem split_digits (d a b r s : ℕ) (hr : r < 2^d) (hs : s < 2^d) :
    (a*2^d+r).choose (b*2^d+s) ≡ a.choose b * r.choose s [MOD 2] := by
  induction d generalizing r s with
  | zero =>
    have er : r=0 := by simpa using hr
    have es : s=0 := by simpa using hs
    simp [er,es,Nat.ModEq.refl]
  | succ d ih =>
    have half (a x : ℕ) : (a*2^(d+1)+x)/2 = a*2^d+x/2 := by
      rw [pow_succ,←Nat.mul_assoc]
      omega
    have low (a x : ℕ) : (a*2^(d+1)+x)%2 = x%2 := by
      rw [pow_succ,←Nat.mul_assoc]
      omega
    have lt (x : ℕ) (hx : x < 2^(d+1)) : x/2 < 2^d := by rw [pow_succ] at hx; omega
    have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=a*2^(d+1)+r) (k:=b*2^(d+1)+s)
    rw [half,half,low,low] at h
    refine h.trans (((ih (r/2) (s/2) (lt _ hr) (lt _ hs)).mul_left _).trans ?_)
    rw [Nat.mul_left_comm]
    exact (Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=r) (k:=s)).symm.mul_left _

theorem all_odd (d j : ℕ) (hj : j < 2^d) : (2^d-1).choose j % 2 = 1 := by
  induction d generalizing j with
  | zero =>
    have : j=0 := by simpa using hj
    simp [this]
  | succ d ih =>
    have p : 0 < 2^d := by positivity
    rw [pow_succ] at hj ⊢
    have e := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p:=2) (n:=2^d*2-1) (k:=j)
    have a : (2^d*2-1)%2=1 := by omega
    have b : (2^d*2-1)/2=2^d-1 := by omega
    have c : Nat.choose 1 (j%2) = 1 := by rcases (by omega : j%2=0 ∨ j%2=1) with h|h <;> simp [h]
    rw [a,b,c,one_mul] at e
    exact Eq.trans e (ih (j/2) (by omega))

def digit (r k : ℕ) : ℕ := if Odd (r.choose k) then 1 else 0
def weight (r : ℕ) := ∑ k ∈ range (r+1), digit r k

private theorem split_sum {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    ∑ k ∈ range (2*n),f k = ∑ k ∈ range n,(f (2*k)+f (2*k+1)) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.mul_succ,Finset.sum_range_succ,Finset.sum_range_succ,ih,Finset.sum_range_succ]; abel

private theorem low_digit (r k a b : ℕ) (ha : a < 2) (hb : b < 2) :
    digit (2*r+a) (2*k+b) = if b ≤ a then digit r k else 0 := by
  have h := split_digits 1 r k a b ha hb
  unfold Nat.ModEq at h
  simp only [pow_one,Nat.mul_comm r 2,Nat.mul_comm k 2] at h
  unfold digit
  simp only [Nat.odd_iff]
  rcases (by omega : a=0 ∨ a=1) with e|e <;> subst a <;>
    rcases (by omega : b=0 ∨ b=1) with e|e <;> subst b <;> simp_all

theorem weight_pos (r : ℕ) : 0 < weight r := by
  unfold weight
  apply Finset.sum_pos'
  · intros; omega
  · exact ⟨0,by simp,by simp [digit]⟩

theorem weight_even (r : ℕ) : weight (2*r) = weight r := by
  have zero : digit (2*r) (2*r+1)=0 := by simp [digit,Nat.choose_eq_zero_of_lt]
  have h := split_sum (digit (2*r)) (r+1)
  rw [Nat.mul_succ,Finset.sum_range_succ,zero,add_zero] at h
  have a (k : ℕ) := low_digit r k 0 0 (by decide) (by decide)
  have b (k : ℕ) := low_digit r k 0 1 (by decide) (by decide)
  simp only [Nat.add_zero,le_refl,if_true,show ¬(1≤0) by decide,if_false] at a b
  simpa only [weight,a,b,add_zero] using h

theorem weight_odd (r : ℕ) : weight (2*r+1) = 2 * weight r := by
  have h := split_sum (digit (2*r+1)) (r+1)
  rw [Nat.mul_succ] at h
  have a (k : ℕ) := low_digit r k 1 0 (by decide) (by decide)
  have b (k : ℕ) := low_digit r k 1 1 (by decide) (by decide)
  simp only [Nat.add_zero,zero_le,le_refl,if_true] at a b
  simp_rw [a,b] at h
  rw [Finset.sum_add_distrib] at h
  exact h.trans (Nat.two_mul _).symm

theorem sum_mixing (q : ℝ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (k : ℕ) :
    ∑ r ∈ range (2^k), q^weight r ≤ (1+q)^k := by
  induction k with
  | zero =>
    have e : weight 0=1 := by decide
    simpa [e] using h1
  | succ k ih =>
    rw [pow_succ',split_sum]
    calc
      _ ≤ ∑ r ∈ range (2^k), (1+q)*q^weight r := by
        apply sum_le_sum
        intro r _
        rw [weight_even,weight_odd,two_mul,pow_add,add_mul,one_mul]
        have h := pow_le_pow_of_le_one h0 h1 (weight_pos r)
        simp only [pow_one] at h
        exact add_le_add_right (mul_le_mul_of_nonneg_right h (pow_nonneg h0 _)) _
      _ ≤ _ := by rw [← mul_sum,pow_succ']; exact mul_le_mul_of_nonneg_left ih (by linarith)

end PascalBinary
end

section
open Finset PascalBinary
namespace PascalCover

def pattern (R J d : ℕ) :=
  ∀ n < d, ∀ j ≤ n, (R+n).choose (J+j)%2 = n.choose j%2

def block (x : ℕ → ℕ → ℝ) (R J d : ℕ) : ℝ :=
  ∑ n ∈ range d, ∑ j ∈ range (n+1), x (R+n) (J+j)

def hole (x : ℕ → ℕ → ℝ) (R J d : ℕ) : ℝ :=
  ∑ t ∈ range d, ∑ i ∈ range (d-(t+1)), x (R+d+t) (J+t+1+i)

theorem partition (x : ℕ → ℕ → ℝ) (R J d : ℕ) :
    block x R J (2*d) = block x R J d + block x (R+d) J d +
      block x (R+d) (J+d) d + hole x R J d := by
  unfold block hole
  rw [two_mul,sum_range_add]
  simp only [← Nat.add_assoc]
  rw [add_assoc,add_assoc]
  apply congrArg (_ + ·)
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro t ht
  have h := mem_range.mp ht
  have eq : d+t+1 = (t+1)+(d-(t+1))+(t+1) := by omega
  conv_lhs => rw [eq,sum_range_add,sum_range_add]
  have eq' : t+1+(d-(t+1))=d := by omega
  simp only [eq',← Nat.add_assoc]
  ring

def bound (q : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 3*bound q k+(2*(1+q))^k

theorem block_bound (x : ℕ → ℕ → ℝ) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (unit : ∀ n j, x n j ≤ 1)
    (seed : ∀ m b r : ℕ, b+r+1 ≤ m → (∀ i ≤ r+1, m.choose (b+i)%2=1) →
      x (m+1+r) (b+r+1) ≤ q^weight r)
    (k R J : ℕ) (valid : J ≤ R) (pat : pattern R J (2^k)) :
    block x R J (2^k) ≤ bound q k := by
  induction k generalizing R J with
  | zero => simpa [block,bound] using unit R J
  | succ k ih =>
    let d := 2^k
    have hd : 0 < d := by dsimp [d]; positivity
    have dim : 2^(k+1)=2*d := pow_succ' ..
    rw [dim] at pat ⊢
    have left : pattern R J d := fun n hn j hj => pat n (by omega) j hj
    have lower (a : ℕ) (ha : a ≤ 1) : pattern (R+d) (J+a*d) d := by
      intro t ht j hj
      have u := pat (d+t) (by omega) (a*d+j) (by nlinarith)
      have s := split_digits k 1 a t j ht (by omega)
      have one : Nat.choose 1 a = 1 := by rcases (by omega : a=0 ∨ a=1) with h|h <;> simp [h]
      simp only [one_mul,one] at s
      simpa only [Nat.add_assoc,d] using u.trans (show (d+t).choose (a*d+j)%2=t.choose j%2 from s)
    have low0 : pattern (R+d) J d := by simpa using lower 0 (by decide)
    have low1 : pattern (R+d) (J+d) d := by simpa using lower 1 (by decide)
    have center : hole x R J d ≤ (2*(1+q))^k := by
      unfold hole
      calc
        _ ≤ ∑ t ∈ range d, (d:ℝ)*q^weight t := by
          apply sum_le_sum
          intro t ht
          have tlt := mem_range.mp ht
          calc
            _ ≤ ∑ _i ∈ range (d-(t+1)), q^weight t := by
              apply sum_le_sum
              intro i hi
              have ilt := mem_range.mp hi
              have s := seed (R+(d-1)) (J+i) t (by omega) (by
                intro h hh
                have one := all_odd k (i+h) (by change i+h < d; omega)
                have p := pat (d-1) (by omega) (i+h) (by omega)
                simpa only [Nat.add_assoc,d] using p.trans one)
              rw [show R+d+t=R+(d-1)+1+t by omega, show J+t+1+i=J+i+t+1 by omega]
              exact s
            _ ≤ _ := by
              rw [sum_const,nsmul_eq_mul,card_range]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le d (t+1)) (pow_nonneg hq _)
        _ ≤ _ := by
          rw [← mul_sum,mul_pow]
          simp only [d,Nat.cast_pow,Nat.cast_ofNat]
          exact mul_le_mul_of_nonneg_left (sum_mixing q hq hq' k) (by positivity)
    have a := ih R J valid left
    have b := ih (R+d) J (by omega) low0
    have c := ih (R+d) (J+d) (by omega) low1
    rw [partition,bound]
    linarith

theorem bound_exp (q : ℝ) (hq : 0 ≤ q) (k : ℕ) :
    bound q k ≤ (k+1 : ℝ)*(max 3 (2*(1+q)))^k := by
  let z : ℝ := max 3 (2*(1+q))
  have hz : 3 ≤ z := le_max_left ..
  have hw : 2*(1+q) ≤ z := le_max_right ..
  induction k with
  | zero => simp [bound]
  | succ k ih =>
    change bound q (k+1) ≤ _*z^(k+1)
    change bound q k ≤ _*z^k at ih
    rw [bound,pow_succ,Nat.cast_succ]
    have a := pow_le_pow_left₀ (by linarith : 0 ≤ 2*(1+q)) hw k
    have b : 0 ≤ z^k := pow_nonneg (by linarith) _
    have c := mul_le_mul_of_nonneg_left hz (show 0 ≤ ((k:ℝ)+1+1)*z^k by positivity)
    nlinarith

end PascalCover
end

section
open Filter Finset MeasureTheory ProbabilityTheory PascalCover PascalBinary PascalParityWindow PascalWindowBias
open scoped Topology
namespace PascalDensity

noncomputable def area (N : ℕ) : ℝ := (N:ℝ)*(N+1)/2

theorem area_nonneg (N : ℕ) : 0 ≤ area N := by unfold area; positivity

theorem vanish (A : ℕ → ℝ) (non : ∀ N, 0 ≤ A N) (mono : Monotone A)
    (z : ℝ) (hz : 0 ≤ z) (hz' : z < 4)
    (h : ∀ k : ℕ, A (2^k) ≤ (k+1:ℝ)*z^k) :
    Tendsto (fun N => A N / area N) atTop (𝓝 0) := by
  have hq : 0 ≤ z/4 := by positivity
  have hq' : z/4 < 1 := by linarith
  have tend : Tendsto (fun k : ℕ => 8*((k+1:ℝ)*(z/4)^k)) atTop (𝓝 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one hq hq'
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one hq hq'
    simpa only [add_mul,one_mul,add_zero,mul_zero] using (a.add b).const_mul 8
  rw [Metric.tendsto_atTop] at tend ⊢
  intro e he
  obtain ⟨K,hK⟩ := tend e he
  refine ⟨2^K, fun N hN => ?_⟩
  have hn : 0 < N := lt_of_lt_of_le (by positivity : 0 < 2^K) hN
  let k := Nat.log 2 N + 1
  have hk : K ≤ k := by have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN; dsimp [k]; omega
  have a : N ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have b : 2^k ≤ 2*N := by
    dsimp [k]
    rw [pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  have b' : (2:ℝ)^k ≤ 2*(N:ℝ) := by exact_mod_cast b
  have four : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  have den : (4:ℝ)^k ≤ 8*area N := by
    rw [four]; unfold area; nlinarith [mul_self_le_mul_self (by positivity : (0:ℝ) ≤ 2^k) b']
  have small := hK k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at small
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (non N) (area_nonneg N))]
  apply lt_of_le_of_lt _ small
  have pos : 0 < area N := by unfold area; positivity
  rw [div_le_iff₀ pos]
  have top := (mono a).trans (h k)
  have m := mul_le_mul_of_nonneg_left den (show 0 ≤ (k+1:ℝ)*(z/4)^k by positivity)
  rw [div_pow] at m ⊢
  have cancel : ((k+1:ℝ)*(z^k/4^k))*4^k=(k+1:ℝ)*z^k := by field_simp
  rw [cancel] at m
  nlinarith only [top,m]

theorem count_weight (r : ℕ) : count r = weight r := by
  unfold count weight digit
  rw [← Fin.sum_univ_eq_sum_range]
  simp

theorem abs_mean_flag {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) :
    Tendsto (fun N => block (fun n j => |∫ ω, flag (entry (fun i => C i ω) n j) ∂μ|) 0 0 N / area N)
      atTop (𝓝 0) := by
  let x (n j : ℕ) := |∫ ω, flag (entry (fun i => C i ω) n j) ∂μ|
  let q := |1-2*p|
  have hq : 0 ≤ q := abs_nonneg _
  have hq' : q < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  have bx (n j : ℕ) : x n j ≤ 1 := by
    apply abs_integral_le_integral_abs.trans
    simp only [abs_flag,integral_const,probReal_univ,smul_eq_mul,one_mul,le_refl]
  have non (N : ℕ) : 0 ≤ block x 0 0 N := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  have mono : Monotone (block x 0 0) := fun _ _ hn =>
    sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  apply vanish _ non mono (max 3 (2*(1+q))) ((by norm_num : (0:ℝ) ≤ 3).trans (le_max_left ..)) (max_lt (by norm_num) (by linarith))
  intro k
  refine (block_bound x q hq hq'.le bx ?_ k 0 0 (by decide) (by intro n hn j hj; simp)).trans (bound_exp _ hq k)
  intro m b r subrun odd
  rw [← count_weight]
  exact window_bias μ p hp.le hp'.le C hm hi h m b r subrun odd

end PascalDensity
end

section
open Filter Finset MeasureTheory ProbabilityTheory PascalCover PascalBinary PascalParityWindow PascalWindowBias PascalDensity OMA.S_mo_479618
open PascalFiniteLaw (row_agrees)
open scoped Topology
namespace PascalResidues

theorem integrable_row {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (n : ℕ) (f : List ℕ → ℝ) :
    Integrable (fun ω => f (row (fun i => C i ω) n)) μ := by
  let J := Fin (n+1) × Fin (n+1)
  let H (ω : Ω) (j : J) := C (j.1.val,j.2.val) ω
  let ext (e : J → Bool) (i : ℕ × ℕ) :=
    if h : i.1 ≤ n ∧ i.2 ≤ n then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let F (e : J → Bool) := f (row (ext e) n)
  have hH : Measurable H := measurable_pi_lambda _ (fun _ => hm _)
  have hF : Integrable F (μ.map H) := .of_finite
  apply (hF.comp_aemeasurable hH.aemeasurable).congr
  refine .of_forall fun ω => congrArg f (row_agrees ?_)
  intro i j le _ lt
  simp [ext,H,le,show j ≤ n by omega]

theorem block_ones (N : ℕ) : block (fun _ _ => 1) 0 0 N = area N := by
  induction N with
  | zero => simp [block,area]
  | succ N ih =>
    unfold block at ih ⊢
    rw [sum_range_succ,ih]
    simp [area]
    ring

theorem weight_sum (k : ℕ) : ∑ n ∈ range (2^k), weight n = 3^k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have split (f : ℕ → ℕ) (n : ℕ) :
        ∑ j ∈ range (2*n), f j = ∑ j ∈ range n, (f (2*j)+f (2*j+1)) := by
      induction n with
      | zero => simp
      | succ n h => rw [Nat.mul_succ,sum_range_succ,sum_range_succ,h,sum_range_succ]; omega
    rw [pow_succ',split]
    simp only [weight_even,weight_odd,sum_add_distrib,← mul_sum,ih,pow_succ]
    ring

theorem odd_density :
    Tendsto (fun N => block (fun n j => (digit n j:ℝ)) 0 0 N / area N) atTop (𝓝 0) := by
  let A (N : ℕ) := block (fun n j => (digit n j:ℝ)) 0 0 N
  have eq (N : ℕ) : A N = (∑ n ∈ range N, weight n : ℕ) := by simp [A,block,weight]
  have non (n : ℕ) : 0 ≤ A n := by rw [eq]; positivity
  have mono : Monotone A := by
    intro m n h
    rw [eq,eq]
    exact_mod_cast sum_le_sum_of_subset (f:=weight) (range_mono h)
  apply vanish A non mono 3 (by norm_num) (by norm_num)
  intro k
  rw [eq,weight_sum,Nat.cast_pow,Nat.cast_ofNat]
  nlinarith [show 0 ≤ (k:ℝ)*3^k by positivity]

def indicator (r n : ℕ) : ℝ := if n%4=r then 1 else 0

theorem residue_density {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (r : ℕ) (hr : r=0 ∨ r=2) :
    Tendsto (fun N => block (fun n j => ∫ ω, indicator r (entry (fun i => C i ω) n j) ∂μ) 0 0 N / area N)
      atTop (𝓝 (1/2)) := by
  let D (n j : ℕ) := ∫ ω, indicator r (entry (fun i => C i ω) n j) ∂μ
  let X (n j : ℕ) := ∫ ω, flag (entry (fun i => C i ω) n j) ∂μ
  have intX (n j : ℕ) : Integrable (fun ω => flag (entry (fun i => C i ω) n j)) μ := integrable_row μ C hm n (fun l => flag (l.getD j 0))
  have point (n j : ℕ) (hj : j ≤ n) : |D n j-1/2| ≤ |X n j|/2 + digit n j := by
    by_cases odd : Odd (n.choose j)
    · have zero : D n j=0 := by
        have eq (ω : Ω) : indicator r (entry (fun i => C i ω) n j)=0 := by
          have a := (entry_parity (fun i => C i ω) n j hj).trans (Nat.odd_iff.mp odd)
          unfold indicator
          split <;> (first | rfl | (exfalso; rcases hr with h|h <;> omega))
        simp [D, eq]
      rw [zero]
      simp [digit,odd]
      linarith [abs_nonneg (X n j)]
    · have even (ω : Ω) : entry (fun i => C i ω) n j % 2 = 0 := by
        have h := entry_parity (fun i => C i ω) n j hj
        rw [Nat.odd_iff] at odd
        omega
      have eq (ω : Ω) : indicator r (entry (fun i => C i ω) n j) =
          (1 + (if r=0 then (1:ℝ) else -1)*flag (entry (fun i => C i ω) n j))/2 := by
        have := even ω
        rcases hr with h|h <;> subst r <;> unfold indicator flag <;>
          split_ifs <;> first | (exfalso; omega) | norm_num
      have dex : D n j = (1 + (if r=0 then (1:ℝ) else -1)*X n j)/2 := by
        simp only [D,X,eq,integral_div,integral_add (integrable_const _) ((intX n j).const_mul _),
          integral_const_mul,integral_const,probReal_univ,smul_eq_mul,one_mul]
      rw [dex]
      simp only [digit,if_neg odd,Nat.cast_zero,add_zero]
      rw [show (1+(if r=0 then (1:ℝ) else -1)*X n j)/2-1/2=(if r=0 then (1:ℝ) else -1)*X n j/2 by ring,
        abs_div,abs_mul]
      split <;> norm_num
  have global (N : ℕ) : |block D 0 0 N-area N/2| ≤
      block (fun n j => |X n j|) 0 0 N / 2 + block (fun n j => (digit n j:ℝ)) 0 0 N := by
    rw [← block_ones]
    unfold block
    simp only [Nat.zero_add,sum_div,← sum_sub_distrib,← sum_add_distrib]
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro n _
    apply (abs_sum_le_sum_abs ..).trans
    exact sum_le_sum fun j hj => point n j (by have := mem_range.mp hj; omega)
  have t := ((abs_mean_flag μ p hp hp' C hm hi h).div_const 2).add odd_density
  rw [Metric.tendsto_atTop] at t ⊢
  intro e he
  obtain ⟨K,hK⟩ := t e he
  refine ⟨max 1 K, fun N hn => ?_⟩
  have hn' : 0 < N := by omega
  have pos : 0 < area N := by unfold area; positivity
  have small := hK N (by omega)
  simp only [zero_div,zero_add,Real.dist_eq,sub_zero] at small
  rw [Real.dist_eq]
  change |block D 0 0 N/area N-1/2| < e
  rw [show block D 0 0 N/area N-1/2=(block D 0 0 N-area N/2)/area N by field_simp <;> ring,
    abs_div,abs_of_pos pos]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right (global N) pos.le)
  apply lt_of_le_of_lt _ small
  apply le_abs.mpr (Or.inl ?_)
  dsimp [X]
  ring_nf
  exact le_rfl

end PascalResidues
end

open Finset Filter MeasureTheory PascalCover PascalDensity PascalResidues PascalParityWindow OMA.S_mo_479618
open scoped Topology

open Finset PascalBinary
namespace PascalBlock

/-- The exponent of seed i in the product of the flags at offsets in S. -/
def exponent (S : Finset ℕ) (r i : ℕ) := ∑ j ∈ S, if j ≤ i then r.choose (i-j) else 0

theorem pivot {S : Finset ℕ} (ne : S.Nonempty) (w s b a t : ℕ)
    (width : ∀ j ∈ S, j ≤ w) (room : a+w < 2^s) :
    exponent S (b*2^s+a) (t*2^s+S.min' ne) ≡ b.choose t [MOD 2] := by
  let m := S.min' ne
  let D := 2^s
  have dm : 0 < D := by dsimp [D]; positivity
  have ha : a < 2^s := by omega
  have lead : m ∈ S := S.min'_mem ne
  have term (j : ℕ) (hj : j ∈ S) (neq : j ≠ m) :
      (if j ≤ t*D+m then (b*D+a).choose (t*D+m-j) else 0) ≡ 0 [MOD 2] := by
    have down : m < j := lt_of_le_of_ne (S.min'_le j hj) (Ne.symm neq)
    have upper := width j hj
    split_ifs with h
    · cases t with
      | zero => simp at h; omega
      | succ u =>
        have shape : (u+1)*D+m-j = u*D+(D-(j-m)) := by rw [Nat.succ_mul]; dsimp [D] at *; omega
        have lo : D-(j-m)<2^s := by dsimp [D]; omega
        have above : a < D-(j-m) := by dsimp [D]; omega
        rw [shape]
        have hsplit := split_digits s b u a (D-(j-m)) ha lo
        simpa [Nat.choose_eq_zero_of_lt above,D] using hsplit
    · rfl
  unfold exponent
  refine (Nat.sum_modEq_single (a := m) (fun absent => (absent lead).elim) term).trans ?_
  simp only [Nat.le_add_left,if_true,Nat.add_sub_cancel]
  simpa [D,m] using split_digits s b t a 0 ha (by positivity)

theorem many_pivots {S : Finset ℕ} (ne : S.Nonempty) (w s b a : ℕ)
    (width : ∀ j ∈ S, j ≤ w) (room : a+w < 2^s) :
    weight b ≤ ((univ : Finset (Fin (b*2^s+a+w+1))).filter
      (fun i : Fin _ => Odd (exponent S (b*2^s+a) i.val))).card := by
  rw [← PascalDensity.count_weight]
  unfold PascalWindowBias.count
  let D := 2^s
  have dm : 0<D := by dsimp [D]; positivity
  let embed (t : Fin (b+1)) : Fin (b*2^s+a+w+1) :=
    ⟨t.val*D+S.min' ne, by
      have ht := Nat.mul_le_mul_right D (show t.val ≤ b by omega)
      have hm := width _ (S.min'_mem ne)
      dsimp [D] at ht ⊢; omega⟩
  apply Finset.card_le_card_of_injOn embed
  · intro t ht
    simp only [Finset.mem_coe,mem_filter,mem_univ,true_and] at ht ⊢
    rw [Nat.odd_iff] at ht ⊢
    exact Eq.trans (pivot ne w s b a t width room) ht
  · intro t _ u _ eq
    have e := congrArg Fin.val eq
    change t.val*D+_ = u.val*D+_ at e
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right dm (Nat.add_right_cancel e))
end PascalBlock
open Finset PascalBinary
namespace PascalBlock

def exponentCount (S : Finset ℕ) (w r : ℕ) : ℕ :=
  ((univ : Finset (Fin (r+w+1))).filter (fun i : Fin _ => Odd (exponent S r i.val))).card

private theorem grouped (f : ℕ → ℝ) (n d : ℕ) :
    ∑ i ∈ range (n*d), f i =
    ∑ b ∈ range n, ∑ a ∈ range d, f (b*d+a) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,sum_range_add,sum_range_succ,ih]

/-- All but w residue classes per dyadic block have disjoint leading pivots. -/
theorem sum_exponent {S : Finset ℕ} (ne : S.Nonempty) (w : ℕ) (width : ∀ j ∈ S, j ≤ w)
    (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1) (s k : ℕ) :
    ∑ r ∈ range (2^k), q^(exponentCount S w r) ≤
      (2:ℝ)^s*(1+q)^k + (w/(2:ℝ)^s)*2^k := by
  let D := 2^s
  have Dpos : 0 < D := by dsimp [D]; positivity
  have qone (r : ℕ) : q^(exponentCount S w r) ≤ 1 := pow_le_one₀ hq hq'
  have stripe (b : ℕ) :
      ∑ a ∈ range D, q^(exponentCount S w (b*D+a)) ≤ (D:ℝ)*q^weight b+w := by
    let good := D-w
    have len : D = good+(D-good) := by dsimp [good]; omega
    calc
      _ = (∑ a ∈ range good, q^(exponentCount S w (b*D+a))) +
          ∑ i ∈ range (D-good), q^(exponentCount S w (b*D+(good+i))) := by
        simpa only [← len] using sum_range_add (fun a => q^(exponentCount S w (b*D+a))) good (D-good)
      _ ≤ (good:ℝ)*q^weight b+(D-good:ℕ) := by
        apply add_le_add
        · calc
            _ ≤ ∑ _a ∈ range good, q^weight b := by
              apply sum_le_sum
              intro a ha
              have h := mem_range.mp ha
              exact pow_le_pow_of_le_one hq hq' (many_pivots ne w s b a width (by dsimp [D,good] at *; omega))
            _ = _ := by simp
        · simpa using sum_le_sum (s := range (D-good)) (fun i _ => qone (b*D+(good+i)))
      _ ≤ _ := by
        have hgood : good ≤ D := Nat.sub_le ..
        have rest : D-good ≤ w := by dsimp [good]; omega
        exact add_le_add (mul_le_mul_of_nonneg_right (by exact_mod_cast hgood) (pow_nonneg hq _)) (by exact_mod_cast rest)
  by_cases small : k < s
  · have bound := sum_le_sum (s := range (2^k)) (fun r _ => qone r)
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one,Nat.cast_pow,Nat.cast_ofNat] at bound
    have ds : (2:ℝ)^k ≤ 2^s := pow_le_pow_right₀ (by norm_num) small.le
    have gain : (1:ℝ) ≤ (1+q)^k := one_le_pow₀ (by linarith)
    have add : 0 ≤ w/(2:ℝ)^s*2^k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left gain (by positivity : 0 ≤ (2:ℝ)^s)]
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt small)
    rw [pow_add, Nat.mul_comm (2^s) (2^l), grouped]
    have sum := sum_le_sum (s := range (2^l)) (fun b _ => stripe b)
    rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at sum
    have bound := sum_mixing q hq hq' l
    have gain : (1+q)^l ≤ (1+q)^(s+l) := pow_le_pow_right₀ (by linarith) (by omega)
    have step := mul_le_mul_of_nonneg_left (bound.trans gain) (show 0 ≤ (D:ℝ) by positivity)
    have cast : (D:ℝ)=(2:ℝ)^s := by simp [D]
    rw [cast] at step
    simp only [Nat.cast_pow,Nat.cast_ofNat] at sum
    have cancel : w/(2:ℝ)^s * 2^(s+l) = 2^l*w := by rw [pow_add]; field_simp
    rw [cancel]
    exact sum.trans (add_le_add_left step _)
end PascalBlock

open MeasureTheory ProbabilityTheory Finset OMA.S_mo_479618
open PascalFiniteLaw (row_agrees finite_coin_formula)
open PascalParityWindow PascalCoinSpectrum
namespace PascalBlock

private theorem realize (c : ℕ × ℕ → Bool) (m b r j : ℕ) (hw : b+j+r+1 ≤ m) :
    let x (i : ℕ) := entry c m (b+i)
    let z (i : ℕ) := combine (c (m+1,b+i+1)) (x i) (x (i+1))
    let op (u i : ℕ) := c (m+1+u+1,b+i+u+2)
    window op z r j = entry c (m+1+r) (b+j+r+1) := by
  induction r generalizing j with
  | zero =>
    simp only [Nat.add_zero,window]
    rw [entry_inner _ (by omega : b+j < m)]
    simp [Nat.add_assoc]
  | succ r ih =>
    dsimp only [window]
    rw [ih j (by omega),ih (j+1) (by omega)]
    rw [show m+1+(r+1)=m+1+r+1 by omega,show b+j+(r+1)+1=(b+j+r+1)+1 by omega,
      entry_inner _ (by omega : b+j+r+1 < m+1+r)]
    simp only [Nat.add_assoc,Nat.add_comm 1]

private theorem entry_factor (c : ℕ × ℕ → Bool) (m b r : ℕ) (hw : b+r+1 ≤ m)
    (odd : ∀ k  ≤  r+1, m.choose (b+k)%2=1) :
    flag (entry c (m+1+r) (b+r+1)) =
      ∏ i : Fin (r+1), (flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) *
        flip (c (m+1,b+i+1))) ^ (r.choose i) := by
  let x (i : ℕ) := entry c m (b+i)
  let z (i : ℕ) := combine (c (m+1,b+i+1)) (x i) (x (i+1))
  let op (u i : ℕ) := c (m+1+u+1,b+i+u+2)
  have odds (i : ℕ) (hi : i ≤ r+1) : x i % 2 = 1 :=
    (entry_parity c m (b+i) (by omega)).trans (odd i hi)
  have seed (i : ℕ) (hi : i ≤ r) := odd_seed (c (m+1,b+i+1)) (odds i (by omega)) (odds (i+1) (by omega))
  have actual : window op z r 0 = entry c (m+1+r) (b+r+1) := by
    simpa only [Nat.add_zero] using realize c m b r 0 (by omega)
  rw [← actual,(window_flag op z r 0 (by intro k hk;simpa only [Nat.zero_add] using (seed k hk).1)).2]
  rw [Fin.prod_univ_eq_prod_range (fun i => (flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) *
    flip (c (m+1,b+i+1))) ^ (r.choose i))]
  apply prod_congr rfl
  intro i hi
  have h := (seed i (by have := mem_range.mp hi; omega)).2
  simpa only [Nat.zero_add,z,x,PascalCoinSpectrum.flip,Nat.add_assoc] using congrArg (fun v : ℝ => v^(r.choose i)) h

private theorem mixed_sum {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]
    (p : ℝ) (f : (J → Bool) → (K → Bool) → ℝ) :
    (∑ e : (J ⊕ K) → Bool, (∏ i, law p (e i))*f (fun j => e (.inl j)) (fun k => e (.inr k))) =
    ∑ a : J → Bool, (∏ j,law p (a j)) * ∑ b : K → Bool, (∏ k,law p (b k))*f a b := by
  rw [← Equiv.sum_comp (Equiv.sumArrowEquivProdArrow J K Bool).symm,Fintype.sum_prod_type]
  simp only [Fintype.prod_sum_type,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  change ((∏ j,law p (a j))*(∏ k,law p (b k)))*f a b=_
  ring


def character (S : Finset ℕ) (c : ℕ × ℕ → Bool) (n j : ℕ) :=
  ∏ a ∈ S, flag (entry c n (j+a))

theorem abs_character (S : Finset ℕ) (c : ℕ × ℕ → Bool) (n j : ℕ) :
    |character S c n j| = 1 := by simp [character,Finset.abs_prod,abs_flag]

private theorem pad (f : ℕ → ℝ) {d w : ℕ} (le : d ≤ w) (r : ℕ) :
    (∏ i : Fin (r+1), (f (d+i.val))^(r.choose i)) =
    ∏ i : Fin (r+w+1), (f i.val)^(if d ≤ i.val then r.choose (i.val-d) else 0) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => (f (d+i))^(r.choose i)),
    Fin.prod_univ_eq_prod_range (fun i => (f i)^(if d ≤ i then r.choose (i-d) else 0))]
  have len : r+w+1=d+(r+1)+(w-d) := by omega
  rw [len,prod_range_add _ (d+(r+1)) (w-d),prod_range_add _ d (r+1)]
  have initial : (∏ i ∈ range d, f i^(if d ≤ i then r.choose (i-d) else 0))=1 :=
    prod_eq_one (fun i hi => by rw [if_neg (Nat.not_le_of_lt (mem_range.mp hi)),pow_zero])
  rw [initial,one_mul]
  have last : (∏ i ∈ range (w-d), f (d+(r+1)+i)^
      (if d ≤ d+(r+1)+i then r.choose (d+(r+1)+i-d) else 0))=1 := by
    apply prod_eq_one
    intro i _
    rw [if_pos (by omega),Nat.choose_eq_zero_of_lt (by omega),pow_zero]
  rw [last,mul_one]
  simp

theorem character_factor (S : Finset ℕ) (w : ℕ) (width : ∀ d ∈ S, d ≤ w)
    (c : ℕ × ℕ → Bool) (m b r : ℕ) (hw : b+r+w+1 ≤ m)
    (odd : ∀ k ≤ r+w+1, m.choose (b+k)%2=1) :
    character S c (m+1+r) (b+r+1) =
      ∏ i : Fin (r+w+1),
      (flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) *
        flip (c (m+1,b+i+1))) ^ exponent S r i := by
  let f (i : ℕ) := flag (Nat.dist (entry c m (b+i)) (entry c m (b+i+1))) * flip (c (m+1,b+i+1))
  unfold character
  calc
    _ = ∏ d ∈ S, ∏ i : Fin (r+w+1), (f i)^(if d ≤ i.val then r.choose (i.val-d) else 0) := by
      apply prod_congr rfl
      intro d hd
      have bound := width d hd
      rw [← pad f bound]
      have h := entry_factor c m (b+d) r (by omega) (fun k hk => by
        rw [Nat.add_assoc]; exact odd _ (by omega))
      simpa only [f,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using h
    _ = _ := by
      rw [Finset.prod_comm]
      apply prod_congr rfl
      intro i _
      simp only [f,exponent,Finset.prod_pow_eq_pow_sum]

theorem character_bias (S : Finset ℕ) (w : ℕ) (width : ∀ d ∈ S, d ≤ w) {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0  ≤  p) (hp' : p ≤ 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (m b r : ℕ) (hw : b+r+w+1 ≤ m) (odd : ∀ k  ≤  r+w+1, m.choose (b+k)%2=1) :
    |∫ ω, character S (fun i => C i ω) (m+1+r) (b+r+1) ∂μ|  ≤  |1-2*p|^((univ : Finset (Fin (r+w+1))).filter (fun i : Fin _ => Odd (exponent S r i.val))).card := by
  classical
  let J := Fin (m+1) × Fin (m+1)
  let K := Fin (r+w+1)
  let idx : J ⊕ K → ℕ × ℕ := Sum.elim (fun x : J => (x.1.val,x.2.val))
    (fun i : K => (m+1,b+i.val+1))
  have inj : Function.Injective idx := by
    rintro (a|a) (t|t) eq
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
    · have e : a.1.val=m+1 := congrArg Prod.fst eq
      have := a.1.isLt
      omega
    · have e : m+1=t.1.val := congrArg Prod.fst eq
      have := t.1.isLt
      omega
    · have e : b+a.val+1=b+t.val+1 := congrArg Prod.snd eq
      exact congrArg Sum.inr (Fin.ext (by omega))
  let ext (a : J → Bool) (x : ℕ × ℕ) := if hx : x.1 < m+1 ∧ x.2 < m+1 then
    a (⟨x.1,hx.1⟩,⟨x.2,hx.2⟩) else false
  let offset (a : J → Bool) (i : K) := flag (Nat.dist (entry (ext a) m (b+i)) (entry (ext a) m (b+i+1)))
  let f (a : J → Bool) (v : K → Bool) := ∏ i, (offset a i*flip (v i))^(exponent S r i)
  have rep (ω : Ω) : character S (fun i => C i ω) (m+1+r) (b+r+1) =
      f (fun j => C (idx (.inl j)) ω) (fun k => C (idx (.inr k)) ω) := by
    rw [character_factor S w width _ _ _ _ hw odd]
    have eqrow : row (ext (fun j => C (idx (.inl j)) ω)) m = row (fun i => C i ω) m :=
      row_agrees (fun i j le _ lt => by simp [ext,idx,le,show j ≤ m by omega])
    simp only [f,offset,entry,eqrow,idx,Sum.elim_inr]
    rfl
  simp_rw [rep]
  rw [finite_coin_formula μ p hp hp' (fun j => C (idx j)) (fun _ => hm _) (hi.precomp inj)
    (fun _ => h _) (fun e => f (fun j => e (.inl j)) (fun k => e (.inr k)))]
  change |∑ e : (J ⊕ K) → Bool, (∏ i, law p (e i))*f (fun j => e (.inl j)) (fun k => e (.inr k))|  ≤  _
  rw [mixed_sum]
  let wt (a : J → Bool) := ∏ j, law p (a j)
  have non (a : J → Bool) : 0  ≤  wt a := prod_nonneg (fun i _ => by cases e : a i <;> simp [law] <;> linarith)
  have total : (∑ a, wt a)=1 := by
    dsimp [wt]
    rw [← Fintype.prod_sum (fun (_ : J) (v : Bool) => law p v)]
    simp [law]
  calc
    _  ≤  ∑ a : J → Bool, |wt a * ∑ v : K → Bool, (∏ i,law p (v i))*f a v| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a : J → Bool, wt a * |1-2*p| ^ ((univ : Finset K).filter (fun i : K => Odd (exponent S r i.val))).card := by
      apply sum_congr rfl
      intro a _
      rw [abs_mul,abs_of_nonneg (non a)]
      exact congrArg (wt a * ·) (abs_coin_product p (offset a) (fun _ => abs_flag _) (fun i : K => exponent S r i))
    _ = _ := by rw [← sum_mul,total,one_mul]

end PascalBlock
open Finset PascalBinary PascalCover
namespace PascalBlock

theorem hole_cost (x : ℕ → ℕ → ℝ) (S : Finset ℕ) (w : ℕ) (q : ℝ)
    (unit : ∀ n j, x n j ≤ 1)
    (window : ∀ m b r, b+r+w+1 ≤ m → (∀ i ≤ r+w+1, m.choose (b+i)%2=1) →
      x (m+1+r) (b+r+1) ≤ q^exponentCount S w r)
    (hq : 0 ≤ q) (k R J : ℕ) (valid : J ≤ R) (pat : pattern R J (2^(k+1))) :
    hole x R J (2^k) ≤ (2:ℝ)^k*((∑ t ∈ range (2^k), q^exponentCount S w t)+w) := by
  let d := 2^k
  have hd : 0 < d := by dsimp [d]; positivity
  have base (i : ℕ) (hi : i < d) : (R+(d-1)).choose (J+i)%2 = 1 :=
    (pat (d-1) (by rw [pow_succ']; change d-1 < 2*d; omega) i (by omega)).trans (all_odd k i hi)
  have line (t : ℕ) (ht : t < d) :
      ∑ i ∈ range (d-(t+1)), x (R+d+t) (J+t+1+i) ≤ (d:ℝ)*q^exponentCount S w t+w := by
    let good := d-(t+w+1)
    let rest := d-(t+1)-good
    have len : good+rest=d-(t+1) := by dsimp [good,rest]; omega
    have bound (i : ℕ) (hi : i < good) : x (R+d+t) (J+t+1+i) ≤ q^exponentCount S w t := by
      have hs : i+t+w+1 < d := by dsimp [good] at hi; omega
      have a := window (R+(d-1)) (J+i) t (by omega) (fun j hj => by
        rw [Nat.add_assoc]; exact base _ (by omega))
      rwa [show R+(d-1)+1+t=R+d+t by omega,show J+i+t+1=J+t+1+i by omega] at a
    let f := fun i => x (R+d+t) (J+t+1+i)
    change ∑ i ∈ range (d-(t+1)), f i ≤ _
    rw [← len,sum_range_add]
    have first := sum_le_sum (s := range good) (fun i hi => bound i (mem_range.mp hi))
    have second := sum_le_sum (s := range rest) (fun i _ => unit (R+d+t) (J+t+1+(good+i)))
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at first second
    have g : good ≤ d := Nat.sub_le ..
    have u : rest ≤ w := by dsimp [good,rest]; omega
    exact add_le_add (first.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast g) (pow_nonneg hq _)))
      (second.trans (by exact_mod_cast u))
  have result := sum_le_sum (s := range d) (fun t ht => line t (mem_range.mp ht))
  rw [sum_add_distrib,←mul_sum,sum_const,card_range,nsmul_eq_mul,←mul_add] at result
  simpa only [hole,d,Nat.cast_pow,Nat.cast_ofNat] using result

theorem dyadic_cost (x : ℕ → ℕ → ℝ) {S : Finset ℕ} (ne : S.Nonempty)
    (w : ℕ) (width : ∀ j ∈ S, j ≤ w) (q : ℝ) (hq : 0 ≤ q) (hq' : q ≤ 1)
    (unit : ∀ n j, x n j ≤ 1)
    (window : ∀ m b r, b+r+w+1 ≤ m → (∀ i ≤ r+w+1, m.choose (b+i)%2=1) →
      x (m+1+r) (b+r+1) ≤ q^exponentCount S w r)
    (s k R J : ℕ) (valid : J ≤ R) (pat : pattern R J (2^k)) :
    block x R J (2^k) ≤ ((2:ℝ)^s+w+1)*(k+1)*(max 3 (2*(1+q)))^k +
      (w/(2:ℝ)^s)*4^k := by
  let C := (2:ℝ)^s+w+1
  let z := max 3 (2*(1+q))
  let δ := w/(2:ℝ)^s
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hz : 3 ≤ z := le_max_left ..
  have hz0 : 0 ≤ z := by linarith
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  change _ ≤ C*(k+1)*z^k+δ*4^k
  induction k generalizing R J with
  | zero =>
    have h := unit R J
    simp only [pow_zero,block,sum_range_one,Nat.add_zero,Nat.cast_zero,zero_add,mul_one]
    dsimp [C]; linarith [show (0:ℝ) ≤ 2^s by positivity,show (0:ℝ) ≤ w by positivity]
  | succ k ih =>
    let d := 2^k
    have hd : 0 < d := by dsimp [d]; positivity
    have dim : 2^(k+1)=2*d := pow_succ' ..
    have hhole := hole_cost x S w q unit window hq k R J valid pat
    rw [dim] at pat ⊢
    have left : pattern R J d := fun n hn j hj => pat n (by omega) j hj
    have lower (a : ℕ) (ha : a ≤ 1) : pattern (R+d) (J+a*d) d := by
      intro t ht j hj
      have u := pat (d+t) (by omega) (a*d+j) (by nlinarith)
      have s := split_digits k 1 a t j ht (by omega)
      have one : Nat.choose 1 a = 1 := by rcases (by omega : a=0 ∨ a=1) with h|h <;> simp [h]
      simp only [one_mul,one] at s
      simpa only [Nat.add_assoc,d] using u.trans (show (d+t).choose (a*d+j)%2=t.choose j%2 from s)
    have low0 : pattern (R+d) J d := by simpa using lower 0 (by decide)
    have low1 : pattern (R+d) (J+d) d := by simpa using lower 1 (by decide)
    have a := ih R J valid left
    have b := ih (R+d) J (by omega) low0
    have c := ih (R+d) (J+d) (by omega) low1
    have bound := sum_exponent ne w width q hq hq' s k
    have twok : (2:ℝ)^k ≤ z^k := pow_le_pow_left₀ (by norm_num) (by linarith) k
    have mix : (2:ℝ)^k*(1+q)^k ≤ z^k := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (le_max_right ..) _
    have four : (2:ℝ)^k*2^k=4^k := by rw [← mul_pow]; norm_num
    have hole : hole x R J d ≤ C*z^k+δ*4^k := by
      calc
        _ ≤ (2:ℝ)^k*((∑ t ∈ range d, q^exponentCount S w t)+w) := hhole
        _ ≤ 2^k*((2:ℝ)^s*(1+q)^k+δ*2^k+w) :=
          mul_le_mul_of_nonneg_left (add_le_add_left bound _) (by positivity)
        _ = 2^s*((2:ℝ)^k*(1+q)^k)+w*2^k+δ*4^k := by rw [← four]; ring
        _ ≤ C*z^k+δ*4^k := by
          dsimp [C]
          nlinarith only [mul_le_mul_of_nonneg_left mix (by positivity : (0:ℝ) ≤ 2^s),
            mul_le_mul_of_nonneg_left twok (by positivity : (0:ℝ) ≤ w),pow_nonneg hz0 k]
    rw [partition]
    simp only [Nat.cast_succ,pow_succ]
    have step := mul_le_mul_of_nonneg_left hz
      (show 0 ≤ C*((k:ℝ)+1+1)*z^k by positivity)
    dsimp only [d] at a b c hole ⊢
    linarith only [a,b,c,hole,step,mul_nonneg hC (pow_nonneg hz0 k)]
end PascalBlock
open Finset Filter MeasureTheory ProbabilityTheory PascalCover PascalDensity PascalParityWindow
open scoped Topology
namespace PascalBlock

private theorem prefix_decay (A : ℕ → ℝ) (non : ∀ n, 0 ≤ A n) (mono : Monotone A)
    (w : ℕ) (z : ℝ) (hz : 0 ≤ z) (hz' : z < 4)
    (bound : ∀ s k : ℕ, A (2^k) ≤ ((2:ℝ)^s+w+1)*(k+1)*z^k+(w/(2:ℝ)^s)*4^k) :
    Tendsto (fun n => A n / area n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro e he
  obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (16*(w:ℝ)/e) (by norm_num : (1:ℝ)<2)
  let δ := w/(2:ℝ)^s
  let C := (2:ℝ)^s+w+1
  have cs : 0 ≤ C := by dsimp [C]; positivity
  have ds : 0 ≤ δ := by dsimp [δ]; positivity
  have slack : 8*δ < e/2 := by
    have h := (div_lt_iff₀ he).mp hs
    dsimp [δ]; rw [mul_div_assoc',div_lt_iff₀ (by positivity)]; linarith
  have q : 0 ≤ z/4 := by positivity
  have q' : z/4 < 1 := by linarith
  have decay : Tendsto (fun k : ℕ => (8*C)*((k+1:ℝ)*(z/4)^k)) atTop (𝓝 0) := by
    have a := tendsto_self_mul_const_pow_of_lt_one q q'
    have b := tendsto_pow_atTop_nhds_zero_of_lt_one q q'
    simpa only [add_mul,one_mul,add_zero,mul_zero] using (a.add b).const_mul (8*C)
  rw [Metric.tendsto_atTop] at decay
  obtain ⟨K,hK⟩ := decay (e/2) (by positivity)
  refine ⟨2^K, fun N hN => ?_⟩
  have hn : 0 < N := lt_of_lt_of_le (by positivity : 0 < 2^K) hN
  let k := Nat.log 2 N + 1
  have hk : K ≤ k := by have := Nat.le_log_of_pow_le (by decide : 1 < 2) hN; dsimp [k]; omega
  have a : N ≤ 2^k := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le
  have b : 2^k ≤ 2*N := by
    dsimp [k]; rw [pow_succ']; exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hn.ne')
  have b' : (2:ℝ)^k ≤ 2*(N:ℝ) := by exact_mod_cast b
  have four : (4:ℝ)^k = ((2:ℝ)^k)^2 := by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num
  have den : (4:ℝ)^k ≤ 8*area N := by
    rw [four]; unfold area; nlinarith [mul_self_le_mul_self (by positivity : 0 ≤ (2:ℝ)^k) b']
  have apos : 0 < area N := by unfold area; positivity
  have small := hK k hk
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)] at small
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg (non N) apos.le)]
  have av : A N / area N ≤ 8*(C*(k+1)*(z/4)^k+δ) := by
    rw [div_le_iff₀ apos]
    calc
      A N ≤ C*(k+1)*z^k+δ*4^k := (mono a).trans (bound s k)
      _ = (C*(k+1)*(z/4)^k+δ)*4^k := by rw [div_pow]; field_simp
      _ ≤ (C*(k+1)*(z/4)^k+δ)*(8*area N) :=
        mul_le_mul_of_nonneg_left den (by positivity)
      _ = _ := by ring
  linarith

/-- Every nonempty finite Walsh character has vanishing absolute expectation
when averaged over the triangle, for every nondegenerate coin bias. -/
theorem character_decay {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (S : Finset ℕ) (ne : S.Nonempty) :
    Tendsto (fun N => block (fun n j => |∫ ω, character S (fun i => C i ω) n j ∂μ|) 0 0 N /
      area N) atTop (𝓝 0) := by
  let w := S.max' ne
  have width (i : ℕ) (mem : i ∈ S) : i ≤ w := S.le_max' i mem
  let q := |1-2*p|
  have hq : 0 ≤ q := abs_nonneg _
  have qlt : q < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  let x (n j : ℕ) := |∫ ω, character S (fun i => C i ω) n j ∂μ|
  have unit (n j : ℕ) : x n j ≤ 1 := by
    apply abs_integral_le_integral_abs.trans
    simp only [abs_character,integral_const,probReal_univ,smul_eq_mul,one_mul,le_refl]
  have non (n : ℕ) : 0 ≤ block x 0 0 n := sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  have mono : Monotone (block x 0 0) := fun _ _ hl =>
    sum_le_sum_of_subset_of_nonneg (range_mono hl) (fun _ _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  apply prefix_decay _ non mono w (max 3 (2*(1+q))) (by positivity) (max_lt (by norm_num) (by linarith))
  intro s k
  exact dyadic_cost x ne w width q hq qlt.le unit
    (fun m b r hw odd => character_bias S w width μ p hp.le hp'.le C hm hi h m b r hw odd)
    s k 0 0 (by decide) (by intro n hn j hj; simp)
end PascalBlock
open Finset Filter MeasureTheory ProbabilityTheory PascalBinary PascalCover PascalDensity PascalParityWindow
open scoped Topology
namespace PascalBlock

def residue (v : Bool) : ℕ := if v then 2 else 0
noncomputable def wordIndicator (T : Finset ℕ) (v : ℕ → Bool) (a : ℕ → ℕ) : ℝ :=
  if ∀ d ∈ T, a d % 4 = residue (v d) then 1 else 0

theorem single_factor (v : Bool) (a : ℕ) (even : a%2=0) :
    1 + PascalCoinSpectrum.flip v * flag a =
    if a%4=residue v then 2 else 0 := by
  cases v <;> simp only [residue,PascalCoinSpectrum.flip,flag,Bool.false_eq_true,if_false,if_true]
  all_goals split_ifs <;> first | (exfalso; omega) | norm_num

theorem expansion (T : Finset ℕ) (v : ℕ → Bool) (a : ℕ → ℕ) (even : ∀ i ∈ T, a i%2=0) :
    2^T.card * wordIndicator T v a = ∑ S ∈ T.powerset,
      (∏ d ∈ S, PascalCoinSpectrum.flip (v d))*(∏ d ∈ S, flag (a d)) := by
  simp_rw [← Finset.prod_mul_distrib]
  rw [← prod_one_add]
  have factors : (∏ d ∈ T, (1+PascalCoinSpectrum.flip (v d)*flag (a d))) =
      ∏ d ∈ T, (if a d%4=residue (v d) then (2:ℝ) else 0) :=
    prod_congr rfl (fun d hd => single_factor _ _ (even d hd))
  rw [factors]
  by_cases yes : ∀ d ∈ T, a d%4=residue (v d)
  · unfold wordIndicator
    rw [if_pos yes,mul_one]
    calc
      _ = ∏ _d ∈ T, (2:ℝ) := by simp
      _ = _ := prod_congr rfl (fun d hd => (if_pos (yes d hd)).symm)
  · unfold wordIndicator; rw [if_neg yes,mul_zero]
    push Not at yes
    obtain ⟨d,hd,diff⟩ := yes
    exact (prod_eq_zero hd (if_neg diff)).symm

theorem parity_everywhere (c : ℕ × ℕ → Bool) (n j : ℕ) :
    entry c n j%2=n.choose j%2 := by
  by_cases le : j ≤ n
  · exact entry_parity c n j le
  · unfold entry
    rw [List.getD_eq_default _ _ (by rw [row_length]; omega),Nat.choose_eq_zero_of_lt (by omega : n < j)]

theorem shifted_odd (n d : ℕ) :
    ∑ j ∈ range (n+1), (digit n (j+d):ℝ) ≤ ∑ j ∈ range (n+1), (digit n j:ℝ) := by
  have tail : (∑ i ∈ range d, (digit n (n+1+i):ℝ))=0 := by
    apply sum_eq_zero
    intro i _
    simp [digit,Nat.choose_eq_zero_of_lt (by omega : n < n+1+i)]
  have eq := sum_range_add (fun j => (digit n j:ℝ)) d (n+1)
  rw [Nat.add_comm d (n+1),sum_range_add,tail,add_zero] at eq
  have non : 0 ≤ ∑ i ∈ range d, (digit n i:ℝ) := sum_nonneg (by intros; positivity)
  simpa only [Nat.add_comm d] using (show ∑ j ∈ range (n+1), (digit n (d+j):ℝ) ≤ _ from
    le_of_le_of_eq (le_add_of_nonneg_left non) eq.symm)

theorem block_sum (I : Finset α) (F : α → ℕ → ℕ → ℝ) (N : ℕ) :
    block (fun n j => ∑ i ∈ I, F i n j) 0 0 N = ∑ i ∈ I, block (F i) 0 0 N := by
  simp only [block,Nat.zero_add]
  rw [sum_comm (s := I)]
  apply sum_congr rfl
  intro n _
  rw [sum_comm (s := range (n+1))]

theorem word_error {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (T : Finset ℕ) (v : ℕ → Bool) (n j : ℕ) :
    |(∫ ω, wordIndicator T v (fun d => entry (fun i => C i ω) n (j+d)) ∂μ) - 1/(2:ℝ)^T.card| ≤
      (∑ S ∈ T.powerset.erase ∅, |∫ ω, character S (fun i => C i ω) n j ∂μ|) +
      ∑ d ∈ T, (digit n (j+d):ℝ) := by
  classical
  let a (ω : Ω) (d : ℕ) := entry (fun i => C i ω) n (j+d)
  let X (ω : Ω) := wordIndicator T v (a ω)
  let c (S : Finset ℕ) := ∏ d ∈ S, PascalCoinSpectrum.flip (v d)
  let Y (S : Finset ℕ) (ω : Ω) := character S (fun i => C i ω) n j
  have yi (S : Finset ℕ) : Integrable (Y S) μ :=
    PascalResidues.integrable_row μ C hm n (fun l => ∏ d ∈ S, flag (l.getD (j+d) 0))
  have norm (S : Finset ℕ) : |c S|=1 := by
    dsimp [c]; rw [Finset.abs_prod]; apply prod_eq_one; intro d _; cases v d <;> norm_num [PascalCoinSpectrum.flip]
  have u : 1 ≤ (2:ℝ)^T.card := one_le_pow₀ (by norm_num)
  have pos : 0 < (2:ℝ)^T.card := by positivity
  by_cases even : ∀ d ∈ T, n.choose (j+d)%2=0
  · have point (ω : Ω) : 2^T.card*X ω = ∑ S ∈ T.powerset, c S * Y S ω :=
      expansion T v (a ω) (fun d hd => (parity_everywhere _ _ _).trans (even d hd))
    have ex : 2^T.card*(∫ ω, X ω ∂μ) = ∑ S ∈ T.powerset, c S * ∫ ω, Y S ω ∂μ := by
      rw [← integral_const_mul]
      simp_rw [point]
      rw [integral_finsetSum _ (fun S _ => (yi S).const_mul _)]
      simp_rw [integral_const_mul]
    have empty : (∅ : Finset ℕ) ∈ T.powerset := mem_powerset.mpr (empty_subset T)
    rw [← add_sum_erase _ _ empty] at ex
    have zero : c ∅*(∫ ω, Y ∅ ω ∂μ)=1 := by simp [c,Y,character]
    rw [zero] at ex
    have eq : 2^T.card*((∫ ω, X ω ∂μ)-1/2^T.card) =
        ∑ S ∈ T.powerset.erase ∅, c S * ∫ ω, Y S ω ∂μ := by
      rw [mul_sub,ex,mul_one_div_cancel (ne_of_gt pos)]; ring
    have absEq := congrArg abs eq
    rw [abs_mul,abs_of_pos pos] at absEq
    have upper := Finset.abs_sum_le_sum_abs (fun S => c S*(∫ ω,Y S ω ∂μ)) (T.powerset.erase ∅)
    simp only [abs_mul,norm,one_mul] at upper
    have small := (le_mul_of_one_le_left (abs_nonneg _) u).trans (absEq.le.trans upper)
    exact small.trans (le_add_of_nonneg_right (sum_nonneg (by intros; positivity)))
  · push Not at even
    obtain ⟨d,hd,odd⟩ := even
    have one : digit n (j+d)=1 := by rw [digit,if_pos (Nat.odd_iff.mpr (by omega))]
    have count := Finset.single_le_sum (fun i (_ : i ∈ T) => Nat.cast_nonneg (α := ℝ) (digit n (j+i))) hd
    rw [one,Nat.cast_one] at count
    have xi : Integrable X μ := PascalResidues.integrable_row μ C hm n (fun l => wordIndicator T v (fun d => l.getD (j+d) 0))
    have bounds (ω : Ω) : 0 ≤ X ω ∧ X ω ≤ 1 := by dsimp [X,wordIndicator]; split <;> norm_num
    have low : 0 ≤ ∫ ω, X ω ∂μ := integral_nonneg (fun ω => (bounds ω).1)
    have high : (∫ ω, X ω ∂μ) ≤ 1 := by simpa using integral_mono xi (integrable_const (1:ℝ)) (fun ω => (bounds ω).2)
    have inverse : 1/(2:ℝ)^T.card ≤ 1 := (div_le_one pos).mpr u
    have dev : |(∫ ω, X ω ∂μ)-1/(2:ℝ)^T.card| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith [one_div_pos.mpr pos]⟩
    exact dev.trans (count.trans (le_add_of_nonneg_left (sum_nonneg (by intros; exact abs_nonneg _))))
end PascalBlock
open Finset Filter MeasureTheory ProbabilityTheory PascalBinary PascalCover PascalDensity PascalParityWindow
open scoped Topology
namespace PascalBlock

noncomputable def wordProb {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (C : ℕ × ℕ → Ω → Bool) (T : Finset ℕ) (v : ℕ → Bool) (n j : ℕ) : ℝ :=
  ∫ ω, wordIndicator T v (fun d => entry (fun i => C i ω) n (j+d)) ∂μ

theorem block_mono {F G : ℕ → ℕ → ℝ} (le : ∀ n j, F n j ≤ G n j) (N : ℕ) :
    block F 0 0 N ≤ block G 0 0 N :=
  sum_le_sum (fun n _ => sum_le_sum (fun j _ => le (0+n) (0+j)))

theorem word_global {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (C : ℕ × ℕ → Ω → Bool) (hm : ∀ i, Measurable (C i)) (T : Finset ℕ) (v : ℕ → Bool) (N : ℕ) :
    block (fun n j => |wordProb μ C T v n j - 1/(2:ℝ)^T.card|) 0 0 N ≤
      (∑ S ∈ T.powerset.erase ∅, block (fun n j => |∫ ω, character S (fun i => C i ω) n j ∂μ|) 0 0 N) +
      T.card * block (fun n j => (digit n j:ℝ)) 0 0 N := by
  have le := block_mono (word_error μ C hm T v) N
  have add (F G : ℕ → ℕ → ℝ) : block (fun n j => F n j + G n j) 0 0 N = block F 0 0 N + block G 0 0 N := by
    simp only [block,sum_add_distrib]
  rw [add,block_sum,block_sum] at le
  apply le.trans
  apply add_le_add_right
  calc
    _ ≤ ∑ _d ∈ T, block (fun n j => (digit n j:ℝ)) 0 0 N := by
      apply sum_le_sum
      intro d _
      simp only [block,Nat.zero_add]
      exact sum_le_sum (fun n _ => shifted_odd n d)
    _ = _ := by simp

theorem word_probability_error {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (T : Finset ℕ) (v : ℕ → Bool) :
    Tendsto (fun N => block (fun n j => |wordProb μ C T v n j - 1/(2:ℝ)^T.card|) 0 0 N /
      area N) atTop (𝓝 0) := by
  let χ (S : Finset ℕ) (N : ℕ) := block (fun n j => |∫ ω, character S (fun i => C i ω) n j ∂μ|) 0 0 N
  let B := T.powerset.erase ∅
  have chars (S : Finset ℕ) (hS : S ∈ B) :
      Tendsto (fun N => χ S N / area N) atTop (𝓝 0) :=
    character_decay μ p hp hp' C hm hi h S (Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase hS))
  have tc : Tendsto (fun N => ∑ S ∈ B, χ S N / area N) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum B chars
  have topBound :=  tc.add (PascalResidues.odd_density.const_mul (T.card:ℝ))
  simp only [mul_zero,add_zero] at topBound
  apply squeeze_zero (fun N => div_nonneg (sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))) (area_nonneg N)) _ topBound
  intro N
  have le := div_le_div_of_nonneg_right (word_global μ C hm T v N) (area_nonneg N)
  rw [add_div,sum_div,mul_div_assoc] at le
  exact le

/-- The expected frequency of every prescribed finite pattern of 0 and 2
modulo four tends to the fair Bernoulli probability, for every 0 < p < 1. -/
theorem word_frequency {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p) (T : Finset ℕ) (v : ℕ → Bool) :
    Tendsto (fun N => block (wordProb μ C T v) 0 0 N / area N) atTop (𝓝 (1/(2:ℝ)^T.card)) := by
  let L := 1/(2:ℝ)^T.card
  have close := word_probability_error μ p hp hp' C hm hi h T v
  rw [Metric.tendsto_atTop] at close ⊢
  intro e he
  obtain ⟨K,hK⟩ := close e he
  refine ⟨max 1 K,fun N hn => ?_⟩
  have hn' : 0 < N := by omega
  have pos : 0 < area N := by unfold area; positivity
  have small := hK N (by omega)
  have non : 0 ≤ block (fun n j => |wordProb μ C T v n j - 1/(2:ℝ)^T.card|) 0 0 N :=
    sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => abs_nonneg _))
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (div_nonneg non pos.le)] at small
  have cst : block (fun _ _ => L) 0 0 N = L * area N := by
    rw [← PascalResidues.block_ones N]
    simp only [block,mul_sum,mul_one]
  rw [Real.dist_eq]
  change |block (wordProb μ C T v) 0 0 N / area N - L| < e
  rw [show block (wordProb μ C T v) 0 0 N/area N-L =
    (block (wordProb μ C T v) 0 0 N-block (fun _ _ => L) 0 0 N)/area N by rw [cst]; field_simp,
    abs_div,abs_of_pos pos]
  apply lt_of_le_of_lt (div_le_div_of_nonneg_right _ pos.le) small
  simp only [block,Nat.zero_add,←sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans (sum_le_sum (fun _ _ => abs_sum_le_sum_abs ..))

end PascalBlock
open Finset Filter MeasureTheory ProbabilityTheory PascalBinary PascalCover PascalDensity
open scoped Topology
namespace PascalBlock

/-- A quantitative estimate uniform in the span and number of tested offsets. -/
theorem word_dyadic_bound {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (p : ℝ) (hp : 0 < p) (hp' : p < 1) (C : ℕ × ℕ → Ω → Bool)
    (hm : ∀ i, Measurable (C i)) (hi : iIndepFun C μ)
    (h : ∀ i, μ {ω | C i ω = true} = ENNReal.ofReal p)
    (T : Finset ℕ) (v : ℕ → Bool) (w : ℕ) (span : ∀ i ∈ T, i ≤ w) (s k : ℕ) :
    block (fun n j => |wordProb μ C T v n j - 1/(2:ℝ)^T.card|) 0 0 (2^k) ≤
      2^T.card*(((2:ℝ)^s+w+1)*(k+1)*(max 3 (2*(1+|1-2*p|)))^k+(w/(2:ℝ)^s)*4^k)
      + T.card*3^k := by
  let q := |1-2*p|
  have hq : 0 ≤ q := abs_nonneg _
  have qlt : q < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
  let U := ((2:ℝ)^s+w+1)*(k+1)*(max 3 (2*(1+q)))^k+(w/(2:ℝ)^s)*4^k
  have pos : 0 ≤ U := by dsimp [U]; positivity
  let B := T.powerset.erase ∅
  let χ (S : Finset ℕ) (n j : ℕ) := |∫ ω, character S (fun i => C i ω) n j ∂μ|
  have val (S : Finset ℕ) (mem : S ∈ B) : block (χ S) 0 0 (2^k) ≤ U := by
    have ne := Finset.nonempty_iff_ne_empty.mpr (ne_of_mem_erase mem)
    have sub : S ⊆ T := mem_powerset.mp (mem_of_mem_erase mem)
    have width (i : ℕ) (hi : i ∈ S) := span i (sub hi)
    have unit (n j : ℕ) : χ S n j ≤ 1 := by
      apply abs_integral_le_integral_abs.trans
      simp only [abs_character,integral_const,probReal_univ,smul_eq_mul,one_mul,le_refl]
    exact dyadic_cost (χ S) ne w width q hq qlt.le unit
      (fun m b r hw odd => character_bias S w width μ p hp.le hp'.le C hm hi h m b r hw odd)
      s k 0 0 (by decide) (by intro n hn j hj; simp)
  have sum := sum_le_sum (s := B) (fun S mem => val S mem)
  rw [sum_const,nsmul_eq_mul] at sum
  have card : B.card ≤ 2^T.card := by
    rw [← card_powerset]; exact card_le_card (erase_subset ..)
  have cap : (B.card:ℝ) ≤ (2:ℝ)^T.card := by exact_mod_cast card
  have count : block (fun n j => (digit n j:ℝ)) 0 0 (2^k)=(3:ℝ)^k := by
    have a := PascalResidues.weight_sum k
    simpa [block,weight] using (show (∑ n ∈ range (2^k), (weight n:ℝ)) = (3:ℝ)^k by exact_mod_cast a)
  have main := word_global μ C hm T v (2^k)
  rw [count] at main
  exact main.trans (add_le_add_left (sum.trans (mul_le_mul_of_nonneg_right cap pos)) _)
end PascalBlock
namespace PascalDiagonal
open PascalBlock PascalParityWindow
/-- The inverse of the binary Pascal transform reads successive
forward differences at position zero. -/
private def differences (v:ℕ→Bool) (i:ℕ) := xor (v i) (v (i+1))
private def seed (v:ℕ→Bool) : ℕ → Bool
  | 0 => v 0
  | k+1 => seed (differences v) k

private theorem read_right (coin:Bool) (a b:ℕ) (u v:Bool) (left:a%4=residue u) :
    combine coin a b%4=residue v ↔ b%4=residue (xor u v) := by
  cases coin <;> cases u <;> cases v <;> simp [combine,Nat.dist,residue] at * <;> omega

private theorem past (c:ℕ×ℕ→Bool) {n j:ℕ} (h:n<j) : entry c n j=0 :=
  List.getD_eq_default _ _ (by rw [row_length];omega)

private theorem step_everywhere (c:ℕ×ℕ→Bool) (n j:ℕ) :
    entry c (n+1) (j+1)=combine (c (n+1,j+1)) (entry c n j) (entry c n (j+1)) := by
  rcases lt_trichotomy j n with small|same|large
  · exact entry_inner c small
  · subst j
    rw [past c (by omega : n<n+1)]
    simp only [entry,right_edge]
    cases c (n+1,n+1) <;> decide
  · rw [past c (by omega : n+1<j+1),past c large,past c (by omega : n<j+1)]
    cases c (n+1,j+1) <;> decide

private theorem read_diagonal (Z:ℕ→ℕ→ℕ)
    (step:∀ r i,∃ h:Bool,Z (r+1) i=combine h (Z r i) (Z r (i+1)))
    (w j:ℕ) (v:ℕ→Bool) :
    (∀ r<w,Z r j%4=residue (v r)) ↔ ∀ k<w,Z 0 (j+k)%4=residue (seed v k) := by
  induction w generalizing j v with
  | zero => simp
  | succ w ih =>
    have next (r:ℕ) (left:Z r j%4=residue (v r)) :
        Z (r+1) j%4=residue (v (r+1)) ↔ Z r (j+1)%4=residue (differences v r) := by
      obtain ⟨h,eq⟩ := step r j
      rw [eq]
      exact read_right h _ _ _ _ left
    constructor
    · intro h
      have right := (ih (j+1) (differences v)).mp
        (fun r hr=>(next r (h r (by omega))).mp (h (r+1) (by omega)))
      intro k hk
      cases k with
      | zero => simpa [seed] using h 0 (by omega)
      | succ k => simpa only [seed,show j+(k+1)=j+1+k by omega] using right k (by omega)
    · intro h
      have right := (ih (j+1) (differences v)).mpr (fun k hk=>by
        simpa only [seed,show j+(k+1)=j+1+k by omega] using h (k+1) (by omega))
      intro r hr
      induction r with
      | zero => simpa [seed] using h 0 (by omega)
      | succ r hprev => exact (next r (hprev (by omega))).mpr (right r (by omega))

/-- At every anchor and for every coin realization, prescribing a
complete diagonal word of even residues is equivalent to prescribing
one horizontal word. This also holds where a word crosses the edge. -/
theorem diagonal_word (c:ℕ×ℕ→Bool) (n j w:ℕ) (v:ℕ→Bool) :
    (∀ r<w,entry c (n+r) (j+r)%4=residue (v r)) ↔
    ∀ k<w,entry c n (j+k)%4=residue (seed v k) := by
  let Z (r i:ℕ) := entry c (n+r) (i+r)
  have step (r i:ℕ) : ∃ h:Bool,Z (r+1) i=combine h (Z r i) (Z r (i+1)) := by
    refine ⟨c (n+r+1,i+r+1),?_⟩
    simpa only [Z,Nat.add_assoc,Nat.add_comm 1 r] using step_everywhere c (n+r) (i+r)
  simpa only [Z,Nat.add_zero] using read_diagonal Z step w j v

/-- For every bias strictly between zero and one, the expected
frequency of each w-letter diagonal word of zeros and twos modulo
four tends to 2^(-w). -/
theorem diagonal_frequency {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (p:ℝ) (hp:0<p) (hp':p<1) (C:ℕ×ℕ→Ω→Bool) (hm:∀ i,Measurable (C i))
    (ind:iIndepFun C μ) (law:∀ i,μ {ω | C i ω=true}=ENNReal.ofReal p) (w:ℕ) (v:ℕ→Bool) :
    Tendsto (fun N=>PascalCover.block (fun n j=>∫ ω,
      if ∀ r<w,entry (fun i=>C i ω) (n+r) (j+r)%4=residue (v r) then (1:ℝ) else 0 ∂μ)
      0 0 N/PascalDensity.area N) atTop (𝓝 (1/(2:ℝ)^w)) := by
  classical
  have eq (n j:ℕ) : (∫ ω, if ∀ r<w,entry (fun i=>C i ω) (n+r) (j+r)%4=residue (v r) then (1:ℝ) else 0 ∂μ)=
      wordProb μ C (Finset.range w) (seed v) n j := by
    apply integral_congr_ae
    filter_upwards with ω
    simp only [wordIndicator,Finset.mem_range,diagonal_word]
  simpa only [eq,Finset.card_range] using word_frequency μ p hp hp' C hm ind law (Finset.range w) (seed v)

private def backwards (c:ℕ×ℕ→Bool) (n origin i:ℕ) :=
  if i≤origin then entry c n (origin-i) else 0

private theorem combine_comm (h:Bool) (a b:ℕ) : combine h a b=combine h b a := by
  cases h <;> simp [combine,Nat.dist,Nat.add_comm]

private theorem backwards_step (c:ℕ×ℕ→Bool) (n origin i:ℕ) :
    ∃ h:Bool,backwards c (n+1) origin i=
      combine h (backwards c n origin i) (backwards c n origin (i+1)) := by
  rcases lt_trichotomy i origin with left|same|right
  · let k := origin-(i+1)
    have eq : origin-i=k+1 := by dsimp [k];omega
    refine ⟨c (n+1,k+1),?_⟩
    simp only [backwards,if_pos left.le,if_pos (show i+1≤origin by omega),eq]
    exact (step_everywhere c n k).trans (combine_comm _ _ _)
  · subst i
    refine ⟨true,?_⟩
    simp only [backwards,if_pos (le_refl origin),if_neg (show ¬origin+1≤origin by omega),Nat.sub_self,entry,left_edge]
    decide
  · refine ⟨true,?_⟩
    simp only [backwards,if_neg (show ¬i≤origin by omega),if_neg (show ¬i+1≤origin by omega)]
    decide

/-- A column through the rightmost cell of a horizontal window has
the same inverse transform, with the order of the window reversed. -/
theorem column_word (c:ℕ×ℕ→Bool) (n j w:ℕ) (v:ℕ→Bool) :
    (∀ r<w,entry c (n+r) (j+(w-1))%4=residue (v r)) ↔
    ∀ k<w,entry c n (j+k)%4=residue (seed v (w-1-k)) := by
  let origin := j+(w-1)
  let Z (r i:ℕ) := backwards c (n+r) origin i
  have steps (r i:ℕ) : ∃ h:Bool,Z (r+1) i=combine h (Z r i) (Z r (i+1)) := by
    simpa only [Z,←Nat.add_assoc] using backwards_step c (n+r) origin i
  have diag := read_diagonal Z steps w 0 v
  have top (k:ℕ) (hk:k<w) : Z 0 k=entry c n (j+(w-1-k)) := by
    simp only [Z,backwards,Nat.add_zero,if_pos (show k≤origin by dsimp [origin];omega)]
    congr 1
    dsimp [origin];omega
  have first (r:ℕ) : Z r 0=entry c (n+r) (j+(w-1)) := by simp [Z,backwards,origin]
  simp only [first,Nat.zero_add] at diag
  rw [diag]
  constructor
  · intro h k hk
    have ix : w-1-k<w := by omega
    have v' := h _ ix
    rwa [top _ ix,show w-1-(w-1-k)=k by omega] at v'
  · intro h k hk
    rw [top _ hk]
    simpa only [show w-1-(w-1-k)=k by omega] using h (w-1-k) (by omega)

/-- The same fair-word law holds in the other lattice direction. Here
j is the left endpoint of the w-wide horizontal seed window. -/
private theorem shifted_column_frequency {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (p:ℝ) (hp:0<p) (hp':p<1) (C:ℕ×ℕ→Ω→Bool) (hm:∀ i,Measurable (C i))
    (ind:iIndepFun C μ) (law:∀ i,μ {ω | C i ω=true}=ENNReal.ofReal p) (w:ℕ) (v:ℕ→Bool) :
    Tendsto (fun N=>PascalCover.block (fun n j=>∫ ω,
      if ∀ r<w,entry (fun i=>C i ω) (n+r) (j+(w-1))%4=residue (v r) then (1:ℝ) else 0 ∂μ)
      0 0 N/PascalDensity.area N) atTop (𝓝 (1/(2:ℝ)^w)) := by
  classical
  have eq (n j:ℕ) : (∫ ω, if ∀ r<w,entry (fun i=>C i ω) (n+r) (j+(w-1))%4=residue (v r) then (1:ℝ) else 0 ∂μ)=
      wordProb μ C (Finset.range w) (fun k=>seed v (w-1-k)) n j := by
    apply integral_congr_ae
    filter_upwards with ω
    simp only [wordIndicator,Finset.mem_range,column_word]
  simpa only [eq,Finset.card_range] using
    word_frequency μ p hp hp' C hm ind law (Finset.range w) (fun k=>seed v (w-1-k))

private theorem shift_cost (F:ℕ→ℕ→ℝ) (unit:∀ n j,F n j∈Set.Icc 0 1) (k N:ℕ) :
    |PascalCover.block F 0 0 N-PascalCover.block (fun n j=>F n (j+k)) 0 0 N|≤(N:ℝ)*k := by
  have rowCost (n:ℕ) : |(∑ j∈range (n+1),F n j)-(∑ j∈range (n+1),F n (j+k))|≤k := by
    have eq := congrArg (fun t:ℕ=>∑ j∈range t,F n j) (Nat.add_comm (n+1) k)
    rw [sum_range_add (F n) (n+1) k,sum_range_add (F n) k (n+1)] at eq
    simp only [Nat.add_comm k] at eq
    have bounded (a:ℕ) : (∑ j∈range k,F n (a+j))∈Set.Icc 0 (k:ℝ) := by
      refine ⟨sum_nonneg (fun i _=>(unit _ _).1),?_⟩
      simpa using (sum_le_sum (s:=range k) (fun i _=>(unit n (a+i)).2))
    have first := bounded 0
    simp only [Nat.zero_add] at first
    have last := bounded (n+1)
    rw [abs_le]
    exact ⟨by linarith [first.1,last.2],by linarith [first.2,last.1]⟩
  simp only [PascalCover.block,Nat.zero_add]
  rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ n∈range N,|(∑ j∈range (n+1),F n j)-(∑ j∈range (n+1),F n (j+k))| := Finset.abs_sum_le_sum_abs ..
    _ ≤ ∑ _n∈range N,(k:ℝ) := sum_le_sum (fun n _=>rowCost n)
    _ = _ := by simp

/-- At unshifted starting columns the boundary contributes at most w-1
positions per row, hence it does not affect the limiting word law. -/
theorem column_frequency {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (p:ℝ) (hp:0<p) (hp':p<1) (C:ℕ×ℕ→Ω→Bool) (hm:∀ i,Measurable (C i))
    (ind:iIndepFun C μ) (law:∀ i,μ {ω | C i ω=true}=ENNReal.ofReal p) (w:ℕ) (v:ℕ→Bool) :
    Tendsto (fun N=>PascalCover.block (fun n j=>∫ ω,
      if ∀ r<w,entry (fun i=>C i ω) (n+r) j%4=residue (v r) then (1:ℝ) else 0 ∂μ)
      0 0 N/PascalDensity.area N) atTop (𝓝 (1/(2:ℝ)^w)) := by
  classical
  let F (n j:ℕ) := ∫ ω, if ∀ r<w,entry (fun i=>C i ω) (n+r) j%4=residue (v r) then (1:ℝ) else 0 ∂μ
  let k := w-1
  let G (n j:ℕ) := F n (j+k)
  have unit (n j:ℕ) : F n j∈Set.Icc 0 1 := by
    dsimp only [F]
    refine ⟨integral_nonneg (fun _=>by split <;> norm_num),?_⟩
    calc
      _ ≤ ∫ _ω:Ω,(1:ℝ) ∂μ := integral_mono_of_nonneg (Eventually.of_forall (fun _=>by split <;> norm_num))
        (integrable_const 1) (Eventually.of_forall (fun _=>by split <;> norm_num))
      _ = _ := by simp
  have linear := PascalDensity.vanish (fun N=>(N:ℝ)) (fun _=>by positivity)
    (fun _ _ h=>Nat.cast_le.mpr h) 2 (by norm_num) (by norm_num)
    (fun t=>by push_cast;nlinarith [show 0≤(t:ℝ)*2^t by positivity])
  have rate := linear.mul_const (k:ℝ)
  simp only [zero_mul] at rate
  have error : Tendsto (fun N=>(PascalCover.block F 0 0 N-PascalCover.block G 0 0 N)/PascalDensity.area N)
      atTop (𝓝 0) := by
    apply squeeze_zero_norm _ rate
    intro N
    simp only [Real.norm_eq_abs,abs_div,abs_of_nonneg (PascalDensity.area_nonneg N)]
    have bound := div_le_div_of_nonneg_right (shift_cost F unit k N) (PascalDensity.area_nonneg N)
    calc
      _ ≤ (N:ℝ)*k/PascalDensity.area N := bound
      _ = _ := by ring
  have good := shifted_column_frequency μ p hp hp' C hm ind law w v
  change Tendsto (fun N=>PascalCover.block G 0 0 N/PascalDensity.area N) _ _ at good
  have both := error.add good
  simpa only [sub_div,sub_add_cancel,zero_add,F] using both
end PascalDiagonal

namespace PascalSpacetime
open scoped Classical
open PascalBlock PascalParityWindow

/-- Evolution of the second bit on a cone whose top entries are all even. -/
def evolve (s:ℕ→Bool) : ℕ→ℕ→Bool
  | 0,i => s i
  | r+1,i => xor (evolve s r i) (evolve s r (i+1))

def extend {w:ℕ} (s:Fin w→Bool) (i:ℕ) : Bool := if h:i<w then s ⟨i,h⟩ else false

private theorem propagate (c:ℕ×ℕ→Bool) (n j w:ℕ) (s:Fin w→Bool)
    (init:∀ i<w,entry c n (j+i)%4=residue (extend s i))
    (r i:ℕ) (h:i+r<w) :
    entry c (n+r) (j+i+r)%4=residue (evolve (extend s) r i) := by
  induction r generalizing i with
  | zero => simpa [evolve] using init i (by omega)
  | succ r ih =>
    have l := ih i (by omega)
    have b := ih (i+1) (by omega)
    rw [show j+(i+1)+r=j+i+r+1 by omega] at b
    rw [show n+(r+1)=n+r+1 by omega,show j+i+(r+1)=j+i+r+1 by omega,
      PascalDiagonal.step_everywhere,evolve]
    apply (PascalDiagonal.read_right _ _ _ _ _ l).mpr
    simpa using b

private def compatible {w:ℕ} (T:Finset (ℕ×ℕ)) (v:ℕ×ℕ→ℕ) (s:Fin w→Bool) : Prop :=
  ∀ q∈T,residue (evolve (extend s) q.1 q.2)=v q

private noncomputable def obs (T:Finset (ℕ×ℕ)) (v:ℕ×ℕ→ℕ) (n j:ℕ) (c:ℕ×ℕ→Bool) : ℝ :=
  if ∀ q∈T,entry c (n+q.1) (j+q.2+q.1)%4=v q then 1 else 0

private noncomputable def atom {w:ℕ} (s:Fin w→Bool) (n j:ℕ) (c:ℕ×ℕ→Bool) : ℝ :=
  wordIndicator (range w) (extend s) (fun i=>entry c n (j+i))

private theorem sandwich (w:ℕ) (T:Finset (ℕ×ℕ)) (width:∀ q∈T,q.2+q.1<w)
    (v:ℕ×ℕ→ℕ) (n j:ℕ) (c:ℕ×ℕ→Bool) :
    let G := univ.filter (compatible (w:=w) T v)
    (∑ s∈G,atom s n j c) ≤ obs T v n j c ∧
      (∑ s∈Gᶜ,atom s n j c) ≤ 1-obs T v n j c := by
  classical
  dsimp only
  let fits (s:Fin w→Bool) := ∀ i<w,entry c n (j+i)%4=residue (extend s i)
  have atom_eq (s:Fin w→Bool) : atom s n j c=if fits s then 1 else 0 := by
    simp only [atom,wordIndicator,mem_range,fits]
  by_cases ex:∃ s,fits s
  · obtain ⟨s,hs⟩ := ex
    have uniq (t:Fin w→Bool) : fits t ↔ t=s := by
      refine ⟨fun ht=>funext fun i=>?_,fun eq=>eq ▸ hs⟩
      have h := (ht i i.isLt).symm.trans (hs i i.isLt)
      simp only [extend,dif_pos i.isLt,Fin.eta] at h
      exact (show Function.Injective residue from fun a b h=>by cases a <;> cases b <;> simp_all [residue]) h
    have outcome : (∀ q∈T,entry c (n+q.1) (j+q.2+q.1)%4=v q) ↔ compatible T v s := by
      unfold compatible
      exact forall_congr' fun q=>forall_congr' fun h=>by rw [propagate c n j w s hs _ _ (width q h)]
    simp only [atom_eq,uniq,obs,outcome,sum_ite_eq',mem_filter,mem_univ,true_and,mem_compl]
    by_cases h:compatible T v s <;> simp [h]
  · have none (s:Fin w→Bool) : ¬fits s := fun h=>ex ⟨s,h⟩
    simp only [atom_eq,if_neg (none _),sum_const_zero,obs]
    split <;> norm_num

private theorem integrable_obs {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (C:ℕ×ℕ→Ω→Bool) (hm:∀ i,Measurable (C i)) (w:ℕ) (T:Finset (ℕ×ℕ))
    (width:∀ q∈T,q.2+q.1<w) (v:ℕ×ℕ→ℕ) (n j:ℕ) :
    Integrable (fun ω=>obs T v n j (fun i=>C i ω)) μ := by
  let H := n+w
  let J := Fin (H+1) × Fin (H+1)
  let X (ω:Ω) (j:J) := C (j.1.val,j.2.val) ω
  let ext (e:J→Bool) (i:ℕ×ℕ) :=
    if h:i.1≤H ∧ i.2≤H then e (⟨i.1,by omega⟩,⟨i.2,by omega⟩) else false
  let F (e:J→Bool) := obs T v n j (ext e)
  have hX : Measurable X := measurable_pi_lambda _ (fun _=>hm _)
  have hF : Integrable F (μ.map X) := .of_finite
  apply (hF.comp_aemeasurable hX.aemeasurable).congr
  refine .of_forall fun ω=>?_
  change obs T v n j (ext (X ω))=_
  have eq (q) (h:q∈T) : row (ext (X ω)) (n+q.1)=row (fun i=>C i ω) (n+q.1) := by
    apply PascalFiniteLaw.row_agrees
    intro i k hi _ hk
    have bound := width q h
    simp [ext,X,show i≤H by dsimp [H];omega,show k≤H by dsimp [H];omega]
  unfold obs
  congr 1
  exact propext (forall_congr' fun q=>forall_congr' fun h=>by simp only [entry,eq q h])

/-- The limiting expected frequency of any finite arrangement of residues modulo
four across several rows is the fraction of horizontal binary seeds whose XOR
evolution produces it. Coordinates (r,i) observe row n+r and column j+i+r. -/
theorem cylinder_frequency {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (p:ℝ) (hp:0<p) (hp':p<1) (C:ℕ×ℕ→Ω→Bool) (hm:∀ i,Measurable (C i))
    (ind:iIndepFun C μ) (law:∀ i,μ {ω | C i ω=true}=ENNReal.ofReal p)
    (w:ℕ) (T:Finset (ℕ×ℕ)) (width:∀ q∈T,q.2+q.1<w) (v:ℕ×ℕ→ℕ) :
    Tendsto (fun N=>block (fun n j=>∫ ω,
      if ∀ q∈T,entry (fun i=>C i ω) (n+q.1) (j+q.2+q.1)%4=v q then (1:ℝ) else 0 ∂μ)
      0 0 N/area N) atTop
      (𝓝 (((univ.filter (fun s:Fin w→Bool=>∀ q∈T,residue (evolve (extend s) q.1 q.2)=v q)).card:ℝ)/(2:ℝ)^w)) := by
  classical
  let G := univ.filter (compatible (w:=w) T v)
  let P (n j:ℕ) := ∫ ω,obs T v n j (fun i=>C i ω) ∂μ
  let A (s:Fin w→Bool) := wordProb μ C (range w) (extend s)
  let M (S:Finset (Fin w→Bool)) (N:ℕ) := block (fun n j=>∑ s∈S,A s n j) 0 0 N/area N
  have lim (S:Finset (Fin w→Bool)) : Tendsto (M S) atTop (𝓝 ((S.card:ℝ)/(2:ℝ)^w)) := by
    have each (s:Fin w→Bool) (_:s∈S) : Tendsto (fun N=>block (A s) 0 0 N/area N) atTop (𝓝 (1/(2:ℝ)^w)) := by
      simpa [A] using word_frequency μ p hp hp' C hm ind law (range w) (extend s)
    simpa only [M,block_sum,sum_div,sum_const,nsmul_eq_mul,mul_one_div] using tendsto_finsetSum S each
  have inte (n j:ℕ) (s:Fin w→Bool) : Integrable (fun ω=>atom s n j (fun i=>C i ω)) μ :=
    PascalResidues.integrable_row μ C hm n (fun l=>wordIndicator (range w) (extend s) (fun i=>l.getD (j+i) 0))
  have lower (n j:ℕ) : (∑ s∈G,A s n j) ≤ P n j := by
    change (∑ s∈G,∫ ω,atom s n j (fun i=>C i ω) ∂μ) ≤ _
    rw [←integral_finsetSum _ (fun s _=>inte n j s)]
    exact integral_mono (integrable_finsetSum _ (fun s _=>inte n j s))
      (integrable_obs μ C hm w T width v n j) (fun ω=>(sandwich w T width v n j _).1)
  have upper (n j:ℕ) : (∑ s∈Gᶜ,A s n j) ≤ 1-P n j := by
    change (∑ s∈Gᶜ,∫ ω,atom s n j (fun i=>C i ω) ∂μ) ≤ _
    rw [←integral_finsetSum _ (fun s _=>inte n j s)]
    have h := integral_mono (integrable_finsetSum Gᶜ (fun s _=>inte n j s))
      ((integrable_const (1:ℝ)).sub (integrable_obs μ C hm w T width v n j))
      (fun ω=>(sandwich w T width v n j (fun i=>C i ω)).2)
    simpa only [Pi.sub_apply,integral_sub (integrable_const (1:ℝ)) (integrable_obs μ C hm w T width v n j),
      integral_const,probReal_univ,one_smul,P] using h
  have card : (Gᶜ.card:ℝ)+G.card=(2:ℝ)^w := by
    exact_mod_cast (show Gᶜ.card+G.card=2^w by simpa using G.card_compl_add_card)
  have eq : 1-(Gᶜ.card:ℝ)/(2:ℝ)^w=G.card/(2:ℝ)^w := by
    field_simp
    linarith
  have high := (tendsto_const_nhds (x:=(1:ℝ))).sub (lim Gᶜ)
  rw [eq] at high
  have hg : (univ.filter (fun s:Fin w→Bool=>∀ q∈T,residue (evolve (extend s) q.1 q.2)=v q))=G := by
    ext s
    simp only [G,mem_filter,compatible]
  rw [hg]
  change Tendsto (fun N=>block P 0 0 N/area N) _ (𝓝 ((G.card:ℝ)/(2:ℝ)^w))
  apply (lim G).squeeze' high
  · exact .of_forall fun N=>div_le_div_of_nonneg_right (block_mono lower N) (area_nonneg N)
  · filter_upwards [eventually_ge_atTop 1] with N hN
    have pos : 0<area N := by
      have : 0<N := by omega
      unfold area
      positivity
    have h := block_mono upper N
    have delta : block (fun n j=>1-P n j) 0 0 N=area N-block P 0 0 N := by
      rw [←PascalResidues.block_ones N]
      simp only [block,sum_sub_distrib]
    rw [delta] at h
    change block P 0 0 N/area N ≤ 1-block (fun n j=>∑ s∈Gᶜ,A s n j) 0 0 N/area N
    rw [le_sub_iff_add_le,←add_div,div_le_iff₀ pos,one_mul]
    linarith
end PascalSpacetime

namespace PascalAmplification
open PascalBlock PascalParityWindow PascalCoinSpectrum
open scoped Classical

private def fresh (n j:ℕ) (i:Fin 3) : ℕ×ℕ :=
  if i=0 then (n+1,j) else if i=1 then (n+1,j+1) else (n+2,j+1)

private theorem double_cell (c:ℕ×ℕ→Bool) (n j:ℕ) (heads:∀ i,c (fresh n j i)=true) :
    2*entry c n j ≤ entry c (n+2) (j+1) := by
  have h₀ : c (n+1,j)=true := by simpa [fresh] using heads 0
  have h₁ : c (n+1,j+1)=true := by simpa [fresh] using heads 1
  have h₂ : c (n+2,j+1)=true := by simpa [fresh] using heads 2
  have left : entry c n j ≤ entry c (n+1) j := by
    cases j with
    | zero => simp only [entry,left_edge,le_refl]
    | succ j => rw [PascalDiagonal.step_everywhere,h₀]; simp [combine]
  have right : entry c n j ≤ entry c (n+1) (j+1) := by
    rw [PascalDiagonal.step_everywhere,h₁];simp [combine]
  rw [show n+2=n+1+1 by omega,PascalDiagonal.step_everywhere,h₂]
  simp only [combine,if_true]
  omega

private theorem fresh_expectation {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (p:ℝ) (hp:0≤p) (hp':p≤1) (C:ℕ×ℕ→Ω→Bool) (hm:∀ i,Measurable (C i))
    (ind:iIndepFun C μ) (bias:∀ i,μ {ω | C i ω=true}=ENNReal.ofReal p)
    (n j:ℕ) (f:List ℕ→ℝ) :
    (∫ ω,if ∀ i,C (fresh n j i) ω=true then f (row (fun i=>C i ω) n) else 0 ∂μ)=
    p^3*(∫ ω,f (row (fun i=>C i ω) n) ∂μ) := by
  classical
  let J := Fin (n+1) × Fin (n+1)
  let past (x:J) : ℕ×ℕ := (x.1.val,x.2.val)
  let idx : J ⊕ Fin 3 → ℕ×ℕ := Sum.elim past (fresh n j)
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq)))
    · have h : a.1.val=(fresh n j b).1 := congrArg Prod.fst eq
      have := a.1.isLt
      fin_cases b <;> simp [fresh] at h <;> omega
    · have h : (fresh n j a).1=b.1.val := congrArg Prod.fst eq
      have := b.1.isLt
      fin_cases a <;> simp [fresh] at h <;> omega
    · apply congrArg Sum.inr
      change fresh n j a=fresh n j b at eq
      fin_cases a <;> fin_cases b <;> simp_all [fresh]
  let ext (a:J→Bool) (x:ℕ×ℕ) := if h:x.1<n+1 ∧ x.2<n+1 then a (⟨x.1,h.1⟩,⟨x.2,h.2⟩) else false
  let F (a:J→Bool) := f (row (ext a) n)
  have rep (ω:Ω) : f (row (fun i=>C i ω) n)=F (fun a=>C (past a) ω) := by
    apply congrArg f
    apply PascalFiniteLaw.row_agrees
    intro i k hi _ hk
    simp only [ext,past,dif_pos (show i<n+1 ∧ k<n+1 by omega)]
  simp_rw [rep]
  have formula := PascalFiniteLaw.finite_coin_formula μ p hp hp' (fun t=>C (idx t)) (fun _=>hm _) (ind.precomp inj)
    (fun _=>bias _) (fun e=>if ∀ i,e (.inr i)=true then F (fun a=>e (.inl a)) else 0)
  simp only [idx,Sum.elim_inl,Sum.elim_inr] at formula
  have rewrite_gate : (∫ ω,if ∀ i,C (fresh n j i) ω=true then F (fun a=>C (past a) ω) else 0 ∂μ)=
      ∑ e:(J ⊕ Fin 3)→Bool,(∏ i,law p (e i))*(if ∀ i,e (.inr i)=true then F (fun a=>e (.inl a)) else 0) := by
    convert! formula using 1
  rw [rewrite_gate]
  rw [PascalFiniteLaw.finite_coin_formula μ p hp hp' (fun a=>C (past a)) (fun _=>hm _)
    (ind.precomp (fun a b h=>Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))))
    (fun _=>bias _) F]
  have mixed := PascalWindowBias.mixed_sum p
    (fun (a:J→Bool) (v:Fin 3→Bool)=>if ∀ i,v i=true then F a else 0)
  change (∑ e:(J ⊕ Fin 3)→Bool,(∏ i,law p (e i))*(if ∀ i,e (.inr i)=true then F (fun a=>e (.inl a)) else 0))=_
  rw [mixed,mul_sum]
  apply sum_congr rfl
  intro a _
  have alltrue (v:Fin 3→Bool) : (∀ i,v i=true) ↔ v=fun _=>true := ⟨fun h=>funext h,fun h=>h ▸ fun _=>rfl⟩
  simp only [alltrue,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true]
  simp [law, mul_left_comm]

variable {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (p:ℝ) (hp:0≤p) (hp':p≤1) (C:ℕ×ℕ→Ω→Bool) (hm:∀ i,Measurable (C i))
    (ind:iIndepFun C μ) (bias:∀ i,μ {ω | C i ω=true}=ENNReal.ofReal p)

include hp hp' hm ind bias

private theorem gain (f g:ℕ→ℝ) (fn:∀ a,0≤f a) (gn:∀ a,0≤g a)
    (scale:∀ a b,2*a≤b→f a≤g b) (n j:ℕ) :
    p^3*(∫ ω,f (entry (fun i=>C i ω) n j) ∂μ) ≤
    ∫ ω,g (entry (fun i=>C i ω) (n+2) (j+1)) ∂μ := by
  unfold entry
  rw [←fresh_expectation μ p hp hp' C hm ind bias n j (fun l=>f (l.getD j 0))]
  apply integral_mono_of_nonneg (.of_forall (fun ω=>by split <;> simp [fn]))
    (PascalResidues.integrable_row μ C hm (n+2) (fun l=>g (l.getD (j+1) 0)))
  filter_upwards with ω
  split
  · exact scale _ _ (double_cell _ n j (by assumption))
  · exact gn _

/-- Probability that a cell reaches an integer threshold. -/
noncomputable def tail (t n j:ℕ) : ℝ :=
  ∫ ω,if t≤entry (fun i=>C i ω) n j then (1:ℝ) else 0 ∂μ

private theorem tail_step (t n j:ℕ) : p^3*tail μ C t n j≤tail μ C (2*t) (n+2) (j+1) := by
  apply gain μ p hp hp' C hm ind bias (fun a=>if t≤a then 1 else 0) (fun a=>if 2*t≤a then 1 else 0)
  · intro a;split <;> norm_num
  · intro a;split <;> norm_num
  · intro a b h
    split_ifs <;> norm_num <;> omega

private theorem tail_iterate (t n j k:ℕ) :
    (p^3)^k*tail μ C t n j≤tail μ C (2^k*t) (n+2*k) (j+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih (pow_nonneg hp 3)
    have step := tail_step μ p hp hp' C hm ind bias (2^k*t) (n+2*k) (j+k)
    convert h.trans step using 1 <;> first | ring | (congr 1 <;> ring)

omit hp hp' hm ind bias in
private theorem shifted_sum (f:ℕ→ℝ) (non:∀ i,0≤f i) (a b c:ℕ) (h:a+b≤c) :
    (∑ i∈range a,f (i+b)) ≤ ∑ i∈range c,f i := by
  calc
    _ ≤ ∑ i∈range (b+a),f i := by
      rw [sum_range_add]; simp only [Nat.add_comm b]
      linarith [sum_nonneg (s:=range b) (fun i _=>non i)]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun i _ _=>non i)

omit hp hp' hm ind bias in
private theorem fit_triangle (F:ℕ→ℕ→ℝ) (non:∀ n j,0≤F n j) (k N:ℕ) :
    block (fun n j=>F (n+2*k) (j+k)) 0 0 N ≤ block F 0 0 (N+2*k) := by
  simp only [block,Nat.zero_add]
  calc
    _ ≤ ∑ n∈range N,∑ j∈range (n+2*k+1),F (n+2*k) j :=
      sum_le_sum (fun n _=>shifted_sum _ (non _) _ _ _ (by omega))
    _ ≤ _ := shifted_sum (fun n=>∑ j∈range (n+1),F n j)
      (fun n=>sum_nonneg (fun j _=>non n j)) _ _ _ (le_refl _)

omit hp hp' hm ind bias in
private theorem area_ratio (k:ℕ) : Tendsto (fun N=>area N/area (N+k)) atTop (𝓝 1) := by
  have h := tendsto_natCast_div_add_atTop (k:ℝ)
  have h' := (tendsto_add_atTop_iff_nat 1).mpr h
  have hprod := h.mul h'
  rw [one_mul] at hprod
  apply hprod.congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : 0 < (N:ℝ) := by exact_mod_cast (by omega : 0<N)
  simp only [area,Nat.cast_add,Nat.cast_one]
  field_simp
  <;> ring

/-- A polynomial lower tail at every nondegenerate bias. In the triangle of
the first N rows, the expected fraction of cells at least 2^(k+1) eventually
exceeds every number below p^(3k)/2. -/
theorem positive_tail_density (hpos:0<p) (hlt:p<1) (k:ℕ) (b:ℝ) (hb:b<(p^3)^k/2) :
    ∀ᶠ N in atTop,b<block (tail μ C (2^(k+1))) 0 0 N/area N := by
  let W := wordProb μ C {0} (fun _=>true)
  have seed (n j:ℕ) : W n j ≤ tail μ C 2 n j := by
    apply integral_mono (PascalResidues.integrable_row μ C hm n (fun l=>wordIndicator {0} (fun _=>true) (fun i=>l.getD (j+i) 0)))
      (PascalResidues.integrable_row μ C hm n (fun l=>if 2≤l.getD j 0 then (1:ℝ) else 0))
    intro ω
    simp only [wordIndicator,mem_singleton,forall_eq,residue,if_true,Nat.add_zero]
    split_ifs <;> norm_num <;> omega
  have freq : Tendsto (fun N=>block W 0 0 N/area N) atTop (𝓝 (1/2:ℝ)) := by
    simpa [W] using word_frequency μ p hpos hlt C hm ind bias {0} (fun _=>true)
  have bound (N:ℕ) : (p^3)^k*block W 0 0 N≤block (tail μ C (2^(k+1))) 0 0 (N+2*k) := by
    have pt (n j:ℕ) : (p^3)^k*W n j≤tail μ C (2^(k+1)) (n+2*k) (j+k) :=
      (mul_le_mul_of_nonneg_left (seed n j) (by positivity)).trans (by
        simpa only [pow_succ] using tail_iterate μ p hp hp' C hm ind bias 2 n j k)
    have first := block_mono pt N
    have last := fit_triangle (tail μ C (2^(k+1))) (fun _ _=>integral_nonneg (fun _=>by split <;> norm_num)) k N
    simpa only [block,mul_sum] using first.trans last
  have h := ((freq.const_mul ((p^3)^k)).mul (area_ratio (2*k)))
  simp only [mul_one,mul_one_div] at h
  obtain ⟨M,hM⟩ := eventually_atTop.mp (h.eventually_const_lt hb)
  filter_upwards [eventually_ge_atTop (M+2*k+1)] with N hN
  let m := N-2*k
  have eq : m+2*k=N := by dsimp [m];omega
  have pos : 0<area m := by
    have : 0 < m := by dsimp [m];omega
    unfold area; positivity
  have hlow := hM m (by dsimp [m];omega)
  change b < ((p^3)^k*(block W 0 0 m/area m))*(area m/area (m+2*k)) at hlow
  rw [←eq]
  apply hlow.trans_le
  calc
    _ = (p^3)^k*block W 0 0 m/area (m+2*k) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (bound m) (area_nonneg _)
/-- Mean of the d-th powers of all cells in the first N rows, in expectation. -/
noncomputable def moment (d N:ℕ) : ℝ :=
  block (fun n j=>∫ ω,(entry (fun i=>C i ω) n j:ℝ)^d ∂μ) 0 0 N/area N

/-- A finite-time version, including the endpoints p=0 and p=1. Repeating
the three-coin doubling event k times above a boundary cell gives geometric
growth of its descendant's d-th moment whenever 2^d p^3 > 1. -/
theorem cell_moment_growth (d k n:ℕ) :
    ((2:ℝ)^d*p^3)^k ≤ ∫ ω,(entry (fun i=>C i ω) (n+2*k) k:ℝ)^d ∂μ := by
  induction k with
  | zero => simp only [pow_zero,Nat.mul_zero,Nat.add_zero,entry,left_edge,Nat.cast_one,one_pow,
      integral_const,probReal_univ,one_smul,le_refl]
  | succ k ih =>
    let r := n+2*k
    have step := gain μ p hp hp' C hm ind bias (fun a=>((2:ℝ)*a)^d) (fun a=>(a:ℝ)^d)
      (fun a=>by positivity) (fun a=>by positivity) (fun a b h=>pow_le_pow_left₀
        (by positivity) (by exact_mod_cast h) d) r k
    simp only [mul_pow,integral_const_mul] at step
    rw [pow_succ]
    calc
      _ ≤ (∫ ω,(entry (fun i=>C i ω) r k:ℝ)^d ∂μ)*((2:ℝ)^d*p^3) :=
        mul_le_mul_of_nonneg_right ih (by positivity)
      _ = p^3*((2:ℝ)^d*∫ ω,(entry (fun i=>C i ω) r k:ℝ)^d ∂μ) := by ring
      _ ≤ _ := by simpa only [r,show n+2*(k+1)=n+2*k+2 by omega] using step

/-- For every positive bias, sufficiently high fixed integer moments diverge.
The sufficient condition is explicit: 2^d times p^3 exceeds one. -/
theorem moment_diverges (hpos:0<p) (hlt:p<1) (d:ℕ) (growth:1<(2:ℝ)^d*p^3) :
    Tendsto (moment μ C d) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (4*b) growth
  have pos : 0 < (p^3)^k := by positivity
  have ht := positive_tail_density μ p hp hp' C hm ind bias hpos hlt k ((p^3)^k/4) (by linarith)
  filter_upwards [ht] with N hN
  let t : ℕ := 2^(k+1)
  have cell (n j:ℕ) : (t:ℝ)^d*tail μ C t n j ≤ ∫ ω,(entry (fun i=>C i ω) n j:ℝ)^d ∂μ := by
    unfold tail
    rw [←integral_const_mul]
    apply integral_mono_of_nonneg (.of_forall (fun ω=>by split <;> positivity))
      (PascalResidues.integrable_row μ C hm n (fun l=>(l.getD j 0:ℝ)^d))
    filter_upwards with ω
    split_ifs with h
    · rw [mul_one]
      exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast h) d
    · rw [mul_zero]; positivity
  have blockbound := div_le_div_of_nonneg_right (block_mono cell N) (area_nonneg N)
  have lower : (t:ℝ)^d*(block (tail μ C t) 0 0 N/area N) ≤ moment μ C d N := by
    simpa only [moment,block,←mul_div_assoc,mul_sum] using blockbound
  have tbound : ((2:ℝ)^d)^k ≤ (t:ℝ)^d := by
    dsimp [t]
    push_cast
    rw [←pow_mul, Nat.mul_comm, pow_mul]
    exact pow_le_pow_left₀ (by positivity) (by
      rw [pow_succ]
      linarith [show 0≤(2:ℝ)^k by positivity]) d
  calc
    b ≤ ((2:ℝ)^d)^k*((p^3)^k/4) := by
      rw [mul_pow] at hk
      linarith
    _ ≤ (t:ℝ)^d*((p^3)^k/4) := mul_le_mul_of_nonneg_right tbound (by positivity)
    _ ≤ _ := (mul_le_mul_of_nonneg_left hN.le (by positivity)).trans lower

end PascalAmplification

namespace PascalFirstMoment
open PascalBlock PascalParityWindow PascalCoinSpectrum
open scoped Classical

private def mix (p:ℝ) (f:Bool→Bool→ℝ) :=
  (1-p)^2*f false false+p*(1-p)*(f true false+f false true)+p^2*f true true

private theorem two_coins (p:ℝ) (f:Bool→Bool→ℝ) :
    (∑ v:Fin 2→Bool,(∏ i,law p (v i))*f (v 0) (v 1))=mix p f := by
  rw [←Equiv.sum_comp (finTwoArrowEquiv Bool).symm]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Fin.prod_univ_two,finTwoArrowEquiv_symm_apply,
    Matrix.cons_val_zero,Matrix.cons_val_one,law,Bool.false_eq_true,if_false,if_true,mix]
  ring

variable {Ω:Type} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    (p:ℝ) (hp:0≤p) (hp':p≤1) (C:ℕ×ℕ→Ω→Bool) (hm:∀ i,Measurable (C i))
    (ind:iIndepFun C μ) (bias:∀ i,μ {ω | C i ω=true}=ENNReal.ofReal p)

include hp hp' hm ind bias

/-- Integrate the two fresh coins underneath a triple of parents, keeping the
entire row above them fixed. -/
private theorem average_pair (n j:ℕ) (f:List ℕ→Bool→Bool→ℝ) :
    (∫ ω,f (row (fun i=>C i ω) n) (C (n+1,j+1) ω) (C (n+1,j+2) ω) ∂μ)=
    ∫ ω,mix p (f (row (fun i=>C i ω) n)) ∂μ := by
  classical
  let J := Fin (n+1) × Fin (n+1)
  let past (x:J) : ℕ×ℕ := (x.1.val,x.2.val)
  let next (t:Fin 2) : ℕ×ℕ := (n+1,j+1+t.val)
  let idx : J ⊕ Fin 2 → ℕ×ℕ := Sum.elim past next
  have ip : Function.Injective past := fun a b h=>Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))
  have inj : Function.Injective idx := by
    rintro (a|a) (b|b) eq
    · exact congrArg Sum.inl (ip eq)
    · have h : a.1.val=n+1 := congrArg Prod.fst eq
      have := a.1.isLt
      omega
    · have h : n+1=b.1.val := congrArg Prod.fst eq
      have := b.1.isLt
      omega
    · have h : j+1+a.val=j+1+b.val := congrArg Prod.snd eq
      exact congrArg Sum.inr (Fin.ext (by omega))
  let ext (a:J→Bool) (x:ℕ×ℕ) := if h:x.1<n+1 ∧ x.2<n+1 then a (⟨x.1,h.1⟩,⟨x.2,h.2⟩) else false
  let F (a:J→Bool) := f (row (ext a) n)
  have rep (ω:Ω) : f (row (fun i=>C i ω) n)=F (fun a=>C (past a) ω) := by
    apply congrArg f
    apply PascalFiniteLaw.row_agrees
    intro i k hi _ hk
    simp only [ext,past,dif_pos (show i<n+1 ∧ k<n+1 by omega)]
  simp_rw [rep]
  have eq := PascalFiniteLaw.finite_coin_formula μ p hp hp' (fun t=>C (idx t)) (fun _=>hm _) (ind.precomp inj)
    (fun _=>bias _) (fun e=>F (fun a=>e (.inl a)) (e (.inr 0)) (e (.inr 1)))
  change (∫ ω,F (fun a=>C (past a) ω) (C (n+1,j+1) ω) (C (n+1,j+2) ω) ∂μ)=_ at eq
  rw [eq,PascalFiniteLaw.finite_coin_formula μ p hp hp' (fun a=>C (past a)) (fun _=>hm _) (ind.precomp ip)
    (fun _=>bias _) (fun a=>mix p (F a))]
  exact (PascalWindowBias.mixed_sum p (fun (a:J→Bool) (v:Fin 2→Bool)=>F a (v 0) (v 1))).trans
    (sum_congr rfl (fun a _=>congrArg (_*·) (two_coins p (F a))))

omit hp hp' hm ind bias

private def distance (a b:ℕ) : ℝ := Nat.dist a b
private def payoff (p:ℝ) (s:Fin 3→Bool) : ℝ :=
  if s 0≠s 2 then 2 else if s 0 && s 1 && s 2 then 8*p*(1-p) else 0

private def discrepancy (p:ℝ) (a b c:ℕ) :=
  mix p (fun u v=>distance (combine u a b) (combine v b c))

private theorem discrepancy_nonneg (p:ℝ) (hp:0≤p) (hq:p≤1) (a b c:ℕ) :
    0≤discrepancy p a b c := by
  unfold discrepancy mix distance
  have : 0≤1-p := sub_nonneg.mpr hq
  positivity

private theorem paid (p:ℝ) (hp:0≤p) (hq:p≤1) (s:Fin 3→Bool) (a b c:ℕ)
    (ha:a%4=residue (s 0)) (hb:b%4=residue (s 1)) (hc:c%4=residue (s 2)) :
    payoff p s≤discrepancy p a b c := by
  have hq' := sub_nonneg.mpr hq
  unfold payoff
  split_ifs with ne allbits
  · have gap (u v:Bool) : 2≤distance (combine u a b) (combine v b c) := by
      have h {w z:Bool} {x y:ℕ} (hw:x%4=residue w) (hz:y%4=residue z) (coin:Bool) :
          combine coin x y%4=residue (xor w z) := (PascalDiagonal.read_right _ _ _ _ _ hw).mpr (by simpa using hz)
      have first := h ha hb u
      have second := h hb hc v
      have natBound : 2≤Nat.dist (combine u a b) (combine v b c) := by
        generalize combine u a b=x at first ⊢
        generalize combine v b c=y at second ⊢
        generalize s 0=A at first ne
        generalize s 1=B at first second
        generalize s 2=D at second ne
        cases A <;> cases B <;> cases D <;> simp_all [residue,Nat.dist] <;> omega
      unfold distance; exact_mod_cast natBound
    have q0 := mul_le_mul_of_nonneg_left (gap false false) (sq_nonneg (1-p))
    have q1 := mul_le_mul_of_nonneg_left (add_le_add (gap true false) (gap false true)) (mul_nonneg hp hq')
    have q2 := mul_le_mul_of_nonneg_left (gap true true) (sq_nonneg p)
    unfold discrepancy mix
    linarith only [q0,q1,q2]
  · have ht : s 0=true ∧ s 1=true ∧ s 2=true := by simpa [and_assoc] using allbits
    simp only [ht.1,ht.2.1,ht.2.2,residue,if_true] at ha hb hc
    have widths : 8 ≤ Nat.dist (combine true a b) (combine false b c)+
        Nat.dist (combine false a b) (combine true b c) := by
      simp only [combine,if_true,Bool.false_eq_true,if_false,Nat.dist]
      omega
    have ds : 8 ≤ distance (combine true a b) (combine false b c)+
        distance (combine false a b) (combine true b c) := by unfold distance; exact_mod_cast widths
    have h := mul_le_mul_of_nonneg_left ds (mul_nonneg hp hq')
    unfold discrepancy mix
    linarith [show 0≤(1-p)^2*distance (combine false a b) (combine false b c) by unfold distance;positivity,
      show 0≤p^2*distance (combine true a b) (combine true b c) by unfold distance;positivity]
  · exact discrepancy_nonneg p hp hq _ _ _

private def bit (s:Fin 3→Bool) (i:ℕ) := if h:i<3 then s ⟨i,h⟩ else false
private theorem pay_sum (p:ℝ) :
    (∑ s:Fin 3→Bool,payoff p s)=8*(1+p*(1-p)) := by
  let e : (Fin 3→Bool) ≃ Bool×Bool×Bool := {
    toFun := fun s=>(s 0,s 1,s 2)
    invFun := fun v=>![v.1,v.2.1,v.2.2]
    left_inv := fun s=>funext fun i=>by fin_cases i <;> rfl
    right_inv := fun _=>rfl }
  rw [←Equiv.sum_comp e.symm]
  have app (v:Bool×Bool×Bool) : e.symm v=![v.1,v.2.1,v.2.2] := rfl
  simp [Fintype.sum_prod_type,Fintype.sum_bool,payoff,app]
  <;> ring

private theorem total_paid (p:ℝ) (hp:0≤p) (hq:p≤1) (a:ℕ→ℕ) :
    (∑ s:Fin 3→Bool,payoff p s*wordIndicator (range 3) (bit s) a)≤discrepancy p (a 0) (a 1) (a 2) := by
  classical
  let fits (s:Fin 3→Bool) := ∀ i:Fin 3,a i%4=residue (s i)
  have atom (s:Fin 3→Bool) : wordIndicator (range 3) (bit s) a=if fits s then 1 else 0 := by
    unfold wordIndicator
    congr 1
    apply propext
    exact ⟨fun h i=>by simpa [bit,i.isLt] using h i (mem_range.mpr i.isLt),
      fun h i hi=>by simpa [bit,mem_range.mp hi] using h ⟨i,mem_range.mp hi⟩⟩
  simp only [atom,mul_ite,mul_one,mul_zero]
  by_cases ex:∃ s,fits s
  · obtain ⟨s,hs⟩ := ex
    have unique (t:Fin 3→Bool) : fits t ↔ t=s := by
      refine ⟨fun ht=>funext fun i=>?_,fun e=>e ▸ hs⟩
      exact (show Function.Injective residue from fun a b h=>by cases a <;> cases b <;> simp_all [residue])
        ((ht i).symm.trans (hs i))
    simp only [unique,sum_ite_eq',mem_univ,if_true]
    exact paid p hp hq s _ _ _ (hs 0) (hs 1) (hs 2)
  · simpa only [if_neg (fun h=>ex ⟨_,h⟩),sum_const_zero] using
      (discrepancy_nonneg p hp hq (a 0) (a 1) (a 2))

private noncomputable def valAt (n j:ℕ) := ∫ ω,(entry (fun i=>C i ω) n j:ℝ) ∂μ
private noncomputable def varAt (n j:ℕ) := ∫ ω,distance (entry (fun i=>C i ω) n j) (entry (fun i=>C i ω) n (j+1)) ∂μ
private noncomputable def reward (n j:ℕ) := ∑ s:Fin 3→Bool,payoff p s*wordProb μ C (range 3) (bit s) n j

include hp hp' hm ind bias
private theorem variation_step (n j:ℕ) : reward μ p C n j≤varAt μ C (n+1) (j+1) := by
  let f (l:List ℕ) (u v:Bool) := distance (combine u (l.getD j 0) (l.getD (j+1) 0))
    (combine v (l.getD (j+1) 0) (l.getD (j+2) 0))
  have v : varAt μ C (n+1) (j+1) = ∫ ω,discrepancy p (entry (fun i=>C i ω) n j)
      (entry (fun i=>C i ω) n (j+1)) (entry (fun i=>C i ω) n (j+2)) ∂μ := by
    unfold varAt
    simp only [PascalDiagonal.step_everywhere]
    simpa only [discrepancy,f,entry] using
      average_pair μ p hp hp' C hm ind bias n j f
  rw [v]
  let atom (s:Fin 3→Bool) (l:List ℕ) := wordIndicator (range 3) (bit s) (fun i=>l.getD (j+i) 0)
  have it (s:Fin 3→Bool) := (PascalResidues.integrable_row μ C hm n (atom s)).const_mul (payoff p s)
  unfold reward
  simp only [wordProb,←integral_const_mul]
  change (∑ s, ∫ ω,payoff p s*atom s (row (fun i=>C i ω) n) ∂μ)≤_
  rw [←integral_finsetSum _ (fun s _=>it s)]
  apply integral_mono (integrable_finsetSum univ (fun s _=>it s))
    (PascalResidues.integrable_row μ C hm n (fun l=>discrepancy p (l.getD j 0) (l.getD (j+1) 0) (l.getD (j+2) 0)))
  intro ω
  simpa only [atom,entry,Nat.add_zero] using total_paid p hp hp' (fun i=>entry (fun h=>C h ω) n (j+i))

private theorem value_step (n j:ℕ) : valAt μ C (n+1) (j+1)=
    p*valAt μ C n j+p*valAt μ C n (j+1)+(1-p)*varAt μ C n j := by
  let f (l:List ℕ) (u _v:Bool) : ℝ := combine u (l.getD j 0) (l.getD (j+1) 0)
  have mixEq (l:List ℕ) : mix p (f l)=p*(l.getD j 0:ℝ)+p*(l.getD (j+1) 0:ℝ)+(1-p)*distance (l.getD j 0) (l.getD (j+1) 0) := by
    simp only [mix,f,combine,if_true,Bool.false_eq_true,if_false,distance,Nat.cast_add]
    ring
  have step := average_pair μ p hp hp' C hm ind bias n j f
  simp_rw [mixEq] at step
  let I := PascalResidues.integrable_row μ C hm n
  have i₁ := (I (fun l=>(l.getD j 0:ℝ))).const_mul p
  have i₂ := (I (fun l=>(l.getD (j+1) 0:ℝ))).const_mul p
  have i₃ := (I (fun l=>distance (l.getD j 0) (l.getD (j+1) 0))).const_mul (1-p)
  unfold valAt varAt
  simp only [PascalDiagonal.step_everywhere]
  rw [integral_add,integral_add] at step
  · simpa only [entry,f,integral_const_mul] using step
  all_goals first | exact i₁ | exact i₂ | exact i₃ | exact i₁.add i₂

private theorem triangle_step (N:ℕ) :
    2*p*block (valAt μ C) 0 0 N+(1-p)*block (varAt μ C) 0 0 N ≤ block (valAt μ C) 0 0 (N+1) := by
  let F := valAt μ C
  let D := varAt μ C
  have first (n:ℕ) : F n 0=1 := by simp only [F,valAt,entry,left_edge,Nat.cast_one,integral_const,probReal_univ,one_smul]
  have last (n:ℕ) : F n (n+1)=0 := by simp only [F,valAt,PascalDiagonal.past _ (Nat.lt_succ_self n),Nat.cast_zero,integral_zero]
  have rowStep (n:ℕ) : 2*p*(∑ j∈range (n+1),F n j)+(1-p)*(∑ j∈range (n+1),D n j) ≤ ∑ j∈range (n+2),F (n+1) j := by
    have shift := sum_range_succ' (F n) (n+1)
    rw [sum_range_succ,last,first,add_zero] at shift
    rw [sum_range_succ' (F (n+1)) (n+1),first]
    change _ ≤ (∑ j∈range (n+1),valAt μ C (n+1) (j+1))+1
    simp only [value_step μ p hp hp' C hm ind bias,sum_add_distrib,←mul_sum]
    change _ ≤ p*(∑ j∈range (n+1),F n j)+p*(∑ j∈range (n+1),F n (j+1))+(1-p)*(∑ j∈range (n+1),D n j)+1
    linarith only [congrArg (p*·) shift,hp']
  have allRows := sum_le_sum (s:=range N) (fun n _=>rowStep n)
  simp only [block,Nat.zero_add,←sum_add_distrib,mul_sum]
  rw [sum_range_succ']
  have non : 0≤∑ j∈range (0+1),F 0 j := by simp [first]
  simpa only [F,D,mul_sum,←sum_add_distrib] using allRows.trans (le_add_of_nonneg_right non)

private theorem triangle_variation (N:ℕ) :
    block (reward μ p C) 0 0 N ≤ block (varAt μ C) 0 0 (N+1) := by
  have bound := block_mono (variation_step μ p hp hp' C hm ind bias) N
  let D := varAt μ C
  have non (n j:ℕ) : 0≤D n j := integral_nonneg (fun _=>Nat.cast_nonneg _)
  apply bound.trans
  unfold block
  simp only [Nat.zero_add]
  calc
    _ ≤ ∑ n∈range N,∑ j∈range (n+1+1),D (n+1) j :=
      sum_le_sum (fun n _=>PascalAmplification.shifted_sum _ (non _) _ _ _ (le_refl _))
    _ ≤ _ := PascalAmplification.shifted_sum (fun n=>∑ j∈range (n+1),D n j)
      (fun n=>sum_nonneg (fun j _=>non n j)) _ _ _ (le_refl _)

omit hp hp' in
private theorem reward_limit (hpos:0<p) (hlt:p<1) :
    Tendsto (fun N=>block (reward μ p C) 0 0 N/area N) atTop (𝓝 (1+p*(1-p))) := by
  have each (s:Fin 3→Bool) (_:s∈univ) := (word_frequency μ p hpos hlt C hm ind bias (range 3) (bit s)).const_mul (payoff p s)
  have h := tendsto_finsetSum univ each
  simp only [card_range,←mul_div_assoc,mul_one,←sum_div,pay_sum] at h
  convert h using 1
  · funext N
    unfold reward
    rw [block_sum univ (fun s n j=>payoff p s*wordProb μ C (range 3) (bit s) n j)]
    simp only [block,mul_sum]
  · congr 1; ring
private def Lower (u:ℕ→ℝ) (x:ℝ) := ∀ b<x,∀ᶠ N in atTop,b<u N

omit hp hp' hm ind bias in
private theorem bootstrap (M R:ℕ→ℝ) (t q x v:ℝ) (ht:0≤t)
    (step:∀ n,t*M (n+1)+q*R n≤M (n+2))
    (lim:Tendsto (fun n=>R n/area n) atTop (𝓝 v)) (lo:Lower (fun n=>M n/area n) x) :
    Lower (fun n=>M n/area n) (t*x+q*v) := by
  intro b hb
  let e := (t*x+q*v-b)/(2*(t+1))
  have he : 0<e := div_pos (sub_pos.mpr hb) (by positivity)
  have margin : b<t*(x-e)+q*v := by
    have id : e*(2*(t+1))=t*x+q*v-b := by dsimp [e];field_simp
    nlinarith [mul_nonneg ht he.le]
  have low := (tendsto_add_atTop_nat 1).eventually (lo (x-e) (by linarith))
  have first := (tendsto_add_atTop_iff_nat 1).mpr (PascalAmplification.area_ratio 1)
  have approx := (first.const_mul (t*(x-e))).add
    ((lim.const_mul q).mul (PascalAmplification.area_ratio 2))
  simp only [mul_one] at approx
  have high := approx.eventually_const_lt margin
  obtain ⟨K,hK⟩ := eventually_atTop.mp (low.and high)
  filter_upwards [eventually_ge_atTop (K+3)] with N hN
  let n := N-2
  have h := hK n (by dsimp [n];omega)
  have h1 : 0<n := by dsimp [n];omega
  have den (s:ℕ) (hs:0<s) : 0<area s := by unfold area;positivity
  have low' : (x-e)*area (n+1) ≤ M (n+1) :=
    (le_div_iff₀ (den _ (by omega))).mp h.1.le
  rw [←show n+2=N by dsimp [n];omega]
  apply h.2.trans_le
  change t*(x-e)*(area (n+1)/area (n+2)) + (q*(R n/area n))*(area n/area (n+2)) ≤ _
  apply (le_div_iff₀ (den _ (by omega))).mpr
  calc
    _ = t*((x-e)*area (n+1))+q*R n := by
      field_simp [(den n h1).ne',(den (n+2) (by omega)).ne']
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left low' ht) (le_refl _)).trans (step n)

omit hp hp' ind bias in
private theorem mean_eq (N:ℕ) : (∫ ω,mean (fun i=>C i ω) N ∂μ) =
    block (valAt μ C) 0 0 N/area N := by
  have rowSum (l:List ℕ) : (l.sum:ℝ)=∑ j∈range l.length,(l.getD j 0:ℝ) := by
    have e : l.sum=∑ j:Fin l.length,l.get j := by
      conv_lhs => rw [←l.ofFn_get,List.sum_ofFn]
    rw [e,Nat.cast_sum,←Fin.sum_univ_eq_sum_range]
    exact sum_congr rfl (fun j _=>by rw [List.getD_eq_getElem _ _ j.isLt];rfl)
  simp only [mean,block,Nat.zero_add,area,integral_div,integral_finsetSum _ (fun n _=>
    PascalResidues.integrable_row μ C hm n (fun l=>(l.sum:ℝ)))]
  simp_rw [rowSum,row_length]
  simp only [valAt,entry,integral_finsetSum _ (fun j _=>PascalResidues.integrable_row μ C hm _ (fun l=>(l.getD j 0:ℝ)))]

omit hp hp' in
/-- At every bias 0 < p < 1/2, the expected arithmetic mean of the first N
rows eventually exceeds each real number below this bound. -/
theorem expected_mean_lower (hpos:0<p) (half:p<1/2) (b:ℝ)
    (hb:b<(1-p)*(1+p*(1-p))/(1-2*p)) :
    ∀ᶠ N in atTop,b<∫ ω,mean (fun i=>C i ω) N ∂μ := by
  have hp := hpos.le
  have hp' : p≤1 := by linarith
  let M := block (valAt μ C) 0 0
  let R := block (reward μ p C) 0 0
  let t := 2*p
  let q := 1-p
  let v := 1+p*(1-p)
  let L := q*v/(1-t)
  have ht : t<1 := by dsimp [t];linarith
  have hq : 0≤q := sub_nonneg.mpr hp'
  have fixed : L*(1-t)=q*v := by dsimp [L];field_simp [(sub_pos.mpr ht).ne']
  have step (n:ℕ) : t*M (n+1)+q*R n ≤ M (n+2) :=
    (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (triangle_variation μ p hp hp' C hm ind bias n) hq)).trans
      (triangle_step μ p hp hp' C hm ind bias (n+1))
  have lower (k:ℕ) : Lower (fun n=>M n/area n) (L*(1-t^k)) := by
    induction k with
    | zero =>
      simp only [pow_zero,sub_self,mul_zero]
      intro a ha
      refine .of_forall fun n=>ha.trans_le (div_nonneg ?_ (area_nonneg n))
      exact sum_nonneg (fun _ _=>sum_nonneg (fun _ _=>integral_nonneg (fun _=>Nat.cast_nonneg _)))
    | succ k ih =>
      have h := bootstrap M R t q _ v (by dsimp [t];positivity) step
        (reward_limit μ p C hm ind bias hpos (by linarith)) ih
      convert h using 1
      rw [pow_succ]
      linarith only [fixed]
  have asym := (tendsto_const_nhds (x:=(1:ℝ))).sub (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0≤t by dsimp [t];positivity) ht)
  have limit := asym.const_mul L
  simp only [sub_zero,mul_one] at limit
  obtain ⟨k,hk⟩ := (limit.eventually_const_lt (show b<L from hb)).exists
  filter_upwards [lower k b hk] with N hN
  rwa [mean_eq μ C hm]
end PascalFirstMoment

theorem OMA.solution : OMA.R_mo_479618_R2.H1 := by
  intro Ω _ μ _ p C hp hp' hm hi h T v
  have hd := PascalBlock.word_frequency μ p hp hp' C hm hi h T v
  unfold block area at hd
  simp only [Nat.zero_add] at hd
  change Tendsto (fun N : ℕ => (∑ n ∈ range N, ∫ ω, ∑ j ∈ range (n+1),
    PascalBlock.wordIndicator T v (fun d => entry (fun i => C i ω) n (j+d)) ∂μ) /
    ((N:ℝ)*(N+1)/2)) atTop (𝓝 (1/(2:ℝ)^T.card))
  have inte (n j : ℕ) : Integrable (fun ω => PascalBlock.wordIndicator T v
      (fun d => entry (fun i => C i ω) n (j+d))) μ :=
    integrable_row μ C hm n (fun l => PascalBlock.wordIndicator T v (fun d => l.getD (j+d) 0))
  simpa only [PascalBlock.wordProb, integral_finsetSum _ (fun j _ => inte _ j)] using hd
