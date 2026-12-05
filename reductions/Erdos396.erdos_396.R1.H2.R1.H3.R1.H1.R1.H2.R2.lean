import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Choose.Factorization

/-!
Credit: @pmaster. The aligned power family is from @sobrien032, PR #52168.
The one-prime digit-counting method is related to Ford and Konyagin, Section 2,
and to the affine sieve in PR #58043. This file proves the finite counting
estimate on the polynomial progression itself.

For each p between the window size L and the cutoff Q, split the parameter
into its residue a modulo p and blocks of p^m lifts above a. In a hitting
class the monomial permutes the m higher digits. More than h copies of p in
the shift cost at most p^(m-h) lifts. Fewer than h high digits cost exactly
the binomial tail appearing below. Sum these losses over the hitting classes
and blocks. H2 asks for more survivors of the p>Q tests than this total.

Finite residue lifts of a monomial on a simple residue class, for the power
progressions in Erdős problem 396.  The prime-unit cancellation below uses
Mathlib's lifting-the-exponent identity `emultiplicity_pow_sub_pow_of_prime`.
-/

namespace Erdos396PowerLift

theorem cancel_power {p A R x y m : ℕ} (hp : p.Prime)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (hy : ¬p ∣ y) (hxy : x ≡ y [MOD p]) :
    A * x ^ R ≡ A * y ^ R [MOD p ^ m] ↔ x ≡ y [MOD p ^ m] := by
  constructor
  · intro h
    have hc : x ^ R ≡ y ^ R [MOD p ^ m] :=
      Nat.ModEq.cancel_left_of_coprime ((hp.coprime_iff_not_dvd.mpr hA).pow_left m) h
    rw [Nat.modEq_iff_dvd] at hc ⊢
    push_cast at hc ⊢
    rw [pow_dvd_iff_le_emultiplicity] at hc ⊢
    have hy' : ¬(p : ℤ) ∣ (y : ℤ) := by exact_mod_cast hy
    have hR' : ¬(p : ℤ) ∣ (R : ℤ) := by exact_mod_cast hR
    rwa [emultiplicity_pow_sub_pow_of_prime (Nat.prime_iff_prime_int.mp hp)
      hxy.dvd hy' hR'] at hc
  · intro h
    exact (h.pow R).mul_left A



theorem liftDigits_bijective {p A R a m : ℕ} (hp : p.Prime)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) :
    Function.Bijective ((fun (p A R a m : ℕ) (hp : 0 < p) (z : Fin (p ^ m)) => (⟨(A*(a+p*z.val)^R/p)%p^m, Nat.mod_lt _ (pow_pos hp _)⟩ : Fin (p^m))) p A R a m hp.pos) := by
  apply Finite.injective_iff_bijective.mp
  intro i j hij
  let x (z : Fin (p ^ m)) := a + p * z.val
  let f (z : Fin (p ^ m)) := A * (x z) ^ R
  have hx (z : Fin (p ^ m)) : x z ≡ a [MOD p] := by simp [x, Nat.ModEq]
  have hf (z : Fin (p ^ m)) : f z ≡ A * a ^ R [MOD p] := ((hx z).pow R).mul_left A
  have split (z : Fin (p ^ m)) : (A * a ^ R) % p + p * (f z / p) = f z := by
    rw [← show f z % p = (A * a ^ R) % p from hf z]
    exact Nat.mod_add_div _ _
  have hq : f i / p ≡ f j / p [MOD p ^ m] := congrArg Fin.val hij
  have h := (hq.mul_left' p).add_left ((A * a ^ R) % p)
  rw [split i, split j, ← pow_succ'] at h
  have hj : ¬p ∣ x j := fun hd => ha (((hx j).dvd_iff (dvd_refl p)).mp hd)
  have hin := (cancel_power hp hA hR hj ((hx i).trans (hx j).symm)).mp h
  rw [pow_succ'] at hin
  apply Fin.ext
  exact (Nat.ModEq.mul_left_cancel' hp.ne_zero
    (Nat.ModEq.add_left_cancel' a hin)).eq_of_lt_of_lt i.isLt j.isLt

/-- Every block of higher digits occurs at exactly one input lift. -/
theorem existsUnique_liftDigits {p A R a m : ℕ} (hp : p.Prime)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) (k : Fin (p ^ m)) :
    ∃! z : Fin (p ^ m), (fun (p A R a m : ℕ) (hp : 0 < p) (z : Fin (p ^ m)) => (⟨(A*(a+p*z.val)^R/p)%p^m, Nat.mod_lt _ (pow_pos hp _)⟩ : Fin (p^m))) p A R a m hp.pos z = k := by
  obtain ⟨z, hz⟩ := (liftDigits_bijective hp hA hR ha).surjective k
  exact ⟨z, hz, fun y hy => (liftDigits_bijective hp hA hR ha).injective (hy.trans hz.symm)⟩

open Finset

/-- The permutation preserves the number of inputs in any prescribed set of digit words. -/
theorem card_preimage_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (s : Finset β) [DecidableEq β] :
    (univ.filter fun a => e a ∈ s).card = s.card := by
  apply card_bij (fun a _ => e a)
  · intro a ha
    exact (mem_filter.mp ha).2
  · intro a _ b _ h
    exact e.injective h
  · intro b hb
    exact ⟨e.symm b, by simpa using hb, e.apply_symm_apply b⟩



theorem card_high_pattern {p m : ℕ} (cut : Fin p) (S : Finset (Fin m)) :
    (univ.filter fun w : Fin m → Fin p => (fun {p m : ℕ} (cut : Fin p) (w : Fin m → Fin p) => Finset.univ.filter fun i => cut ≤ w i) cut w = S).card =
      (p - cut.val) ^ S.card * cut.val ^ (m - S.card) := by
  have hf : (univ.filter fun w : Fin m → Fin p => (fun {p m : ℕ} (cut : Fin p) (w : Fin m → Fin p) => Finset.univ.filter fun i => cut ≤ w i) cut w = S) =
      Fintype.piFinset (fun i => if i ∈ S then Ici cut else Iio cut) := by
    ext w
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h i
      by_cases hi : i ∈ S
      · have hmem := Finset.ext_iff.mp h i
        simpa [hi] using (hmem.mpr hi)
      · have hn := (Finset.ext_iff.mp h i).not.mpr hi
        simpa [hi] using hn
    · intro h
      ext i
      by_cases hi : i ∈ S <;> simpa [hi] using h i
  rw [hf, Fintype.card_piFinset]
  simp_rw [apply_ite Finset.card, Fin.card_Ici, Fin.card_Iio]
  rw [Finset.prod_ite]
  have hs : (univ.filter fun i => i ∉ S).card = m - S.card := by
    rw [← sdiff_eq_filter, card_sdiff_of_subset (subset_univ _)]
    simp
  simp [hs]

theorem card_exact_high {p m : ℕ} (cut : Fin p) (j : ℕ) :
    (univ.filter fun w : Fin m → Fin p => ((fun {p m : ℕ} (cut : Fin p) (w : Fin m → Fin p) => Finset.univ.filter fun i => cut ≤ w i) cut w).card = j).card =
      m.choose j * (p - cut.val) ^ j * cut.val ^ (m - j) := by
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m → Fin p))
    ((univ : Finset (Fin m)).powersetCard j) ((fun {p m : ℕ} (cut : Fin p) (w : Fin m → Fin p) => Finset.univ.filter fun i => cut ≤ w i) cut)
  simp only [mem_powersetCard, subset_univ, true_and] at h
  rw [← h]
  calc
    _ = ∑ _S ∈ (univ : Finset (Fin m)).powersetCard j,
        (p - cut.val) ^ j * cut.val ^ (m - j) := by
          apply sum_congr rfl
          intro S hS
          rw [card_high_pattern, (mem_powersetCard.mp hS).2]
    _ = _ := by simp [mul_assoc]

theorem card_few_high {p m : ℕ} (cut : Fin p) (h : ℕ) :
    (univ.filter fun w : Fin m → Fin p => ((fun {p m : ℕ} (cut : Fin p) (w : Fin m → Fin p) => Finset.univ.filter fun i => cut ≤ w i) cut w).card < h).card =
      ∑ j ∈ range h, m.choose j * (p - cut.val) ^ j * cut.val ^ (m - j) := by
  have e := sum_card_fiberwise_eq_card_filter (univ : Finset (Fin m → Fin p))
    (range h) (fun w => ((fun {p m : ℕ} (cut : Fin p) (w : Fin m → Fin p) => Finset.univ.filter fun i => cut ≤ w i) cut w).card)
  simp only [mem_range] at e
  rw [← e]
  exact sum_congr rfl fun j _ => card_exact_high cut j





theorem wordEquiv_digit {p A R a m : ℕ} (hp : p.Prime)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) (z : Fin (p ^ m)) (i : Fin m) :
    (((fun {p A R a m : ℕ} (hp : p.Prime) (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) => ((Equiv.ofBijective _ (liftDigits_bijective (m:=m) hp hA hR ha)).trans finFunctionFinEquiv.symm)) hp hA hR ha z i : Fin p) : ℕ) =
      (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z / p ^ (i.val + 1) % p := by
  let X := (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z
  change (X / p % p ^ m) / p ^ i.val % p = X / p ^ (i.val + 1) % p
  have hd : p ^ i.val * p ∣ p ^ m := by
    rw [← pow_succ]
    exact pow_dvd_pow p i.isLt
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ hd,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, ← pow_succ']



theorem card_few_lift_high {p A R a m : ℕ} (hp : p.Prime)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) (cut : Fin p) (h : ℕ) :
    (univ.filter fun z : Fin (p^m) => ((fun {p m : ℕ} (A R a cut : ℕ) (z : Fin (p ^ m)) => Finset.univ.filter fun i : Fin m => cut ≤ (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z / p^(i.val+1) % p) A R a cut.val z).card < h).card =
      ∑ j ∈ range h, m.choose j * (p-cut.val)^j * cut.val^(m-j) := by
  let e := (fun {p A R a m : ℕ} (hp : p.Prime) (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) => ((Equiv.ofBijective _ (liftDigits_bijective (m:=m) hp hA hR ha)).trans finFunctionFinEquiv.symm)) (m := m) hp hA hR ha
  have he (z : Fin (p ^ m)) : (fun {p m : ℕ} (cut : Fin p) (w : Fin m → Fin p) => Finset.univ.filter fun i => cut ≤ w i) cut (e z) = (fun {p m : ℕ} (A R a cut : ℕ) (z : Fin (p ^ m)) => Finset.univ.filter fun i : Fin m => cut ≤ (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z / p^(i.val+1) % p) A R a cut.val z := by
    ext i
    simp only [mem_filter, mem_univ, true_and, Fin.le_def]
    exact Iff.of_eq (congrArg (fun n : ℕ => cut.val ≤ n) (wordEquiv_digit hp hA hR ha z i))
  have hcard := card_preimage_equiv e
    (univ.filter fun w : Fin m → Fin p => ((fun {p m : ℕ} (cut : Fin p) (w : Fin m → Fin p) => Finset.univ.filter fun i => cut ≤ w i) cut w).card < h)
  simpa only [mem_filter, mem_univ, true_and, he, card_few_high] using hcard

theorem card_multiple_words {p m h : ℕ} (hp : 0 < p) (hm : h ≤ m) :
    (univ.filter fun z : Fin (p ^ m) => p ^ h ∣ z.val).card ≤ p ^ (m-h) := by
  rw [← card_range (p ^ (m-h))]
  apply card_le_card_of_injOn (fun z : Fin (p^m) => z.val / p^h)
  · intro z _
    apply mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul (pow_pos hp _)).2
    simpa [← pow_add, Nat.sub_add_cancel hm] using z.isLt
  · intro z hz w hw eq
    have hz' := (mem_filter.mp hz).2
    have hw' := (mem_filter.mp hw).2
    apply Fin.ext
    calc
      z.val = (z.val / p^h) * p^h := (Nat.div_mul_cancel hz').symm
      _ = (w.val / p^h) * p^h := congrArg (· * p^h) eq
      _ = w.val := Nat.div_mul_cancel hw'

theorem card_large_valuation {p A R a m h d : ℕ} (hp : p.Prime)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) (hm : h ≤ m)
    (hd : A * a^R % p = d) :
    (univ.filter fun z : Fin (p ^ m) => h < padicValNat p ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z - d)).card
 ≤ p ^ (m-h) := by
  let e := Equiv.ofBijective _ (liftDigits_bijective (m := m) hp hA hR ha)
  let S := univ.filter fun w : Fin (p^m) => p^h ∣ w.val
  apply le_trans _ (card_multiple_words hp.pos hm)
  change _ ≤ S.card
  rw [← card_preimage_equiv e S]
  apply card_le_card
  intro z hz
  have hv := (mem_filter.mp hz).2
  let X := (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z
  have hres : X % p = d := by
    have eq : a + p*z.val ≡ a [MOD p] := by simp [Nat.ModEq]
    exact Eq.trans ((eq.pow R).mul_left A : X % p = (A * a^R) % p) hd
  have hs : X - d = p * (X / p) := by
    have := Nat.mod_add_div X p
    omega
  have powdiv : p ^ (h+1) ∣ X-d :=
    (padicValNat_dvd_iff_of_ne_one hp.ne_one (h+1) (X-d)).2 (Or.inr hv)
  rw [hs, pow_succ'] at powdiv
  have divq : p^h ∣ X/p := Nat.dvd_of_mul_dvd_mul_left hp.pos powdiv
  apply mem_filter.mpr
  refine ⟨mem_univ _, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
  exact (Nat.dvd_mod_iff (pow_dvd_pow p hm)).2 divq

/-- An explicit exception bound for powers in one hitting residue class.
Here m is the number of digits above the fixed units digit. -/
theorem exception_bound {p A R a m h d : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) (hm : h ≤ m)
    (hd : A * a^R % p = d) :
    (univ.filter fun z : Fin (p ^ m) =>
      h < padicValNat p ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z - d) ∨
      ((fun {p m : ℕ} (A R a cut : ℕ) (z : Fin (p ^ m)) => Finset.univ.filter fun i : Fin m => cut ≤ (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z / p^(i.val+1) % p) A R a ((p+1)/2) z).card < h).card ≤ 
      p^(m-h) + ∑ j ∈ range h, m.choose j * ((p-1)/2)^j * ((p+1)/2)^(m-j) := by
  let cut : Fin p := ⟨(p+1)/2, by have := hp.one_lt; omega⟩
  have hi : p - cut.val = (p-1)/2 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two hodd
    dsimp [cut]
    omega
  have hcount := card_few_lift_high (m := m) hp hA hR ha cut h
  rw [hi] at hcount
  have hv := card_large_valuation hp hA hR ha hm hd
  rw [Finset.filter_or]
  exact (card_union_le _ _).trans (Nat.add_le_add hv hcount.le)

/-- Each upper-half digit in the next m positions supplies a different carry. -/
theorem high_digits_le_central {p : ℕ} (hp : p.Prime) (n m : ℕ) :
    (univ.filter fun i : Fin m => (p+1)/2 ≤ n / p^(i.val+1) % p).card
 ≤ n.centralBinom.factorization p := by
  let b := max (m+3) (Nat.log p (n+n)+1)
  have hb : Nat.log p (n+n) < b := lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right _ _)
  rw [Nat.centralBinom, two_mul, Nat.factorization_choose' hp hb]
  apply card_le_card_of_injOn (fun i : Fin m => i.val+2)
  · intro i hi
    have hi' := (mem_filter.mp hi).2
    change i.val+2 ∈ (Ico 1 b).filter _
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, ?_⟩, ?_⟩
    · have hmb : m+3 ≤ b := le_max_left _ _
      have := i.isLt
      omega
    · let q := p^(i.val+1)
      have hd : p ≤ 2 * (n / q % p) := by
        dsimp [q]
        omega
      have hlow := Nat.div_mul_le_self (n % (q*p)) q
      rw [Nat.mod_mul_right_div_self] at hlow
      change p^((i.val+1)+1) ≤ n % p^((i.val+1)+1) + n % p^((i.val+1)+1)
      rw [pow_succ]
      change q*p ≤ n%(q*p) + n%(q*p)
      calc
        q*p ≤ q*(2*(n/q%p)) := Nat.mul_le_mul_left _ hd
        _ = 2*((n/q%p)*q) := by ring
        _ ≤ 2*(n%(q*p)) := Nat.mul_le_mul_left 2 hlow
        _ = _ := two_mul _
  · intro i _ j _ eq
    apply Fin.ext
    exact Nat.add_right_cancel eq

theorem kummer_exception_bound {p A R a m h d : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) (hm : h ≤ m)
    (hd : A * a^R % p = d) :
    (univ.filter fun z : Fin (p^m) =>
      ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z).centralBinom.factorization p <
        padicValNat p ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z - d)).card ≤ 
      p^(m-h) + ∑ j ∈ range h, m.choose j * ((p-1)/2)^j * ((p+1)/2)^(m-j) := by
  apply le_trans _ (exception_bound hp hodd hA hR ha hm hd)
  apply card_le_card
  intro z hz
  have hv := (mem_filter.mp hz).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  have hg : ((fun {p m : ℕ} (A R a cut : ℕ) (z : Fin (p ^ m)) => Finset.univ.filter fun i : Fin m => cut ≤ (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z / p^(i.val+1) % p) A R a ((p+1)/2) z).card ≤ 
      ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z).centralBinom.factorization p := high_digits_le_central hp _ _
  omega

theorem shifted_kummer_exception_bound {p A R a m h d s : ℕ} (hp : p.Prime) (hodd : p ≠ 2)
    (hA : ¬p ∣ A) (hR : ¬p ∣ R) (ha : ¬p ∣ a) (hm : h ≤ m)
    (hd : A * a^R % p = d) (hs : s ≤ d) :
    (univ.filter fun z : Fin (p^m) =>
      ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z - s).centralBinom.factorization p <
        padicValNat p ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z - d)).card ≤ 
      p^(m-h) + ∑ j ∈ range h, m.choose j * ((p-1)/2)^j * ((p+1)/2)^(m-j) := by
  apply le_trans _ (exception_bound hp hodd hA hR ha hm hd)
  apply card_le_card
  intro z hz
  have hv := (mem_filter.mp hz).2
  apply mem_filter.mpr
  refine ⟨mem_univ _, ?_⟩
  let X := (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z
  have hx : X%p=d := by
    have eq : a + p*z.val ≡ a [MOD p] := by simp [Nat.ModEq]
    exact Eq.trans ((eq.pow R).mul_left A : X % p = (A * a^R) % p) hd
  have hdiv : (X-s)/p = X/p := by
    have hxsplit := Nat.mod_add_div X p
    have xd : X-s = (d-s) + p*(X/p) := by omega
    have dp : d < p := hx ▸ Nat.mod_lt X hp.pos
    rw [xd, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by omega : d-s < p), zero_add]
  have hsdiv (i : Fin m) : (X-s) / p^(i.val+1) = X / p^(i.val+1) := by
    rw [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv]
  have hg := high_digits_le_central hp (X-s) m
  simp only [hsdiv] at hg
  change ((fun {p m : ℕ} (A R a cut : ℕ) (z : Fin (p ^ m)) => Finset.univ.filter fun i : Fin m => cut ≤ (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R a z / p^(i.val+1) % p) A R a ((p+1)/2) z).card ≤ (X-s).centralBinom.factorization p at hg
  change (X-s).centralBinom.factorization p < padicValNat p (X-d) at hv
  change h < padicValNat p (X-d) ∨ _
  omega


end Erdos396PowerLift

namespace Erdos396PowerLift
open Finset







theorem block_count {A R p m h a b L : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hR : 0<R) (hRA : R ∣ A) (ha : a ∈ (fun (p A R L : ℕ) => (Finset.range p).filter fun a => A*a^R%p ∈ Finset.Icc 1 L) p A R L) (hm : h ≤ m) :
    ((fun (A R p m a b : ℕ) => let base := (fun (p m a b : ℕ) => a+p*(p^m*b)) p m a b; let d := A*a^R%p; (Finset.univ.filter fun z : Fin (p^m) => ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R base z-d).centralBinom.factorization p < padicValNat p ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R base z-d)).image fun z => base+p*z.val) A R p m a b).card ≤ (fun (p m h : ℕ) => p^(m-h) + ∑ j ∈ Finset.range h, m.choose j * ((p-1)/2)^j * ((p+1)/2)^(m-j)) p m h := by
  have hpos := (mem_Icc.mp (mem_filter.mp ha).2).1
  have habs : ¬p ∣ A*a^R := fun ht => by
    rw [Nat.mod_eq_zero_of_dvd ht] at hpos
    omega
  have hA : ¬p ∣ A := fun ht => habs (ht.trans (dvd_mul_right _ _))
  have hpow : ¬p ∣ R := fun ht => hA (ht.trans hRA)
  have hna : ¬p ∣ a := fun ht =>
    habs ((ht.trans (dvd_pow_self a hR.ne')).trans (dvd_mul_left _ _))
  have eq : (fun (p m a b : ℕ) => a+p*(p^m*b)) p m a b ≡ a [MOD p] := by simp [Nat.ModEq]
  have hbase : ¬p ∣ (fun (p m a b : ℕ) => a+p*(p^m*b)) p m a b := fun ht => hna ((eq.dvd_iff (dvd_refl p)).mp ht)
  exact card_image_le.trans (shifted_kummer_exception_bound hp h2 hA hpow hbase hm
    ((eq.pow R).mul_left A : A*((fun (p m a b : ℕ) => a+p*(p^m*b)) p m a b)^R%p=A*a^R%p) (le_refl _))



theorem mem_localBad {A R L Q T t : ℕ} :
    t ∈ (fun (A R L Q T : ℕ) => @Finset.filter ℕ (fun t : ℕ => ∃ p ∈ (fun (L Q : ℕ) => (Finset.Ioc L Q).filter Nat.Prime) L Q, ∃ d ∈ Finset.Icc 1 L, d ≤ A*t^R ∧ (A*t^R-d).centralBinom.factorization p < padicValNat p (A*t^R-d)) (fun _ => Classical.propDecidable _) (Finset.range T)) A R L Q T ↔ t ∈ range T ∧
    ∃ p ∈ (fun (L Q : ℕ) => (Finset.Ioc L Q).filter Nat.Prime) L Q, ∃ d ∈ Icc 1 L, d ≤ A*t^R ∧
    (A*t^R-d).centralBinom.factorization p < padicValNat p (A*t^R-d) := by
  classical
  simp only [Finset.mem_filter]

theorem localBad_count {A R L Q T : ℕ} (m h : ℕ → ℕ) (hL : 2 ≤ L)
    (hR : 0<R) (hRA : R ∣ A) (hm : ∀ p ∈ (fun (L Q : ℕ) => (Finset.Ioc L Q).filter Nat.Prime) L Q, h p ≤ m p) :
    ((fun (A R L Q T : ℕ) => @Finset.filter ℕ (fun t : ℕ => ∃ p ∈ (fun (L Q : ℕ) => (Finset.Ioc L Q).filter Nat.Prime) L Q, ∃ d ∈ Finset.Icc 1 L, d ≤ A*t^R ∧ (A*t^R-d).centralBinom.factorization p < padicValNat p (A*t^R-d)) (fun _ => Classical.propDecidable _) (Finset.range T)) A R L Q T).card ≤ (fun (A R L Q T : ℕ) (m h : ℕ → ℕ) => ∑ p ∈ (fun (L Q : ℕ) => (Finset.Ioc L Q).filter Nat.Prime) L Q, ∑ _a ∈ (fun (p A R L : ℕ) => (Finset.range p).filter fun a => A*a^R%p ∈ Finset.Icc 1 L) p A R L, ∑ _b ∈ (fun (T p m : ℕ) => Finset.range (T/p/p^m+1)) T p (m p), (fun (p m h : ℕ) => p^(m-h) + ∑ j ∈ Finset.range h, m.choose j * ((p-1)/2)^j * ((p+1)/2)^(m-j)) p (m p) (h p)) A R L Q T m h := by
  classical
  let U := ((fun (L Q : ℕ) => (Finset.Ioc L Q).filter Nat.Prime) L Q).biUnion fun p => ((fun (p A R L : ℕ) => (Finset.range p).filter fun a => A*a^R%p ∈ Finset.Icc 1 L) p A R L).biUnion fun a =>
    ((fun (T p m : ℕ) => Finset.range (T/p/p^m+1)) T p (m p)).biUnion fun b => (fun (A R p m a b : ℕ) => let base := (fun (p m a b : ℕ) => a+p*(p^m*b)) p m a b; let d := A*a^R%p; (Finset.univ.filter fun z : Fin (p^m) => ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R base z-d).centralBinom.factorization p < padicValNat p ((fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R base z-d)).image fun z => base+p*z.val) A R p (m p) a b
  have hsub : (fun (A R L Q T : ℕ) => @Finset.filter ℕ (fun t : ℕ => ∃ p ∈ (fun (L Q : ℕ) => (Finset.Ioc L Q).filter Nat.Prime) L Q, ∃ d ∈ Finset.Icc 1 L, d ≤ A*t^R ∧ (A*t^R-d).centralBinom.factorization p < padicValNat p (A*t^R-d)) (fun _ => Classical.propDecidable _) (Finset.range T)) A R L Q T ⊆ U := by
    intro t ht
    obtain ⟨htT,p,hp,d,hd,hdX,hv⟩ := mem_localBad.mp ht
    have hp' := (mem_filter.mp hp).2
    have hLp := (mem_Ioc.mp (mem_filter.mp hp).1).1
    have hdp : d<p := lt_of_le_of_lt (mem_Icc.mp hd).2 hLp
    have hvpos : 1 ≤ padicValNat p (A*t^R-d) := lt_of_le_of_lt (Nat.zero_le _) hv
    have div : p ∣ A*t^R-d := dvd_of_one_le_padicValNat hvpos
    have residue : A*t^R%p=d := by
      have hh := ((Nat.modEq_iff_dvd' hdX).2 div).symm
      exact Eq.trans hh (Nat.mod_eq_of_lt hdp)
    let a := t%p
    let b := t/p/p^(m p)
    let z : Fin (p^(m p)) := ⟨t/p%p^(m p),Nat.mod_lt _ (pow_pos hp'.pos _)⟩
    have hat : t ≡ a [MOD p] := by simp [a, Nat.ModEq]
    have hit : A*a^R%p=d := Eq.trans ((hat.symm.pow R).mul_left A) residue
    have ha : a ∈ (fun (p A R L : ℕ) => (Finset.range p).filter fun a => A*a^R%p ∈ Finset.Icc 1 L) p A R L := mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp'.pos), hit ▸ hd⟩
    have hb : b ∈ (fun (T p m : ℕ) => Finset.range (T/p/p^m+1)) T p (m p) := by
      apply mem_range.mpr
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (mem_range.mp htT).le))
    have he : (fun (p m a b : ℕ) => a+p*(p^m*b)) p (m p) a b + p*z.val = t := calc
      _ = a+p*(z.val+p^(m p)*b) := by dsimp []; ring
      _ = t := by
        change t%p+p*(t/p%p^(m p)+p^(m p)*(t/p/p^(m p)))=t
        rw [Nat.mod_add_div, Nat.mod_add_div]
    have hout : (fun {p m : ℕ} (A R a : ℕ) (z : Fin (p ^ m)) => A*(a+p*z.val)^R) A R ((fun (p m a b : ℕ) => a+p*(p^m*b)) p (m p) a b) z = A*t^R := by simp [he]
    exact mem_biUnion.mpr ⟨p,hp,mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨b,hb,
      mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,by simpa only [hout, hit] using hv⟩,he⟩⟩⟩⟩
  apply (card_le_card hsub).trans
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro p hp
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro a ha
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro b _
  have hLp := (mem_Ioc.mp (mem_filter.mp hp).1).1
  exact block_count (mem_filter.mp hp).2 (by omega) hR hRA ha (hm p hp)

end Erdos396PowerLift

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R2
open Finset Erdos396PowerLift

/-- Explicit (fun (A R L Q T : ℕ) (m h : ℕ → ℕ) => ∑ p ∈ (fun (L Q : ℕ) => (Finset.Ioc L Q).filter Nat.Prime) L Q, ∑ _a ∈ (fun (p A R L : ℕ) => (Finset.range p).filter fun a => A*a^R%p ∈ Finset.Icc 1 L) p A R L, ∑ _b ∈ (fun (T p m : ℕ) => Finset.range (T/p/p^m+1)) T p (m p), (fun (p m h : ℕ) => p^(m-h) + ∑ j ∈ Finset.range h, m.choose j * ((p-1)/2)^j * ((p+1)/2)^(m-j)) p (m p) (h p)) from all primes between the window size and the chosen cutoff. -/
def H1 : Prop := ∀ A R L Q T : ℕ, ∀ m h : ℕ → ℕ,
  let P := (Ioc L Q).filter Nat.Prime
  let C := fun p : ℕ => (range p).filter fun a => A*a^R%p ∈ Icc 1 L
  let E := fun p : ℕ => p^(m p-h p) + ∑ j ∈ range (h p),
    (m p).choose j * ((p-1)/2)^j * ((p+1)/2)^(m p-j)
  let loss := ∑ p ∈ P, ∑ _a ∈ C p, ∑ _b ∈ range (T/p/p^(m p)+1), E p
  let bad := @Finset.filter ℕ (fun t : ℕ => ∃ p ∈ P, ∃ d ∈ Icc 1 L,
    d ≤ A*t^R ∧ (A*t^R-d).centralBinom.factorization p < padicValNat p (A*t^R-d))
    (fun _ => Classical.propDecidable _) (range T)
  2 ≤ L → 0<R → R ∣ A → (∀ p ∈ P, h p ≤ m p) → bad.card ≤ loss


theorem small_prime_bound : H1 := fun _ _ _ _ _ m h => localBad_count m h

/-- The residual asks for sufficiently many parameters passing the tests solely
at primes above a cutoff that grows at least as a fixed power of T. -/
def H2 : Prop := ∀ k : ℕ, 17 ≤ k →
  (∃ n : ℕ, n.descFactorial (k+1) ∣ n.centralBinom) →
  let L := k+2
  ∃ A R v : ℕ, 0<R ∧ R ∣ A ∧ 0<v ∧
    (∀ t : ℕ, 0<t → L+1 ≤ A*t^R ∧ L.factorial^2 ∣ A*t^R ∧
      ∀ d ∈ Icc 1 L, ∃ r y : ℕ, 0<r ∧ 2 ≤ y ∧ r ∣ A*t^R ∧
        6*r.totient ≤ r ∧ A*t^R=d*y^r) ∧
    ∀ B : ℕ, ∃ Q T : ℕ, B ≤ T ∧ L ≤ Q ∧ T ≤ Q^v ∧
    ∃ m h : ℕ → ℕ, ∃ G : Finset ℕ,
  let P := (Ioc L Q).filter Nat.Prime
  let C := fun p : ℕ => (range p).filter fun a => A*a^R%p ∈ Icc 1 L
  let E := fun p : ℕ => p^(m p-h p) + ∑ j ∈ range (h p),
    (m p).choose j * ((p-1)/2)^j * ((p+1)/2)^(m p-j)
  let loss := ∑ p ∈ P, ∑ _a ∈ C p, ∑ _b ∈ range (T/p/p^(m p)+1), E p
  G ⊆ range T ∧ (∀ t ∈ G, 0<t) ∧ (∀ p ∈ P, h p ≤ m p) ∧ loss < G.card ∧
  ∀ t ∈ G, ∀ d ∈ Icc 1 L, ∀ p : ℕ, p.Prime → Q<p →
    padicValNat p (A*t^R-d) ≤ (A*t^R-d).centralBinom.factorization p


theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1.H2 := by
  classical
  intro small tail k hk prior
  let L := k+2
  obtain ⟨A,R,v,hR,hRA,_,pattern,large⟩ := tail k hk prior
  obtain ⟨Q,T,_,_,_,m,h,G,hG,hpos,hm,hsize,hgt⟩ := large 1
  have hcount := small A R L Q T m h (by dsimp [L]; omega) hR hRA hm
  obtain ⟨t,ht,htgood⟩ := exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hcount hsize)
  let X := A*t^R
  obtain ⟨hX,hfac,_⟩ := pattern t (hpos t ht)
  change L+1 ≤ X at hX
  change L.factorial^2 ∣ X at hfac
  let a := X-(L+1)
  have he : a + (k+2) + 1 = X := by dsimp [a, L] at *; omega
  refine ⟨a, he ▸ hfac, ?_⟩
  intro j hj htop p hp hLp
  let d := L+1-j
  have hd : d ∈ Icc 1 L := by
    apply mem_Icc.mpr; dsimp [d, L]; omega
  have hdX : d ≤ X := (mem_Icc.mp hd).2.trans (by omega)
  have hxj : a+j=X-d := by dsimp [a, d, L] at *; omega
  have hval : padicValNat p (X-d) ≤ (X-d).centralBinom.factorization p := by
    by_cases hQp : Q<p
    · exact hgt t ht d hd p hp hQp
    · by_contra! hbad
      exact htgood (mem_localBad.mpr ⟨hG ht,p,
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨hLp,by omega⟩, hp⟩, d,hd,hdX,hbad⟩)
  have kum := Nat.factorization_choose' (n := a+j) (k := a+j) (b := Nat.log p (2*(a+j))+1)
    hp (by rw [← two_mul]; omega)
  rw [Nat.factorization_def _ hp]
  rw [← hxj] at hval
  unfold Nat.centralBinom at hval
  rw [two_mul, kum] at hval
  simpa only [two_mul] using hval

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H3_R1_H1_R1_H2_R2
