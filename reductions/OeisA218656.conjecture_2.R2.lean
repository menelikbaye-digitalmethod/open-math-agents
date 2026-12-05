import FormalConjectures.OEIS.«218656»
import Mathlib

/-!
Write S = 2n+1 and Q(x) = x² + (S−x)². Let Y be the least integer
with S² ≤ Y³ and Z its integer square root. The reference count J counts
the interval surviving trial division by primes through Z.

A first sieve estimate asks that more than J/3 survive through Y. A distinct
bilinear estimate allows at most J/3 ordered prime pairs p ≤ q past Y with
S² < 2pq < 2S² and 2pq−S² a square. Any composite among the survivors has
precisely two prime factors, including multiplicities. Its prime pair and
the identity 2Q(x) = S²+(S−2x)² determine x. The estimates force a prime.

The computed range ends at 38 because the first estimate fails there.
-/
namespace OMA.R_OeisA218656_conjecture_2_R2

/-- Lower-bound survivors of the cube-root sieve relative to the shallower sieve. -/
def H1 : Prop := ∀ n > 38,
  let S := 2*n+1
  let Y := Nat.nthRoot 3 (S^2-1) + 1
  let Q (x : ℕ) := x^2+(S-x)^2
  let J := ((Finset.Icc 1 n).filter (fun x => (Q x).Coprime Y.sqrt.factorial)).card
  J < 3 * ((Finset.Icc 1 n).filter (fun x => (Q x).Coprime Y.factorial)).card

/-- Upper-bound ordered prime pairs admitting a square discriminant. -/
def H2 : Prop := ∀ n > 38,
  let S := 2*n+1
  let Y := Nat.nthRoot 3 (S^2-1) + 1
  let Q (x : ℕ) := x^2+(S-x)^2
  let J := ((Finset.Icc 1 n).filter (fun x => (Q x).Coprime Y.sqrt.factorial)).card
  let P := ((Finset.Icc (Y+1) S) ×ˢ (Finset.Icc (Y+1) (S^2/(Y+1)))).filter
    (fun t : ℕ × ℕ => t.1 ≤ t.2 ∧ t.1.Prime ∧ t.2.Prime ∧ S^2 < 2*t.1*t.2 ∧
      t.1*t.2 < S^2 ∧ (2*t.1*t.2-S^2).sqrt^2 = 2*t.1*t.2-S^2)
  3 * P.card ≤ J

lemma rough_composite_below_cube (Q Y : ℕ) (hQ : 1 < Q) (hb : Q ≤ Y^3)
    (hs : ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ Q) (hcomp : ¬ Q.Prime) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Y < p ∧ p ≤ q ∧ Y < q ∧ Q = p*q := by
  let p := Q.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ Q := Nat.minFac_dvd Q
  obtain ⟨q, hq⟩ := hd
  have hq1 : q ≠ 1 := by intro h; rw [h, mul_one] at hq; exact hcomp (hq ▸ hp)
  have hq0 : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; omega
  have hqd : q ∣ Q := hq ▸ dvd_mul_left _ _
  have hYp : Y < p := by by_contra! h; exact hs p hp h (Nat.minFac_dvd Q)
  have hYq : Y < q.minFac := by
    by_contra! h
    exact hs _ (Nat.minFac_prime hq1) h ((Nat.minFac_dvd q).trans hqd)
  have hqprime : q.Prime := by
    by_contra h'
    have hqsize := Nat.minFac_sq_le_self (Nat.pos_of_ne_zero hq0) h'
    have hlarge : (Y+1)^3 ≤ Q := by
      rw [hq]
      calc
        (Y+1)^3 = (Y+1) * (Y+1)^2 := by ring
        _ ≤ p * q := Nat.mul_le_mul hYp ((Nat.pow_le_pow_left hYq 2).trans hqsize)
    nlinarith
  exact ⟨p,q,hp,hqprime,hYp,Nat.minFac_le_of_dvd hqprime.two_le hqd, by rwa [hqprime.minFac_eq] at hYq, hq⟩

lemma rough_square_sum_composite (n x Y : ℕ) (hx : x ∈ Finset.Icc 1 n)
    (hcube : (2*n+1)^2 ≤ Y^3)
    (hs : ∀ p : ℕ, p.Prime → p ≤ Y → ¬p ∣ x^2+(2*n+1-x)^2)
    (hcomp : ¬ Nat.Prime (x^2+(2*n+1-x)^2)) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ Y < p ∧ p ≤ q ∧ Y < q ∧ x^2+(2*n+1-x)^2=p*q := by
  obtain ⟨hx1,hxn⟩ := Finset.mem_Icc.mp hx
  have hsum : x+(2*n+1-x)=2*n+1 := by omega
  have hpos : 1 ≤ 2*n+1-x := by omega
  apply rough_composite_below_cube _ _ _ _ hs hcomp
  · nlinarith [Nat.mul_le_mul hx1 hx1, Nat.mul_le_mul hpos hpos]
  · refine le_trans ?_ hcube
    conv_rhs => rw [← hsum]
    nlinarith

lemma no_small_prime_of_coprime_factorial {Q Y : ℕ} (h : Q.Coprime Y.factorial) :
    ∀ p : ℕ, p.Prime → p ≤ Y → ¬ p ∣ Q := by
  intro p hp hYp hpQ
  exact hp.ne_one (Nat.eq_one_of_dvd_coprimes h hpQ (Nat.dvd_factorial hp.pos hYp))

lemma diagonal_norm_identity (n x : ℕ) (hx : x ≤ n) :
    2*(x^2+(2*n+1-x)^2) = (2*n+1)^2 + (2*n+1-2*x)^2 := by
  let d := 2*n+1-2*x
  have h₁ : 2*n+1-x = d+x := by dsimp [d]; omega
  have h₂ : 2*n+1 = d+2*x := by dsimp [d]; omega
  calc
    _ = (d+2*x)^2 + d^2 := by rw [h₁]; ring
    _ = _ := by rw [← h₂]

lemma diagonal_norm_injective (n a b : ℕ) (ha : a ≤ n) (hb : b ≤ n)
    (h : a^2+(2*n+1-a)^2 = b^2+(2*n+1-b)^2) : a=b := by
  have h₁ := diagonal_norm_identity n a ha
  have h₂ := diagonal_norm_identity n b hb
  have he : (2*n+1-2*a)^2 = (2*n+1-2*b)^2 := by omega
  have hd := Nat.pow_left_injective (by decide : 2 ≠ 0) he
  omega

lemma sieve_pair_injection (n Y : ℕ) (hcube : (2*n+1)^2 ≤ Y^3)
    (hcomp : ∀ x ∈ Finset.Icc 1 n, ¬Nat.Prime (x^2+(2*n+1-x)^2)) :
    let S := 2*n+1
    let Q (x : ℕ) := x^2+(S-x)^2
    let A := (Finset.Icc 1 n).filter (fun x => (Q x).Coprime Y.factorial)
    let P := ((Finset.Icc (Y+1) S) ×ˢ (Finset.Icc (Y+1) (S^2/(Y+1)))).filter
      (fun t : ℕ × ℕ => t.1 ≤ t.2 ∧ t.1.Prime ∧ t.2.Prime ∧ S^2 < 2*t.1*t.2 ∧
        t.1*t.2 < S^2 ∧ (2*t.1*t.2-S^2).sqrt^2 = 2*t.1*t.2-S^2)
    A.card ≤ P.card := by
  classical
  dsimp only
  let S := 2*n+1
  let Q (x : ℕ) := x^2+(S-x)^2
  let A := (Finset.Icc 1 n).filter (fun x => (Q x).Coprime Y.factorial)
  let P := ((Finset.Icc (Y+1) S) ×ˢ (Finset.Icc (Y+1) (S^2/(Y+1)))).filter
      (fun t : ℕ × ℕ => t.1 ≤ t.2 ∧ t.1.Prime ∧ t.2.Prime ∧ S^2 < 2*t.1*t.2 ∧
        t.1*t.2 < S^2 ∧ (2*t.1*t.2-S^2).sqrt^2 = 2*t.1*t.2-S^2)
  change A.card ≤ P.card
  have encode (x : ℕ) (hx : x ∈ A) : ∃ t ∈ P, t.1 * t.2 = Q x := by
    obtain ⟨hxI, hrough⟩ := Finset.mem_filter.mp hx
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hxI
    obtain ⟨p,q,hp,hq,hy,hpq,hyq, hfac⟩ := rough_square_sum_composite n x Y hxI hcube
      (no_small_prime_of_coprime_factorial hrough) (hcomp _ hxI)
    change Q x = p*q at hfac
    have hi : 2*(Q x) = S^2 + (S-2*x)^2 := diagonal_norm_identity n x hu
    have hpos : 0 < S-2*x := by dsimp [S]; omega
    have hprod : p*q < S^2 := by
      have hsum : x + (S-x) = S := by dsimp [S]; omega
      have hypos : 0 < S-x := by dsimp [S]; omega
      rw [← hfac]
      change x^2+(S-x)^2 < S^2
      calc _ < (x+(S-x))^2 := by nlinarith [Nat.mul_pos hl hypos]
           _ = S^2 := by rw [hsum]
    have hps : p ≤ S := by
      by_contra! h
      have hsq := Nat.pow_le_pow_left (show S+1 ≤ p by omega) 2
      have hm := Nat.mul_le_mul_left p hpq
      nlinarith
    have hqs : q ≤ S^2/(Y+1) := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < Y+1)).2
      exact (Nat.mul_le_mul_left q hy).trans (by rw [mul_comm]; omega)
    have hdis : 2*p*q-S^2 = (S-2*x)^2 := by rw [mul_assoc, ← hfac]; omega
    refine ⟨(p,q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨Finset.mem_Icc.mpr ⟨hy,hps⟩, Finset.mem_Icc.mpr ⟨hyq,hqs⟩⟩,
      hpq, hp, hq, ?_, hprod, ?_⟩, hfac.symm⟩
    · change S^2 < 2*p*q
      rw [mul_assoc, ← hfac, hi]
      exact Nat.lt_add_of_pos_right (pow_pos hpos _)
    · change (2*p*q-S^2).sqrt^2 = 2*p*q-S^2
      rw [hdis, Nat.sqrt_eq']
  let F (x : ℕ) := if hx : x ∈ A then (encode x hx).choose else (0,0)
  have hF (x : ℕ) (hx : x ∈ A) : F x ∈ P ∧ (F x).1*(F x).2 = Q x := by
    simpa only [F, dif_pos hx] using (encode x hx).choose_spec
  apply Finset.card_le_card_of_injOn F (fun x hx => (hF x hx).1)
  intro a ha b hb eq
  apply diagonal_norm_injective n a b
    (Finset.mem_Icc.mp (Finset.mem_filter.mp ha).1).2
    (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
  exact ((hF a ha).2.symm.trans (congrArg (fun t : ℕ × ℕ => t.1*t.2) eq)).trans (hF b hb).2

theorem quadratic_roots_split {K : Type*} [Field K] {s r : K} (h2 : (2 : K) ≠ 0)
    (hr : r^2 = -1) (x : K) :
    x^2 + (s-x)^2 = 0 ↔ x = (s + s*r)/2 ∨ x = (s - s*r)/2 := by
  have h : (x*2-(s+s*r))*(x*2-(s-s*r)) = 2*(x^2+(s-x)^2) := by
    linear_combination -s^2 * hr
  rw [← mul_eq_zero_iff_left h2, ← h, mul_eq_zero]
  simp only [sub_eq_zero, eq_div_iff h2]

theorem quadratic_root_count {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (s : ZMod p) :
    (Finset.univ.filter (fun x : ZMod p => x^2 + (s-x)^2 = 0)).card =
      if s = 0 then 1 else if p % 4 = 3 then 0 else 2 := by
  classical
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    have h : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz
    exact hp2 (Nat.prime_two.eq_one_or_self_of_dvd p h |>.resolve_left (Fact.out : p.Prime).ne_one)
  by_cases hs : s = 0
  · subst s
    rw [if_pos rfl]
    suffices H : (Finset.univ.filter (fun x : ZMod p => x^2 + (0-x)^2 = 0)) = {0} by rw [H, Finset.card_singleton]
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, zero_sub, neg_sq]
    rw [← two_mul, mul_eq_zero, or_iff_right h2]
    simp
  rw [if_neg hs]
  by_cases h3 : p%4 = 3
  · rw [if_pos h3, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hx hy
    have hxy : x^2 = -(s-x)^2 := eq_neg_of_add_eq_zero_left hy
    by_cases hx0 : x = 0
    · simp [hx0, hs] at hy
    · exact ZMod.mod_four_ne_three_of_sq_eq_neg_sq hx0 hxy h3
  rw [if_neg h3]
  obtain ⟨r, hr'⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr h3
  have hr : r^2 = -1 := by rw [pow_two]; exact hr'.symm
  have hr0 : r ≠ 0 := by intro hz; simp [hz] at hr
  let u := (s+s*r)/2
  let v := (s-s*r)/2
  have huv : u ≠ v := by
    intro he
    have he' : s+s*r = s-s*r := (div_left_inj' h2).mp he
    have hsr : 2*(s*r) = 0 := by linear_combination he'
    exact mul_ne_zero h2 (mul_ne_zero hs hr0) hsr
  have hf : (Finset.univ.filter (fun x : ZMod p => x^2 + (s-x)^2 = 0)) = {u,v} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact quadratic_roots_split h2 hr x
  rw [hf, Finset.card_pair huv]

theorem quadratic_root_count_two (n : ℕ) :
    (Finset.univ.filter (fun x : ZMod 2 => x^2 + (((2*n+1 : ℕ) : ZMod 2)-x)^2 = 0)).card = 0 := by
  have h : ((2*n+1 : ℕ) : ZMod 2) = 1 := by push_cast; have : (2 : ZMod 2) = 0 := rfl; simp [this]
  rw [h]
  decide

theorem quadratic_root_count_coprime_mul (a b s : ℕ) [NeZero a] [NeZero b] (hab : a.Coprime b) :
    (Finset.univ.filter (fun x : ZMod (a*b) => x^2+((s : ZMod (a*b))-x)^2=0)).card =
    (Finset.univ.filter (fun x : ZMod a => x^2+((s : ZMod a)-x)^2=0)).card *
    (Finset.univ.filter (fun x : ZMod b => x^2+((s : ZMod b)-x)^2=0)).card := by
  classical
  let P (n : ℕ) (x : ZMod n) := x^2+((s : ZMod n)-x)^2=0
  let e := ZMod.chineseRemainder hab
  have he (x : ZMod (a*b)) : P (a*b) x ↔ P a (e x).1 ∧ P b (e x).2 := by
    dsimp only [P]
    rw [← e.injective.eq_iff, map_zero, map_add, map_pow, map_pow, map_sub, map_natCast]
    exact Prod.ext_iff
  let E : {x // P (a*b) x} ≃ {x // P a x} × {x // P b x} :=
    (e.toEquiv.subtypeEquiv (fun x => he x)).trans Equiv.subtypeProdEquivProd
  simpa only [Fintype.card_prod, Fintype.card_subtype, P] using Fintype.card_congr E

theorem quadratic_root_count_squarefree (n d : ℕ) [NeZero d] (hd : Squarefree d) :
    (Finset.univ.filter (fun x : ZMod d => x^2 + (((2*n+1 : ℕ) : ZMod d)-x)^2=0)).card =
    ∏ p ∈ d.primeFactors, (if p=2 then 0 else if p ∣ 2*n+1 then 1 else if p%4=3 then 0 else 2) := by
  classical
  let s := 2*n+1
  let R (m : ℕ) := Nat.card {x : ZMod m // x^2+((s : ZMod m)-x)^2=0}
  have hR (m : ℕ) [NeZero m] : R m = (Finset.univ.filter (fun x : ZMod m =>
      x^2+((s : ZMod m)-x)^2=0)).card := by
    dsimp only [R]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  let w (p : ℕ) := if p=2 then 0 else if p ∣ s then 1 else if p%4=3 then 0 else 2
  have hpR (p : ℕ) (hp : p.Prime) : R p = w p := by
    let _ : Fact p.Prime := ⟨hp⟩
    rw [hR]
    by_cases h2 : p=2
    · subst p
      simpa only [w, if_pos rfl, s] using quadratic_root_count_two n
    · simp only [quadratic_root_count h2, ZMod.natCast_eq_zero_iff, w, if_neg h2]
  have hprod (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
      R (∏ p ∈ P, p) = ∏ p ∈ P, w p := by
    induction P using Finset.induction_on with
    | empty =>
      have he (x : ZMod 1) : x^2+((s : ZMod 1)-x)^2=0 := Subsingleton.elim _ _
      simp only [Finset.prod_empty, hR, he, Finset.filter_true, Finset.card_univ, ZMod.card]
    | @insert p P hNot ih =>
      have hp : p.Prime := hP p (Finset.mem_insert_self ..)
      have hPs (q) (hq : q ∈ P) := hP q (Finset.mem_insert_of_mem hq)
      have hCo : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr
        fun q hq => (Nat.coprime_primes hp (hPs q hq)).mpr (fun h => hNot (h ▸ hq))
      let _ : NeZero p := ⟨hp.ne_zero⟩
      let _ : NeZero (∏ q ∈ P, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (hPs q hq).ne_zero⟩
      simp only [Finset.prod_insert hNot]
      rw [hR, quadratic_root_count_coprime_mul _ _ _ hCo, ← hR, ← hR, hpR p hp, ih hPs]
  have h := hprod d.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
  rwa [Nat.prod_primeFactors_of_squarefree hd, hR] at h

theorem quadratic_unit_count_coprime_mul (a b s : ℕ) [NeZero a] [NeZero b] (hab : a.Coprime b) :
    Nat.card {x : ZMod (a*b) // IsUnit (x^2+((s : ZMod (a*b))-x)^2)} =
    Nat.card {x : ZMod a // IsUnit (x^2+((s : ZMod a)-x)^2)} *
    Nat.card {x : ZMod b // IsUnit (x^2+((s : ZMod b)-x)^2)} := by
  let P (m : ℕ) (x : ZMod m) := IsUnit (x^2+((s : ZMod m)-x)^2)
  let e := ZMod.chineseRemainder hab
  have he (x : ZMod (a*b)) : P (a*b) x ↔ P a (e x).1 ∧ P b (e x).2 := by
    dsimp only [P]
    rw [← isUnit_map_iff e _, map_add, map_pow, map_pow, map_sub, map_natCast]
    exact Prod.isUnit_iff
  let E : {x // P (a*b) x} ≃ {x // P a x} × {x // P b x} :=
    (e.toEquiv.subtypeEquiv (fun x => he x)).trans Equiv.subtypeProdEquivProd
  simpa only [Nat.card_prod, P] using Nat.card_congr E

theorem quadratic_admissible_classes (n : ℕ) (P : Finset ℕ) (hP : ∀ p ∈ P, Nat.Prime p) :
    Nat.card {x : ZMod (∏ p ∈ P, p) // IsUnit (x^2+(((2*n+1 : ℕ) : ZMod (∏ p ∈ P, p))-x)^2)} =
      ∏ p ∈ P, (p-(if p=2 then 0 else if p ∣ 2*n+1 then 1 else if p%4=3 then 0 else 2)) := by
  classical
  let s := 2*n+1
  let R (m : ℕ) := Nat.card {x : ZMod m // IsUnit (x^2+((s : ZMod m)-x)^2)}
  let w (p : ℕ) := if p=2 then 0 else if p ∣ s then 1 else if p%4=3 then 0 else 2
  have hprime (p : ℕ) (hp : p.Prime) : R p = p - w p := by
    let _ : Fact p.Prime := ⟨hp⟩
    dsimp only [R]
    rw [Nat.card_eq_fintype_card]
    simp_rw [isUnit_iff_ne_zero]
    rw [Fintype.card_subtype_compl, ZMod.card, Fintype.card_subtype]
    by_cases h2 : p=2
    · subst p
      simp only [s, quadratic_root_count_two n, w, if_pos rfl]
    · simp only [quadratic_root_count h2, ZMod.natCast_eq_zero_iff, w, if_neg h2]
  change R (∏ p ∈ P, p) = ∏ p ∈ P, (p-w p)
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    dsimp only [R]
    have he (x : ZMod 1) : IsUnit (x^2+((s : ZMod 1)-x)^2) := by
      rw [Subsingleton.elim (x^2+((s : ZMod 1)-x)^2) 1]
      exact isUnit_one
    simp only [Nat.card_eq_fintype_card, he, Fintype.card_subtype_true, ZMod.card]
  | @insert p P hpP ih =>
    have hp : p.Prime := hP p (Finset.mem_insert_self ..)
    have hPs (q) (hq : q ∈ P) := hP q (Finset.mem_insert_of_mem hq)
    have hCo : p.Coprime (∏ q ∈ P, q) := Nat.coprime_prod_right_iff.mpr
      fun q hq => (Nat.coprime_primes hp (hPs q hq)).mpr (fun h => hpP (h ▸ hq))
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let _ : NeZero (∏ q ∈ P, q) := ⟨Finset.prod_ne_zero_iff.mpr fun q hq => (hPs q hq).ne_zero⟩
    simp only [Finset.prod_insert hpP]
    exact (quadratic_unit_count_coprime_mul _ _ s hCo).trans (congrArg₂ (·*·) (hprime p hp) (ih hPs))

lemma square_sum_of_discriminant (n T : ℕ) (hl : (2*n+1)^2 < 2*T)
    (hu : T < (2*n+1)^2)
    (hd : Nat.sqrt (2*T-(2*n+1)^2) ^ 2 = 2*T-(2*n+1)^2) :
    ∃ x ∈ Finset.Icc 1 n, x^2 + (2*n+1-x)^2 = T := by
  let d := Nat.sqrt (2*T-(2*n+1)^2)
  have hsum : d^2 + (2*n+1)^2 = 2*T := by rw [show d^2 = _ from hd, Nat.sub_add_cancel hl.le]
  have hform : (2*n+1)^2 = 2*(2*n^2+2*n)+1 := by ring
  have hdodd : Odd d := (Nat.odd_pow_iff (by decide : 2 ≠ 0)).1 (Nat.odd_iff.2 (by omega))
  have hdlt : d < 2*n+1 := by
    by_contra! hc
    have := Nat.pow_le_pow_left hc 2
    omega
  obtain ⟨u, hdu⟩ := hdodd
  let x := n-u
  have hx : 1 ≤ x ∧ x ≤ n := by dsimp [x]; omega
  have hy : 2*n+1-x = x+d := by dsimp [x]; omega
  have hS : 2*n+1 = 2*x+d := by dsimp [x]; omega
  refine ⟨x, Finset.mem_Icc.mpr hx, ?_⟩
  have hnorm : 2*(x^2 + (2*n+1-x)^2) = 2*T := calc
    2*(x^2+(2*n+1-x)^2) = d^2+(2*n+1)^2 := by rw [hy,hS]; ring
    _ = 2*T := hsum
  omega

lemma unbounded_prime_square_sums (B : ℕ) :
    ∃ n > B, ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x ^ 2 + (2*n+1-x)^2) := by
  obtain ⟨p, hp, hbig, hmod⟩ := Nat.exists_prime_gt_modEq_one (k := 4) ((2*B+1)^2) (by decide)
  let _ : Fact p.Prime := ⟨hp⟩
  have hm : p % 4 = 1 := hmod
  obtain ⟨u,v,hs⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  obtain ⟨a,b,hab,hsq⟩ : ∃ a b : ℕ, a ≤ b ∧ a^2+b^2=p := by
    rcases le_total u v with h | h
    · exact ⟨u, v, h, hs⟩
    · exact ⟨v, u, h, (Nat.add_comm ..).trans hs⟩
  have ha : 0 < a := by
    by_contra! ha
    obtain rfl : a = 0 := by omega
    have hpow : (b^2).Prime := by simpa [← hsq] using hp
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) hpow
  have hopp := hp.odd_of_ne_two (by omega)
  rw [← hsq] at hopp
  have hodd : Odd (a+b) := by
    simpa only [Nat.odd_add, ← Nat.not_odd_iff_even, Nat.odd_pow_iff (by decide : 2 ≠ 0)] using hopp
  obtain ⟨n, hn⟩ := hodd
  have hle : p ≤ (2*n+1)^2 := by rw [← hn, ← hsq]; nlinarith
  have hBn : B < n := by
    by_contra! h
    exact (not_lt_of_ge (hle.trans (Nat.pow_le_pow_left (by omega : 2*n+1 ≤ 2*B+1) 2))) hbig
  refine ⟨n, hBn, a, ha, by omega, ?_⟩
  rwa [show 2*n+1-a=b by omega, hsq]

lemma infinitely_many_prime_square_sums : Set.Infinite {n : ℕ | ∃ x : ℕ,
    1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x^2+(2*n+1-x)^2)} := by
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  obtain ⟨n, hn, hx⟩ := unbounded_prime_square_sums B
  exact ⟨n, hx, hn⟩

theorem unbounded_avoidance_of_fixed_witnesses (B T : ℕ) :
    ∃ n : ℕ, T < n ∧ B < n ∧ ∀ x : ℕ, 1 ≤ x → x ≤ B →
      ¬ Nat.Prime (x ^ 2 + (2 * n + 1 - x) ^ 2) := by
  classical
  let d (x : ℕ) := x ^ 2 + (x + 1) ^ 2
  let M := ∏ x ∈ Finset.Icc 1 B, d x
  have hM : 0 < M := Finset.prod_pos (fun x _ => by dsimp [d]; positivity)
  let n := (T + B + 2) * M - 1
  have hlow : T + B + 2 ≤ (T + B + 2) * M := by
    simpa using Nat.mul_le_mul_left (T + B + 2) (show 1 ≤ M by omega)
  have hnplus : n + 1 = (T + B + 2) * M := by dsimp [n]; omega
  have hT : T < n := by dsimp [n]; omega
  have hB : B < n := by dsimp [n]; omega
  refine ⟨n, hT, hB, ?_⟩
  intro x hx hxb hp
  have hdvdM : d x ∣ M := Finset.dvd_prod_of_mem d (Finset.mem_Icc.mpr ⟨hx, hxb⟩)
  have hdvd : d x ∣ n + 1 := by
    rw [hnplus]
    exact hdvdM.trans (dvd_mul_left _ _)
  have hnx : x < n := lt_of_le_of_lt hxb hB
  have he : x ^ 2 + (2 * n + 1 - x) ^ 2 = d x + (n + 1) * (4 * (n - x)) := by
    have hsub : 2 * n + 1 - x = x + 1 + 2 * (n - x) := by omega
    rw [hsub]
    dsimp [d]
    generalize hy : n - x = y
    have hn : n = x + y := by omega
    rw [hn]
    ring
  rw [he] at hp
  have hproper : 0 < (n + 1) * (4 * (n - x)) := by
    have : 0 < n - x := by omega
    positivity
  have hd1 : 1 < d x := by dsimp [d]; nlinarith [Nat.zero_le (x ^ 2)]
  have h := hp.eq_one_or_self_of_dvd (d x) (dvd_add (dvd_refl _) (dvd_mul_of_dvd_left hdvd _))
  omega

lemma square_sum_base38 (n : ℕ) (h1 : 1 ≤ n) (h38 : n ≤ 38) :
    ∃ x : ℕ, 1 ≤ x ∧ x ≤ n ∧ Nat.Prime (x^2+(2*n+1-x)^2) := by
  interval_cases n
  · exact ⟨1, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨2, by decide, by decide, by norm_num⟩
  · exact ⟨4, by decide, by decide, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num⟩
  · exact ⟨5, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num⟩
  · exact ⟨7, by decide, by decide, by norm_num⟩
  · exact ⟨9, by decide, by decide, by norm_num⟩
  · exact ⟨8, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨12, by decide, by decide, by norm_num⟩
  · exact ⟨10, by decide, by decide, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num⟩
  · exact ⟨11, by decide, by decide, by norm_num⟩
  · exact ⟨14, by decide, by decide, by norm_num⟩
  · exact ⟨17, by decide, by decide, by norm_num⟩
  · exact ⟨15, by decide, by decide, by norm_num⟩
  · exact ⟨19, by decide, by decide, by norm_num⟩
  · exact ⟨18, by decide, by decide, by norm_num⟩
  · exact ⟨20, by decide, by decide, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num⟩
  · exact ⟨22, by decide, by decide, by norm_num⟩
  · exact ⟨24, by decide, by decide, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num⟩
  · exact ⟨25, by decide, by decide, by norm_num⟩
  · exact ⟨23, by decide, by decide, by norm_num⟩
  · exact ⟨26, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num⟩
  · exact ⟨29, by decide, by decide, by norm_num⟩
  · exact ⟨32, by decide, by decide, by norm_num⟩
  · exact ⟨30, by decide, by decide, by norm_num⟩
  · exact ⟨34, by decide, by decide, by norm_num⟩
  · exact ⟨35, by decide, by decide, by norm_num⟩
  · exact ⟨34, by decide, by decide, by norm_num⟩
  · exact ⟨34, by decide, by decide, by norm_num⟩
  · exact ⟨37, by decide, by decide, by norm_num⟩

theorem main : H1 → H2 → type_of% @OeisA218656.conjecture_2 := by
  intro hsurv hpairs n hn
  by_cases hsmall : n ≤ 38
  · exact square_sum_base38 n hn hsmall
  let S := 2*n+1
  let Y := Nat.nthRoot 3 (S^2-1) + 1
  let Q (x : ℕ) := x^2+(S-x)^2
  let J := ((Finset.Icc 1 n).filter (fun x => (Q x).Coprime Y.sqrt.factorial)).card
  let A := (Finset.Icc 1 n).filter (fun x => (Q x).Coprime Y.factorial)
  let P := ((Finset.Icc (Y+1) S) ×ˢ (Finset.Icc (Y+1) (S^2/(Y+1)))).filter
    (fun t : ℕ × ℕ => t.1 ≤ t.2 ∧ t.1.Prime ∧ t.2.Prime ∧ S^2 < 2*t.1*t.2 ∧
      t.1*t.2 < S^2 ∧ (2*t.1*t.2-S^2).sqrt^2 = 2*t.1*t.2-S^2)
  have hA : J < 3*A.card := hsurv n (by omega)
  have hP : 3*P.card ≤ J := hpairs n (by omega)
  have hcube : S^2 ≤ Y^3 := by
    have h := Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) (S^2-1)
    dsimp [Y]
    omega
  by_contra h
  have hcomp (x : ℕ) (hx : x ∈ Finset.Icc 1 n) : ¬Nat.Prime (x^2+(2*n+1-x)^2) :=
    fun hq => h ⟨x,(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2,hq⟩
  have hle : A.card ≤ P.card := sieve_pair_injection n Y hcube hcomp
  omega

end OMA.R_OeisA218656_conjecture_2_R2
