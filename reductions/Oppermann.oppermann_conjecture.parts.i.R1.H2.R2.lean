import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1

/-!
# The lower Oppermann interval via a sieve up to the cube root

Credit: @csjune

Sorenson and Webster, "An algorithm and computation to verify Legendre's
conjecture up to 7 · 10¹³" (Research in Number Theory, 2024), also verified
both halves of Oppermann for every index through 2^46. Above that range,
sieving out factors whose cube is less than x² leaves only primes and
products of two primes. The smaller factor of such a product is strictly
below x and the larger strictly above it. We count the latter products
without multiplicity by summing prime counts in explicit quotient intervals.
-/

namespace OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2

open Finset

/-- The finite range covered by the Sorenson-Webster computation. -/
def H1 : Prop := ∀ x : ℕ, 1000 < x → x ≤ 2^46 →
  ∃ p ∈ Ioo (x*(x-1)) (x^2), p.Prime

/-- A lower estimate for the integers surviving the sieve. -/
def H2 : Prop := ∀ x : ℕ, 2^46 < x →
  x / Nat.log 2 x < ((Ioo (x*(x-1)) (x^2)).filter (fun n => x^2 ≤ n.minFac^3)).card

/-- An upper estimate for semiprimes, expressed using the prime counts in the
complementary-factor intervals. The two estimates use the same threshold. -/
def H3 : Prop := ∀ x : ℕ, 2^46 < x →
  (∑ p ∈ (range x).filter (fun p => p.Prime ∧ x^2 ≤ p^3),
    ((Ioc (x*(x-1)/p) ((x^2-1)/p)).filter Nat.Prime).card) ≤ x / Nat.log 2 x

/-- Unique orientation of a composite surviving the sieve. -/
lemma split_survivor {x n : ℕ} (hx : 2 ≤ x) (lo : x*(x-1) < n) (hi : n < x^2)
    (cut : x^2 ≤ n.minFac^3) (comp : ¬ n.Prime) :
    n.minFac.Prime ∧ (n/n.minFac).Prime ∧ n.minFac < x ∧ x < n/n.minFac := by
  have x1 : 1 ≤ x-1 := by omega
  have nx : x ≤ x*(x-1) := by simpa using Nat.mul_le_mul_left x x1
  have hp := Nat.minFac_prime (n := n) (by omega)
  let p := n.minFac
  let q := n/p
  have hprod : p*q=n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have q2 : 2 ≤ q := by
    have nz : q ≠ 0 := by
      intro e
      rw [e, Nat.mul_zero] at hprod
      omega
    have no : q ≠ 1 := by
      intro e
      rw [e, Nat.mul_one] at hprod
      exact comp (hprod ▸ (show p.Prime from hp))
    have pos : 0 < q := Nat.pos_of_ne_zero nz
    exact Nat.lt_of_le_of_ne pos (Ne.symm no)
  have qd : q ∣ n := hprod ▸ dvd_mul_left q p
  have pq : p ≤ q := Nat.minFac_le_of_dvd q2 qd
  have primeQ : q.Prime := by
    by_contra h
    let r := q.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    obtain ⟨s, hs⟩ := Nat.minFac_dvd q
    change q = r*s at hs
    have s2 : 2 ≤ s := by
      by_contra! hsmall
      rcases (by omega : s=0 ∨ s=1) with e | e
      · rw [e, Nat.mul_zero] at hs
        omega
      · rw [e, Nat.mul_one] at hs
        exact h (hs ▸ hr)
    have pr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le ((Nat.minFac_dvd q).trans qd)
    have ps : p ≤ s := Nat.minFac_le_of_dvd s2 ((hs ▸ dvd_mul_left s r).trans qd)
    have cube : p^3 ≤ n := calc
      p^3 = p*(p*p) := by ring
      _ ≤ p*(r*s) := Nat.mul_le_mul_left p (Nat.mul_le_mul pr ps)
      _ = n := by rw [← hs, hprod]
    exact (Nat.not_le_of_gt hi) (cut.trans cube)
  have px : p < x := by
    by_contra! h
    have b := Nat.mul_le_mul h (h.trans pq)
    rw [← pow_two, hprod] at b
    omega
  have xq : x < q := by
    by_contra! h
    have b := Nat.mul_le_mul (show p ≤ x-1 by omega) h
    rw [hprod, Nat.mul_comm (x-1) x] at b
    omega
  exact ⟨hp, primeQ, px, xq⟩

/-- In the reverse direction the smaller prime is recovered by minFac. -/
lemma minFac_pair {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (ord : p < q) :
    (p*q).minFac = p := by
  have product : 1 < p*q := by nlinarith [hp.two_le, hq.two_le]
  have hm := Nat.minFac_prime (n := p*q) (by omega)
  have small := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  rcases hm.dvd_mul.mp (Nat.minFac_dvd (p*q)) with d | d
  · exact (Nat.prime_dvd_prime_iff_eq hm hp).mp d
  · have e := (Nat.prime_dvd_prime_iff_eq hm hq).mp d
    omega

/-- An exact count of all the surviving composites, valid independently of
the two asymptotic estimates. -/
lemma count_semiprimes (x : ℕ) (hx : 2 ≤ x) :
    (((Ioo (x*(x-1)) (x^2)).filter (fun n => x^2 ≤ n.minFac^3)).filter
      (fun n => ¬ n.Prime)).card =
    ∑ p ∈ (range x).filter (fun p => p.Prime ∧ x^2 ≤ p^3),
      ((Ioc (x*(x-1)/p) ((x^2-1)/p)).filter Nat.Prime).card := by
  let P := (range x).filter (fun p => p.Prime ∧ x^2 ≤ p^3)
  let Q := fun p => (Ioc (x*(x-1)/p) ((x^2-1)/p)).filter Nat.Prime
  let S := ((Ioo (x*(x-1)) (x^2)).filter (fun n => x^2 ≤ n.minFac^3)).filter
    (fun n => ¬ n.Prime)
  change S.card = ∑ p ∈ P, (Q p).card
  rw [← card_sigma]
  have forward {n : ℕ} (h : n ∈ S) : (⟨n.minFac,n/n.minFac⟩ : Σ _ : ℕ, ℕ) ∈ P.sigma Q := by
    obtain ⟨member,comp⟩ := mem_filter.mp h
    obtain ⟨bounds,cut⟩ := mem_filter.mp member
    obtain ⟨lo,hi⟩ := mem_Ioo.mp bounds
    obtain ⟨hp,hq,px,_⟩ := split_survivor hx lo hi cut comp
    have eq : (n/n.minFac)*n.minFac=n := Nat.div_mul_cancel (Nat.minFac_dvd n)
    apply mem_sigma.mpr
    refine ⟨mem_filter.mpr ⟨mem_range.mpr px,hp,cut⟩, mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_,?_⟩,hq⟩⟩
    · apply (Nat.div_lt_iff_lt_mul hp.pos).mpr
      change x*(x-1) < (n/n.minFac)*n.minFac
      rwa [eq]
    · apply (Nat.le_div_iff_mul_le hp.pos).mpr
      change (n/n.minFac)*n.minFac ≤ x^2-1
      rw [eq]
      omega
  have backward {w : Σ _ : ℕ, ℕ} (h : w ∈ P.sigma Q) :
      w.1*w.2 ∈ S ∧ (w.1*w.2).minFac=w.1 := by
    rcases w with ⟨p,q⟩
    change p*q ∈ S ∧ (p*q).minFac = p
    obtain ⟨hP,hQ⟩ := mem_sigma.mp h
    change p ∈ P at hP
    change q ∈ Q p at hQ
    obtain ⟨hpX,hp,cut⟩ := mem_filter.mp hP
    obtain ⟨bounds,hq⟩ := mem_filter.mp hQ
    have px := mem_range.mp hpX
    obtain ⟨l,r⟩ := mem_Ioc.mp bounds
    have lo := (Nat.div_lt_iff_lt_mul hp.pos).mp l
    have hi := (Nat.le_div_iff_mul_le hp.pos).mp r
    rw [Nat.mul_comm q p] at lo hi
    have xq : x < q := by
      by_contra! le
      have b := Nat.mul_le_mul (show p ≤ x-1 by omega) le
      rw [Nat.mul_comm (x-1) x] at b
      omega
    have least := minFac_pair hp hq (px.trans xq)
    have nonprime : ¬ (p*q).Prime := by
      intro bad
      have d := bad.eq_one_or_self_of_dvd p (dvd_mul_right p q)
      rcases d with e|e
      · exact hp.ne_one e
      · nlinarith [hp.two_le, hq.two_le]
    have xpositive : 0 < x^2 := by positivity
    have rough : x^2 ≤ (p*q).minFac^3 := by rwa [least]
    exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Ioo.mpr ⟨lo,by omega⟩,rough⟩,nonprime⟩,least⟩
  apply card_bij' (fun n _ => (⟨n.minFac,n/n.minFac⟩ : Σ _ : ℕ, ℕ)) (fun w _ => w.1*w.2)
  · exact fun _ h => forward h
  · exact fun _ h => (backward h).1
  · exact fun n _ => Nat.mul_div_cancel' (Nat.minFac_dvd n)
  · intro w h
    obtain ⟨p,q⟩ := w
    have eq := (backward h).2
    have hp := (mem_filter.mp (mem_sigma.mp h).1).2.1
    dsimp at eq hp ⊢
    rw [eq, Nat.mul_div_cancel_left q hp.pos]

/-- A survivor is either a prime in the original interval or one of the
semiprimes counted by the quotient intervals. -/
lemma sieve_identity (x : ℕ) (hx : 2 ≤ x) :
    ((Ioo (x*(x-1)) (x^2)).filter (fun n => x^2 ≤ n.minFac^3)).card =
    ((Ioo (x*(x-1)) (x^2)).filter Nat.Prime).card +
    ∑ p ∈ (range x).filter (fun p => p.Prime ∧ x^2 ≤ p^3),
      ((Ioc (x*(x-1)/p) ((x^2-1)/p)).filter Nat.Prime).card := by
  let window := Ioo (x*(x-1)) (x^2)
  let S := window.filter (fun n => x^2 ≤ n.minFac^3)
  have keep : S.filter Nat.Prime = window.filter Nat.Prime := by
    ext n
    simp only [S, mem_filter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · rintro ⟨hw,hn⟩
      refine ⟨⟨hw,?_⟩,hn⟩
      have xl : x ≤ x*(x-1) := by
        simpa using Nat.mul_le_mul_left x (show 1 ≤ x-1 by omega)
      have xn : x ≤ n := xl.trans (mem_Ioo.mp hw).1.le
      rw [hn.minFac_eq]
      exact (Nat.pow_le_pow_left xn 2).trans (Nat.pow_le_pow_right hn.pos (by decide : 2 ≤ 3))
  rw [← count_semiprimes x hx]
  have counts := card_filter_add_card_filter_not (s := S) Nat.Prime
  rw [keep] at counts
  exact counts.symm

theorem main : H1 → H2 → H3 → OMA.R_Oppermann_oppermann_conjecture_parts_i_R1.H2 := by
  intro small rough pairs x hx
  by_cases finite : x ≤ 2^46
  · exact small x hx finite
  have total := rough x (by omega)
  rw [sieve_identity x (by omega)] at total
  have upper := pairs x (by omega)
  have nonempty : 0 < ((Ioo (x*(x-1)) (x^2)).filter Nat.Prime).card := by omega
  obtain ⟨p,hp⟩ := card_pos.mp nonempty
  exact ⟨p,(mem_filter.mp hp).1,(mem_filter.mp hp).2⟩

end OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2
