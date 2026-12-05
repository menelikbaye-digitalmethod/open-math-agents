import FormalConjectures.ErdosProblems.«307»

/-!
# Recovering an exact product from a strict overestimate

Credit: @aptimass

For total cardinality k, set B(0) = 1 and
B(k+1) = 2 B(k) + (2 (k+1) B(k))^(k+1).
A reciprocal product strictly between 1 and 1 + 1/B(k) contains an exact
witness on subsets. Erasing a denominator above 2 k B(k-1) changes the
product by at most k divided by that denominator. If every denominator is
below or equal to this cutoff, clearing denominators forces equality.

Conversely, adjoining one sufficiently large prime to an exact witness gives
the required strict overestimate. Every prime in an exact witness with k
terms is at most 2 k B(k-1).
-/

namespace OMA.R_Erdos307_erdos_307_R3

open Finset

/-- A strict overestimate within a tolerance determined by the number of terms. -/
def H1 : Prop :=
  let B : ℕ → ℕ := Nat.rec 1 (fun n b => 2*b + (2*(n+1)*b)^(n+1))
  ∃ P Q : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ (∀ q ∈ Q, q.Prime) ∧
    let x := (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)
    1 < x ∧ (x-1) * (Nat.cast (R := ℚ) (B (P.card + Q.card))) < 1

/-- Separation on the rational grid when every denominator is bounded by M. -/
def H2 : Prop :=
  ∀ (P Q : Finset ℕ) (M : ℕ),
    (∀ p ∈ P, 0 < p ∧ p ≤ M) → (∀ q ∈ Q, 0 < q ∧ q ≤ M) →
    let x := (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)
    |x-1| * (M : ℚ)^(P.card + Q.card) < 1 → x = 1

section Proof

private theorem clear_sum (P : Finset ℕ) (h : ∀ p ∈ P, 0 < p) :
    ((∏ p ∈ P, p : ℕ) : ℚ) * (∑ p ∈ P, (p : ℚ)⁻¹) =
      ((∑ p ∈ P, ∏ t ∈ P.erase p, t : ℕ) : ℚ) := by
  rw [Nat.cast_prod, mul_sum, Nat.cast_sum]
  apply sum_congr rfl
  intro p hp
  rw [Nat.cast_prod, ← mul_prod_erase P (fun p : ℕ => (p : ℚ)) hp]
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (h p hp).ne'
  field_simp

theorem bounded_denominator_gap : H2 := by
  intro P Q M hP hQ
  dsimp only
  let u := ∑ p ∈ P, (p : ℚ)⁻¹
  let v := ∑ q ∈ Q, (q : ℚ)⁻¹
  let a := ∏ p ∈ P, p
  let b := ∏ q ∈ Q, q
  let c := ∑ p ∈ P, ∏ t ∈ P.erase p, t
  let d := ∑ q ∈ Q, ∏ t ∈ Q.erase q, t
  intro hnear
  change |u*v-1| * (M : ℚ)^(P.card + Q.card) < 1 at hnear
  change u*v = 1
  have ha : 0 < a := prod_pos (fun p hp => (hP p hp).1)
  have hb : 0 < b := prod_pos (fun q hq => (hQ q hq).1)
  have hbound : a*b ≤ M^(P.card + Q.card) := by
    rw [pow_add]
    exact Nat.mul_le_mul (prod_le_pow_card P id M (fun p hp => (hP p hp).2))
      (prod_le_pow_card Q id M (fun q hq => (hQ q hq).2))
  have hc : (a : ℚ)*u = c := clear_sum P (fun p hp => (hP p hp).1)
  have hd : (b : ℚ)*v = d := clear_sum Q (fun q hq => (hQ q hq).1)
  have hpos : (0 : ℚ) < ↑(a*b) := by exact_mod_cast Nat.mul_pos ha hb
  have he : (u*v-1) * (↑(a*b) : ℚ) = ↑(c*d) - (↑(a*b) : ℚ) := by
    push_cast
    rw [← hc, ← hd]
    ring
  have hgap : |(↑(c*d) : ℚ) - (↑(a*b) : ℚ)| < 1 := by
    rw [← he, abs_mul, abs_of_pos hpos]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by exact_mod_cast hbound) (abs_nonneg _)) hnear
  rw [abs_lt] at hgap
  have l : (↑(a*b) : ℚ) < ↑(c*d) + 1 := by linarith [hgap.1]
  have r : (↑(c*d) : ℚ) < ↑(a*b) + 1 := by linarith [hgap.2]
  have l' : a*b < c*d + 1 := by exact_mod_cast l
  have r' : c*d < a*b + 1 := by exact_mod_cast r
  have heq : c*d = a*b := by omega
  rw [heq, sub_self] at he
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_right hpos.ne')

private theorem erase_error (P Q : Finset ℕ) (p n b : ℕ)
    (hp : p ∈ P) (hQ : ∀ q ∈ Q, q.Prime) (hn : Q.card ≤ n)
    (hb : 0 < b) (hbig : 2*n*b < p)
    (hclose : |(∑ i ∈ P, (i : ℚ)⁻¹) * (∑ i ∈ Q, (i : ℚ)⁻¹)-1| * (2*b : ℕ) < 1) :
    |(∑ i ∈ P.erase p, (i : ℚ)⁻¹) * (∑ i ∈ Q, (i : ℚ)⁻¹)-1| * b < 1 := by
  let v := ∑ i ∈ Q, (i : ℚ)⁻¹
  let w := ∑ i ∈ P.erase p, (i : ℚ)⁻¹
  have hv : v ≤ n := calc
    v ≤ ∑ _i ∈ Q, (1 : ℚ) := sum_le_sum (fun q hq => by
      have h1 : (1 : ℚ) ≤ q := by exact_mod_cast (hQ q hq).one_le
      exact (inv_le_one₀ (by linarith : (0 : ℚ) < q)).mpr h1)
    _ ≤ n := by simpa using (show (Q.card : ℚ) ≤ n by exact_mod_cast hn)
  have hv0 : 0 ≤ v := sum_nonneg (fun i _ => by positivity)
  have hp0 : (0 : ℚ) < p := by exact_mod_cast (by omega : 0 < p)
  have hb0 : (0 : ℚ) < b := by exact_mod_cast hb
  have hbig' : 2*(n : ℚ)*b < p := by exact_mod_cast hbig
  have hv' : v * (2*b) < (p : ℚ) := calc
    v * (2*b) ≤ (n : ℚ) * (2*b) := mul_le_mul_of_nonneg_right hv (by positivity)
    _ < p := by linarith
  have hinc : (p : ℚ)⁻¹ * v * (2*b) < 1 := by
    have h := (div_lt_one hp0).mpr hv'
    simpa only [div_eq_inv_mul, mul_assoc] using h
  rw [← add_sum_erase P (fun i : ℕ => (i : ℚ)⁻¹) hp] at hclose
  push_cast at hclose
  change |((p : ℚ)⁻¹ + w)*v - 1| * (2*(b : ℚ)) < 1 at hclose
  change |w*v-1| * (b : ℚ) < 1
  have htri : |w*v-1| ≤ |((p : ℚ)⁻¹ + w)*v-1| + (p : ℚ)⁻¹*v := by
    calc
      _ = |(((p : ℚ)⁻¹+w)*v-1) - (p : ℚ)⁻¹*v| := by ring_nf
      _ ≤ _ := by simpa [abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) hv0)] using
        (abs_sub _ ((p : ℚ)⁻¹*v))
  have ht := mul_le_mul_of_nonneg_right htri (show (0 : ℚ) ≤ b from hb0.le)
  linarith

/-- Repeatedly erase a denominator above the current cutoff. When all remaining
denominators lie below it, integer separation forces equality. -/
private theorem extract_subsets (grid : H2) (B : ℕ → ℕ) (hzero : B 0 = 1)
    (hstep : ∀ n, B (n+1) = 2*B n + (2*(n+1)*B n)^(n+1)) (k : ℕ)
    (P Q : Finset ℕ) (hk : P.card + Q.card = k)
    (hP : ∀ p ∈ P, p.Prime) (hQ : ∀ q ∈ Q, q.Prime)
    (near : |(∑ p ∈ P, (p : ℚ)⁻¹)*(∑ q ∈ Q, (q : ℚ)⁻¹)-1| * (B k : ℚ) < 1) :
    ∃ U ⊆ P, ∃ V ⊆ Q, (∑ p ∈ U, (p : ℚ)⁻¹)*(∑ q ∈ V, (q : ℚ)⁻¹) = 1 := by
  have hpos (j : ℕ) : 0 < B j := by
    induction j with
    | zero => omega
    | succ j ih => rw [hstep]; omega
  induction k generalizing P Q with
  | zero =>
    have he : P = ∅ := card_eq_zero.mp (by omega)
    simp [he, hzero] at near
  | succ n ih =>
    let M := 2*(n+1)*B n
    let s (T : Finset ℕ) := ∑ p ∈ T, (p : ℚ)⁻¹
    change |s P * s Q - 1| * (B (n+1) : ℚ) < 1 at near
    have small (u : ℕ) (hu : u ≤ B (n+1)) : |s P*s Q-1| * u < 1 :=
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) (abs_nonneg _)).trans_lt near
    have h2b : |s P*s Q-1| * (2*B n : ℕ) < 1 :=
      small _ (by rw [hstep]; omega)
    by_cases hpbig : ∃ p ∈ P, M < p
    · obtain ⟨p, hp, hbig⟩ := hpbig
      have hcard : 0 < P.card := card_pos.mpr ⟨p,hp⟩
      have he : (P.erase p).card + Q.card = n := by rw [card_erase_of_mem hp]; omega
      obtain ⟨U, hU, V, hV, e⟩ := ih (P.erase p) Q he
        (fun i hi => hP i (mem_of_mem_erase hi)) hQ
        (erase_error P Q p (n+1) (B n) hp hQ (by omega) (hpos _) hbig h2b)
      exact ⟨U, hU.trans (erase_subset _ _), V, hV, e⟩
    by_cases hqbig : ∃ q ∈ Q, M < q
    · obtain ⟨q, hq, hbig⟩ := hqbig
      have hcard : 0 < Q.card := card_pos.mpr ⟨q,hq⟩
      have he : P.card + (Q.erase q).card = n := by rw [card_erase_of_mem hq]; omega
      have hswap : |s Q*s P-1| * (2*B n : ℕ) < 1 := by rwa [mul_comm (s Q)]
      have hn := erase_error Q P q (n+1) (B n) hq hP (by omega) (hpos _) hbig hswap
      rw [mul_comm (∑ i ∈ Q.erase q, (i : ℚ)⁻¹)] at hn
      obtain ⟨U, hU, V, hV, e⟩ := ih P (Q.erase q) he hP
        (fun i hi => hQ i (mem_of_mem_erase hi)) hn
      exact ⟨U, hU, V, hV.trans (erase_subset _ _), e⟩
    refine ⟨P, Subset.rfl, Q, Subset.rfl, grid P Q M
      (fun p hp => ⟨(hP p hp).pos, le_of_not_gt (fun h => hpbig ⟨p,hp,h⟩)⟩)
      (fun q hq => ⟨(hQ q hq).pos, le_of_not_gt (fun h => hqbig ⟨q,hq,h⟩)⟩) ?_⟩
    rw [hk, ← Nat.cast_pow]
    exact small _ (by rw [hstep]; dsimp [M]; omega)

theorem main : H1 → H2 → type_of% @Erdos307.erdos_307 := by
  let B : ℕ → ℕ := Nat.rec 1 (fun n b => 2*b + (2*(n+1)*b)^(n+1))
  rintro ⟨P,Q,hP,hQ,habove,hnear⟩ grid
  obtain ⟨U,hU,V,hV,hprod⟩ := extract_subsets grid B rfl (fun _ => rfl)
    (P.card + Q.card) P Q rfl hP hQ (by rw [abs_of_pos (sub_pos.mpr habove)]; exact hnear)
  exact ⟨U,V,fun p hp => hP p (hU hp),fun q hq => hQ q (hV hq),hprod.symm⟩

/-- At a fixed total cardinality every exact witness lies in an explicit finite box.
The same bound applies on the right by exchanging the two sets. -/
theorem exact_prime_bound (P Q : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹)*(∑ q ∈ Q, (q : ℚ)⁻¹) = 1) :
    let B : ℕ → ℕ := Nat.rec 1 (fun n b => 2*b + (2*(n+1)*b)^(n+1))
    let k := P.card + Q.card
    ∀ p ∈ P, p ≤ 2*k*B (k-1) := by
  let B : ℕ → ℕ := Nat.rec 1 (fun n b => 2*b + (2*(n+1)*b)^(n+1))
  let k := P.card + Q.card
  let s (T : Finset ℕ) := ∑ i ∈ T, (i : ℚ)⁻¹
  have hn (T : Finset ℕ) : 0 ≤ s T := sum_nonneg (fun _ _ => by positivity)
  have hmono {A C : Finset ℕ} (h : A ⊆ C) : s A ≤ s C :=
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
  change s P * s Q = 1 at heq
  have hv : 0 < s Q := lt_of_le_of_ne (hn _) (by
    intro h
    simp [← h] at heq)
  have hb (j : ℕ) : 0 < B j := by
    induction j with
    | zero => decide
    | succ j ih => change 0 < 2*B j + _; omega
  change ∀ p ∈ P, p ≤ 2*k*B (k-1)
  intro p hp
  by_contra! hlarge
  have hclose : |s P*s Q-1| * (2*B (k-1) : ℕ) < 1 := by simp [heq]
  have herr := erase_error P Q p k (B (k-1)) hp hQ (by dsimp [k]; omega) (hb _) hlarge hclose
  have hcard : 0 < P.card := card_pos.mpr ⟨p,hp⟩
  obtain ⟨U,hU,V,hV,hUV⟩ := extract_subsets bounded_denominator_gap B rfl (fun _ => rfl)
    (k-1) (P.erase p) Q (by rw [card_erase_of_mem hp]; dsimp [k]; omega)
    (fun i hi => hP i (mem_of_mem_erase hi)) hQ herr
  have hlt : s (P.erase p) < s P := by
    have hp0 : 0 < (p : ℚ) := by exact_mod_cast (hP p hp).pos
    have he := add_sum_erase P (fun i : ℕ => (i : ℚ)⁻¹) hp
    change (p : ℚ)⁻¹ + s (P.erase p) = s P at he
    linarith [inv_pos.mpr hp0]
  change s U*s V = 1 at hUV
  have hle := mul_le_mul (hmono hU) (hmono hV) (hn V) (hn (P.erase p))
  have hlt' := mul_lt_mul_of_pos_right hlt hv
  linarith

private theorem adjoin_prime (P Q : Finset ℕ)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹) = 1)
    (b : ℕ) :
    ∃ r : ℕ, r.Prime ∧ r ∉ P ∧
      let x := (∑ p ∈ insert r P, (p : ℚ)⁻¹) * (∑ q ∈ Q, (q : ℚ)⁻¹)
      1 < x ∧ (x-1)*(b : ℚ) < 1 := by
  let v := ∑ q ∈ Q, (q : ℚ)⁻¹
  have hv0 : 0 ≤ v := sum_nonneg (fun q _ => by positivity)
  have hv : 0 < v := lt_of_le_of_ne hv0 (by
    intro hz
    change (∑ p ∈ P, (p : ℚ)⁻¹) * v = 1 at heq
    simp [← hz] at heq)
  obtain ⟨N, hN⟩ := exists_nat_gt (v*b)
  obtain ⟨r, hr, hrp⟩ := Nat.exists_infinite_primes (max N (P.sup id + 1))
  have hn : N ≤ r := (le_max_left _ _).trans hr
  have hsup : P.sup id + 1 ≤ r := (le_max_right _ _).trans hr
  have hnew : r ∉ P := by
    intro hm
    have h := le_sup (f := id) hm
    change r ≤ P.sup id at h
    omega
  refine ⟨r,hrp,hnew,?_⟩
  dsimp only
  rw [sum_insert hnew, add_mul, heq]
  have hr0 : (0 : ℚ) < r := by exact_mod_cast hrp.pos
  change 1 < (r : ℚ)⁻¹*v + 1 ∧ ((r : ℚ)⁻¹*v + 1 - 1)*b < 1
  constructor
  · linarith [mul_pos (inv_pos.mpr hr0) hv]
  · rw [add_sub_cancel_right, mul_assoc, ← div_eq_inv_mul, div_lt_one hr0]
    exact hN.trans_le (by exact_mod_cast hn)

/-- An exact witness supplies the strict overestimate by adjoining one fresh prime. -/
theorem converse (P Q : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (hQ : ∀ q ∈ Q, q.Prime)
    (heq : (∑ p ∈ P, (p : ℚ)⁻¹)*(∑ q ∈ Q, (q : ℚ)⁻¹) = 1) : H1 := by
  let B : ℕ → ℕ := Nat.rec 1 (fun n b => 2*b + (2*(n+1)*b)^(n+1))
  obtain ⟨r,hr,hnew,hnear⟩ := adjoin_prime P Q heq (B (P.card + 1 + Q.card))
  refine ⟨insert r P,Q,?_,hQ,?_⟩
  · intro p hp
    rcases mem_insert.mp hp with rfl | h
    · exact hr
    · exact hP p h
  · change 1 < _ ∧ (_ - 1) * (Nat.cast (R := ℚ) (B ((insert r P).card + Q.card))) < 1
    rw [card_insert_of_notMem hnew]
    exact hnear

end Proof

end OMA.R_Erdos307_erdos_307_R3
