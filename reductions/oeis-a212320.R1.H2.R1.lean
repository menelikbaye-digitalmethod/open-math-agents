import OMAReductions.R_oeis_a212320_R1

/-!
# Two obstructions to distinct factorial residues

For primes greater than 5, a square root of 5 gives two consecutive factors
with product 1. A root of x³ − x = 1 gives three consecutive factors with
product 1, provided the factors lie strictly between 2 and the prime.
Each product therefore supplies equal factorial residues at distinct indices.
Quadratic reciprocity and a finite certificate leave the two nonsquare
classes modulo 5 at primes above 1000 without a cubic root. The cubic
discriminant forces each such prime to be a square modulo 23 as well.

The quadratic obstruction is due to Rokowska and Schinzel, “Sur un problème
de M. Erdős” (1960). See also T. Trudgian, arXiv:1310.6403, Section 1.

Credit: @lozeio and @alexbesp18
-/

namespace OMA.R_oeis_a212320_R1_H2_R1

open OMA.S_oeis_a212320 (pr)

-- The cubic discriminant lemmas below were contributed by @alexbesp18
-- in project notes 907968 and 907969, following Stickelberger–Swan.
open Polynomial

/-- The prime field already supplies all p roots of X^p−X in any extension. -/
private theorem fixed_from_prime_field {p : ℕ} [Fact p.Prime] {E : Type*}
    [Field E] [Algebra (ZMod p) E] [CharP E p] (x : E)
    (fixed : frobenius E p x = x) : ∃ y : ZMod p, algebraMap (ZMod p) E y = x := by
  classical
  have hp : p.Prime := Fact.out
  let f : E[X] := X ^ p - X
  have hd : f.natDegree = p := by
    have h : (X : E[X]).natDegree < (X ^ p : E[X]).natDegree := by
      simpa only [natDegree_X, natDegree_X_pow] using hp.one_lt
    simpa only [f, natDegree_X_pow] using natDegree_sub_eq_left_of_natDegree_lt h
  have hn : f ≠ 0 := by
    intro h
    have e : 0 = p := by simpa [h] using hd
    exact hp.ne_zero e.symm
  let roots := f.roots.toFinset
  let i := algebraMap (ZMod p) E
  have mem_roots_fixed (y : E) : y ∈ roots ↔ frobenius E p y = y := by
    simp only [roots, Multiset.mem_toFinset, Polynomial.mem_roots hn, Polynomial.IsRoot.def,
      f, eval_sub, eval_pow, eval_X, sub_eq_zero, frobenius_def]
  have hsize : roots.card ≤ p := by
    exact (Multiset.toFinset_card_le f.roots).trans ((Polynomial.card_roots' f).trans_eq hd)
  have hi (y : ZMod p) : frobenius E p (i y) = i y := by
    obtain ⟨n, rfl⟩ := ZMod.natCast_zmod_surjective y
    simp only [i, map_natCast]
  have hsubset : (Finset.univ.image i) ⊆ roots := by
    intro y hy
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hy
    exact (mem_roots_fixed _).mpr (hi z)
  have himage : (Finset.univ.image i).card = p := by
    rw [Finset.card_image_of_injective _ i.injective, Finset.card_univ, ZMod.card]
  have heq : Finset.univ.image i = roots :=
    Finset.eq_of_subset_of_card_le hsubset (hsize.trans_eq himage.symm)
  have hx : x ∈ Finset.univ.image i := by rw [heq]; exact (mem_roots_fixed x).mpr fixed
  obtain ⟨y, _, hy⟩ := Finset.mem_image.mp hx
  exact ⟨y, hy⟩

private theorem root_pair {E : Type*} [Field E] {a b : E}
    (ha : a ^ 3 - a - 1 = 0) (hb : b ^ 3 - b - 1 = 0) (hab : a ≠ b) :
    a ^ 2 + a * b + b ^ 2 - 1 = 0 := by
  have h : (a - b) * (a ^ 2 + a * b + b ^ 2 - 1) = 0 := by
    linear_combination ha - hb
  exact (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hab)

private theorem third_root {E : Type*} [Field E] {a b : E}
    (ha : a ^ 3 - a - 1 = 0) (hb : b ^ 3 - b - 1 = 0) (hab : a ≠ b) :
    (-a - b) ^ 3 - (-a - b) - 1 = 0 := by
  have h := root_pair ha hb hab
  linear_combination 2 * ha - hb - 3 * a * h

/-- The discriminant −23 must be a square when X³−X−1 has no root over the prime field. -/
private theorem cubic_root_of_nonsquare_discriminant (p : ℕ) (hp : p.Prime)
    (nonsquare : ¬ IsSquare (-23 : ZMod p)) : ∃ z : ZMod p, z ^ 3 - z - 1 = 0 := by
  classical
  letI : Fact p.Prime := ⟨hp⟩
  by_contra none
  let f : (ZMod p)[X] := X ^ 3 - X - 1
  have low : (X + 1 : (ZMod p)[X]).natDegree ≤ 1 := by
    simpa only [natDegree_X, natDegree_one, max_eq_left (show (0 : ℕ) ≤ 1 by decide)] using
      (natDegree_add_le (X : (ZMod p)[X]) 1)
  have deg : f.natDegree = 3 := by
    have h : (X + 1 : (ZMod p)[X]).natDegree < (X ^ 3 : (ZMod p)[X]).natDegree := by
      rw [natDegree_X_pow]
      exact low.trans_lt (by decide)
    simpa only [f, sub_sub, natDegree_X_pow] using natDegree_sub_eq_left_of_natDegree_lt h
  have irred : Irreducible f := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by rw [deg]; decide)
    intro y hy
    apply none
    exact ⟨y, by simpa only [Polynomial.IsRoot.def, f, eval_sub, eval_pow, eval_X, eval_one] using hy⟩
  letI : Fact (Irreducible f) := ⟨irred⟩
  let E := AdjoinRoot f
  let i := algebraMap (ZMod p) E
  letI : CharP E p := (CharP.charP_iff_prime_eq_zero (R := E) hp).mpr (by
    rw [← map_natCast i p, ZMod.natCast_self, map_zero])
  let phi := frobenius E p
  let a : E := AdjoinRoot.root f
  let b := phi a
  let c := phi b
  have ha : a ^ 3 - a - 1 = 0 := by
    simpa only [f, a, eval₂_sub, eval₂_pow, eval₂_X, eval₂_one] using AdjoinRoot.eval₂_root f
  have preserves (x : E) (hx : x ^ 3 - x - 1 = 0) : (phi x) ^ 3 - phi x - 1 = 0 := by
    simpa only [map_sub, map_pow, map_one, map_zero] using congrArg phi hx
  have hb : b ^ 3 - b - 1 = 0 := preserves a ha
  have hc : c ^ 3 - c - 1 = 0 := preserves b hb
  have not_fixed (x : E) (hx : x ^ 3 - x - 1 = 0) : phi x ≠ x := by
    intro fixed
    obtain ⟨y, hy⟩ := fixed_from_prime_field x fixed
    apply none
    refine ⟨y, i.injective ?_⟩
    change i (y ^ 3 - y - 1) = i 0
    change i y = x at hy
    rw [map_sub, map_sub, map_pow, map_one, map_zero, hy]
    exact hx
  have hab : a ≠ b := fun h => not_fixed a ha h.symm
  have hac : a ≠ c := by
    intro h
    apply not_fixed (-a - b) (third_root ha hb hab)
    rw [map_sub, map_neg]
    change -b - c = -a - b
    rw [← h]
    ring
  have qab := root_pair ha hb hab
  have qac := root_pair ha hc hac
  have hbc : b ≠ c := fun h => not_fixed b hb h.symm
  have sum0 : a + b + c = 0 := by
    have prod : (b - c) * (a + b + c) = 0 := by linear_combination qab - qac
    exact (mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr hbc)
  have sum2 : a * b + a * c + b * c = -1 := by
    linear_combination (a + b) * sum0 - qab
  have prod : a * b * c = 1 := by
    linear_combination a * sum2 - a ^ 2 * sum0 + ha
  have cycle : phi c = a := by
    have rot : b + c + phi c = 0 := by
      simpa only [map_add, map_zero] using congrArg phi sum0
    linear_combination rot - sum0
  let delta := (a - b) * (b - c) * (c - a)
  have dfix : phi delta = delta := by
    change phi ((a - b) * (b - c) * (c - a)) = _
    simp only [map_mul, map_sub]
    change (b - c) * (c - phi c) * (phi c - b) = (a - b) * (b - c) * (c - a)
    rw [cycle]
    ac_rfl
  have discr : delta ^ 2 = -23 := by
    have formula : delta ^ 2 = (a + b + c) ^ 2 * (a * b + a * c + b * c) ^ 2 -
        4 * (a * b + a * c + b * c) ^ 3 - 4 * (a + b + c) ^ 3 * (a * b * c) -
        27 * (a * b * c) ^ 2 + 18 * (a + b + c) * (a * b + a * c + b * c) * (a * b * c) := by
      dsimp only [delta]
      ring
    rw [sum0, sum2, prod] at formula
    norm_num at formula
    exact formula
  obtain ⟨s, hs⟩ := fixed_from_prime_field delta dfix
  apply nonsquare
  refine ⟨s, i.injective ?_⟩
  calc
    i (-23 : ZMod p) = (-23 : E) := by
      have cast23 : i (23 : ZMod p) = (23 : E) := by
        simpa only [Nat.cast_ofNat] using map_natCast i (23 : ℕ)
      rw [map_neg, cast23]
    _ = delta * delta := by simpa only [pow_two] using discr.symm
    _ = i (s * s) := by rw [map_mul, hs]

private theorem square_mod_twenty_three {p : ℕ} [Fact p.Prime] (h4 : p % 4 = 1)
    (hn : ¬ ∃ x : ZMod p, x ^ 3 - x = 1) : IsSquare (p : ZMod 23) := by
  have hs : IsSquare (-23 : ZMod p) := by
    by_contra h
    obtain ⟨x, hx⟩ := cubic_root_of_nonsquare_discriminant p Fact.out h
    exact hn ⟨x, sub_eq_zero.mp hx⟩
  have hneg : IsSquare (-1 : ZMod p) := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega)
  have hpos : IsSquare ((23 : ℕ) : ZMod p) := by simpa using hneg.mul hs
  let _ : Fact (Nat.Prime 23) := ⟨by decide⟩
  exact (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 23 ≠ 2)).mp hpos

private theorem gap_two {p : ℕ} [Fact p.Prime] (hp : 6 < p)
    (hs : IsSquare (5 : ZMod p)) :
    ¬ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p) := by
  obtain ⟨s, hs⟩ := hs
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro hz
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp hz)
  let t : ZMod p := (s - 1) / 2
  have ht : t * (t + 1) = 1 := by
    dsimp [t]
    field_simp
    linear_combination -hs
  have hmod : t.val * (t.val + 1) % p = 1 % p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    push_cast
    simpa using ht
  have hlo : 3 ≤ t.val := by
    by_contra! h
    have h0 : t.val = 0 ∨ t.val = 1 ∨ t.val = 2 := by omega
    rcases h0 with h | h | h <;> rw [h] at hmod <;> norm_num at hmod
    all_goals simp_all [Nat.mod_eq_of_lt (show 1 < p by omega),
      Nat.mod_eq_of_lt (show 2 < p by omega), Nat.mod_eq_of_lt (show 6 < p by omega)]
  have hhi : t.val + 1 < p := by
    have hv := t.val_lt
    by_contra! h
    have he : t.val + 1 = p := by omega
    rw [he, Nat.mul_mod_left, Nat.mod_eq_of_lt (by omega)] at hmod
    contradiction
  let k := t.val - 1
  have hk : k + 1 = t.val := by dsimp [k]; omega
  have hfac : (k + 2).factorial % p = k.factorial % p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have htt : (k : ZMod p) + 1 = t := by
      simpa using congrArg (fun i : ℕ => (i : ZMod p)) hk
    calc
      _ = (((k : ZMod p) + 1) * (((k : ZMod p) + 1) + 1)) * (k.factorial : ZMod p) := by ring
      _ = _ := by rw [htt, ht, one_mul]
  intro hi
  have hcontra := hi (x₁ := k + 2) (x₂ := k) (by constructor <;> dsimp [k] <;> omega)
    (by constructor <;> dsimp [k] <;> omega) hfac
  omega

private theorem square_five {p : ℕ} [Fact p.Prime] (hp : p % 4 = 1)
    (h : p % 5 = 1 ∨ p % 5 = 4) : IsSquare (5 : ZMod p) := by
  let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  change IsSquare ((5 : ℕ) : ZMod p)
  apply (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one hp (by decide : 5 ≠ 2)).mpr
  rcases h with h | h
  · refine ⟨1, ?_⟩
    have hv : (p : ZMod 5) = (1 : ℕ) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa using h)
    simpa using hv
  · refine ⟨2, ?_⟩
    have hv : (p : ZMod 5) = (4 : ℕ) := (ZMod.natCast_eq_natCast_iff' _ _ _).mpr (by simpa using h)
    norm_num at hv ⊢
    exact hv
private theorem gap_three {p : ℕ} [Fact p.Prime] (hp : 24 < p)
    {x : ZMod p} (hx : x ^ 3 - x = 1) :
    ¬ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p) := by
  have hhi : x.val + 1 < p := by
    have hv := x.val_lt
    by_contra! h
    have he : x.val + 1 = p := by omega
    have he' := congrArg (fun n : ℕ => (n : ZMod p)) he
    push_cast at he'
    simp at he'
    have : x = -1 := by linear_combination he'
    rw [this] at hx
    norm_num at hx
  have hlo : 4 ≤ x.val := by
    by_contra! h
    have hv : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 := by omega
    have hcast := (ZMod.natCast_zmod_val x).symm
    rcases hv with h | h | h | h <;> rw [h] at hcast <;> rw [hcast] at hx
    · norm_num at hx
    · norm_num at hx
    · have he : (5 : ZMod p) = 0 := by linear_combination hx
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 5 p).mp he)
    · have he : (23 : ZMod p) = 0 := by linear_combination hx
      exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega) ((ZMod.natCast_eq_zero_iff 23 p).mp he)
  let k := x.val - 2
  have hk : k + 2 = x.val := by dsimp [k]; omega
  have hfac : (k + 3).factorial % p = k.factorial % p := by
    apply (ZMod.natCast_eq_natCast_iff' _ _ _).mp
    rw [Nat.factorial_succ, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    have hkk : (k : ZMod p) + 2 = x := by
      simpa using congrArg (fun n : ℕ => (n : ZMod p)) hk
    calc
      _ = ((((k : ZMod p) + 2) ^ 3 - ((k : ZMod p) + 2)) * (k.factorial : ZMod p)) := by ring
      _ = _ := by rw [hkk, hx, one_mul]
  intro hi
  have hcontra := hi (x₁ := k + 3) (x₂ := k) (by constructor <;> dsimp [k] <;> omega)
    (by constructor <;> dsimp [k] <;> omega) hfac
  omega

private theorem small {p : ℕ} (hlim : p < 1001) (hpp : p.Prime)
    (hc : p % 20 = 13 ∨ p % 20 = 17) :
    ¬ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p) := by
  let triples : List (ℕ × ℕ × ℕ) :=
    [(13, 4, 9), (17, 3, 6), (37, 6, 13), (53, 2, 12), (73, 4, 8),
     (97, 15, 19), (113, 2, 11), (137, 3, 12), (157, 13, 19), (173, 10, 15),
     (193, 27, 37), (197, 3, 9), (233, 21, 25), (257, 14, 22), (277, 17, 43),
     (293, 17, 26), (313, 4, 19), (317, 10, 21), (337, 7, 27), (353, 2, 15),
     (373, 5, 14), (397, 36, 45), (433, 16, 34), (457, 12, 48), (557, 8, 40),
     (577, 23, 49), (593, 19, 39), (613, 30, 38), (617, 6, 37), (653, 22, 34),
     (673, 16, 25), (677, 9, 21), (733, 35, 40), (757, 24, 51), (773, 32, 57),
     (797, 51, 63), (853, 30, 38), (857, 11, 52), (877, 84, 100), (937, 23, 40),
     (953, 19, 23), (977, 17, 20), (997, 54, 72)]
  let check (q : ℕ) : Bool :=
    if q.Prime then
      triples.any fun (r, i, j) =>
        q == r && decide (1 < i ∧ i < j ∧ j < q ∧ i.factorial % q = j.factorial % q)
    else true
  have cert : (List.range 50).all (fun k => check (20 * k + 13) && check (20 * k + 17)) = true := by
    decide +kernel
  have hq : p / 20 < 50 := by omega
  have hb := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp cert (p / 20) (List.mem_range.mpr hq))
  have h : check p = true := by
    rcases hc with hc | hc
    · have hre : 20 * (p / 20) + 13 = p := by omega
      simpa only [hre] using hb.1
    · have hre : 20 * (p / 20) + 17 = p := by omega
      simpa only [hre] using hb.2
  simp only [check, if_pos hpp] at h
  obtain ⟨⟨q, i, j⟩, _, ht⟩ := List.any_eq_true.mp h
  obtain ⟨_, he⟩ := Bool.and_eq_true_iff.mp ht
  have hpair : 1 < i ∧ i < j ∧ j < p ∧ i.factorial % p = j.factorial % p :=
    of_decide_eq_true he
  obtain ⟨hi, hij, hj, heq⟩ := hpair
  intro hinj
  have := hinj (x₁ := i) (x₂ := j) ⟨hi, by omega⟩ ⟨by omega, hj⟩ heq
  omega

/-- The remaining primes congruent to 2 modulo 5. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p % 4 = 1 → p % 5 = 2 →
    IsSquare (p : ZMod 23) → (∀ x : ZMod p, x ^ 3 - x ≠ 1) →
    ¬ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p)

/-- The remaining primes congruent to 3 modulo 5. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 1000 < p → p % 4 = 1 → p % 5 = 3 →
    IsSquare (p : ZMod 23) → (∀ x : ZMod p, x ^ 3 - x ≠ 1) →
    ¬ Set.InjOn (fun k : ℕ => k.factorial % p) (Set.Ioo 1 p)

theorem main : H1 → H2 → OMA.R_oeis_a212320_R1.H2 := by
  intro h₁ h₂ n hn h4
  have hp : (pr n).Prime := Nat.prime_nth_prime _
  let _ : Fact (pr n).Prime := ⟨hp⟩
  have h7 : 7 ≤ pr n := by
    have h := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
      (show 3 ≤ n - 1 by omega)
    simpa [pr, Nat.nth_prime_three_eq_seven] using h
  by_cases hs : IsSquare (5 : ZMod (pr n))
  · exact gap_two h7 hs
  have hr0 : pr n % 5 ≠ 0 := by
    intro h
    have := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  have hr14 : ¬ (pr n % 5 = 1 ∨ pr n % 5 = 4) := fun h => hs (square_five h4 h)
  have hclasses : pr n % 5 = 2 ∨ pr n % 5 = 3 := by omega
  by_cases hlim : pr n < 1001
  · exact small hlim hp (by omega)
  by_cases hc : ∃ x : ZMod (pr n), x ^ 3 - x = 1
  · obtain ⟨x, hx⟩ := hc
    exact gap_three (by omega) hx
  have h23 := square_mod_twenty_three h4 hc
  rcases hclasses with h | h
  · exact h₁ _ hp (by omega) h4 h h23 (by simpa using hc)
  · exact h₂ _ hp (by omega) h4 h h23 (by simpa using hc)

end OMA.R_oeis_a212320_R1_H2_R1
