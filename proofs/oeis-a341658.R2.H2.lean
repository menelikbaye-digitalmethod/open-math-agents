import OMAReductions.R_oeis_a341658_R2

namespace A341658Sieve

private def triple {R : Type*} [CommRing R] (x : R) : R :=
  (24*x+5)*(6*x+1)*(4*x+1)

private noncomputable def count (m : ℕ) : ℕ := Nat.card {x : ZMod m // IsUnit (triple x)}

private theorem count_mul {m n : ℕ} (h : m.Coprime n) : count (m*n) = count m * count n := by
  let e := ZMod.chineseRemainder h
  have equiv : {x : ZMod (m*n) // IsUnit (triple x)} ≃
      {x : ZMod m // IsUnit (triple x)} × {x : ZMod n // IsUnit (triple x)} := by
    refine (e.toEquiv.subtypeEquiv (q := fun z => IsUnit (triple z.1) ∧ IsUnit (triple z.2)) ?_).trans
      (Equiv.subtypeProdEquivProd (p := fun x : ZMod m => IsUnit (triple x))
        (q := fun x : ZMod n => IsUnit (triple x)))
    intro x
    rw [← isUnit_map_iff e (triple x)]
    simp only [triple, map_mul, map_add, map_ofNat, map_one, Prod.isUnit_iff]
    rfl
  exact (Nat.card_congr equiv).trans (Nat.card_prod _ _)

private theorem prime_filter (p : ℕ) [Fact p.Prime] :
    count p = (Finset.univ.filter (fun x : ZMod p => triple x ≠ 0)).card := by
  let s := Finset.univ.filter (fun x : ZMod p => triple x ≠ 0)
  apply (Nat.card_congr (Equiv.subtypeEquiv (q := fun x => x ∈ s) (Equiv.refl _) ?_)).trans
    (Nat.card_eq_finsetCard s)
  intro x
  simp [s, isUnit_iff_ne_zero]

private theorem count_large_prime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : count p = p - 3 := by
  let _ : Fact p.Prime := ⟨hp⟩
  have hc (a : ℕ) (apos : 0 < a) (small : a < p) : (a : ZMod p) ≠ 0 := by
    intro h
    exact (Nat.le_of_dvd apos ((ZMod.natCast_eq_zero_iff _ _).mp h)).not_gt small
  have h2 : (2 : ZMod p) ≠ 0 := hc 2 (by decide) (by omega)
  have h3 : (3 : ZMod p) ≠ 0 := hc 3 (by decide) (by omega)
  have h4 : (4 : ZMod p) ≠ 0 := hc 4 (by decide) (by omega)
  have h6 : (6 : ZMod p) ≠ 0 := by
    convert mul_ne_zero h2 h3 using 1; norm_num
  have h24 : (24 : ZMod p) ≠ 0 := by
    convert mul_ne_zero h4 h6 using 1; norm_num
  let b : Finset (ZMod p) := {-5, -4, -6}
  have hb : b.card = 3 := by
    have ne₁ : (-5 : ZMod p) ≠ -4 := by
      intro h; apply one_ne_zero (α := ZMod p); linear_combination -h
    have ne₂ : (-5 : ZMod p) ≠ -6 := by
      intro h; apply one_ne_zero (α := ZMod p); linear_combination h
    have ne₃ : (-4 : ZMod p) ≠ -6 := by
      intro h; apply h2; linear_combination h
    simp [b, ne₁, ne₂, ne₃]
  let e : ZMod p ≃ ZMod p := Equiv.mulLeft₀ (24 : ZMod p) h24
  have equiv : {x : ZMod p // IsUnit (triple x)} ≃ ↥bᶜ := by
    refine e.subtypeEquiv ?_
    intro x
    have eq₁ : 24*x = -5 ↔ 24*x+5=0 := by constructor <;> intro h <;> linear_combination h
    have eq₂ : 24*x = -4 ↔ 6*x+1=0 := by
      constructor
      · intro h
        have h' : (4 : ZMod p)*(6*x+1) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h').resolve_left h4
      · intro h; linear_combination 4*h
    have eq₃ : 24*x = -6 ↔ 4*x+1=0 := by
      constructor
      · intro h
        have h' : (6 : ZMod p)*(4*x+1) = 0 := by linear_combination h
        exact (mul_eq_zero.mp h').resolve_left h6
      · intro h; linear_combination 6*h
    change IsUnit (triple x) ↔ 24*x ∈ bᶜ
    simp only [isUnit_iff_ne_zero, triple, mul_eq_zero, ne_eq, b, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton, eq₁, eq₂, eq₃]
    tauto
  calc
    count p = Nat.card ↥bᶜ := Nat.card_congr equiv
    _ = (bᶜ).card := Nat.card_eq_finsetCard _
    _ = p-3 := by rw [Finset.card_compl, ZMod.card, hb]

private theorem count_prime {p : ℕ} (hp : p.Prime) :
    count p = if p = 2 ∨ p = 3 then 2 else p - 3 := by
  by_cases small : p = 2 ∨ p = 3
  · rw [if_pos small]
    rcases small with rfl | rfl <;> rw [prime_filter] <;> decide
  · rw [if_neg small]
    apply count_large_prime hp
    have two := hp.two_le
    have four : p ≠ 4 := fun h => by subst p; exact (by decide : ¬ Nat.Prime 4) hp
    omega

/-- Exact number of residues where the product of the three forms is a unit. -/
theorem squarefree_count {M : ℕ} (hM : Squarefree M) :
    Nat.card {x : ZMod M // IsUnit ((24*x+5)*(6*x+1)*(4*x+1))} =
      ∏ p ∈ M.primeFactors, (if p = 2 ∨ p = 3 then 2 else p-3) := by
  change count M = _
  have products (s : Finset ℕ) (hs : ∀ p ∈ s, Nat.Prime p) :
      count (∏ p ∈ s, p) = ∏ p ∈ s, (if p = 2 ∨ p = 3 then 2 else p-3) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.prod_empty]
      have _ : Unique {x : ZMod 1 // IsUnit (triple x)} := by
        letI : Nonempty {x : ZMod 1 // IsUnit (triple x)} := ⟨⟨0, by
          have h : triple (0 : ZMod 1) = 1 := Subsingleton.elim _ _
          rw [h]; exact isUnit_one⟩⟩
        exact uniqueOfSubsingleton (Classical.choice inferInstance)
      exact Nat.card_unique
    | insert p s hn ih =>
      have hP := hs p (by simp)
      have hS (q : ℕ) (hq : q ∈ s) := hs q (Finset.mem_insert_of_mem hq)
      have cop : p.Coprime (∏ q ∈ s, q) := Nat.Coprime.prod_right fun q hq =>
        (Nat.coprime_primes hP (hS q hq)).2 (fun eq => hn (eq ▸ hq))
      rw [Finset.prod_insert hn, Finset.prod_insert hn, count_mul cop, count_prime hP, ih hS]
  simpa only [Nat.prod_primeFactors_of_squarefree hM] using
    products M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)

end A341658Sieve

theorem OMA.solution : OMA.R_oeis_a341658_R2.H2 := by
  intro M hM
  exact A341658Sieve.squarefree_count hM
