import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1

/-!
# Descendants of a prime in the unitary divisor sum

Follow an edge from `s` to each prime in `S` dividing `1 + s`. For the descendants
`T` of a root `x`, including the root, put `E = ∑ s ∈ T, v₂(1 + s)`. The balance
equation gives a divisor `d` of the odd core `c` such that

    ∏ s ∈ T, (1 + s) = (2^E * d) * ∏ s ∈ T.erase x, s,
    x < 2^E * d ≤ 2*x.

The first step bounds the number of descendants of the smaller child at the fork.
The second bounds the individual valuations for sets of bounded size satisfying
these product constraints.

Credit: @yuka30240
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1

open scoped BigOperators Classical

private theorem child_lt {l s : ℕ} (hl : l.Prime) (hl3 : 3 ≤ l)
    (hs : s.Prime) (hs3 : 3 ≤ s) (hd : l ∣ 1 + s) : l < s := by
  have he : 2 ∣ 1 + s := by
    simpa [add_comm] using even_iff_two_dvd.mp ((hs.odd_of_ne_two (by omega)).add_one)
  have hcop := Nat.coprime_two_left.mpr (hl.odd_of_ne_two (by omega))
  have := Nat.le_of_dvd (show 0 < 1 + s by omega) (hcop.mul_dvd_of_dvd_of_dvd he hd)
  omega

private theorem reachable_mem_le {S : Finset ℕ} {x z : ℕ} (hx : x ∈ S)
    (h : Relation.ReflTransGen (fun s l : ℕ => l ∈ S ∧ l < s ∧ l ∣ 1 + s) x z) :
    z ∈ S ∧ z ≤ x := by
  induction h with
  | refl => exact ⟨hx, le_rfl⟩
  | tail _ edge ih => exact ⟨edge.1, edge.2.1.le.trans ih.2⟩

/-- Among the primes of `S`, the ones in the shifted product are exactly the
non-root descendants. The last edge of a path supplies each such prime. -/
private theorem descendant_support {S : Finset ℕ} {x : ℕ} (hx : x ∈ S)
    (hS : ∀ s ∈ S, s.Prime ∧ 3 ≤ s) :
    let T := S.filter (Relation.ReflTransGen
      (fun s l : ℕ => l ∈ S ∧ l < s ∧ l ∣ 1 + s) x)
    ∀ z ∈ S, z ∣ (∏ s ∈ T, (1 + s)) ↔ z ∈ T.erase x := by
  intro T z hz
  constructor
  · intro hd
    obtain ⟨s, hsT, hzs⟩ := (Prime.dvd_finsetProd_iff (hS z hz).1.prime _).mp hd
    obtain ⟨hs, path⟩ := Finset.mem_filter.mp hsT
    have hlt := child_lt (hS z hz).1 (hS z hz).2 (hS s hs).1 (hS s hs).2 hzs
    have hzx := hlt.trans_le (reachable_mem_le hx path).2
    exact Finset.mem_erase.mpr ⟨hzx.ne, Finset.mem_filter.mpr ⟨hz, path.tail ⟨hz, hlt, hzs⟩⟩⟩
  · intro h
    obtain ⟨hne, hzT⟩ := Finset.mem_erase.mp h
    obtain ⟨s, path, edge⟩ := (Finset.mem_filter.mp hzT).2.cases_tail.resolve_left hne
    have hsT : s ∈ T := Finset.mem_filter.mpr ⟨(reachable_mem_le hx path).1, path⟩
    exact edge.2.2.trans (Finset.dvd_prod_of_mem (fun s => 1 + s) hsT)

private theorem shift_product_le {b : ℕ} {S : Finset ℕ} (hb : b ≠ 0)
    (hbal : (∏ z ∈ b.primeFactors, (1 + z ^ b.factorization z)) * (∏ s ∈ S, (1 + s)) =
      2 * b * (∏ s ∈ S, s)) :
    (∏ s ∈ S, (1 + s)) ≤ 2 * (∏ s ∈ S, s) := by
  have hu : b ≤ ∏ z ∈ b.primeFactors, (1 + z ^ b.factorization z) :=
    (Nat.prod_primeFactors_pow_factorization hb).le.trans
      (Finset.prod_le_prod' fun _ _ => Nat.le_add_left _ _)
  apply Nat.le_of_mul_le_mul_left (c := b) _ (Nat.pos_of_ne_zero hb)
  calc
    _ ≤ _ := Nat.mul_le_mul_right _ hu
    _ = 2 * b * (∏ s ∈ S, s) := hbal
    _ = _ := by ac_rfl

/-- An upper bound for the product of abundance ratios descends to subsets,
since every omitted ratio is at least one. -/
private theorem subset_shift_le {S T : Finset ℕ} (hT : T ⊆ S)
    (hpos : ∀ s ∈ S, 0 < s) (hle : (∏ s ∈ S, (1 + s)) ≤ 2 * (∏ s ∈ S, s)) :
    (∏ s ∈ T, (1 + s)) ≤ 2 * (∏ s ∈ T, s) := by
  have hP : 0 < ∏ s ∈ S \ T, s :=
    Finset.prod_pos fun s hs => hpos s (Finset.mem_sdiff.mp hs).1
  apply Nat.le_of_mul_le_mul_left (c := ∏ s ∈ S \ T, s) _ hP
  calc
    _ ≤ (∏ s ∈ S \ T, (1 + s)) * (∏ s ∈ T, (1 + s)) :=
      Nat.mul_le_mul_right _ (Finset.prod_le_prod' fun _ _ => Nat.le_add_left _ _)
    _ = _ := Finset.prod_sdiff hT
    _ ≤ 2 * (∏ s ∈ S, s) := hle
    _ = _ := by rw [← Finset.prod_sdiff (f := fun s : ℕ => s) hT]; ac_rfl

/-- Cancel the non-root prime factors. The quotient divides the even component
times `c`, and its odd part therefore divides `c`. -/
theorem subtree_balance {S T : Finset ℕ} {x a c : ℕ} (hT : T ⊆ S) (hx : x ∈ T)
    (hS : ∀ s ∈ S, s.Prime ∧ 3 ≤ s)
    (hdvd : (∏ s ∈ S, (1 + s)) ∣ 2 ^ (a + 1) * c * (∏ s ∈ S, s))
    (hle : (∏ s ∈ S, (1 + s)) ≤ 2 * (∏ s ∈ S, s))
    (hsupp : ∀ z ∈ S, z ∣ (∏ s ∈ T, (1 + s)) ↔ z ∈ T.erase x) :
    let E := ∑ s ∈ T, (1 + s).factorization 2
    ∃ d : ℕ, d ∣ c ∧ (∏ s ∈ T, (1 + s)) = (2 ^ E * d) * (∏ s ∈ T.erase x, s) ∧
      x < 2 ^ E * d ∧ 2 ^ E * d ≤ 2 * x := by
  intro E
  let R := T.erase x
  let P := ∏ s ∈ R, s
  let A := ∏ s ∈ T, (1 + s)
  have hR : R ⊆ S := (Finset.erase_subset x T).trans hT
  have hPpos : 0 < P := Finset.prod_pos fun s hs => (hS s (hR hs)).1.pos
  have hApos : 0 < A := Finset.prod_pos fun s _ => Nat.add_pos_left Nat.one_pos s
  have hRA : R ⊆ A.primeFactors := fun s hs =>
    Nat.mem_primeFactors.mpr ⟨(hS s (hR hs)).1, (hsupp s (hR hs)).mpr hs, hApos.ne'⟩
  have hPA : P ∣ A := (Finset.prod_dvd_prod_of_subset _ _ (fun s : ℕ => s) hRA).trans
    (Nat.prod_primeFactors_dvd A)
  have hcop : Nat.Coprime A (∏ s ∈ S \ R, s) := by
    apply Nat.coprime_prod_right_iff.mpr
    intro s hs
    obtain ⟨hsS, hsR⟩ := Finset.mem_sdiff.mp hs
    exact ((hS s hsS).1.coprime_iff_not_dvd.mpr fun hd => hsR ((hsupp s hsS).mp hd)).symm
  have hAc : A ∣ 2 ^ (a + 1) * c * P := by
    apply hcop.dvd_of_dvd_mul_left
    have h := (Finset.prod_dvd_prod_of_subset T S (fun s => 1 + s) hT).trans hdvd
    rw [← Finset.prod_sdiff (f := fun s : ℕ => s) hR] at h
    simpa only [P, A, mul_assoc, mul_left_comm, mul_comm] using h
  obtain ⟨k, hk⟩ := hPA
  have hkpos : 0 < k := by
    by_contra! hz
    have hk0 : k = 0 := by omega
    simp [hk0] at hk
    omega
  have hkdiv : k ∣ 2 ^ (a + 1) * c := by
    apply Nat.dvd_of_mul_dvd_mul_left hPpos
    rw [← hk, Nat.mul_comm P]
    exact hAc
  have hPodd : ¬ 2 ∣ P := by
    intro hd
    obtain ⟨s, hs, h2s⟩ := (Prime.dvd_finsetProd_iff Nat.prime_two.prime _).mp hd
    have hs' := hS s (hR hs)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hs'.1).mp h2s
    omega
  have hEval : k.factorization 2 = E := calc
    k.factorization 2 = (P * k).factorization 2 := by
      rw [Nat.factorization_mul hPpos.ne' hkpos.ne', Finsupp.coe_add, Pi.add_apply,
        Nat.factorization_eq_zero_of_not_dvd hPodd, zero_add]
    _ = A.factorization 2 := by rw [hk]
    _ = E := Nat.factorization_prod_apply fun s _ => by omega
  let d := ordCompl[2] k
  have hdc : d ∣ c := ((Nat.coprime_ordCompl Nat.prime_two hkpos.ne').symm.pow_right (a + 1))
    |>.dvd_of_dvd_mul_left ((Nat.ordCompl_dvd k 2).trans hkdiv)
  have hfactor : 2 ^ E * d = k := by
    rw [← hEval]
    exact Nat.ordProj_mul_ordCompl_eq_self k 2
  refine ⟨d, hdc, ?_⟩
  rw [hfactor]
  have hAk : A = k * P := hk.trans (Nat.mul_comm P k)
  refine ⟨hAk, Nat.lt_of_mul_lt_mul_right (a := P) ?_, (Nat.mul_le_mul_right_iff hPpos).mp ?_⟩
  · calc
      x * P < (1 + x) * P := Nat.mul_lt_mul_of_pos_right (by omega) hPpos
      _ ≤ (1 + x) * (∏ s ∈ R, (1 + s)) :=
        Nat.mul_le_mul_left _ (Finset.prod_le_prod' fun _ _ => Nat.le_add_left _ _)
      _ = A := Finset.mul_prod_erase T (fun s => 1 + s) hx
      _ = _ := hAk
  · calc
      k * P = A := hAk.symm
      _ ≤ 2 * (∏ s ∈ T, s) := subset_shift_le hT (fun s hs => (hS s hs).1.pos) hle
      _ = (2 * x) * P := by rw [← Finset.mul_prod_erase T (fun s => s) hx]; exact (mul_assoc ..).symm

/-- Bound the number of distinct primes reached from the smaller child. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ z ∈ c.primeFactors, 2 ≤ c.factorization z) → ∃ N : ℕ,
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ z ∈ b.primeFactors, (1 + z ^ b.factorization z)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ z ∈ S, z.Prime ∧ ¬ z ∣ b) →
      u * (∏ z ∈ S, (1 + z)) = 2 * b * (∏ z ∈ S, z) →
      ∀ w ∈ S, w ∣ 2 ^ a + 1 → ∀ q ∈ S, q ∣ 1 + w →
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r →
      (∃ t ∈ S, t ≠ p ∧ t ≠ r ∧ 2 * p * r * t ∣ 1 + q) →
      let T := S.filter (Relation.ReflTransGen
        (fun s l : ℕ => l ∈ S ∧ l < s ∧ l ∣ 1 + s) (min p r))
      T.card ≤ N

/-- Bound the individual valuations under a fixed cardinality cap and the
exact subtree product equation. No paths need to be constructed in this step. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ z ∈ c.primeFactors, 2 ≤ c.factorization z) → ∀ N : ℕ, ∃ V : ℕ,
    ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ z ∈ b.primeFactors, (1 + z ^ b.factorization z)
      5 ≤ a → 5 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ z ∈ S, z.Prime ∧ ¬ z ∣ b) →
      u * (∏ z ∈ S, (1 + z)) = 2 * b * (∏ z ∈ S, z) →
      ∀ w ∈ S, w ∣ 2 ^ a + 1 → ∀ q ∈ S, q ∣ 1 + w →
      ∀ p ∈ S, ∀ r ∈ S, p ≠ r →
      (∃ t ∈ S, t ≠ p ∧ t ≠ r ∧ 2 * p * r * t ∣ 1 + q) →
      let x := min p r
      ∀ T : Finset ℕ, T ⊆ S → x ∈ T → (∀ s ∈ T, s ≤ x) → T.card ≤ N →
        ∀ d : ℕ, d ∣ c →
          let E := ∑ s ∈ T, (1 + s).factorization 2
          (∏ s ∈ T, (1 + s)) = (2 ^ E * d) * (∏ s ∈ T.erase x, s) →
          x < 2 ^ E * d → 2 ^ E * d ≤ 2 * x →
          ∀ s ∈ T, (1 + s).factorization 2 ≤ V

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1.H1 := by
  intro h1 h2 c hc hpower
  obtain ⟨N, hN⟩ := h1 c hc hpower
  obtain ⟨V, hV⟩ := h2 c hc hpower N
  refine ⟨2 ^ (N * V) * c, ?_⟩
  intro a S b u ha hcard hI hS hbal q hq _ p r _ _ hp hr hpr ht _ _ _ _ hw
  obtain ⟨t, htS, _, htp, htr, _, htriple, _, _⟩ := ht
  obtain ⟨w, hwS, _, _, _, hqw, _, hwseed⟩ := hw
  have hfork : ∃ t ∈ S, t ≠ p ∧ t ≠ r ∧ 2 * p * r * t ∣ 1 + q := ⟨t, htS, htp, htr, htriple⟩
  let x := min p r
  let T := S.filter (Relation.ReflTransGen (fun s l : ℕ => l ∈ S ∧ l < s ∧ l ∣ 1 + s) x)
  have hxS : x ∈ S := by
    rcases le_total p r with h | h
    · simpa [x, min_eq_left h] using hp
    · simpa [x, min_eq_right h] using hr
  have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, .refl⟩
  have hTS : T ⊆ S := Finset.filter_subset _ _
  have hprime : ∀ s ∈ S, s.Prime ∧ 3 ≤ s := fun s hs =>
    ⟨(hS s hs).1, (Finset.mem_Icc.mp (hI hs)).1⟩
  have hmax : ∀ s ∈ T, s ≤ x := fun _ hs => (reachable_mem_le hxS (Finset.mem_filter.mp hs).2).2
  have hcpos : 0 < c := by obtain ⟨j, hj⟩ := hc; omega
  have hb : b ≠ 0 := Nat.mul_ne_zero (by positivity) hcpos.ne'
  have hdiv : (∏ s ∈ S, (1 + s)) ∣ 2 ^ (a + 1) * c * (∏ s ∈ S, s) := by
    have heq : u * (∏ s ∈ S, (1 + s)) = 2 ^ (a + 1) * c * (∏ s ∈ S, s) := by
      rw [hbal, pow_succ]
      dsimp only [b]
      ring
    exact heq ▸ Nat.dvd_mul_left _ u
  obtain ⟨d, hdc, heq, hlo, hhi⟩ :=
    subtree_balance hTS hxT hprime hdiv (shift_product_le hb hbal) (descendant_support hxS hprime)
  have hsize : T.card ≤ N := hN a S ha hcard hI hS hbal w hwS hwseed q hq hqw p hp r hr hpr hfork
  have hval := hV a S ha hcard hI hS hbal w hwS hwseed q hq hqw p hp r hr hpr hfork
    T hTS hxT hmax hsize d hdc heq hlo hhi
  have hsum : (∑ s ∈ T, (1 + s).factorization 2) ≤ N * V := calc
    _ ≤ ∑ _s ∈ T, V := Finset.sum_le_sum hval
    _ = T.card * V := Finset.sum_const_nat fun _ _ => rfl
    _ ≤ _ := Nat.mul_le_mul_right V hsize
  exact hlo.le.trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hsum) (Nat.le_of_dvd hcpos hdc))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R1_H2_R3_H3_R1_H1_R1
