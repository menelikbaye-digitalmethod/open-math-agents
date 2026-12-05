import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R3.H2.R2.H1
-- Credit: @dotneet

/-!
Every regular odd-weight prime with another such prime as its half-successor
has weight exactly one. Follow that map until it exits the set. A chain with
at least 28 links has bottom term b congruent to 1 modulo 5, 11 and 29:
two generates the nonzero residues at each modulus, and all terms of the
chain are primes congruent to 1 modulo 3, excluding the three moduli themselves.
Short chains are counted by their endpoints and long chains by their bases.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H1_R2

open Finset
open scoped Classical

/-- Follow the half-successor until a terminal vertex is reached or until all k links exist. -/
private theorem trace_chain (T : Finset ℕ) (k x : ℕ) (hx : x ∈ T)
    (oddT : ∀ p ∈ T, Odd p) :
    (∃ j < k, ∃ b ∈ T, (b+1)/2 ∉ T ∧ x = 2^j * (b-1)+1) ∨
    (∃ b ∈ T, x = 2^k * (b-1)+1 ∧ ∀ j ≤ k, 2^j * (b-1)+1 ∈ T) := by
  induction k with
  | zero =>
    have ⟨t, ht⟩ := oddT x hx
    right
    refine ⟨x, hx, by simp; omega, ?_⟩
    intro j hj
    have : j = 0 := by omega
    simpa [this, Nat.sub_add_cancel (show 1 ≤ x by omega)] using hx
  | succ k ih =>
    rcases ih with ⟨j, hj, b, hb, hstop, heq⟩ | ⟨b, hb, heq, path⟩
    · exact Or.inl ⟨j, by omega, b, hb, hstop, heq⟩
    by_cases hnext : (b+1)/2 ∈ T
    · right
      let c := (b+1)/2
      have ⟨t, ht⟩ := oddT b hb
      have hshift : b-1 = 2*(c-1) := by dsimp [c]; omega
      have shift (i : ℕ) : 2^(i+1)*(c-1)+1 = 2^i*(b-1)+1 := by
        rw [hshift, pow_succ]; ring
      refine ⟨c, hnext, heq.trans (shift k).symm, ?_⟩
      intro j hj
      cases j with
      | zero =>
        have cpos : 1 ≤ c := by dsimp [c]; omega
        simpa [Nat.sub_add_cancel cpos] using hnext
      | succ i => rw [shift]; exact path i (by omega)
    · exact Or.inl ⟨k, by omega, b, hb, hnext, heq⟩

/-- A full chain of 28 links avoids three complete nonzero residue orbits. -/
private theorem chain_modulus (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ p % 3 = 1) {u : ℕ}
    (path : ∀ j ≤ 28, 2^j * u + 1 ∈ T) : 1595 ∣ u := by
  have sieve (m : ℕ) (hm : m = 5 ∨ m = 11 ∨ m = 29)
      (cover : ∀ a : Fin m, a.val ≠ 0 → ∃ j : Fin 28, (2^j.val*a.val+1)%m = 0) : m ∣ u := by
    by_contra h
    have mpos : 0 < m := by rcases hm with h|h|h <;> omega
    obtain ⟨j, hj⟩ := cover ⟨u%m, Nat.mod_lt _ mpos⟩ (fun e => h (Nat.dvd_of_mod_eq_zero e))
    let p := 2^j.val*u+1
    have pmem := path j.val (by omega)
    have hd : m ∣ p := by
      apply Nat.dvd_of_mod_eq_zero
      dsimp [p]
      simpa only [Nat.add_mod, Nat.mul_mod, Nat.mod_mod] using hj
    have pr := hp _ pmem
    have hne : m ≠ 1 := by omega
    have eq := (Nat.dvd_prime pr.1).mp hd |>.resolve_left hne
    rcases hm with h5|h11|h29 <;> omega
  have h5 := sieve 5 (by simp) (by decide +kernel)
  have h11 := sieve 11 (by simp) (by decide +kernel)
  have h29 := sieve 29 (by simp) (by decide +kernel)
  omega

/-- The weighted sum is controlled by its endpoints and the number of full chains
whose odd prime divisors avoid all three small-prime obstructions. -/
private theorem chain_bound (T : Finset ℕ)
    (hp : ∀ p ∈ T, p.Prime ∧ p % 3 = 1)
    (hw : ∀ p ∈ T, Odd ((p+1).factorization 2)) :
    let w := fun p : ℕ => (p+1).factorization 2
    let D := T.filter fun p => (p+1)/2 ∉ T
    let B := T.filter fun b => 1595 ∣ b-1 ∧ ∀ j ≤ 28, 2^j*(b-1)+1 ∈ T
    T.sum w ≤ 29 * D.sum w + B.card := by
  intro w D B
  let V := T.filter fun p => (p+1)/2 ∈ T
  have oddT (p) (h : p ∈ T) : Odd p :=
    (hp p h).1.odd_of_ne_two (by have := (hp p h).2; omega)
  have wone (p) (h : p ∈ V) : w p = 1 := by
    obtain ⟨hpT, hhalf⟩ := mem_filter.mp h
    obtain ⟨a, ha⟩ := oddT p hpT
    obtain ⟨b, hb⟩ := oddT ((p+1)/2) hhalf
    have eq : p+1 = 2*(2*b+1) := by omega
    have hn : ¬ 2 ∣ 2*b+1 := by omega
    simp [w, eq, Nat.factorization_mul (by decide : 2 ≠ 0) (by omega : 2*b+1 ≠ 0),
      Nat.factorization_eq_zero_of_not_dvd hn, Nat.Prime.factorization_self Nat.prime_two]
  have VD : V ∪ D = T := by ext x; simp [V, D]; tauto
  have dis : Disjoint V D := Finset.disjoint_left.mpr fun _ hx hy =>
    (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have cover : V ⊆ ((range 28).biUnion (fun j => D.image (fun b => 2^j*(b-1)+1))) ∪
      B.image (fun b => 2^28*(b-1)+1) := by
    intro x hx
    rcases trace_chain T 28 x (mem_filter.mp hx).1 oddT with
      ⟨j,hj,b,hb,stop,eq⟩ | ⟨b,hb,eq,path⟩
    · exact mem_union_left _ (mem_biUnion.mpr ⟨j, mem_range.mpr hj,
        mem_image.mpr ⟨b, mem_filter.mpr ⟨hb,stop⟩, eq.symm⟩⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨b, mem_filter.mpr
          ⟨hb, chain_modulus T hp path, path⟩, eq.symm⟩)
  have bound : V.card ≤ 28 * D.card + B.card := by
    calc
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add (card_biUnion_le.trans
        (sum_le_sum (fun _ _ => card_image_le))) card_image_le
      _ = _ := by simp
  have Dle : D.card ≤ D.sum w := by
    calc
      _ = ∑ _ ∈ D, 1 := by simp
      _ ≤ _ := sum_le_sum fun p hm => by
        obtain ⟨k, hk⟩ := hw p (mem_filter.mp hm).1
        change 1 ≤ (p+1).factorization 2
        omega
  have sumV : V.sum w = V.card := by
    calc
      _ = ∑ _ ∈ V, 1 := sum_congr rfl wone
      _ = _ := by simp
  calc
    T.sum w = (V ∪ D).sum w := congrArg (fun X : Finset ℕ => X.sum w) VD.symm
    _ = V.sum w + D.sum w := sum_union dis
    _ = V.card + D.sum w := congrArg (· + D.sum w) sumV
    _ ≤ 29*D.sum w+B.card := by omega

/-- Bound the total weight of the primes where the half-successor leaves the set. -/
def H1 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p+1).factorization 2
    let S := P.filter fun p => p+1 ≠ 2^w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1
    let T := S.filter fun p => good p ∧ Odd (w p)
    (T.filter fun b => (b+1)/2 ∉ T).sum w ≤ C

/-- Bound the number of bases supporting 29 consecutive eligible primes in one chain. -/
def H2 : Prop := ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ z : ℕ, z.Prime → 5 ≤ z → z < 2100 →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z) →
    (z % 3 = 2 → Odd (n.factorization z) → n.factorization z % 6 = 1) →
    (z = 5 → (n.factorization 5 = 2 ∨ n.factorization 5 = 4 ∨ 41 ≤ n.factorization 5) ∧
      ∀ d ∈ ({5, 6, 7, 8, 10, 12, 13, 14, 16, 19, 20, 22, 26, 28, 29, 31, 32, 34, 37, 38} : Finset ℕ),
        n.factorization 5 % (2 * d) ≠ d) →
    (z = 7 → 41 ≤ n.factorization 7 ∧
      ∀ d ∈ ({2, 3, 4, 5, 7, 8, 11, 13, 16, 17, 19, 23, 29, 31, 32, 37} : Finset ℕ),
        n.factorization 7 % (2 * d) ≠ d) →
    let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ))
    let w := fun p : ℕ => (p+1).factorization 2
    let S := P.filter fun p => p+1 ≠ 2^w p
    let good := fun p : ℕ => p % 3 = 1 ∧ ∀ q ∈ (ordCompl[z] (ordCompl[2] (p+1))).primeFactors, q % 3 = 1
    let T := S.filter fun p => good p ∧ Odd (w p)
    (T.filter fun b => 1595 ∣ b-1 ∧ ∀ j ≤ 28, 2^j*(b-1)+1 ∈ T).card ≤ C

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2.H1 := by
  rintro ⟨c, hc⟩ ⟨d, hd⟩
  refine ⟨29*c+d, ?_⟩
  intro n hn z hz low high rep modz h5 h7
  dsimp only
  refine (chain_bound _ ?_ ?_).trans (Nat.add_le_add (Nat.mul_le_mul_left 29 ?_) ?_)
  · intro p h
    simp only [Finset.mem_filter, Finset.mem_erase] at h
    exact ⟨Nat.prime_of_mem_primeFactors h.1.1.1.2, h.2.1.1⟩
  · intro p h
    simp only [Finset.mem_filter] at h
    exact h.2.2
  · exact hc n hn z hz low high rep modz h5 h7
  · exact hd n hn z hz low high rep modz h5 h7

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R3_H2_R2_H1_R2
