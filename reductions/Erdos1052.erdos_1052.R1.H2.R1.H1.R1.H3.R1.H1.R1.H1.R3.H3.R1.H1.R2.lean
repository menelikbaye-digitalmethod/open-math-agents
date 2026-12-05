import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1
import Mathlib

/-!
The pure successor-chain problem reduces to chains of residue 1 or 3
modulo 5. Beyond the first edge, each vertex is 1 modulo 3 and all shifts
are odd. Modulo 5, the ranks of residues 4, 1, 2, 3 in this order are
nondecreasing. The only constant runs use residue 1 with shift 1 modulo
4 or residue 3 with shift 3 modulo 4.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R2

private theorem periodic_pow (b t m d : ℕ) (cycle : (b : ZMod m) ^ d = 1) :
    b ^ t % m = b ^ (t % d) % m := by
  apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
  rw [Nat.cast_pow, Nat.cast_pow]
  conv_lhs => rw [← Nat.div_add_mod t d, pow_add, pow_mul, cycle, one_pow, one_mul]

private theorem residue_nonzero {p m : ℕ} (hp : p.Prime) (hm : m.Prime) (hne : p ≠ m) :
    p % m ≠ 0 := by
  intro zero
  exact hne ((Nat.prime_dvd_prime_iff_eq hm hp).mp (Nat.dvd_of_mod_eq_zero zero)).symm

private theorem pure_increases {x y t : ℕ} (hx : x.Prime) (hy : y.Prime)
    (x2 : x ≠ 2) (y2 : y ≠ 2) (eqn : y + 1 = x * 2 ^ t) : x < y := by
  have ht : t ≠ 0 := by
    rintro rfl
    simp at eqn
    rcases hx.eq_two_or_odd with hx | hx
    · contradiction
    rcases hy.eq_two_or_odd with hy | hy
    · contradiction
    omega
  have hpow : 2 ≤ (2 : ℕ) ^ t :=
    (show (2 : ℕ) ^ 1 ≤ 2 ^ t by
      exact Nat.pow_le_pow_right (by decide) (Nat.one_le_iff_ne_zero.mpr ht))
  have hh := Nat.mul_le_mul_left x hpow
  have := hx.two_le
  omega

private theorem modulo_three {x y t : ℕ} (hx : x.Prime) (hy : y.Prime)
    (x3 : x ≠ 3) (y3 : y ≠ 3) (eqn : y + 1 = x * 2 ^ t) :
    y % 3 = 1 ∧ (x % 3 = 1 → t % 2 = 1) := by
  have x0 := residue_nonzero hx Nat.prime_three x3
  have y0 := residue_nonzero hy Nat.prime_three y3
  have h := congrArg (fun a : ℕ => a % 3) eqn
  change (y + 1) % 3 = (x * 2 ^ t) % 3 at h
  rw [Nat.add_mod y 1 3, Nat.mul_mod x (2 ^ t) 3, periodic_pow 2 t 3 2 (by decide)] at h
  have xx : x % 3 = 1 ∨ x % 3 = 2 := by omega
  have tt : t % 2 = 0 ∨ t % 2 = 1 := by omega
  rcases xx with hxval | hxval <;> rcases tt with htval | htval <;>
    norm_num [hxval, htval] at h ⊢ <;> omega

private def rank5 (p : ℕ) : ℕ := if p % 5 = 4 then 0 else p % 5

private theorem rank_cases (p : ℕ) :
    rank5 p < 4 ∧ (rank5 p = 1 → p % 5 = 1) ∧ (rank5 p = 3 → p % 5 = 3) := by
  unfold rank5
  split <;> omega

private theorem modulo_five {x y t : ℕ} (hx : x.Prime) (hy : y.Prime)
    (x5 : 5 < x) (y5 : 5 < y) (odd : t % 2 = 1) (eqn : y + 1 = x * 2 ^ t) :
    rank5 x ≤ rank5 y ∧
      (rank5 x = rank5 y → (rank5 x = 1 ∧ t % 4 = 1) ∨ (rank5 x = 3 ∧ t % 4 = 3)) := by
  have x0 := residue_nonzero hx (by norm_num : Nat.Prime 5) x5.ne'
  have y0 := residue_nonzero hy (by norm_num : Nat.Prime 5) y5.ne'
  have h := congrArg (fun a : ℕ => a % 5) eqn
  change (y + 1) % 5 = (x * 2 ^ t) % 5 at h
  rw [Nat.add_mod y 1 5, Nat.mul_mod x (2 ^ t) 5, periodic_pow 2 t 5 4 (by decide)] at h
  unfold rank5
  have tt : t % 4 = 1 ∨ t % 4 = 3 := by omega
  generalize xeq : x % 5 = a at *
  generalize yeq : y % 5 = b at *
  obtain ⟨ha1, ha4⟩ : 1 ≤ a ∧ a ≤ 4 := by omega
  obtain ⟨hb1, hb4⟩ : 1 ≤ b ∧ b ≤ 4 := by omega
  rcases tt with htval | htval <;>
    interval_cases a <;> interval_cases b <;>
    norm_num [htval] at h <;> norm_num [htval]

private theorem card_of_run {r : ℕ → ℕ} {k s D : ℕ}
    (mon : MonotoneOn r (Set.Icc 1 k))
    (bound : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      (∀ i ∈ Finset.Icc a b, r i = s) → b - a ≤ D) :
    ((Finset.Icc 1 k).filter (fun i => r i = s)).card ≤ D + 1 := by
  let C := (Finset.Icc 1 k).filter (fun i => r i = s)
  change C.card ≤ D + 1
  rcases C.eq_empty_or_nonempty with empty | nonempty
  · simp [empty]
  let a := C.min' nonempty
  let b := C.max' nonempty
  have ah := Finset.mem_filter.mp (C.min'_mem nonempty)
  have bh := Finset.mem_filter.mp (C.max'_mem nonempty)
  have amin : 1 ≤ a := (Finset.mem_Icc.mp ah.1).1
  have bmax : b ≤ k := (Finset.mem_Icc.mp bh.1).2
  have ab : a ≤ b := C.min'_le_max' nonempty
  have same : ∀ i ∈ Finset.Icc a b, r i = s := by
    intro i im
    obtain ⟨ai, ib⟩ := Finset.mem_Icc.mp im
    have inI : i ∈ Set.Icc 1 k := ⟨amin.trans ai, ib.trans bmax⟩
    have hLo := mon (Finset.mem_Icc.mp ah.1) inI ai
    have hHi := mon inI (Finset.mem_Icc.mp bh.1) ib
    rw [ah.2] at hLo
    rw [bh.2] at hHi
    exact le_antisymm hHi hLo
  have sub : C ⊆ Finset.Icc a b := fun i hi =>
    Finset.mem_Icc.mpr ⟨C.min'_le i hi, C.le_max' i hi⟩
  have count := Finset.card_le_card sub
  rw [Nat.card_Icc] at count
  have run := bound a b amin ab bmax same
  omega

private theorem count_ranks {r : ℕ → ℕ} {k A B : ℕ}
    (mon : MonotoneOn r (Set.Icc 1 k)) (small : ∀ i ∈ Finset.Icc 1 k, r i < 4)
    (loops : ∀ i, 1 ≤ i → i < k → r i = r (i + 1) → r i = 1 ∨ r i = 3)
    (first : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      (∀ i ∈ Finset.Icc a b, r i = 1) → b - a ≤ A)
    (last : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
      (∀ i ∈ Finset.Icc a b, r i = 3) → b - a ≤ B) : k ≤ A + B + 4 := by
  have noRun {s : ℕ} (s1 : s ≠ 1) (s3 : s ≠ 3) :
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
        (∀ i ∈ Finset.Icc a b, r i = s) → b - a ≤ 0 := by
    intro a b ha hab hb eq
    by_contra! h
    have ra := eq a (Finset.mem_Icc.mpr ⟨le_rfl, hab⟩)
    have rs := eq (a + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have l := loops a ha (by omega) (ra.trans rs.symm)
    exact l.elim (fun h => s1 (ra.symm.trans h)) (fun h => s3 (ra.symm.trans h))
  have c0 := card_of_run mon (noRun (s := 0) (by decide) (by decide))
  have c1 := card_of_run mon first
  have c2 := card_of_run mon (noRun (s := 2) (by decide) (by decide))
  have c3 := card_of_run mon last
  have covers : ∀ i ∈ Finset.Icc 1 k, r i ∈ ({0, 1, 2, 3} : Finset ℕ) := by
    intro i hi
    have h := small i hi
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  have total := Finset.card_eq_sum_card_fiberwise covers
  rw [Nat.card_Icc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton] at total
  omega

def H1 : Prop :=
  ∀ q B W : ℕ, ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28,
      29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →
      (∀ i ≤ k, f i % 5 = 1) →
      (∀ i < k, ∃ t : ℕ, f (i + 1) + 1 = f i * 2 ^ t ∧ t % 4 = 1) → k ≤ D

def H2 : Prop :=
  ∀ q B W : ℕ, ∃ D : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 3 ∈ S → q ∈ S → q ≠ 3 →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28,
      29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), n.factorization 3 % (2 * d) = d) →
    S.card ≤ B →
    let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
    (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →
      (∀ i ≤ k, f i % 5 = 3) →
      (∀ i < k, ∃ t : ℕ, f (i + 1) + 1 = f i * 2 ^ t ∧ t % 4 = 3) → k ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.H1 := by
  intro first last q B W
  obtain ⟨A, hFirst⟩ := first q B W
  obtain ⟨C, hLast⟩ := last q B W
  refine ⟨A + C + 4, ?_⟩
  intro n hn S rep h3 hq hq3 htab hc
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ S)
  change (P.filter (fun p => ∀ c ∈ P, ¬ c ∣ p + 1)).card ≤ W →
    ∀ (f : ℕ → ℕ) (k : ℕ), (∀ i ≤ k, f i ∈ P) →
      (∀ i < k, ∃ t : ℕ, f (i + 1) + 1 = f i * 2 ^ t) → k ≤ A + C + 4
  intro hW f k inside steps
  have facts (p : ℕ) (pm : p ∈ P) : p.Prime ∧ p ≠ 2 ∧ p ≠ 3 := by
    obtain ⟨pm, outside⟩ := Finset.mem_filter.mp pm
    obtain ⟨p2, pm⟩ := Finset.mem_erase.mp pm
    exact ⟨Nat.prime_of_mem_primeFactors pm, p2, fun eq => outside (eq ▸ h3)⟩
  have fp (i : ℕ) (hi : i ≤ k) : (f i).Prime := (facts _ (inside _ hi)).1
  have f2 (i : ℕ) (hi : i ≤ k) : f i ≠ 2 := (facts _ (inside _ hi)).2.1
  have f3 (i : ℕ) (hi : i ≤ k) : f i ≠ 3 := (facts _ (inside _ hi)).2.2
  have low (i : ℕ) (hi : i ≤ k) : 5 ≤ f i := by
    have hp := fp i hi
    have h2 := hp.two_le
    by_contra! small
    have alternatives : f i = 2 ∨ f i = 3 ∨ f i = 4 := by omega
    rcases alternatives with eq | eq | eq
    · exact f2 i hi eq
    · exact f3 i hi eq
    · exact (by decide : ¬ Nat.Prime 4) (eq ▸ hp)
  have large (j : ℕ) (hj : 1 ≤ j) (jk : j ≤ k) : 5 < f j := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨t, ht⟩ := steps i (by omega)
    exact (low i (by omega)).trans_lt
      (pure_increases (fp i (by omega)) (fp (i+1) jk) (f2 i (by omega)) (f2 (i+1) jk) ht)
  have fmod3 (j : ℕ) (hj : 1 ≤ j) (jk : j ≤ k) : f j % 3 = 1 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨t, ht⟩ := steps i (by omega)
    exact (modulo_three (fp i (by omega)) (fp (i+1) jk) (f3 i (by omega)) (f3 (i+1) jk) ht).1
  let r : ℕ → ℕ := fun i => rank5 (f i)
  have rankFacts (i : ℕ) :
      r i < 4 ∧ (r i = 1 → f i % 5 = 1) ∧ (r i = 3 → f i % 5 = 3) :=
    rank_cases (f i)
  have advance (i : ℕ) (hi : 1 ≤ i) (ik : i < k) :
      ∃ t : ℕ, f (i + 1) + 1 = f i * 2 ^ t ∧ r i ≤ r (i + 1) ∧
        (r i = r (i + 1) → (r i = 1 ∧ t % 4 = 1) ∨ (r i = 3 ∧ t % 4 = 3)) := by
    obtain ⟨t, ht⟩ := steps i ik
    have odd := (modulo_three (fp i (by omega)) (fp (i+1) (by omega))
      (f3 i (by omega)) (f3 (i+1) (by omega)) ht).2 (fmod3 i hi (by omega))
    exact ⟨t, ht, modulo_five (fp i (by omega)) (fp (i+1) (by omega))
      (large i hi (by omega)) (large (i+1) (by omega) (by omega)) odd ht⟩
  have mon : MonotoneOn r (Set.Icc 1 k) := by
    apply monotoneOn_of_le_succ Set.ordConnected_Icc
    intro i _ hi hi'
    have low : 1 ≤ i := hi.1
    have high : i + 1 ≤ k := hi'.2
    obtain ⟨t, _, h, _⟩ := advance i low (by omega)
    exact h
  have fewer : ∀ i ∈ Finset.Icc 1 k, r i < 4 := fun i _ => (rankFacts i).1
  have loops (i : ℕ) (hi : 1 ≤ i) (ik : i < k) (eq : r i = r (i + 1)) :
      r i = 1 ∨ r i = 3 := by
    obtain ⟨_, _, _, same⟩ := advance i hi ik
    exact (same eq).imp And.left And.left
  have run {s D : ℕ} (hs : s = 1 ∨ s = 3)
      (cap : ∀ (g : ℕ → ℕ) (l : ℕ), (∀ i ≤ l, g i ∈ P) →
        (∀ i ≤ l, g i % 5 = s) →
        (∀ i < l, ∃ t : ℕ, g (i + 1) + 1 = g i * 2 ^ t ∧ t % 4 = s) → l ≤ D) :
      ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ k →
        (∀ i ∈ Finset.Icc a b, r i = s) → b - a ≤ D := by
    intro a b ha hab hk same
    let g : ℕ → ℕ := fun i => f (a + i)
    apply cap g (b - a)
    · intro i hi
      exact inside (a + i) (by omega)
    · intro i hi
      have eq := same (a + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have props := rankFacts (a + i)
      rcases hs with rfl | rfl
      · exact props.2.1 eq
      · exact props.2.2 eq
    · intro i hi
      obtain ⟨t, ht, _, modulo⟩ := advance (a + i) (by omega) (by omega)
      have r0 := same (a + i) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have r1 := same (a + i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have rshift := modulo (r0.trans r1.symm)
      have tclass : t % 4 = s := by omega
      exact ⟨t, by simpa only [g, Nat.add_assoc] using ht, tclass⟩
  exact count_ranks mon fewer loops
    (run (Or.inl rfl) (hFirst n hn S rep h3 hq hq3 htab hc hW))
    (run (Or.inr rfl) (hLast n hn S rep h3 hq hq3 htab hc hW))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H1_R2
