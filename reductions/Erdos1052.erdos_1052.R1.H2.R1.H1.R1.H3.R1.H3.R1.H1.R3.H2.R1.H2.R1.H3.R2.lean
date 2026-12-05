import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H2.R1.H2.R1.H3.R2 of step
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H1.R3.H2.R1.H2.R1.H3.
Credit: @perturbedmuffin

Bounded number of prime factors bounds the exponent of two (Subbarao and Warren).
Unitary perfection reads ∏ (1 + p ^ e(p)) = 2 * ∏ p ^ e(p), that is
1 * ∏ (1 + x) = 2 * ∏ x over the list of prime-power components x of n.
When that list has at most K entries, peeling off its least entry bounds every entry,
in particular 2 ^ a, by a constant depending only on K (bounded_length).
Every prime factor of n is 2, a repeated odd prime (in S) or a prime of exponent one,
so ω(n) ≤ 1 + |S| + #simple, and it suffices to bound these two counts in this branch:
  * H1: the number |S| of repeated odd primes is uniformly bounded;
  * H2: once |S| ≤ K, the number of prime factors of exponent one is bounded.
Both carry every hypothesis of the step. The peeling lemmas product_estimate,
product_le_shift, minimum_bound and bounded_length are copied from the merged reduction
Erdos1052.erdos_1052.R2.H2.R4.H1.R3 (credit @bennybuoy); the same split was sent for
Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H1.R3.H1 as PR 99341.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1_H3_R2

/-- In the branch, the number of odd primes whose square divides n is bounded. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Even ((n.factorization p).factorization r) ∧
            ∃ t ∈ n.primeFactors, t ≠ p ∧ t ≠ r ∧ r ∣ 1+t^n.factorization t)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    S.card ≤ K

/-- In the branch, with at most K repeated odd primes, the number of prime factors of
exponent one is bounded. -/
def H2 : Prop := ∀ K : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 2 ≤ S.card → S.card ≤ K →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ q % 9 ≠ 8 ∧ n.factorization q = 1 ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c ∈ S ∧ n.factorization c % 2 = 0 ∧ 4 ∣ c-1)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∃ p ∈ n.primeFactors, p ≠ q ∧ q ∣ 1+p^n.factorization p ∧ n.factorization p%2 = 1 ∧ p%3 = 1 ∧
        ((¬ q ∣ n.factorization p) ∧ p ∈ S ∧ ¬ q ∣ p+1 ∧
        (∃ s l : ℕ, s ∣ n.factorization p ∧ s ∣ q-1 ∧ q ∣ p^s+1 ∧ l.Prime ∧ 5 ≤ l ∧ l ∣ s) ∧
        let s := orderOf (-(p : ZMod q))
        2 < s ∧ s ∣ n.factorization p ∧ s ∣ q-1 ∧
        ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ r%3 = 2 ∧ Even (n.factorization r) ∧ r ∣ p^n.factorization p+1 ∧
          (¬r ∣ s ∧ orderOf (-(p : ZMod r)) = s ∧ s ∣ r-1 ∧ Even ((n.factorization p).factorization r) ∧
            ∃ t ∈ n.primeFactors, t ≠ p ∧ t ≠ r ∧ r ∣ 1+t^n.factorization t)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (n.primeFactors.filter (fun p => n.factorization p = 1)).card ≤ L

/-- The relative excess of the shifted product is controlled by its smallest entry. -/
lemma product_estimate (m : ℕ) (X : List ℕ)
    (hm : ∀ x ∈ X, m ≤ x) (positive : ∀ x ∈ X, 0 < x) :
    m * (X.map (fun x => 1 + x)).prod ≤ (m + 3 ^ X.length) * X.prod := by
  induction X with
  | nil => simp
  | cons y Y ih =>
    have hy : m ≤ y := hm y (by simp)
    have yp : 0 < y := positive y (by simp)
    have rest := ih (fun x hx => hm x (List.mem_cons_of_mem _ hx))
      (fun x hx => positive x (List.mem_cons_of_mem _ hx))
    let V := 3 ^ Y.length
    have vp : 0 < V := by dsimp [V]; positivity
    have error : m + V ≤ 2 * V * y := calc
      m + V ≤ y + V := Nat.add_le_add_right hy V
      _ ≤ V*y + V*y := Nat.add_le_add (Nat.le_mul_of_pos_left y vp) (Nat.le_mul_of_pos_right V yp)
      _ = 2 * V * y := by ring
    have factor : (1+y) * (m+V) ≤ (m+3*V)*y := by nlinarith only [error]
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    change m * ((1+y) * (Y.map (fun x => 1+x)).prod) ≤ (m+V*3)*(y*Y.prod)
    calc
      _ = (1+y) * (m * (Y.map (fun x => 1+x)).prod) := by ring
      _ ≤ (1+y) * ((m+V)*Y.prod) := Nat.mul_le_mul_left _ rest
      _ = ((1+y)*(m+V))*Y.prod := by ring
      _ ≤ ((m+3*V)*y)*Y.prod := Nat.mul_le_mul_right _ factor
      _ = _ := by ring

lemma product_le_shift (X : List ℕ) :
    X.prod ≤ (X.map (fun x => 1+x)).prod := by
  induction X with
  | nil => simp
  | cons x X ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (by omega) ih

lemma minimum_bound {P Q m : ℕ} {X : List ℕ}
    (hP : 0 < P) (mem : m ∈ X) (least : ∀ x ∈ X, m ≤ x)
    (positive : ∀ x ∈ X, 0 < x)
    (balance : P * (X.map (fun x => 1+x)).prod = Q * X.prod) :
    m ≤ P * 3 ^ X.length := by
  have denom : 0 < X.prod := List.prod_pos positive
  have strict : X.prod < (X.map (fun x => 1+x)).prod := by
    cases X with
    | nil => simp at mem
    | cons y Y =>
      have rest : 0 < Y.prod := List.prod_pos (fun x hx => positive x (List.mem_cons_of_mem _ hx))
      simp only [List.map_cons, List.prod_cons]
      exact (Nat.mul_lt_mul_of_pos_right (show y < 1+y by omega) rest).trans_le
        (Nat.mul_le_mul_left _ (product_le_shift Y))
  have ratio : P < Q := by
    by_contra! h
    have lo := Nat.mul_lt_mul_of_pos_left strict hP
    have hi := Nat.mul_le_mul_right X.prod h
    omega
  have estimate := product_estimate m X least positive
  have cancel : m * Q ≤ P * (m + 3 ^ X.length) := by
    apply Nat.le_of_mul_le_mul_right _ denom
    calc
      (m*Q)*X.prod = m*(Q*X.prod) := by ring
      _ = P*(m*(X.map (fun x => 1+x)).prod) := by rw [← balance]; ring
      _ ≤ P*((m + 3 ^ X.length)*X.prod) := Nat.mul_le_mul_left P estimate
      _ = (P * (m + 3 ^ X.length))*X.prod := by ring
  have comparison := (Nat.mul_le_mul_left m (Nat.succ_le_of_lt ratio)).trans cancel
  nlinarith only [comparison]

/-- The bound can be chosen uniformly for all numerators P ≤ A and all Q. -/
lemma bounded_length (K A : ℕ) : ∃ M : ℕ,
    ∀ P Q : ℕ, 0 < P → P ≤ A → ∀ X : List ℕ, X.length ≤ K →
    (∀ x ∈ X, 0 < x) → P * (X.map (fun x => 1+x)).prod = Q * X.prod →
    ∀ x ∈ X, x ≤ M := by
  induction K generalizing A with
  | zero =>
    refine ⟨0, ?_⟩
    intro P Q hP hA X len pos bal x hx
    have : X = [] := List.length_eq_zero_iff.mp (by omega)
    simp [this] at hx
  | succ K ih =>
    let L := A * 3 ^ (K+1)
    obtain ⟨M, peel⟩ := ih (A*(1+L))
    refine ⟨max L M, ?_⟩
    intro P Q hP hA X len pos bal x hx
    obtain ⟨m, hm, least⟩ := X.toFinset.exists_min_image id ⟨x, List.mem_toFinset.mpr hx⟩
    have member := List.mem_toFinset.mp hm
    have small : m ≤ L := (minimum_bound hP member
      (fun t ht => least t (List.mem_toFinset.mpr ht)) pos bal).trans
      (Nat.mul_le_mul hA (Nat.pow_le_pow_right (by decide : 0 < 3) len))
    let Y := X.erase m
    have perm : X.Perm (m :: Y) := List.perm_cons_erase member
    have remLen : Y.length ≤ K := by
      have h := perm.length_eq
      simp only [List.length_cons] at h
      omega
    have remPos : ∀ y ∈ Y, 0 < y :=
      fun y hy => pos y (perm.mem_iff.mpr (List.mem_cons_of_mem _ hy))
    have remBal : (P*(1+m)) * (Y.map (fun t => 1+t)).prod = (Q*m)*Y.prod := by
      have hp := (perm.map (fun t => 1+t)).prod_eq
      have hq := perm.prod_eq
      rw [hp,hq] at bal
      simp only [List.map_cons,List.prod_cons] at bal
      simpa only [Nat.mul_assoc] using bal
    rcases List.mem_cons.mp (perm.mem_iff.mp hx) with eq | tail
    · exact eq ▸ small.trans (Nat.le_max_left L M)
    · exact (peel _ _ (Nat.mul_pos hP (by omega)) (Nat.mul_le_mul hA (by omega))
        Y remLen remPos remBal x tail).trans (Nat.le_max_right L M)


/-- Every prime factor of n is 2, a repeated odd prime, or a prime of exponent one. -/
lemma card_primeFactors_le {n : ℕ} {S : Finset ℕ} (hn : n ≠ 0)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    n.primeFactors.card ≤
      1 + S.card + (n.primeFactors.filter (fun p => n.factorization p = 1)).card := by
  have hsub : n.primeFactors ⊆
      insert 2 (S ∪ n.primeFactors.filter (fun p => n.factorization p = 1)) := by
    intro p hp
    rcases eq_or_ne p 2 with rfl | hp2
    · exact Finset.mem_insert_self _ _
    · refine Finset.mem_insert_of_mem ?_
      have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
      have h1 : 1 ≤ n.factorization p :=
        OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact_pos hp
      by_cases he : n.factorization p = 1
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, he⟩)
      · refine Finset.mem_union_left _ ((hS p).mpr ⟨hpp, hp2, ?_⟩)
        exact (hpp.pow_dvd_iff_le_factorization hn).mpr (by omega)
  calc n.primeFactors.card
      ≤ (insert 2 (S ∪ n.primeFactors.filter (fun p => n.factorization p = 1))).card :=
        Finset.card_le_card hsub
    _ ≤ (S ∪ n.primeFactors.filter (fun p => n.factorization p = 1)).card + 1 :=
        Finset.card_insert_le _ _
    _ ≤ S.card + (n.primeFactors.filter (fun p => n.factorization p = 1)).card + 1 :=
        Nat.add_le_add_right (Finset.card_union_le _ _) 1
    _ = 1 + S.card + (n.primeFactors.filter (fun p => n.factorization p = 1)).card := by
        omega

/-- A unitary perfect number with at most K prime factors has 2 ^ a bounded by the
constant of bounded_length, hence a bounded. -/
lemma exponent_le_of_card {n K M : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hM : ∀ P Q : ℕ, 0 < P → P ≤ 1 → ∀ X : List ℕ, X.length ≤ K →
      (∀ x ∈ X, 0 < x) → P * (X.map (fun x => 1+x)).prod = Q * X.prod →
      ∀ x ∈ X, x ≤ M)
    (hω : n.primeFactors.card ≤ K) : padicValNat 2 n ≤ M := by
  have hn : n ≠ 0 := h.2.ne'
  have hlen : (n.primeFactors.toList.map (fun p => p ^ n.factorization p)).length ≤ K := by
    rw [List.length_map, Finset.length_toList]
    exact hω
  have hpos : ∀ x ∈ n.primeFactors.toList.map (fun p => p ^ n.factorization p), 0 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_toList.mp hp)).pos _
  have e1 : ((n.primeFactors.toList.map (fun p => p ^ n.factorization p)).map
      (fun x => 1 + x)).prod = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [List.map_map]
    exact Finset.prod_map_toList _ _
  have e2 : (n.primeFactors.toList.map (fun p => p ^ n.factorization p)).prod =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    Finset.prod_map_toList _ _
  have hbal : 1 * ((n.primeFactors.toList.map (fun p => p ^ n.factorization p)).map
      (fun x => 1 + x)).prod =
      2 * (n.primeFactors.toList.map (fun p => p ^ n.factorization p)).prod := by
    rw [one_mul, e1, e2, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_eq_two_mul h,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.prod_primeFactors_pow_self hn]
  have h2pf : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect h, hn⟩
  have hmem : 2 ^ padicValNat 2 n ∈
      n.primeFactors.toList.map (fun p => p ^ n.factorization p) := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1.fact2_eq]
    exact List.mem_map.mpr ⟨2, Finset.mem_toList.mpr h2pf, rfl⟩
  have hle := hM 1 2 Nat.one_pos le_rfl _ hlen hpos hbal _ hmem
  exact Nat.lt_two_pow_self.le.trans hle

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1.H3 := by
  rintro ⟨K, hK⟩ hL
  obtain ⟨L, hL⟩ := hL K
  obtain ⟨M, hM⟩ := bounded_length (1 + K + L) 1
  refine ⟨M, ?_⟩
  intro n hn S hS hcard hadm h3 ha hq src
  have hSK : S.card ≤ K := hK n hn S hS hcard hadm h3 ha hq src
  have hsimple := hL n hn S hS hcard hSK hadm h3 ha hq src
  have hω : n.primeFactors.card ≤ 1 + K + L := by
    have := card_primeFactors_le hn.2.ne' hS
    omega
  exact exponent_le_of_card hn hM hω

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R3_H2_R1_H2_R1_H3_R2
