import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1

/-! Bound the binary exponent by covering simple primes with paths from terminal primes. -/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R1.H1
-- Credit: @RickyDash

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2

open scoped Classical

/-- Uniformly bound the number of terminal simple primes in this branch. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    (S.filter fun l => ∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)).card ≤ K

/-- Uniformly bound the number of simple primes above one terminal prime on
the p+1 divisibility relation. The relation stays inside the same support. -/
def H2 : Prop :=
  ∃ H : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    800 < n.factorization 3 →
    n.factorization 3 % 4 = 2 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({31, 40, 41, 43, 44, 47, 49, 53, 58, 61, 71, 73, 79, 88, 89, 92, 93, 101, 103, 104, 107, 109,
        113, 127, 128, 129, 136, 137, 139, 148, 151, 159, 161, 163, 164, 166, 167, 172, 173,
        174, 176, 178, 179, 181, 183, 184, 187, 188, 191, 193, 194, 197, 199, 200} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    (∀ d ∈ ({2, 6, 9, 11, 13, 21, 23, 158, 169, 219, 272, 302, 332, 356, 373} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    let S := (n.primeFactors.erase 2).erase 3
    ∀ l ∈ S, (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) →
      (S.filter fun p => Relation.ReflTransGen (fun q p : ℕ => q ∈ S ∧ p ∈ S ∧ q < p ∧ q ∣ p+1) l p).card ≤ H

/-- Bound the excess in a tail whose elements are all at least x. -/
theorem tail_bound (xs : List ℕ) (x : ℕ) (hx : 0 < x) (hm : ∀ y ∈ xs, x ≤ y) :
    (xs.map (fun y : ℕ => y+1)).prod ≤ 2^xs.length * xs.prod ∧
    x * (xs.map (fun y : ℕ => y+1)).prod ≤ (x + 2^xs.length) * xs.prod := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    have hxy : x ≤ y := hm y (by simp)
    have hy : 0 < y := by omega
    obtain ⟨h₁,h₂⟩ := ih (fun z hz => hm z (by simp [hz]))
    change (y+1)*(ys.map (fun y : ℕ => y+1)).prod ≤ 2^(ys.length+1)*(y*ys.prod) ∧
      x*((y+1)*(ys.map (fun y : ℕ => y+1)).prod) ≤ (x+2^(ys.length+1))*(y*ys.prod)
    constructor
    · calc
        (y+1)*(ys.map (fun y : ℕ => y+1)).prod ≤ (2*y)*(2^ys.length*ys.prod) := Nat.mul_le_mul (by omega) h₁
        _ = _ := by ring
    · calc
        x*((y+1)*(ys.map (fun y : ℕ => y+1)).prod) = y*(x*(ys.map (fun y : ℕ => y+1)).prod) + x*(ys.map (fun y : ℕ => y+1)).prod := by ring
        _ ≤ y*((x+2^ys.length)*ys.prod) + y*(2^ys.length*ys.prod) :=
          Nat.add_le_add (Nat.mul_le_mul_left y h₂) (Nat.mul_le_mul hxy h₁)
        _ = _ := by ring

private theorem prod_le_bumped (xs : List ℕ) : xs.prod ≤ (xs.map (fun y : ℕ => y+1)).prod := by
  induction xs with
  | nil => simp
  | cons y ys ih => exact Nat.mul_le_mul (by omega : y ≤ y+1) ih

/-- The minimum component is at most u times 2 to the number of remaining
components when their product ratio is the rational number v/u. -/
theorem head_bound {x : ℕ} {xs : List ℕ} {u v : ℕ} (hu : 0 < u) (hx : 0 < x)
    (hm : ∀ y ∈ xs, x ≤ y)
    (eqn : u*((x::xs).map (fun y : ℕ => y+1)).prod = v*(x::xs).prod) : x ≤ u*2^(x::xs).length := by
  let L := x::xs
  have hpos : 0 < xs.prod := List.prod_pos (fun z hz => by have := hm z hz; omega)
  have hlpos : 0 < L.prod := Nat.mul_pos hx hpos
  have hlt : L.prod < (L.map (fun y : ℕ => y+1)).prod := by
    calc
      L.prod = x*xs.prod := rfl
      _ < (x+1)*xs.prod := Nat.mul_lt_mul_of_pos_right (by omega) hpos
      _ ≤ (L.map (fun y : ℕ => y+1)).prod := Nat.mul_le_mul_left _ (prod_le_bumped xs)
  have huv : u < v := by
    have hh := Nat.mul_lt_mul_of_pos_left hlt hu
    change u*(L.map (fun y : ℕ => y+1)).prod = v*L.prod at eqn
    rw [eqn] at hh
    exact Nat.lt_of_mul_lt_mul_right hh
  have htail : ∀ y ∈ L, x ≤ y := by
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · rfl
    · exact hm _ hy
  have hh := Nat.mul_le_mul_left u (tail_bound L x hx htail).2
  have hbound : x*v ≤ (x+2^L.length)*u := by
    refine Nat.le_of_mul_le_mul_right (c := L.prod) ?_ hlpos
    calc
      x*v*L.prod = u*(x*(L.map (fun y : ℕ => y+1)).prod) := by
        change u*(L.map (fun y : ℕ => y+1)).prod = v*L.prod at eqn
        calc _ = x*(v*L.prod) := by ring
             _ = _ := by rw [← eqn]; ring
      _ ≤ _ := by simpa only [mul_assoc, mul_left_comm, mul_comm] using hh
  have hstep := Nat.mul_le_mul_left x (show u+1 ≤ v by omega)
  have hfinal : x*u+x ≤ x*u+u*2^L.length := by
    calc _ = x*(u+1) := by ring
         _ ≤ x*v := hstep
         _ ≤ (x+2^L.length)*u := hbound
         _ = _ := by ring
  exact Nat.le_of_add_le_add_left hfinal


/-- For a fixed length bound, a rational product ratio controls the components
uniformly over all numerator values u up to b. -/
theorem sorted_cap (r b : ℕ) : ∃ B, ∀ (xs : List ℕ) (u v : ℕ),
    xs.length ≤ r → (∀ x ∈ xs, 0 < x) → xs.Pairwise (· ≤ ·) →
    0 < u → u ≤ b → u*(xs.map (fun y => y+1)).prod = v*xs.prod →
    ∀ z ∈ xs, z ≤ B := by
  induction r generalizing b with
  | zero =>
    refine ⟨0, ?_⟩
    intro xs u v hl hp ho hu hub he
    have hz : xs = [] := List.length_eq_zero_iff.mp (by omega)
    simp [hz]
  | succ r ih =>
    obtain ⟨B, hb⟩ := ih (b*(b*2^(r+1)+1))
    refine ⟨max (b*2^(r+1)) B, ?_⟩
    intro xs u v hlen hpos hord hu hub hbal
    cases xs with
    | nil => simp
    | cons x tail =>
      have hp : 0 < x := hpos x (by simp)
      have ho := List.pairwise_cons.mp hord
      have hmin := head_bound hu hp ho.1 hbal
      have hmax : x ≤ b*2^(r+1) :=
        hmin.trans (Nat.mul_le_mul hub (Nat.pow_le_pow_right (by decide) hlen))
      have htail : ∀ y ∈ tail, y ≤ B := by
        apply hb tail (u*(x+1)) (v*x)
        · simp only [List.length_cons] at hlen; omega
        · exact fun y hy => hpos y (List.mem_cons_of_mem _ hy)
        · exact ho.2
        · exact Nat.mul_pos hu (by omega)
        · exact Nat.mul_le_mul hub (by omega)
        · change u*((x+1)*(tail.map (fun y => y+1)).prod) = v*(x*tail.prod) at hbal
          simpa only [mul_assoc] using hbal
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact le_max_of_le_left hmax
      · exact le_max_of_le_right (htail _ hz)

/-- A cardinality bound on S bounds both seed powers, independently of e.
Subbarao and Warren (1966), Theorem 4, proved fixed-factor-count finiteness;
Tang and Yang (2016), Theorem 2, generalized it. The merged sibling
Erdos1052.erdos_1052.R2.H1.R1 has a rational small-component proof. Here
the sorted integer argument supplies the bound for the graph reduction. -/
theorem powers_of_card (r : ℕ) : ∃ B, ∀ (a e : ℕ) (S : Finset ℕ), S.card ≤ r →
    (∀ p ∈ S, 0 < p) →
    (2^a+1)*(3^e+1)*(∏ p ∈ S, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ S, p) →
    2^a ≤ B ∧ 3^e ≤ B := by
  obtain ⟨B,hB⟩ := sorted_cap (r+2) 1
  refine ⟨B, ?_⟩
  intro a e S hcard hpos hbal
  let xs : List ℕ := 2^a :: 3^e :: S.toList
  let ys := xs.mergeSort (fun a b => decide (a ≤ b))
  have perm : ys.Perm xs := List.mergeSort_perm xs _
  have hs : ys.Pairwise (· ≤ ·) := List.pairwise_mergeSort' (· ≤ ·) xs
  have hlen : xs.length ≤ r+2 := by
    simpa only [xs, List.length_cons, Finset.length_toList] using Nat.add_le_add_right hcard 2
  have hp : ∀ x ∈ xs, 0 < x := by
    intro x hx
    simp only [xs, List.mem_cons, Finset.mem_toList] at hx
    rcases hx with rfl | rfl | hx <;> first | positivity | exact hpos x hx
  have hb : 1*(ys.map (fun y => y+1)).prod = 2*ys.prod := by
    rw [(perm.map (fun y => y+1)).prod_eq, perm.prod_eq]
    simpa only [xs, List.map_cons, List.prod_cons, Finset.prod_map_toList,
      Finset.prod_toList, one_mul, pow_succ, mul_assoc, mul_comm, mul_left_comm] using hbal
  have ht := hB ys 1 2 (perm.length_eq.le.trans hlen)
    (fun y hy => hp y (perm.mem_iff.mp hy)) hs (by omega) le_rfl hb
  exact ⟨ht _ (perm.mem_iff.mpr (by simp [xs])), ht _ (perm.mem_iff.mpr (by simp [xs]))⟩

/-- Every vertex is reached from a terminal vertex under any strictly
increasing relation on a finite set of natural-number labels. -/
theorem reaches_leaf {S : Finset ℕ} (edge : ℕ → ℕ → Prop)
    (strict : ∀ q ∈ S, ∀ p ∈ S, edge q p → q < p) :
    ∀ p ∈ S, ∃ l ∈ S, (∀ q ∈ S, ¬edge q l) ∧ Relation.ReflTransGen edge l p := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hp
    by_cases leaf : ∀ q ∈ S, ¬edge q p
    · exact ⟨p, hp, leaf, .refl⟩
    · push Not at leaf
      obtain ⟨q, hq, he⟩ := leaf
      obtain ⟨l, hl, hterm, hpath⟩ := ih q (strict q hq p hp he) hq
      exact ⟨l, hl, hterm, hpath.tail he⟩



/-- The structural balance from the merged repeated-prime reduction for the
canonical support with 2 and 3 removed. -/
theorem balance_three {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hrep : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p=3) :
    let S := (n.primeFactors.erase 2).erase 3
    (∀ p ∈ S, 0 < p) ∧
      (2^padicValNat 2 n+1)*(3^n.factorization 3+1)*(∏ p ∈ S, (p+1)) =
      2^(padicValNat 2 n+1)*3^n.factorization 3*(∏ p ∈ S, p) := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he =>
      hr3 ((hrep r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩)
    omega
  have h3dvd : 3 ∣ n := (dvd_pow_self 3 (by decide : 2 ≠ 0)).trans ((hrep 3).mpr rfl).2.2
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3dvd, hn0⟩
  obtain ⟨hp, eqn⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.kernel_balance_one h h3pf (by decide) hs
  have hset : (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) =
      (n.primeFactors.erase 2).erase 3 := by ext q; simp [and_comm, and_left_comm]
  rw [hset] at hp eqn
  exact ⟨fun p hmem => (hp p hmem).1.pos, by
    simpa only [Nat.factorization_def n Nat.prime_two, Nat.add_comm 1 (3 ^ n.factorization 3)] using eqn⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨K, hK⟩ ⟨H, hH⟩
  obtain ⟨B, hB⟩ := powers_of_card (K*H)
  refine ⟨B, ?_⟩
  intro n hn hr he hmod hE hA hB' hC
  let S := (n.primeFactors.erase 2).erase 3
  let edge := fun q p : ℕ => q ∈ S ∧ p ∈ S ∧ q < p ∧ q ∣ p+1
  have strict : ∀ q ∈ S, ∀ p ∈ S, edge q p → q < p := fun _ _ _ _ h => h.2.2.1
  have hleaf (l : ℕ) (hl : l ∈ S) :
      (∀ q ∈ S, ¬edge q l) ↔ (∀ q ∈ S, ¬(q<l ∧ q∣l+1)) := by
    constructor
    · exact fun h q hq hd => h q hq ⟨hq,hl,hd⟩
    · exact fun h q hq hd => h q hq hd.2.2
  have hterms := hK n hn hr he hmod hE hA hB' hC
  have habove := hH n hn hr he hmod hE hA hB' hC
  let L := S.filter fun l => ∀ q ∈ S, ¬(q<l ∧ q∣l+1)
  let upper := fun l => S.filter fun p => Relation.ReflTransGen edge l p
  have hLC : L.card ≤ K := hterms
  have hU (l : ℕ) (hl : l ∈ L) : (upper l).card ≤ H := by
    obtain ⟨hmem, hterm⟩ := Finset.mem_filter.mp hl
    exact habove l hmem hterm
  have cov : S ⊆ L.biUnion upper := by
    intro p hp
    obtain ⟨l, hl, ht, path⟩ := reaches_leaf edge strict p hp
    exact Finset.mem_biUnion.mpr
      ⟨l, Finset.mem_filter.mpr ⟨hl, (hleaf l hl).mp ht⟩, Finset.mem_filter.mpr ⟨hp,path⟩⟩
  have hcard : S.card ≤ K*H := by
    calc
      S.card ≤ (L.biUnion upper).card := Finset.card_le_card cov
      _ ≤ ∑ l ∈ L, (upper l).card := Finset.card_biUnion_le
      _ ≤ ∑ _l ∈ L, H := Finset.sum_le_sum hU
      _ = L.card*H := by simp
      _ ≤ K*H := Nat.mul_le_mul_right H hLC
  obtain ⟨hpos, hbal⟩ := balance_three hn hr
  exact (Nat.lt_two_pow_self (n := padicValNat 2 n)).le.trans
    (hB (padicValNat 2 n) (n.factorization 3) S hcard hpos hbal).1

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2
