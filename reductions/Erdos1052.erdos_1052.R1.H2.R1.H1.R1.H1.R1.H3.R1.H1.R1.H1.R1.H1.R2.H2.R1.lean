import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2

-- Credit: @UlteriorAI

/-! Measure the height of the two prime-factor trees directly from their seeds.
In one round each prime p is replaced by the prime factors of p+1 above 3.
Under the unitary balance the largest cone above a terminal has size at most D
exactly when both seed sets are empty after D rounds.

For e congruent to 2 modulo 4, split the product of the seeds into 10, a
Fermat number B, and the product of the two remaining cofactors. The factor
10 disappears after one round, so only B and the cofactor product need bounds.

The parent balance and terminal reachability are due to @RickyDash. We use
@adammcarter's simple-prime ownership lemmas, as described by @keithtyser
in desk note 267652. Related work by @drdedge and @salesforceMekel partitions
the support by the two original seeds and asks for rank functions. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H2_R1

open scoped Classical

theorem empty_later {F : Finset ℕ → Finset ℕ} (fixed : F ∅ = ∅)
    {X : Finset ℕ} {d k : ℕ} (empty : F^[d] X = ∅) (le : d ≤ k) :
    F^[k] X = ∅ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm, Function.iterate_add_apply, empty]
  exact Function.iterate_fixed fixed j

/-- Each edge can be read upwards by the unique supplier function or downwards
by one round of factoring. A path synchronizes the two iteration counts. -/
theorem trace_path {E : ℕ → ℕ → Prop} {f : ℕ → ℕ} {F : Finset ℕ → Finset ℕ}
    (owner : ∀ {q p}, E q p → f q = p)
    (next : ∀ {q p} {T : Finset ℕ}, E q p → p ∈ T → q ∈ F T)
    {l p : ℕ} (path : Relation.ReflTransGen E l p) :
    ∃ k : ℕ, f^[k] l = p ∧ ∀ (X : Finset ℕ) (d : ℕ), p ∈ F^[d] X → l ∈ F^[d+k] X := by
  induction path with
  | refl => exact ⟨0, rfl, fun _ _ h => h⟩
  | tail path edge ih =>
    obtain ⟨k, hit, back⟩ := ih
    refine ⟨k+1, ?_, ?_⟩
    · rw [Function.iterate_succ_apply', hit, owner edge]
    · intro X d hm
      have prev := next edge hm
      rw [← Function.iterate_succ_apply' F d X] at prev
      simpa only [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using back X (d+1) prev

/-- Every prime in the support occurs in a layer of one of the two seeds.
An uncovered prime of largest label could have no supplier. -/
theorem occurs_in_layer {S X Y : Finset ℕ} {F : Finset ℕ → Finset ℕ} {E : ℕ → ℕ → Prop}
    (supply : ∀ q ∈ S, q ∈ X ∨ q ∈ Y ∨ ∃ p ∈ S, E q p)
    (strict : ∀ {q p}, E q p → q < p)
    (next : ∀ {q p} {T : Finset ℕ}, E q p → p ∈ T → q ∈ F T) :
    ∀ q ∈ S, ∃ d : ℕ, q ∈ F^[d] X ∨ q ∈ F^[d] Y := by
  classical
  let missing := S.filter fun q => ¬ ∃ d : ℕ, q ∈ F^[d] X ∨ q ∈ F^[d] Y
  intro q hq
  by_contra h
  have hne : missing.Nonempty := ⟨q, Finset.mem_filter.mpr ⟨hq, h⟩⟩
  let m := missing.max' hne
  obtain ⟨hm, absent⟩ := Finset.mem_filter.mp (missing.max'_mem hne)
  change m ∈ S at hm
  change ¬ ∃ d : ℕ, m ∈ F^[d] X ∨ m ∈ F^[d] Y at absent
  rcases supply m hm with hx | hy | ⟨p, hp, edge⟩
  · exact absent ⟨0, Or.inl hx⟩
  · exact absent ⟨0, Or.inr hy⟩
  · have outside : p ∉ missing := fun hin => (strict edge).not_ge (missing.le_max' p hin)
    have appears : ∃ d : ℕ, p ∈ F^[d] X ∨ p ∈ F^[d] Y := by
      by_contra h'
      exact outside (Finset.mem_filter.mpr ⟨hp, h'⟩)
    obtain ⟨d, hX | hY⟩ := appears
    · apply absent
      exact ⟨d+1, Or.inl (by rw [Function.iterate_succ_apply']; exact next edge hX)⟩
    · apply absent
      exact ⟨d+1, Or.inr (by rw [Function.iterate_succ_apply']; exact next edge hY)⟩

/-- Two empty layers bound the whole upward cone of every starting vertex. -/
theorem cone_from_layers {S X Y : Finset ℕ} {F : Finset ℕ → Finset ℕ}
    {E : ℕ → ℕ → Prop} {D : ℕ} (fixed : F ∅ = ∅)
    (supply : ∀ q ∈ S, q ∈ X ∨ q ∈ Y ∨ ∃ p ∈ S, E q p)
    (strict : ∀ {q p}, E q p → q < p)
    (unique : Relator.RightUnique E)
    (next : ∀ {q p} {T : Finset ℕ}, E q p → p ∈ T → q ∈ F T)
    (hx : F^[D] X = ∅) (hy : F^[D] Y = ∅) (l : ℕ) :
    (S.filter fun p => Relation.ReflTransGen E l p).card ≤ D := by
  classical
  let f (q : ℕ) := if h : ∃ p, E q p then h.choose else q
  have owner {q p : ℕ} (edge : E q p) : f q = p := by
    have h : ∃ v, E q v := ⟨p, edge⟩
    simpa only [f, dif_pos h] using unique h.choose_spec edge
  have sub : (S.filter fun p => Relation.ReflTransGen E l p) ⊆
      (Finset.range D).image (fun k : ℕ => f^[k] l) := by
    intro p hp
    obtain ⟨hin, path⟩ := Finset.mem_filter.mp hp
    obtain ⟨k, hit, back⟩ := trace_path (E := E) (f := f) (F := F) owner next path
    obtain ⟨d, appears⟩ := occurs_in_layer (E := E) (F := F) supply strict next p hin
    refine Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr ?_, hit⟩
    by_contra! hk
    rcases appears with mem | mem
    · have bad := back X d mem
      rw [empty_later fixed hx (by omega : D ≤ d+k)] at bad
      exact Finset.notMem_empty _ bad
    · have bad := back Y d mem
      rw [empty_later fixed hy (by omega : D ≤ d+k)] at bad
      exact Finset.notMem_empty _ bad
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (Finset.card_range D).le)

/-- A nonempty layer at depth k exhibits k+1 distinct vertices of the support
above its member. -/
theorem layer_witness {S A : Finset ℕ} {F : Finset ℕ → Finset ℕ} {E : ℕ → ℕ → Prop}
    (start : A ⊆ S)
    (inside : ∀ {q p}, E q p → q ∈ S)
    (strict : ∀ {q p}, E q p → q < p)
    (step : ∀ {T : Finset ℕ}, T ⊆ S → ∀ q ∈ F T, ∃ p ∈ T, E q p)
    (k : ℕ) : ∀ q ∈ F^[k] A, q ∈ S ∧ ∃ C : Finset ℕ, k+1 ≤ C.card ∧
      ∀ r ∈ C, r ∈ S ∧ q ≤ r ∧ Relation.ReflTransGen E q r := by
  induction k with
  | zero =>
    intro q hq
    have hs := start hq
    refine ⟨hs, {q}, by simp, ?_⟩
    intro r hr
    obtain rfl := Finset.mem_singleton.mp hr
    exact ⟨hs, le_rfl, .refl⟩
  | succ k ih =>
    intro q hq
    rw [Function.iterate_succ_apply'] at hq
    have sub : F^[k] A ⊆ S := fun x hx => (ih x hx).1
    obtain ⟨p, hp, edge⟩ := step sub q hq
    obtain ⟨_, C, size, above⟩ := ih p hp
    have fresh : q ∉ C := fun hc => (strict edge).not_ge (above q hc).2.1
    refine ⟨inside edge, insert q C, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem fresh]
      omega
    · intro r hr
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact ⟨inside edge, le_rfl, .refl⟩
      · obtain ⟨hs, hpr, path⟩ := above r hr
        exact ⟨hs, (strict edge).le.trans hpr, path.head edge⟩

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_three_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2
  (balance_three reaches_leaf)

theorem smaller_shift_factor {q p : ℕ} (hq : q.Prime) (hp : p.Prime)
    (hq' : 3 < q) (hp' : 3 < p) (div : q ∣ p+1) : q < p := by
  obtain ⟨t, ht⟩ := hp.odd_of_ne_two (by omega)
  rw [show p+1 = 2*(t+1) by omega] at div
  rcases hq.dvd_mul.mp div with two | half
  · have := Nat.le_of_dvd (by decide : 0 < 2) two
    omega
  · have := Nat.le_of_dvd (Nat.succ_pos t) half
    omega

/-- For each n the same numerical cutoff works in both directions. The two
seed computations use only the corresponding exponent. -/
theorem seed_layers_iff (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (hr : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n ↔ p = 3) (D : ℕ) :
    let Q := fun m : ℕ => m.primeFactors.filter (3 < ·)
    let F := fun T : Finset ℕ => T.biUnion fun p => Q (p+1)
    let S := (n.primeFactors.erase 2).erase 3
    let E := fun q p : ℕ => q ∈ S ∧ p ∈ S ∧ q < p ∧ q ∣ p+1
    (∀ l ∈ S, (∀ q ∈ S, ¬ (q < l ∧ q ∣ l+1)) →
      (S.filter fun p => Relation.ReflTransGen E l p).card ≤ D) ↔
      F^[D] (Q (2^padicValNat 2 n + 1)) = ∅ ∧ F^[D] (Q (3^n.factorization 3 + 1)) = ∅ := by
  classical
  intro Q F S E
  let a := padicValNat 2 n
  let e := n.factorization 3
  let X := Q (2^a+1)
  let Y := Q (3^e+1)
  have memQ {m q : ℕ} (nonzero : m ≠ 0) : q ∈ Q m ↔ q.Prime ∧ 3 < q ∧ q ∣ m := by
    simp only [Q, Finset.mem_filter, Nat.mem_primeFactors_of_ne_zero nonzero]
    tauto
  have pr {p : ℕ} (hp : p ∈ S) : p.Prime ∧ 3 < p := by
    obtain ⟨ne3, hp'⟩ := Finset.mem_erase.mp hp
    obtain ⟨ne2, mem⟩ := Finset.mem_erase.mp hp'
    have prime := Nat.prime_of_mem_primeFactors mem
    exact ⟨prime, by have := prime.two_le; omega⟩
  have hP (p : ℕ) (hp : p ∈ S) : p.Prime ∧ p ≠ 2 :=
    ⟨(pr hp).1, by have := (pr hp).2; omega⟩
  have away {p : ℕ} (above : 3 < p) : p ∉ ({3} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  have bal : (2^a+1)*(3^e+1)*(∏ p ∈ S, (p+1)) = 2^(a+1)*3^e*(∏ p ∈ S, p) :=
    (balance_three hn hr).2
  obtain ⟨closed, binary, unique, _, _, _, ternary, _⟩ := facts hP prime_dvd_three_pow bal
  have makeEdge {q p : ℕ} (hq : q ∈ S) (hp : p ∈ S) (hd : q ∣ p+1) : E q p :=
    ⟨hq, hp, smaller_shift_factor (pr hq).1 (pr hp).1 (pr hq).2 (pr hp).2 hd, hd⟩
  have Xsub : X ⊆ S := by
    intro p hp
    obtain ⟨pp, gt, div⟩ := (memQ (by positivity : 2^a+1 ≠ 0)).mp hp
    exact binary p pp (by omega) (away gt) div
  have Ysub : Y ⊆ S := by
    intro p hp
    obtain ⟨pp, gt, div⟩ := (memQ (by positivity : 3^e+1 ≠ 0)).mp hp
    exact ternary p pp (by omega) (away gt) div
  have supply (q : ℕ) (hq : q ∈ S) : q ∈ X ∨ q ∈ Y ∨ ∃ p ∈ S, E q p := by
    obtain ⟨qp, gt⟩ := pr hq
    have divides : q ∣ (2^a+1)*(3^e+1)*(∏ p ∈ S, (p+1)) := by
      rw [bal]
      exact (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq).mul_left _
    rcases qp.dvd_mul.mp divides with seed | shifts
    · rcases qp.dvd_mul.mp seed with h | h
      · exact Or.inl ((memQ (by positivity)).mpr ⟨qp, gt, h⟩)
      · exact Or.inr (Or.inl ((memQ (by positivity)).mpr ⟨qp, gt, h⟩))
    · obtain ⟨p, hp, hd⟩ := (Prime.dvd_finsetProd_iff qp.prime _).mp shifts
      exact Or.inr (Or.inr ⟨p, hp, makeEdge hq hp hd⟩)
  have strict {q p : ℕ} (edge : E q p) : q < p := edge.2.2.1
  have next {q p : ℕ} {T : Finset ℕ} (edge : E q p) (hp : p ∈ T) : q ∈ F T :=
    Finset.mem_biUnion.mpr ⟨p, hp, (memQ (Nat.succ_ne_zero p)).mpr
      ⟨(pr edge.1).1, (pr edge.1).2, edge.2.2.2⟩⟩
  have step {T : Finset ℕ} (sub : T ⊆ S) (q : ℕ) (hq : q ∈ F T) : ∃ p ∈ T, E q p := by
    obtain ⟨p, hp, hc⟩ := Finset.mem_biUnion.mp hq
    obtain ⟨qp, gt, div⟩ := (memQ (Nat.succ_ne_zero p)).mp hc
    have hin := closed q qp (by omega) (away gt) p (sub hp) div
    exact ⟨p, hp, makeEdge hin (sub hp) div⟩
  constructor
  · intro cap
    have extinct (A : Finset ℕ) (sub : A ⊆ S) : F^[D] A = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hs, C, size, chain⟩ := layer_witness (E := E) (F := F) sub
        (fun h => h.1) strict step D q hq
      obtain ⟨l, hl, leaf, path⟩ := reaches_leaf E (fun _ _ _ _ h => strict h) q hs
      have root : ∀ r ∈ S, ¬ (r < l ∧ r ∣ l+1) := fun r hr' pair => leaf r hr' ⟨hr', hl, pair⟩
      have incl : C ⊆ S.filter (fun r => Relation.ReflTransGen E l r) := by
        intro r hrc
        obtain ⟨hsr, _, right⟩ := chain r hrc
        exact Finset.mem_filter.mpr ⟨hsr, path.trans right⟩
      have upper := (Finset.card_le_card incl).trans (cap l hl root)
      omega
    exact ⟨extinct X Xsub, extinct Y Ysub⟩
  · rintro ⟨hx, hy⟩ l _ _
    have functional : Relator.RightUnique E := by
      intro q p r u v
      exact unique q (pr u.1).1 (hP q u.1).2 (away (pr u.1).2) p u.2.1 r v.2.1 u.2.2.2 v.2.2.2
    exact cone_from_layers (S := S) (X := X) (Y := Y) (E := E) (F := F)
      (by simp [F]) supply strict functional next hx hy l

/-- The lowest dyadic part of the binary exponent supplies a Fermat factor.
The lowest dyadic part of the ternary exponent supplies exactly the factor
3^2+1 in this factorization. -/
theorem seed_product (a e : ℕ) (ha : a ≠ 0) (he : e % 4 = 2) :
    let U := 2^a+1
    let V := 3^e+1
    let B := 2^(ordProj[2] a)+1
    U*V = 10*B*((U/B)*(V/10)) := by
  intro U V B
  have ho : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp
    (fun h => Nat.not_dvd_ordCompl Nat.prime_two ha (even_iff_two_dvd.mp h))
  have hB : B ∣ U := by
    have power : ((2 : ℕ)^(ordProj[2] a))^(ordCompl[2] a) = 2^a := by
      rw [← pow_mul, Nat.ordProj_mul_ordCompl_eq_self]
    have lift := ho.nat_add_dvd_pow_add_pow (2^(ordProj[2] a)) 1
    rw [power, one_pow] at lift
    exact lift
  have oddPart : Odd (2*(e/4)+1) := ⟨e/4, by omega⟩
  have h10 : 10 ∣ V := by
    have power : ((3 : ℕ)^2)^(2*(e/4)+1) = 3^e := by
      rw [← pow_mul, show 2*(2*(e/4)+1) = e by omega]
    have lift := oddPart.nat_add_dvd_pow_add_pow (3^2 : ℕ) 1
    rw [power, one_pow] at lift
    exact lift
  calc
    U * V = (B*(U/B))*(10*(V/10)) :=
      congrArg₂ (· * ·) (Nat.mul_div_cancel' hB).symm (Nat.mul_div_cancel' h10).symm
    _ = _ := by ring

/-- At every positive depth the Fermat factor and the product of the remaining
cofactors together generate exactly the same primes as the two original seeds. -/
theorem cofactor_layers (a e D : ℕ) (ha : a ≠ 0) (he : e % 4 = 2) (hD : 0 < D) :
    let Q := fun m : ℕ => m.primeFactors.filter (3 < ·)
    let F := fun T : Finset ℕ => T.biUnion fun p => Q (p+1)
    let U := 2^a+1
    let V := 3^e+1
    let B := 2^(ordProj[2] a)+1
    F^[D] (Q U) ∪ F^[D] (Q V) = F^[D] (Q B) ∪ F^[D] (Q ((U/B)*(V/10))) := by
  intro Q F U V B
  let C := (U/B)*(V/10)
  have product : U*V = 10*B*C := seed_product a e ha he
  have posU : 0 < U := Nat.succ_pos _
  have posV : 0 < V := Nat.succ_pos _
  have posB : 0 < B := Nat.succ_pos _
  have nonzeroC : C ≠ 0 := by
    intro zero
    rw [zero, Nat.mul_zero] at product
    exact (Nat.mul_pos posU posV).ne' product
  have primeUnion {x y : ℕ} (hx : x ≠ 0) (hy : y ≠ 0) : Q (x*y) = Q x ∪ Q y := by
    simp only [Q, Nat.primeFactors_mul hx hy, Finset.filter_union]
  have seeds : Q U ∪ Q V = (Q 10 ∪ Q B) ∪ Q C := by
    rw [← primeUnion posU.ne' posV.ne', product,
      primeUnion (by positivity) nonzeroC, primeUnion (by decide) posB.ne']
  have rounds (k : ℕ) (T W : Finset ℕ) : F^[k] (T ∪ W) = F^[k] T ∪ F^[k] W := by
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, F, Finset.union_biUnion]
  have ten : F^[1] (Q 10) = ∅ := by decide +kernel
  have dies := empty_later (F := F) (by simp [F]) ten hD
  have same := congrArg (F^[D]) seeds
  simpa only [rounds, dies, Finset.empty_union] using same

/-- Uniform termination for the Fermat factor indexed by the binary exponent. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    let Q := fun m : ℕ => m.primeFactors.filter (3 < ·)
    let a := padicValNat 2 n
    (fun T : Finset ℕ => T.biUnion fun p => Q (p+1))^[D] (Q (2^(ordProj[2] a)+1)) = ∅

/-- Uniform termination for the product left after removing the Fermat factor
from the binary seed and 10 from the ternary seed. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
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
    let Q := fun m : ℕ => m.primeFactors.filter (3 < ·)
    let a := padicValNat 2 n
    let B := 2^(ordProj[2] a)+1
    let C := ((2^a+1)/B)*((3^n.factorization 3+1)/10)
    (fun T : Finset ℕ => T.biUnion fun p => Q (p+1))^[D] (Q C) = ∅

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2.H2 := by
  rintro ⟨i, fermat⟩ ⟨j, rest⟩
  let D := max 1 (max i j)
  refine ⟨D, ?_⟩
  intro n hn hr he hmod hE hA hB hC
  let Q := fun m : ℕ => m.primeFactors.filter (3 < ·)
  let F := fun T : Finset ℕ => T.biUnion fun p => Q (p+1)
  have fixed : F ∅ = ∅ := by simp [F]
  let a := padicValNat 2 n
  let e := n.factorization 3
  let B := 2^(ordProj[2] a)+1
  let C := ((2^a+1)/B)*((3^e+1)/10)
  have two := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn
  have pos : 0 < a := by
    change 0 < padicValNat 2 n
    rw [← Nat.factorization_def n Nat.prime_two]
    exact Nat.prime_two.factorization_pos_of_dvd hn.2.ne' two
  have hF : F^[i] (Q B) = ∅ := fermat n hn hr he hmod hE hA hB hC
  have hR : F^[j] (Q C) = ∅ := rest n hn hr he hmod hE hA hB hC
  have same := cofactor_layers a e D pos.ne' hmod (by dsimp [D]; omega)
  change F^[D] (Q (2^a+1)) ∪ F^[D] (Q (3^e+1)) = F^[D] (Q B) ∪ F^[D] (Q C) at same
  rw [empty_later fixed hF (by dsimp [D]; omega : i ≤ D),
    empty_later fixed hR (by dsimp [D]; omega : j ≤ D), Finset.empty_union] at same
  exact (seed_layers_iff n hn hr D).mpr (Finset.union_eq_empty.mp same)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R2_H2_R1
