import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H2_R1

/-! # Odd-part descent on the one-child primes

For a simple prime p put d(p) equal to the odd part of p+1. On the set U of
one-child primes in the high window, all steps that stay in U strictly
decrease. A prime in U can be the image of at most one other member of U by
the unitary divisor product. Hence the terminal vertex and distance to it
determine every vertex of U. Seven compulsory odd primes already have their unique suppliers in the small
window. Only 223, 7933 and 19423 can be supplied by a high vertex, each once.
If at most R other vertices exit immediately and at most one vertex exits
after exactly D internal steps, every vertex outside a longest descent has
one of at most R+2 other terminal vertices and depth less than D. Including
the fixed small window gives a bound of (R+2)*D+7.

The unitary balance identity of Subbarao and Warren and uniqueness of a
simple supplier are formalized in @adammcarter's merged reductions. The window and the
one-chain criterion are from @jaredsaintaubin (PR #58234), following
@Rexarrior (PR #45732). The three available small primes also occur in
the supplier sieve of @jaredsaintaubin (PR #39881). @romius's related
parent reduction (PR #91542) also counts vertices by terminal and depth
and identifies these three small children. Here a single fixed depth with
at most one vertex allows the longest pure path to have arbitrary length. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1

/-- If at most R starting vertices have no smaller neighbor and a single root supports
depth D, all but at most (R-1)D vertices lie on one path. -/
private theorem pathCover (descend : ℕ → ℕ) (U : Finset ℕ) (R D : ℕ)
    (decreases : ∀ p ∈ U, descend p < p)
    (uniqueStep : ∀ p ∈ U, ∀ q ∈ U, descend p ∈ U → descend p = descend q → p = q)
    (roots : (U.filter (fun p => descend p ∉ U)).card ≤ R)
    : let stopsAfter (V : Finset ℕ) (p k : ℕ) :=
        (∀ i ≤ k, descend^[i] p ∈ V) ∧ descend (descend^[k] p) ∉ V
      (∀ p q, stopsAfter U p D → stopsAfter U q D → descend^[D] p = descend^[D] q) →
    ∃ L : List ℕ, L.Nodup ∧ L.IsChain (fun p q => p = descend q) ∧
      (∀ p ∈ L, p ∈ U) ∧ (U \ L.toFinset).card ≤ (R - 1) * D := by
  classical
  intro stopsAfter uniqueDeepRoot
  have existsStop (U : Finset ℕ)
      (decreases : ∀ p ∈ U, descend p < p) (p : ℕ) (hp : p ∈ U) :
      ∃ k, stopsAfter U p k := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      by_cases inside : descend p ∈ U
      · obtain ⟨k, path, last⟩ := ih _ (decreases p hp) inside
        refine ⟨k + 1, ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact hp
          | succ i => exact path i (by omega)
        · exact last
      · refine ⟨0, ?_, inside⟩
        intro i hi
        obtain rfl : i = 0 := by omega
        exact hp

  have cancelDescent (U : Finset ℕ)
      (uniqueStep : ∀ p ∈ U, ∀ q ∈ U, descend p ∈ U → descend p = descend q → p = q)
      {p q k : ℕ} (hp : ∀ i ≤ k, descend^[i] p ∈ U)
      (hq : ∀ i ≤ k, descend^[i] q ∈ U) (eq : descend^[k] p = descend^[k] q) :
      p = q := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      apply ih (fun i hi => hp i (by omega)) (fun i hi => hq i (by omega))
      have hlast := hp (k+1) (by omega)
      rw [Function.iterate_succ_apply'] at hlast
      simp only [Function.iterate_succ_apply'] at eq
      exact uniqueStep _ (hp k (by omega)) _ (hq k (by omega)) hlast eq

  have shiftStop {U : Finset ℕ} {p k : ℕ} (path : stopsAfter U p k)
      {d : ℕ} (hd : d ≤ k) :
      stopsAfter U (descend^[k-d] p) d ∧
        descend^[d] (descend^[k-d] p) = descend^[k] p := by
    have last : descend^[d] (descend^[k-d] p) = descend^[k] p := by
      rw [← Function.iterate_add_apply, Nat.add_sub_of_le hd]
    refine ⟨⟨?_, by rw [last]; exact path.2⟩, last⟩
    intro i hi
    rw [← Function.iterate_add_apply]
    exact path.1 _ (by omega)
  by_cases nonempty : U.Nonempty
  · let depth (p : ℕ) := if hp : p ∈ U then (existsStop U decreases p hp).choose else 0
    have hdepth (p : ℕ) (hp : p ∈ U) : stopsAfter U p (depth p) := by
      simpa only [depth, dif_pos hp] using (existsStop U decreases p hp).choose_spec
    let root (p : ℕ) := descend^[depth p] p
    obtain ⟨m, hm, longest⟩ := U.exists_max_image depth nonempty
    let L : List ℕ := List.ofFn (fun i : Fin (depth m + 1) => descend^[depth m - i.val] m)
    have pathMem {i : ℕ} (hi : i ≤ depth m) : descend^[i] m ∈ L := by
      apply List.mem_ofFn.mpr
      exact ⟨⟨depth m - i, by omega⟩, by simp only; congr 2; omega⟩
    have members (p : ℕ) (hp : p ∈ L) : p ∈ U := by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact (hdepth m hm).1 _ (Nat.sub_le _ _)
    have increasing : L.IsChain (· < ·) := by
      apply List.isChain_ofFn.mpr
      intro i hi
      change descend^[depth m - i] m < descend^[depth m - (i+1)] m
      rw [show depth m - i = (depth m - (i+1)) + 1 by omega, Function.iterate_succ_apply']
      exact decreases _ ((hdepth m hm).1 _ (Nat.sub_le _ _))
    have edges : L.IsChain (fun p q => p = descend q) := by
      apply List.isChain_ofFn.mpr
      intro i hi
      change descend^[depth m - i] m = descend (descend^[depth m - (i+1)] m)
      rw [show depth m - i = (depth m - (i+1)) + 1 by omega, Function.iterate_succ_apply']
    have nod : L.Nodup := (List.isChain_iff_pairwise.mp increasing).imp (fun h => Nat.ne_of_lt h)
    refine ⟨L, nod, edges, members, ?_⟩
    have sameRoot {p : ℕ} (hp : p ∈ U) (hr : root p = root m) : p ∈ L := by
      have le := longest p hp
      obtain ⟨shorter, same⟩ := shiftStop (hdepth m hm) le
      have eq := cancelDescent U uniqueStep (hdepth p hp).1 shorter.1 (hr.trans same.symm)
      exact eq ▸ pathMem (Nat.sub_le _ _)
    let rootsSet := U.filter (fun p => descend p ∉ U)
    have biggestRoot : root m ∈ rootsSet :=
      Finset.mem_filter.mpr ⟨(hdepth m hm).1 _ le_rfl, (hdepth m hm).2⟩
    let code (p : ℕ) := (root p, depth p)
    have maps : Set.MapsTo code (↑(U \ L.toFinset) : Set ℕ)
        (↑(rootsSet.erase (root m) ×ˢ Finset.range D) : Set (ℕ × ℕ)) := by
      intro p hp
      obtain ⟨pu, missing⟩ := Finset.mem_sdiff.mp hp
      have depth_lt : depth p < D := by
        by_contra! deep
        obtain ⟨left, hl⟩ := shiftStop (hdepth p pu) deep
        obtain ⟨right, hr⟩ := shiftStop (hdepth m hm) (deep.trans (longest p pu))
        have eq := uniqueDeepRoot _ _ left right
        exact missing (List.mem_toFinset.mpr (sameRoot pu (hl.symm.trans (eq.trans hr))))
      exact Finset.mem_product.mpr
        ⟨Finset.mem_erase.mpr ⟨fun eq => missing (List.mem_toFinset.mpr (sameRoot pu eq)),
          Finset.mem_filter.mpr ⟨(hdepth p pu).1 _ le_rfl, (hdepth p pu).2⟩⟩,
         Finset.mem_range.mpr depth_lt⟩
    have inj : Set.InjOn code (↑(U \ L.toFinset) : Set ℕ) := by
      intro p hp q hq he
      have hroot : root p = root q := congrArg Prod.fst he
      have hlen : depth p = depth q := congrArg Prod.snd he
      have lp := hdepth p (Finset.mem_sdiff.mp hp).1
      have lq := hdepth q (Finset.mem_sdiff.mp hq).1
      unfold root at hroot
      rw [← hlen] at lq hroot
      exact cancelDescent U uniqueStep lp.1 lq.1 hroot
    have count := Finset.card_le_card_of_injOn code maps inj
    apply count.trans
    rw [Finset.card_product, Finset.card_range, Finset.card_erase_of_mem biggestRoot]
    exact Nat.mul_le_mul_right D (Nat.sub_le_sub_right roots 1)
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp nonempty
    exact ⟨[], by simp, by simp, by simp, by simp⟩

private theorem supplierFacts {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) (dn : 2 ∣ n) :
    let simple := fun p : ℕ => p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p, simple p → c ∣ p+1 → c ∣ n) ∧
    (∀ c : ℕ, c.Prime → c ≠ 2 → c ∉ S → ∀ p, simple p → ∀ q, simple q →
      c ∣ p+1 → c ∣ q+1 → p = q) := by
  intro simple
  obtain ⟨K, K', P, primes, ker, _, _, balance, support⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7
      hn hs dn
  obtain ⟨closed, _, unique, _⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts primes ker balance
  refine ⟨?_, ?_⟩
  · intro c cp c2 cs p pp hd
    exact ((support c).mp (closed c cp c2 cs p ((support p).mpr pp) hd)).2.2.1
  · intro c cp c2 cs p pp q qp
    exact unique c cp c2 cs p ((support p).mpr pp) q ((support q).mpr qp)

set_option maxHeartbeats 600000 in
private theorem lowSuppliers {n : ℕ} {S : Finset ℕ} (U : Finset ℕ)
    (hn : Erdos1052.IsUnitaryPerfect n) (dn : 2 ∣ n)
    (hs : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (minimum : ∀ p ∈ S, 25000 ≤ p) (h5 : 5 ∣ n) (h19 : 19 ∣ n) (h223 : 223 ∣ n)
    (h607 : 607 ∣ n) (h3967 : 3967 ∣ n) (h7933 : 7933 ∣ n) (h19423 : 19423 ∣ n)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
        q = 3967 ∨ q = 7933 ∨ q = 19423)
    (highFloor : ∀ p ∈ U, 49468 ≤ p)
    (highSimple : ∀ {p}, p ∈ U → p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S) :
    let child (p : ℕ) := (p+1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S)
    let lowChildren (p : ℕ) := (child p).filter (· < 49468)
    (U.filter (fun p => (lowChildren p).Nonempty)).card ≤ 3 := by
  classical
  intro children lowChildren
  obtain ⟨closure, unique⟩ := supplierFacts hn hs dn
  let slots : Finset ℕ := {223, 7933, 19423}
  have available {p c : ℕ} (hp : p ∈ U) (hc : c ∈ lowChildren p) : c ∈ slots := by
    obtain ⟨ordinary, small⟩ := Finset.mem_filter.mp hc
    obtain ⟨cf, c2, cs⟩ := Finset.mem_filter.mp ordinary
    obtain ⟨cp, cd, _⟩ := Nat.mem_primeFactors.mp cf
    have ps := highSimple hp
    have cn := closure c cp c2 cs p ps cd
    have sq : ¬ c^2 ∣ n := fun h => cs ((hs c).mpr ⟨cp, c2, h⟩)
    have taken (r : ℕ) (rp : r.Prime) (r2 : r ≠ 2) (rn : r ∣ n) (lo : r < 25000)
        (edge : c ∣ r+1) : False := by
      have rs : r ∉ S := fun h => (Nat.not_le_of_lt lo) (minimum r h)
      have eq := unique c cp c2 cs p ps r ⟨rp, r2, rn, rs⟩ cd edge
      have above : 49468 ≤ r := eq ▸ highFloor p hp
      exact (Nat.not_le_of_lt lo) ((by decide : 25000 ≤ 49468).trans above)
    rcases gap c cp cn sq small with h|h|h|h|h|h|h|h|h|h|h <;> subst c
    · exact (c2 rfl).elim
    · exact (taken 5 (by norm_num) (by decide) h5 (by decide) (by decide)).elim
    · exact (taken 19 (by norm_num) (by decide) h19 (by decide) (by decide)).elim
    · exact (taken 223 (by norm_num) (by decide) h223 (by decide) (by decide)).elim
    · exact (taken 607 (by norm_num) (by decide) h607 (by decide) (by decide)).elim
    · exact (taken 3967 (by norm_num) (by decide) h3967 (by decide) (by decide)).elim
    · decide
    · exact (taken 19423 (by norm_num) (by decide) h19423 (by decide) (by decide)).elim
    · exact (taken 7933 (by norm_num) (by decide) h7933 (by decide) (by decide)).elim
    · decide
    · decide
  let W := (U).filter (fun p => (lowChildren p).Nonempty)
  let child (p : ℕ) := if h : (lowChildren p).Nonempty then (lowChildren p).min' h else 0
  have chosen {p : ℕ} (hp : p ∈ W) : child p ∈ lowChildren p := by
    have h := (Finset.mem_filter.mp hp).2
    simpa only [child, dif_pos h] using (lowChildren p).min'_mem h
  have inj : Set.InjOn child (↑W : Set ℕ) := by
    intro p hp q hq eq
    obtain ⟨cf, c2, cs⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp (chosen hp)).1
    have cq := Nat.dvd_of_mem_primeFactors (Finset.mem_filter.mp (Finset.mem_filter.mp (chosen hq)).1).1
    exact unique _ (Nat.prime_of_mem_primeFactors cf) c2 cs p
      (highSimple (Finset.mem_filter.mp hp).1) q (highSimple (Finset.mem_filter.mp hq).1)
      (Nat.dvd_of_mem_primeFactors cf) (eq ▸ cq)
  have maps : Set.MapsTo child (↑W : Set ℕ) (↑slots : Set ℕ) := fun _ hp =>
    available (Finset.mem_filter.mp hp).1 (chosen hp)
  exact (Finset.card_le_card_of_injOn child maps inj).trans (by decide : slots.card ≤ 3)

private theorem highOrSmall {n p : ℕ} {S : Finset ℕ}
    (pf : p ∈ n.primeFactors) (p2 : p ≠ 2) (e : n.factorization p = 1)
    (one : ((p+1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S)).card = 1)
    (gap : ∀ q : ℕ, q.Prime → q ∣ n → ¬ q^2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨
        q = 3967 ∨ q = 7933 ∨ q = 19423) :
    49468 ≤ p ∨ p ∈ ({5, 19, 223, 607, 3967, 7933, 19423} : Finset ℕ) := by
  by_cases large : 49468 ≤ p
  · exact Or.inl large
  obtain ⟨pr, div, nz⟩ := Nat.mem_primeFactors.mp pf
  have square : ¬ p^2 ∣ n := by
    intro hs
    have := (pr.pow_dvd_iff_le_factorization nz).mp hs
    omega
  change ((p+1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S)).card = 1 at one
  have nontrivial : (p+1).primeFactors ≠ {2} := by
    intro eq
    have empty : ({2} : Finset ℕ).filter (fun q => q ≠ 2 ∧ q ∉ S) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨h, ne, _⟩ := Finset.mem_filter.mp hq
      exact ne (Finset.mem_singleton.mp h)
    rw [eq, empty] at one
    contradiction
  right
  rcases gap p pr div square (by omega) with h|h|h|h|h|h|h|h|h|h|h <;> subst p
  · exact (p2 rfl).elim
  · exact (nontrivial (Nat.primeFactors_prime_pow (k := 2) (by decide) Nat.prime_two)).elim
  · decide
  · exact (nontrivial (Nat.primeFactors_prime_pow (k := 3) (by decide) Nat.prime_two)).elim
  · decide
  · exact (nontrivial (Nat.primeFactors_prime_pow (k := 5) (by decide) Nat.prime_two)).elim
  all_goals decide

/-- Bound the immediate exits whose unique ordinary child is also in the high window. -/
def H1 : Prop := ∃ R : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
     Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    let X := (Nat.log2 (a+2)+1)*(a+2)
    let V := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1 ∧ p<X)
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun q=>q≠2 ∧ q∉S)
    let U := (V.filter (fun p => (child p).card = 1)).filter (49468 ≤ ·)
    let d := fun p : ℕ => (p+1).divMaxPow 2
    (U.filter (fun p => d p ∉ U ∧ ((child p).filter (· < 49468)) = ∅)).card ≤ R

/-- At some fixed depth at most one high prime exits immediately after that many steps. -/
def H2 : Prop := ∃ D : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
     Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 48 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 49468 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 7933 ∨ q = 19423) →
    let X := (Nat.log2 (a+2)+1)*(a+2)
    let V := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1 ∧ p<X)
    let child := fun p : ℕ => (p+1).primeFactors.filter (fun q=>q≠2 ∧ q∉S)
    let U := (V.filter (fun p => (child p).card = 1)).filter (49468 ≤ ·)
    let d := fun p : ℕ => (p+1).divMaxPow 2
    let exits := fun p : ℕ => (∀ i ≤ D, d^[i] p ∈ U) ∧ d (d^[D] p) ∉ U
    ∀ p q : ℕ, exits p → exits q → p = q

section
set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H2_R1.H2 := by
  classical
  rintro ⟨R, number⟩ ⟨D, deep⟩
  refine ⟨(R + 2) * D + 7, ?_⟩
  intro n
  dsimp only
  intro hn nsq S hs large prod h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin minimum h8191 h7933 h19423 gap
  let a := padicValNat 2 n
  let X := (Nat.log2 (a+2)+1)*(a+2)
  let V := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧ p < X)
  let child (p : ℕ) := (p+1).primeFactors.filter (fun q => q ≠ 2 ∧ q ∉ S)
  let marked := V.filter (fun p => (child p).card = 1)
  let U := marked.filter (49468 ≤ ·)
  let descend (p : ℕ) := (p+1).divMaxPow 2
  let lowChildren (p : ℕ) := (child p).filter (· < 49468)
  let smallPrimes : Finset ℕ := {5, 19, 223, 607, 3967, 7933, 19423}
  have bound := number n hn nsq S hs large prod h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin minimum h8191 h7933 h19423 gap
  have level := deep n hn nsq S hs large prod h4 h3 h5 h7 h19 stable h16 h64 h31 h223 h607 h3967 h48 thin minimum h8191 h7933 h19423 gap
  have val : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have dn : 2 ∣ n := Nat.dvd_of_factorization_pos (by
    rw [val]
    exact (lt_of_lt_of_le (by decide : 0 < 48) h48).ne')
  have markedInfo {p : ℕ} (hp : p ∈ marked) :
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
    obtain ⟨v, _⟩ := Finset.mem_filter.mp hp
    obtain ⟨pf, h2, e, _⟩ := Finset.mem_filter.mp v
    exact ⟨pf, h2, e⟩

  have oddPartStep {p : ℕ} (hp : p ∈ marked) :
      (∃ j : ℕ, 0 < j ∧ p + 1 = 2^j * descend p) ∧ descend p < p := by
    obtain ⟨pf, p2, _⟩ := markedInfo hp
    have pp := Nat.prime_of_mem_primeFactors pf
    have evenSucc := (pp.odd_of_ne_two p2).add_one
    have pos : 0 < padicValNat 2 (p+1) :=
      one_le_padicValNat_of_dvd (Nat.succ_ne_zero _) evenSucc.two_dvd
    have eq : p+1 = 2^(padicValNat 2 (p+1)) * descend p :=
      (Nat.pow_padicValNat_mul_divMaxPow 2 (p+1)).symm
    have pow : 2^1 ≤ 2^(padicValNat 2 (p+1)) := Nat.pow_le_pow_right (by decide) pos
    have le := (Nat.mul_le_mul_right (descend p) pow).trans_eq eq.symm
    have low := pp.two_le
    simp only [pow_one] at le
    refine ⟨⟨_, pos, eq⟩, ?_⟩
    clear * - le low
    omega

  have highSimple {p : ℕ} (hp : p ∈ U) :
      p.Prime ∧ p ≠ 2 ∧ p ∣ n ∧ p ∉ S := by
    obtain ⟨pf, p2, e⟩ := markedInfo (Finset.mem_filter.mp hp).1
    obtain ⟨pr, div, nz⟩ := Nat.mem_primeFactors.mp pf
    refine ⟨pr, p2, div, ?_⟩
    intro hz
    have h := (pr.pow_dvd_iff_le_factorization nz).mp ((hs p).mp hz).2.2
    clear * - e h
    omega

  have highUniqueStep :
      ∀ p ∈ U, ∀ q ∈ U, descend p ∈ U → descend p = descend q → p = q := by
    have divides (p : ℕ) : descend p ∣ p+1 :=
      ⟨2^padicValNat 2 (p+1), (Nat.divMaxPow_mul_pow_padicValNat 2 (p+1)).symm⟩
    intro p hp q hq hh eq
    obtain ⟨pr, h2, _, ns⟩ := highSimple hh
    apply (supplierFacts hn hs dn).2 _ pr h2 ns p (highSimple hp) q (highSimple hq)
      (divides p)
    exact eq ▸ divides q
  have boundary : (U.filter (fun p => descend p ∉ U)).card ≤ R+3 := by
    have sub : U.filter (fun p => descend p ∉ U) ⊆
        U.filter (fun p => descend p ∉ U ∧ lowChildren p = ∅) ∪
        U.filter (fun p => (lowChildren p).Nonempty) := by
      intro p hp
      obtain ⟨pu, exit⟩ := Finset.mem_filter.mp hp
      rcases (lowChildren p).eq_empty_or_nonempty with h | h
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨pu, exit, h⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨pu, h⟩)
    exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (bound) (lowSuppliers U hn dn hs minimum h5 h19 h223 h607 h3967 h7933 h19423 gap
          (fun _ hp => (Finset.mem_filter.mp hp).2) highSimple)))
  obtain ⟨L, nod, chain, members, off⟩ := pathCover descend U (R+3) D
    (fun p hp => (oddPartStep (Finset.mem_filter.mp hp).1).2) highUniqueStep
    boundary (fun p q u v => congrArg (descend^[D]) (level p q u v))
  refine ⟨L, nod, ?_, fun p hp => markedInfo (Finset.mem_filter.mp (members p hp)).1, ?_⟩
  · apply List.isChain_iff_getElem.mpr
    intro i hi
    have rel := List.isChain_iff_getElem.mp chain i hi
    obtain ⟨j, hj, eq⟩ := (oddPartStep (Finset.mem_filter.mp
      (members _ (List.getElem_mem (l := L) (n := i+1) hi))).1).1
    exact ⟨j, hj, by rwa [rel]⟩
  · change (marked \ L.toFinset).card ≤ (R+2)*D+7
    have offCount : (U \ L.toFinset).card ≤ (R+2)*D := off
    have subset : marked \ L.toFinset ⊆ (U \ L.toFinset) ∪ smallPrimes := by
      intro p hp
      obtain ⟨markedMem, outside⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨pf, p2, e⟩ := markedInfo markedMem
      rcases highOrSmall pf p2 e (Finset.mem_filter.mp markedMem).2 gap with h | h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨markedMem, h⟩, outside⟩)
      · exact Finset.mem_union_right _ h
    have count : smallPrimes.card = 7 := by decide
    exact (Finset.card_le_card subset).trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add offCount count.le))

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R3_H2_R1_H2_R1
