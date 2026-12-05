import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1
import Mathlib

/-! Bound square-exponent targets by configurations of primes dividing two shifts. The valuation and cut estimates are from the parent reduction by sobrien032. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1_H1_R1
open Finset
open scoped BigOperators Classical
open OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1 (external_valuation family_estimates marked_profiles marked_coordinates marked_packet one_simple_occurrence)

/-- A maximum family of disjoint supports meets every support. -/
lemma packing_bound (Q : Finset ℕ) (v : ℕ → Finset ℕ) (B C : ℕ)
    (non : ∀ q ∈ Q, (v q).Nonempty)
    (degree : ∀ q ∈ Q, (Q.filter fun t => ¬ Disjoint (v q) (v t)).card ≤ B)
    (packs : ∀ Y ⊆ Q, (Y : Set ℕ).Pairwise (fun q t => Disjoint (v q) (v t)) → Y.card ≤ C) :
    Q.card ≤ B*C := by
  classical
  let L : Finset (Finset ℕ) := Q.powerset.filter fun (Y : Finset ℕ) => (Y : Set ℕ).Pairwise (fun q t => Disjoint (v q) (v t))
  have empty : ∅ ∈ L := by simp [L]
  obtain ⟨Y, yL, best⟩ := exists_max_image L card ⟨∅,empty⟩
  obtain ⟨ys, sep⟩ := mem_filter.mp yL
  have sub := mem_powerset.mp ys
  have cover : Q ⊆ Y.biUnion (fun q => Q.filter fun t => ¬ Disjoint (v q) (v t)) := by
    intro t ht
    by_contra absent
    have apart (q : ℕ) (hq : q ∈ Y) : Disjoint (v q) (v t) := by
      by_contra h
      exact absent (mem_biUnion.mpr ⟨q,hq,mem_filter.mpr ⟨ht,h⟩⟩)
    have miss : t ∉ Y := fun h => (non t ht).ne_empty (disjoint_self.mp (apart t h))
    have larger : insert t Y ∈ L := by
      apply mem_filter.mpr
      refine ⟨mem_powerset.mpr (insert_subset ht sub),?_⟩
      rw [coe_insert,Set.pairwise_insert]
      exact ⟨sep,fun q hq _ => ⟨(apart q hq).symm,apart q hq⟩⟩
    have bad := best _ larger
    rw [card_insert_of_notMem miss] at bad
    omega
  calc Q.card ≤ _ := card_le_card cover
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _q ∈ Y, B := sum_le_sum fun q hq => degree q (sub hq)
       _ = B*Y.card := by simp [Nat.mul_comm]
       _ ≤ B*C := Nat.mul_le_mul_left _ (packs Y sub sep)

/-- A bound on each fiber and on each injective selection bounds the domain. -/
lemma fan_bound (Z : Finset ℕ) (f : ℕ → ℕ) (A B : ℕ)
    (fiber : ∀ q ∈ Z, (Z.filter fun t => f t = f q).card ≤ A)
    (fans : ∀ Y ⊆ Z, Set.InjOn f (Y : Set ℕ) → Y.card ≤ B) : Z.card ≤ A*B := by
  classical
  apply packing_bound Z (fun q => {f q}) A B (by simp)
  · intro q hq
    simpa [eq_comm] using fiber q hq
  · intro Y sub sep
    apply fans Y sub
    intro a ha b hb eq
    by_contra ne
    have h := sep ha hb ne
    simp [eq] at h

/-- Bound the large exponent-two prime factors of one common divisor of shifts. -/
def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ,
  let S := n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1
  let shared := fun p r : ℕ =>
    ((p + 1).gcd (1 + r ^ n.factorization r)).primeFactors.filter
      fun t => 7 ≤ t ∧ n.factorization t = 2
  Erdos1052.IsUnitaryPerfect n → 4 ≤ S.card →
  ∀ p ∈ S, ∀ r ∈ n.primeFactors \ S, (shared p r).card ≤ A

/-- Bound selections with a fixed donor of one kind and distinct donors of the other kind. -/
def H2 : Prop := ∃ B : ℕ, ∀ n : ℕ,
  let S := n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1
  let shared := fun p r : ℕ =>
    ((p + 1).gcd (1 + r ^ n.factorization r)).primeFactors.filter
      fun t => 7 ≤ t ∧ n.factorization t = 2
  Erdos1052.IsUnitaryPerfect n → 4 ≤ S.card →
  ∀ (Y : Finset ℕ) (p r : ℕ → ℕ), (∀ q ∈ Y, p q ∈ S ∧ r q ∈ n.primeFactors \ S ∧
    q ∈ shared (p q) (r q)) →
    ((∃ a, ∀ q ∈ Y, p q = a) ∧ Set.InjOn r (Y : Set ℕ) ∨
     (∃ b, ∀ q ∈ Y, r q = b) ∧ Set.InjOn p (Y : Set ℕ)) → Y.card ≤ B

/-- Bound selections in which the two donors and the target use no prime from another triple. -/
def H3 : Prop := ∃ C : ℕ, ∀ n : ℕ,
  let S := n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1
  let shared := fun p r : ℕ =>
    ((p + 1).gcd (1 + r ^ n.factorization r)).primeFactors.filter
      fun t => 7 ≤ t ∧ n.factorization t = 2
  Erdos1052.IsUnitaryPerfect n → 4 ≤ S.card →
  ∀ (Y : Finset ℕ) (p r : ℕ → ℕ), (∀ q ∈ Y, p q ∈ S ∧ r q ∈ n.primeFactors \ S ∧
    q ∈ shared (p q) (r q)) →
    (Y : Set ℕ).Pairwise (fun q t => Disjoint ({q, p q, r q} : Finset ℕ) ({t, p t, r t} : Finset ℕ)) → Y.card ≤ C

/-- The common-divisor test spends both valuation units, forcing exactly one simple occurrence. -/
lemma mark_of_common {n q p r : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (edge : (let S := n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1
      p ∈ S ∧ r ∈ n.primeFactors \ S ∧ q ∈ (((p+1).gcd (1+r^n.factorization r)).primeFactors.filter fun t => 7 ≤ t ∧ n.factorization t = 2))) :
    let F := n.primeFactors
    let S := (n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1)
    let T := F \ S
    let w := fun s : ℕ => 1+s^n.factorization s
    let U := ∏ s ∈ S, (s+1)
    let A := U.primeFactors.filter (fun t => 7≤t ∧ U.factorization t=1)
    let D := fun t : ℕ => T.filter (fun s => t∣w s)
    q ∈ A.filter (fun t => (D t).Nonempty) ∧ n.factorization q = 2 := by
  classical
  intro F S T w U A D
  obtain ⟨ps,rt,hq⟩ := edge
  obtain ⟨qg,lo,exp⟩ := mem_filter.mp hq
  have qp := Nat.prime_of_mem_primeFactors qg
  obtain ⟨dp,dr⟩ := Nat.dvd_gcd_iff.mp (Nat.dvd_of_mem_primeFactors qg)
  have rd : r ∈ D q := mem_filter.mpr ⟨rt,dr⟩
  have w0 : w r ≠ 0 := by dsimp [w]; positivity
  have u0 : U ≠ 0 := prod_ne_zero_iff.mpr fun _ _ => Nat.succ_ne_zero _
  have du : q ∣ U := dp.trans (dvd_prod_of_mem (fun s : ℕ => s+1) ps)
  have low := (qp.dvd_iff_one_le_factorization u0).mp du
  have total : n.factorization q=U.factorization q+∑s∈D q,(w s).factorization q :=
    external_valuation hn q qp (by omega)
  have term := single_le_sum (fun s (_ : s ∈ D q) => Nat.zero_le ((w s).factorization q)) rd
  have pos := (qp.dvd_iff_one_le_factorization w0).mp dr
  refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨qp,du,u0⟩,lo,?_⟩,r,rd⟩,exp⟩
  omega

/-- The parallel-prime bound and the two fan bounds control the number of labels at a donor. -/
lemma center_bound (Q : Finset ℕ) (f g : ℕ → ℕ) (a A B : ℕ)
    (parallel : ∀ b, (Q.filter fun t => f t=a ∧ g t=b).card ≤ A)
    (fan : ∀ Y ⊆ Q, (∀ t ∈ Y, f t=a) → Set.InjOn g (Y : Set ℕ) → Y.card ≤ B) :
    (Q.filter fun q => f q=a).card ≤ A*B := by
  classical
  let Z := Q.filter fun q => f q=a
  apply fan_bound Z g A B
  · intro q _
    apply le_trans _ (parallel (g q))
    apply card_le_card
    intro t ht
    obtain ⟨tz,eq⟩ := mem_filter.mp ht
    obtain ⟨tq,fa⟩ := mem_filter.mp tz
    exact mem_filter.mpr ⟨tq,fa,eq⟩
  · intro Y sub inj
    exact fan Y (sub.trans (filter_subset ..)) (fun t ht => (mem_filter.mp (sub ht)).2) inj

/-- Cover by a maximal disjoint family of arithmetic triples. Each of its at most
three vertices can be one target and is a donor of at most one of the two kinds. -/
lemma count_triples {n : ℕ} (Q : Finset ℕ) (p r : ℕ → ℕ) (A B C : ℕ)
    (edges : ∀ q ∈ Q, (let S := n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1
      (p q) ∈ S ∧ (r q) ∈ n.primeFactors \ S ∧ q ∈ ((((p q)+1).gcd (1+(r q)^n.factorization (r q))).primeFactors.filter fun t => 7 ≤ t ∧ n.factorization t = 2)))
    (packets : ∀ a ∈ (n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1), ∀ b ∈ n.primeFactors \ (n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1), (((a+1).gcd (1+b^n.factorization b)).primeFactors.filter fun t => 7 ≤ t ∧ n.factorization t = 2).card ≤ A)
    (fans : ∀ Y ⊆ Q,
      ((∃ a, ∀ q ∈ Y, p q = a) ∧ Set.InjOn r (Y : Set ℕ) ∨
       (∃ b, ∀ q ∈ Y, r q = b) ∧ Set.InjOn p (Y : Set ℕ)) → Y.card ≤ B)
    (matching : ∀ Y ⊆ Q, (Y : Set ℕ).Pairwise
      (fun q t => Disjoint ({q, p q, r q} : Finset ℕ) ({t, p t, r t} : Finset ℕ)) → Y.card ≤ C) :
    Q.card ≤ (3*(A*B+1))*C := by
  classical
  have parallel (a b : ℕ) : (Q.filter fun t => p t=a ∧ r t=b).card ≤ A := by
    let X := Q.filter fun t => p t=a ∧ r t=b
    change X.card ≤ A
    rcases X.eq_empty_or_nonempty with h | ⟨t,ht⟩
    · simp [h]
    obtain ⟨tq,pa,rb⟩ := mem_filter.mp ht
    obtain ⟨ps,rt,_⟩ := edges t tq
    apply le_trans _ (packets a (pa ▸ ps) b (rb ▸ rt))
    apply card_le_card
    intro u hu
    obtain ⟨uq,ua,ub⟩ := mem_filter.mp hu
    simpa only [←ua,←ub] using (edges u uq).2.2
  have simple (a : ℕ) : (Q.filter fun q => p q=a).card ≤ A*B :=
    center_bound Q p r a A B (parallel a)
      (fun Y sub same inj => fans Y sub (Or.inl ⟨⟨a,same⟩,inj⟩))
  have second (a : ℕ) : (Q.filter fun q => r q=a).card ≤ A*B :=
    center_bound Q r p a A B (fun b => by simpa only [and_comm] using parallel b a)
      (fun Y sub same inj => fans Y sub (Or.inr ⟨⟨a,same⟩,inj⟩))
  let D := fun a : ℕ => Q.filter fun t => a ∈ ({t, p t, r t} : Finset ℕ)
  have incidence (a : ℕ) : (D a).card ≤ A*B+1 := by
    by_cases hs : a ∈ (n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1)
    · have cover : D a ⊆ insert a (Q.filter fun t => p t=a) := by
        intro t ht
        obtain ⟨tq,hit⟩ := mem_filter.mp ht
        simp only [mem_insert,mem_singleton] at hit
        rcases hit with same | left | right
        · subst t; exact mem_insert_self ..
        · exact mem_insert_of_mem (mem_filter.mpr ⟨tq,left.symm⟩)
        · exact False.elim ((mem_sdiff.mp (edges t tq).2.1).2 (right ▸ hs))
      exact (card_le_card cover).trans ((card_insert_le ..).trans (Nat.add_le_add_right (simple a) 1))
    · have cover : D a ⊆ insert a (Q.filter fun t => r t=a) := by
        intro t ht
        obtain ⟨tq,hit⟩ := mem_filter.mp ht
        simp only [mem_insert,mem_singleton] at hit
        rcases hit with same | left | right
        · subst t; exact mem_insert_self ..
        · exact False.elim (hs (left.symm ▸ (edges t tq).1))
        · exact mem_insert_of_mem (mem_filter.mpr ⟨tq,right.symm⟩)
      exact (card_le_card cover).trans ((card_insert_le ..).trans (Nat.add_le_add_right (second a) 1))
  apply packing_bound Q (fun q : ℕ => ({q,p q,r q} : Finset ℕ)) _ C (fun q _ => ⟨q,mem_insert_self ..⟩) _ matching
  intro q _
  have cover : (Q.filter fun t => ¬ Disjoint ({q, p q, r q} : Finset ℕ) ({t, p t, r t} : Finset ℕ)) ⊆
      ({q, p q, r q} : Finset ℕ).biUnion D := by
    intro t ht
    obtain ⟨tq,bad⟩ := mem_filter.mp ht
    obtain ⟨a,aq,at'⟩ := Finset.not_disjoint_iff.mp bad
    exact mem_biUnion.mpr ⟨a,aq,mem_filter.mpr ⟨tq,at'⟩⟩
  have three : ({q, p q, r q} : Finset ℕ).card ≤ 3 := by
    have h := card_insert_le q ({p q, r q} : Finset ℕ)
    have k := card_insert_le (p q) ({r q} : Finset ℕ)
    rw [card_singleton] at k
    omega
  calc _ ≤ _ := card_le_card cover
       _ ≤ _ := card_biUnion_le
       _ ≤ ∑ _a ∈ ({q, p q, r q} : Finset ℕ), (A*B+1) := sum_le_sum fun a _ => incidence a
       _ = ({q, p q, r q} : Finset ℕ).card*(A*B+1) := by simp
       _ ≤ 3*(A*B+1) := Nat.mul_le_mul_right _ three

/-- Choose the actual two arithmetic donors for each marked square-exponent prime. -/
lemma select_donors {n : ℕ} (Q : Finset ℕ) :
    let F := n.primeFactors
    let S := (n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1)
    let T := F \ S
    let w := fun s : ℕ => 1+s^n.factorization s
    let U := ∏ s ∈ S, (s+1)
    let A := U.primeFactors.filter (fun t => 7≤t ∧ U.factorization t=1)
    let D := fun t : ℕ => T.filter (fun s => t∣w s)
    Q ⊆ A.filter (fun t => (D t).Nonempty) → (∀ q ∈ Q, n.factorization q=2) →
      ∃ p r : ℕ → ℕ, ∀ q ∈ Q, (let S := n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1
      (p q) ∈ S ∧ (r q) ∈ n.primeFactors \ S ∧ q ∈ ((((p q)+1).gcd (1+(r q)^n.factorization (r q))).primeFactors.filter fun t => 7 ≤ t ∧ n.factorization t = 2)) := by
  classical
  intro F S T w U A D sub exp
  have all (q : ℕ) : ∃ p r : ℕ, q ∈ Q → (let S := n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1
      p ∈ S ∧ r ∈ n.primeFactors \ S ∧ q ∈ (((p+1).gcd (1+r^n.factorization r)).primeFactors.filter fun t => 7 ≤ t ∧ n.factorization t = 2)) := by
    by_cases hq : q ∈ Q
    · obtain ⟨qa,r,rd⟩ := mem_filter.mp (sub hq)
      obtain ⟨qu,lo,one⟩ := mem_filter.mp qa
      have qp := Nat.prime_of_mem_primeFactors qu
      obtain ⟨_,p,ps,dp,_⟩ := (one_simple_occurrence qp).mp one
      obtain ⟨rt,dr⟩ := mem_filter.mp rd
      have nonzero : (p+1).gcd (1+r^n.factorization r) ≠ 0 :=
        Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ (Nat.succ_pos _))
      exact ⟨p,r,fun _ => ⟨ps,rt,mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨qp,Nat.dvd_gcd dp dr,nonzero⟩,lo,exp q hq⟩⟩⟩
    · exact ⟨0,0,fun h => (hq h).elim⟩
  choose p r edge using all
  exact ⟨p,r,edge⟩

/-- The parent mass bound controls all three configurations, using only their gcd conditions. -/
theorem converse (parent : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1.H1) :
    H1 ∧ H2 ∧ H3 := by
  classical
  obtain ⟨K,bound⟩ := parent
  have count {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (four : 4 ≤ ((n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1)).card)
      (Q : Finset ℕ) (p r : ℕ → ℕ)
      (edge : ∀ q ∈ Q, (let S := n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1
      (p q) ∈ S ∧ (r q) ∈ n.primeFactors \ S ∧ q ∈ ((((p q)+1).gcd (1+(r q)^n.factorization (r q))).primeFactors.filter fun t => 7 ≤ t ∧ n.factorization t = 2))) : Q.card ≤ 2*K := by
    let S := (n.primeFactors.filter fun s => s ≠ 2 ∧ n.factorization s = 1)
    let U := ∏ s ∈ S, (s+1)
    let A := U.primeFactors.filter (fun t => 7≤t ∧ U.factorization t=1)
    let D := fun t : ℕ => (n.primeFactors \ S).filter (fun s => t∣1+s^n.factorization s)
    let M := A.filter (fun t => (D t).Nonempty)
    have sub : Q ⊆ M := by
      intro q hq
      exact (mark_of_common hn (edge q hq)).1
    have exp (q : ℕ) (hq : q ∈ Q) := (mark_of_common hn (edge q hq)).2
    have prof := marked_profiles hn
    apply (family_estimates hn Q sub).1 K
    exact bound n Q hn four sub
      (fun q hq => ⟨exp q hq,(prof q (sub hq)).2.2.1 (exp q hq)⟩)
      (fun q hq => (prof q (sub hq)).1) (fun q hq => (prof q (sub hq)).2.2.2)
      (fun q hq => marked_coordinates hn q (sub hq)) (marked_packet hn Q sub)
  refine ⟨⟨2*K,?_⟩,⟨2*K,?_⟩,⟨2*K,?_⟩⟩
  · intro n S shared hn four p ps r rt
    exact count hn four _ (fun _ => p) (fun _ => r) (fun _ hq => ⟨ps,rt,hq⟩)
  · intro n S shared hn four Q p r edge _
    exact count hn four Q p r edge
  · intro n S shared hn four Q p r edge _
    exact count hn four Q p r edge

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1.H1 := by
  classical
  rintro ⟨A,packets⟩ ⟨B,fans⟩ ⟨C,matching⟩
  refine ⟨2^(2*((3*(A*B+1))*C)),?_⟩
  intro n Q F S T w U targets D M P cut G O E hn four sub square _ _ _ _
  obtain ⟨p,r,edge⟩ := select_donors Q sub (fun q hq => (square q hq).1)
  apply (family_estimates hn Q sub).2
  exact count_triples Q p r A B C edge (packets n hn four)
    (fun Y hY => fans n hn four Y p r (fun q hq => edge q (hY hq)))
    (fun Y hY => matching n hn four Y p r (fun q hq => edge q (hY hq)))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H1_R2_H2_R1_H1_R1
