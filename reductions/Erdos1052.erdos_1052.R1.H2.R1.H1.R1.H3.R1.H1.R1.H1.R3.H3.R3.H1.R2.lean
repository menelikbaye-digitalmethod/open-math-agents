import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3
import Mathlib

/-!
# Bounded multiplier rays, repeated prime budgets, and exterior components

A single ternary seed level fits two bounds at every depth. In the bounded
exterior case, rational remainders live in a finite integer interval. The
two extreme multipliers cannot share a state, so an aperiodic ray then needs
at least three recurring values. The other case requires arbitrarily many
exterior prime factors. The graph framework is due to futurum-dev (PR 50151),
the power-seed divisibility lemma to adammcarter, and the component-limit
argument and exterior-product lemmas to futurum-dev (PRs 52476, 52532,
59244). Their multiplier-only support bound is in PR 59207.
-/

namespace Erdos1052.ForcedCore

private theorem simple_square_impossible {n r : ℕ} (nz : n≠0)
    (rp : r.Prime) (odd : r≠2) (simple : n.factorization r=1) : ¬ r^2 ∣ 2*n := by
  intro sq
  have cp := (Nat.coprime_primes rp Nat.prime_two).mpr odd
  have two := (rp.pow_dvd_iff_le_factorization nz).mp ((cp.pow_left 2).dvd_of_dvd_mul_left sq)
  omega

private theorem simple_shift_source_unique {n r s t : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    (rp : r.Prime) (odd : r≠2) (simple : n.factorization r=1)
    (hs : s ∈ n.primeFactors) (ht : t ∈ n.primeFactors)
    (ds : r ∣ 1+s^n.factorization s) (dt : r ∣ 1+t^n.factorization t) : s=t := by
  by_contra ne
  have sub : ({s,t} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | h
    · exact hs
    · exact Finset.mem_singleton.mp h ▸ ht
  have pair := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1+p^n.factorization p) sub
  rw [Finset.prod_pair ne,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect] at pair
  apply simple_square_impossible perfect.2.ne' rp odd simple
  simpa only [pow_two] using (mul_dvd_mul ds dt).trans pair

private theorem width_of_free_children (P E : Finset ℕ) (sub : E ⊆ P)
    (unique : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (free : ∀ p ∈ P, (∃ c ∈ P, c ∣ p+1) → ∃ c ∈ P, c ∉ E ∧ c ∣ p+1) :
    E.card ≤ (P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card := by
  classical
  let L := P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1
  let U := P \ L
  have inside : U ⊆ P := Finset.sdiff_subset
  have options : ∀ p ∈ U, ∃ c ∈ P, c ∉ E ∧ c ∣ p+1 := by
    intro p hp
    have outside := (Finset.mem_sdiff.mp hp).2
    apply free p (inside hp)
    by_contra! empty
    exact outside (Finset.mem_filter.mpr ⟨inside hp,empty⟩)
  choose! child good using options
  have inj : Set.InjOn child (↑U : Set ℕ) := by
    intro p hp q hq eq
    apply unique (child p) (good p hp).1 p (inside hp) q (inside hq) (good p hp).2.2
    exact eq ▸ (good q hq).2.2
  have selected : U.image child ⊆ P \ E := by
    intro c hc
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_sdiff.mpr ⟨(good p hp).1,(good p hp).2.1⟩
  have count := Finset.card_le_card selected
  rw [Finset.card_image_of_injOn inj] at count
  have sum1 : U.card+L.card=P.card := Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)
  have sum2 := Finset.card_sdiff_add_card_eq_card sub
  change E.card≤L.card
  omega

theorem ray_seed_and_multiplier_budget {n k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    {f m : ℕ → ℕ} (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    (∀ j ≤ k, f j ∈ P) → ∀ D : Finset ℕ,
      (∀ r ∈ D, r.Prime ∧ r≠2 ∧
        (r ∈ S ∨ (∃ s ∈ n.primeFactors, s ∉ P ∧ r ∣ 1+s^n.factorization s) ∨
          ∃ i < k, r ∣ m i)) →
      D.card ≤ S.card+(P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card := by
  classical
  intro S P full D data
  let E := D \ S
  have props {p : ℕ} (hp : p ∈ P) :
      p ∈ n.primeFactors ∧ p≠2 ∧ n.factorization p=1 := Finset.mem_filter.mp hp
  have shift {c p : ℕ} (hp : p ∈ P) (h : c ∣ p+1) : c ∣ 1+p^n.factorization p := by
    simpa only [(props hp).2.2,pow_one,Nat.add_comm 1 p] using h
  have mass {p : ℕ} (hp : p ∈ n.primeFactors) : 1+p^n.factorization p ∣ 2*n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect]
    exact Finset.dvd_prod_of_mem (fun t => 1+t^n.factorization t) hp
  have regular (r : ℕ) (hr : r ∈ E) :
      (∃ s ∈ n.primeFactors, s ∉ P ∧ r ∣ 1+s^n.factorization s) ∨ ∃ i < k, r ∣ m i :=
    (data r (Finset.mem_sdiff.mp hr).1).2.2.resolve_left (Finset.mem_sdiff.mp hr).2
  have side {r i : ℕ} (h : r ∣ m i) : r ∣ f (i+1)+1 := by
    rw [edge i]
    exact h.trans (dvd_mul_right _ _)
  have child (i : ℕ) : f i ∣ f (i+1)+1 := by
    rw [edge i]
    exact dvd_mul_left _ _
  have sub : E ⊆ P := by
    intro r hr
    obtain ⟨rp,odd,_⟩ := data r (Finset.mem_sdiff.mp hr).1
    have contains : r ∣ 2*n := by
      rcases regular r hr with ⟨s,hs,_,d⟩ | ⟨i,hi,d⟩
      · exact d.trans (mass hs)
      · have hp := full (i+1) (by omega)
        exact (shift hp (side d)).trans (mass (props hp).1)
    have div := (rp.dvd_mul.mp contains).resolve_left
      (fun d => odd ((Nat.prime_dvd_prime_iff_eq rp Nat.prime_two).mp d))
    have mem := Nat.mem_primeFactors.mpr ⟨rp,div,perfect.2.ne'⟩
    refine Finset.mem_filter.mpr ⟨mem,odd,?_⟩
    by_contra nonsimple
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨mem,odd,nonsimple⟩)
  have unique (c : ℕ) (hc : c ∈ P) (p : ℕ) (hp : p ∈ P) (z : ℕ) (hz : z ∈ P)
      (dp : c ∣ p+1) (dz : c ∣ z+1) : p=z :=
    simple_shift_source_unique perfect (Nat.prime_of_mem_primeFactors (props hc).1)
      (props hc).2.1 (props hc).2.2 (props hp).1 (props hz).1 (shift hp dp) (shift hz dz)
  have seed_blocked {r s p : ℕ} (hr : r ∈ P) (hs : s ∈ n.primeFactors) (outside : s ∉ P)
      (d : r ∣ 1+s^n.factorization s) (hp : p ∈ P) : ¬r ∣ p+1 := by
    intro dp
    have eq := simple_shift_source_unique perfect (Nat.prime_of_mem_primeFactors (props hr).1)
      (props hr).2.1 (props hr).2.2 hs (props hp).1 d (shift hp dp)
    exact outside (eq ▸ hp)
  have spine_free (i : ℕ) (hi : i<k) : f i ∉ E := by
    intro hr
    have prev := full i (by omega)
    have curr := full (i+1) (by omega)
    rcases regular (f i) hr with ⟨s,hs,outside,d⟩ | ⟨j,hj,d⟩
    · exact seed_blocked prev hs outside d curr (child i)
    · have next := full (j+1) (by omega)
      have eq := inc.injective (unique (f i) prev (f (i+1)) curr (f (j+1)) next (child i) (side d))
      have same : j=i := by omega
      subst j
      have sq : f i*f i ∣ f (i+1)+1 := by
        rw [edge i]
        exact mul_dvd_mul d (dvd_refl _)
      apply simple_square_impossible perfect.2.ne' (Nat.prime_of_mem_primeFactors (props prev).1)
        (props prev).2.1 (props prev).2.2
      rw [pow_two]
      exact (shift curr sq).trans (mass (props curr).1)
  have free (p : ℕ) (hp : p ∈ P) (has : ∃ c ∈ P, c ∣ p+1) : ∃ c ∈ P, c ∉ E ∧ c ∣ p+1 := by
    obtain ⟨c,hc,dc⟩ := has
    by_cases he : c ∈ E
    · rcases regular c he with ⟨s,hs,outside,d⟩ | ⟨i,hi,d⟩
      · exact (seed_blocked hc hs outside d hp dc).elim
      · have curr := full (i+1) (by omega)
        have eq := unique c hc p hp (f (i+1)) curr dc (side d)
        exact ⟨f i,full i (by omega),spine_free i hi,eq ▸ child i⟩
    · exact ⟨c,hc,he,dc⟩
  have count := width_of_free_children P E sub unique free
  have rest : D.card ≤ E.card+S.card := Finset.card_le_card_sdiff_add_card
  omega

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

theorem ray_ternary_cofactor_dvd {n d k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    {f m : ℕ → ℕ} (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (three : 3 ∈ n.primeFactors) (repeated : n.factorization 3≠1)
    (cong : n.factorization 3%(2*d)=d)
    (full : ∀ j ≤ k, f j ∈ n.primeFactors ∧ n.factorization (f j)=1) :
    ((1+3^d)*(∏ i ∈ Finset.range k, m i)) * (∏ i ∈ Finset.range k, f i) ∣ 2*n := by
  classical
  let g (i : ℕ) := f (i+1)
  let T := (Finset.range k).image g
  let shift (p : ℕ) := 1+p^n.factorization p
  have inj : Set.InjOn g (↑(Finset.range k) : Set ℕ) := by
    intro i _ j _ eq
    have h : i+1=j+1 := inc.injective eq
    omega
  have sub : T ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (full (i+1) (Finset.mem_range.mp hi)).1
  have disj : 3 ∉ T := by
    intro ht
    obtain ⟨i,hi,same⟩ := Finset.mem_image.mp ht
    exact repeated (same ▸ (full (i+1) (Finset.mem_range.mp hi)).2)
  have each (i : ℕ) (hi : i ∈ Finset.range k) : shift (g i)=m i*f i := by
    change 1+f (i+1)^n.factorization (f (i+1))=m i*f i
    rw [(full (i+1) (Finset.mem_range.mp hi)).2,pow_one,Nat.add_comm 1,edge]
  have values : (∏ i ∈ Finset.range k, m i*f i)=∏ p ∈ T, shift p := by
    rw [Finset.prod_image inj]
    exact Finset.prod_congr rfl (fun i hi => (each i hi).symm)
  have seed : 1+3^d ∣ shift 3 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul cong
  calc
    ((1+3^d)*(∏ i ∈ Finset.range k, m i)) * (∏ i ∈ Finset.range k, f i)
        = (1+3^d)*(∏ i ∈ Finset.range k, m i*f i) := by rw [Finset.prod_mul_distrib,mul_assoc]
    _ ∣ shift 3 * (∏ p ∈ T, shift p) := mul_dvd_mul seed (dvd_of_eq values)
    _ = ∏ p ∈ insert 3 T, shift p := (Finset.prod_insert disj).symm
    _ ∣ ∏ p ∈ n.primeFactors, shift p :=
      Finset.prod_dvd_prod_of_subset _ _ shift (Finset.insert_subset three sub)
    _ = 2*n := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul perfect

theorem ray_ternary_square_budget {n d q k : ℕ} (perfect : Erdos1052.IsUnitaryPerfect n)
    {f m : ℕ → ℕ} (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (cong : n.factorization 3%(2*d)=d) :
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let C := (1+3^d)*(∏ i ∈ Finset.range k, m i)
    3 ∈ S → q ∈ S → (∀ j ≤ k, f j ∈ P) →
    ({3,q} : Finset ℕ) ∪ (C.primeFactors.erase 2).filter (fun r => r^2 ∣ C) ⊆ S := by
  classical
  intro S P C h3 hq full
  apply Finset.union_subset
  · exact Finset.insert_subset h3 (Finset.singleton_subset_iff.mpr hq)
  intro r hr
  obtain ⟨hm,sq⟩ := Finset.mem_filter.mp hr
  have rp := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hm)
  have odd := Finset.ne_of_mem_erase hm
  have rhs := ray_ternary_cofactor_dvd perfect inc edge (Finset.mem_filter.mp h3).1
    (Finset.mem_filter.mp h3).2.2 cong (fun j hj => ⟨(Finset.mem_filter.mp (full j hj)).1,
      (Finset.mem_filter.mp (full j hj)).2.2⟩)
  have charge : r^2 ∣ 2*n := (sq.trans (dvd_mul_right C _)).trans rhs
  have cop := (Nat.coprime_primes rp Nat.prime_two).mpr odd
  have two := (rp.pow_dvd_iff_le_factorization perfect.2.ne').mp ((cop.pow_left 2).dvd_of_dvd_mul_left charge)
  have mem : r ∈ n.primeFactors := by
    rw [← Nat.support_factorization]
    exact Finsupp.mem_support_iff.mpr (by omega)
  exact Finset.mem_filter.mpr ⟨mem,odd,by omega⟩

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

theorem ray_ternary_joint_budget {q B W : ℕ} {f m : ℕ → ℕ}
    (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i) (levels : Finset ℕ) :
    let C (d k : ℕ) := (1+3^d)*(∏ i ∈ Finset.range k, m i)
    (∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
      let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
      3 ∈ S → q ∈ S → (∃ d ∈ levels, n.factorization 3%(2*d)=d) →
      S.card≤B → (P.filter fun p => ∀ c ∈ P, ¬c ∣ p+1).card≤W →
      ∃ j ≤ k, f j ∉ P) ∨
    (∃ d ∈ levels, ∀ k : ℕ,
      let A := (C d k).primeFactors.erase 2
      (({3,q} : Finset ℕ) ∪ A).card ≤ B+W ∧
      (({3,q} : Finset ℕ) ∪ (A.filter fun r => r^2 ∣ C d k)).card ≤ B) := by
  classical
  intro C
  let fits (d k : ℕ) : Prop :=
    let A := (C d k).primeFactors.erase 2
    (({3,q} : Finset ℕ) ∪ A).card ≤ B+W ∧
    (({3,q} : Finset ℕ) ∪ (A.filter fun r => r^2 ∣ C d k)).card ≤ B
  by_cases possible : ∃ d ∈ levels, ∀ k, fits d k
  · exact Or.inr possible
  have someBad : ∀ d ∈ levels, ∃ k, ¬fits d k := by
    intro d hd
    by_contra! allFit
    exact possible ⟨d,hd,allFit⟩
  choose! index bad using someBad
  refine Or.inl ⟨levels.sup index,?_⟩
  intro n perfect S P h3 hq level support width
  obtain ⟨d,hd,cong⟩ := level
  by_contra! embedded
  let k := index d
  have full (j : ℕ) (hj : j≤k) : f j ∈ P :=
    embedded j (hj.trans (Finset.le_sup (f:=index) hd))
  apply bad d hd
  let A := (C d k).primeFactors.erase 2
  have h3info := Finset.mem_filter.mp h3
  have seed : 1+3^d ∣ 1+3^n.factorization 3 :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_pow_dvd_of_odd_mul cong
  have seeds (r : ℕ) (hr : r ∈ ({3,q} : Finset ℕ)) : r ∈ S := by
    rcases Finset.mem_insert.mp hr with rfl | singleton
    · exact h3
    · exact Finset.mem_singleton.mp singleton ▸ hq
  constructor
  · apply (ray_seed_and_multiplier_budget perfect inc edge full (({3,q} : Finset ℕ) ∪ A) ?_).trans
      (Nat.add_le_add support width)
    intro r hr
    rcases Finset.mem_union.mp hr with fixed | primeFactor
    · have mem := seeds r fixed
      have info := Finset.mem_filter.mp mem
      exact ⟨Nat.prime_of_mem_primeFactors info.1,info.2.1,Or.inl mem⟩
    · have mem := Finset.mem_of_mem_erase primeFactor
      have rp := Nat.prime_of_mem_primeFactors mem
      have odd := Finset.ne_of_mem_erase primeFactor
      have divides : r ∣ (1+3^d)*(∏ i ∈ Finset.range k, m i) := Nat.dvd_of_mem_primeFactors mem
      refine ⟨rp,odd,Or.inr ?_⟩
      rcases rp.dvd_mul.mp divides with fromSeed | fromMult
      · exact Or.inl ⟨3,h3info.1,fun h => h3info.2.2 (Finset.mem_filter.mp h).2.2,fromSeed.trans seed⟩
      · obtain ⟨i,hi,dvd⟩ := (rp.prime.dvd_finsetProd_iff m).mp fromMult
        exact Or.inr ⟨i,Finset.mem_range.mp hi,dvd⟩
  · exact (Finset.card_le_card (ray_ternary_square_budget perfect inc edge cong h3 hq full)).trans support

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

private theorem period_of_determined_states {m : ℕ → ℕ} {t : ℕ → ℤ} {D : ℤ} {N : ℕ}
    (bounds : ∀ i, 0 < t i ∧ t i ≤ D)
    (carry : ∀ i, (m i : ℤ) * t i = D + t (i+1))
    (determined : ∀ i ≥ N, ∀ j ≥ N, t i = t j → m i = m j) :
    ∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
  obtain ⟨i,j,lt,eq⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := fun z : ℕ => t (N+z)) (t := Set.Icc (0:ℤ) D)
    (fun z => ⟨(bounds _).1.le,(bounds _).2⟩) (Set.finite_Icc ..)
  let K := N+i
  let d := j-i
  have base : t K = t (K+d) := by
    have id : K+d = N+j := by dsimp [K,d]; omega
    rw [id]
    exact eq
  have paired (k : ℕ) : t (K+k) = t (K+k+d) := by
    induction k with
    | zero => simpa using base
    | succ k ih =>
      have sameM := determined (K+k) (by dsimp [K]; omega) (K+k+d) (by dsimp [K]; omega) ih
      have e := carry (K+k)
      rw [sameM,ih,carry (K+k+d)] at e
      have en : t (K+k+1) = t (K+k+d+1) := by omega
      have left : K + (k+1) = K+k+1 := by omega
      have right : K+(k+1)+d = K+k+d+1 := by omega
      change t (K+(k+1)) = t (K+(k+1)+d)
      rw [right,left]
      exact en
  refine ⟨K,d,by dsimp [K]; omega,by dsimp [d]; omega,?_⟩
  intro j hj
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hj
  exact (determined (K+k) (by dsimp [K]; omega) (K+k+d) (by dsimp [K]; omega) (paired k)).symm

theorem ray_period_of_separated_states {m : ℕ → ℕ} {t : ℕ → ℤ} {D : ℤ} {N : ℕ}
    (bounds : ∀ i, 0 < t i ∧ t i ≤ D)
    (carry : ∀ i, (m i : ℤ) * t i = D + t (i+1))
    (sep : ∀ i ≥ N, ∀ j ≥ N, m i < m j → 2*m i ≤ m j) :
    ∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
  apply period_of_determined_states bounds carry
  intro i hi j hj same
  have cannot (a b : ℕ) (ha : N ≤ a) (hb : N ≤ b) (hab : t a = t b) : ¬m a < m b := by
    intro lt
    have ratio : 2*(m a:ℤ) ≤ (m b:ℤ) := by exact_mod_cast sep a ha b hb lt
    have bound := mul_le_mul_of_nonneg_right ratio (bounds a).1.le
    have ea := carry a
    have eb := carry b
    rw [←hab] at eb
    nlinarith only [bound,ea,eb,(bounds (a+1)).1,(bounds (b+1)).2]
  exact Nat.le_antisymm (Nat.le_of_not_gt (cannot j i hj hi same.symm))
    (Nat.le_of_not_gt (cannot i j hi hj same))

theorem ray_extreme_multipliers_separate {m : ℕ → ℕ} {t : ℕ → ℤ} {D : ℤ} {N a b : ℕ}
    (bounds : ∀ i, 0 < t i ∧ t i ≤ D)
    (carry : ∀ i, (m i : ℤ) * t i = D + t (i+1))
    (letters : ∀ i ≥ N, a ≤ m i ∧ m i ≤ b) (lt : a < b) :
    ∀ i ≥ N, ∀ j ≥ N, m i = a → m j = b → t i ≠ t j := by
  classical
  let T := (Finset.Icc (1:ℤ) D).filter fun z => ∃ i ≥ N, t i = z
  have mem (i : ℕ) (hi : N ≤ i) : t i ∈ T :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(bounds i).1,(bounds i).2⟩,i,hi,rfl⟩
  have ne : T.Nonempty := ⟨t N,mem N le_rfl⟩
  let l := T.min' ne
  let u := T.max' ne
  have small (i : ℕ) (hi : N ≤ i) : l ≤ t i := Finset.min'_le _ _ (mem i hi)
  have big (i : ℕ) (hi : N ≤ i) : t i ≤ u := Finset.le_max' _ _ (mem i hi)
  obtain ⟨il,hil,hl⟩ := (Finset.mem_filter.mp (show l ∈ T from T.min'_mem ne)).2
  obtain ⟨iu,hiu,hu⟩ := (Finset.mem_filter.mp (show u ∈ T from T.max'_mem ne)).2
  have lpos : 0 < l := hl ▸ (bounds il).1
  have uD : u ≤ D := hu ▸ (bounds iu).2
  have lo : D+l ≤ (b:ℤ)*l := by
    have e := carry il
    have bnd : (m il:ℤ) ≤ (b:ℤ) := by exact_mod_cast (letters il hil).2
    have pay := mul_le_mul_of_nonneg_right bnd (bounds il).1.le
    rw [hl] at e pay
    linarith only [e,pay,small (il+1) (by omega)]
  have hi : (a:ℤ)*u ≤ D+u := by
    have e := carry iu
    have bnd : (a:ℤ) ≤ (m iu:ℤ) := by exact_mod_cast (letters iu hiu).1
    have pay := mul_le_mul_of_nonneg_right bnd (bounds iu).1.le
    rw [hu] at e pay
    linarith only [e,pay,big (iu+1) (by omega)]
  have ab : (a:ℤ)+1 ≤ (b:ℤ) := by exact_mod_cast lt
  have diff := mul_le_mul_of_nonneg_right ab ((bounds N).1.le.trans (bounds N).2)
  have gap : (a:ℤ)*(D+u) < (b:ℤ)*(D+l) := by
    nlinarith only [lo,hi,diff,lpos,uD]
  intro i hni j hnj ei ej same
  have e1 := carry i
  have e2 := carry j
  rw [ei,same] at e1
  rw [ej] at e2
  have below := mul_le_mul_of_nonneg_left (small (i+1) (by omega)) (Nat.cast_nonneg b (α:=ℤ))
  have above := mul_le_mul_of_nonneg_left (big (j+1) (by omega)) (Nat.cast_nonneg a (α:=ℤ))
  have cross : (b:ℤ)*(D+t (i+1)) = (a:ℤ)*(D+t (j+1)) := by rw [←e1,←e2]; ring
  nlinarith only [gap,below,above,cross]

theorem ray_period_of_two_multipliers {m : ℕ → ℕ} {t : ℕ → ℤ} {D : ℤ} {N a b : ℕ}
    (bounds : ∀ i, 0 < t i ∧ t i ≤ D)
    (carry : ∀ i, (m i : ℤ) * t i = D + t (i+1))
    (letters : ∀ i ≥ N, m i = a ∨ m i = b) :
    ∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
  apply period_of_determined_states bounds carry
  intro i hi j hj same
  by_contra diff
  wlog lt : m i < m j generalizing i j
  · exact this j hj i hi same.symm (Ne.symm diff) (by omega)
  have endpoints (k : ℕ) (hk : N ≤ k) : m i ≤ m k ∧ m k ≤ m j := by
    rcases letters i hi with e | e <;> rcases letters j hj with e' | e' <;>
      rcases letters k hk with g | g <;> omega
  exact ray_extreme_multipliers_separate bounds carry endpoints lt i hi j hj rfl rfl same

end Erdos1052.ForcedCore

namespace Erdos1052.ForcedCore

open Finset Filter Topology
private theorem exterior_tuple (S : Finset ℕ) (f : ℕ → ℕ) (B : ℕ) (h : S.card ≤ B) :
    ∃ x : Fin B → ℕ, (∏ i, (1+1/(x i:ℚ))) = ∏ p∈S,(1+1/(f p:ℚ)) := by
  classical
  induction B generalizing S with
  | zero =>
    have empty := card_eq_zero.mp (show S.card=0 by omega)
    exact ⟨fun _ => 0,by simp [empty]⟩
  | succ B ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨p,hp⟩ := ne
      obtain ⟨x,hx⟩ := ih (S.erase p) (by rw [card_erase_of_mem hp]; omega)
      refine ⟨Fin.cons (f p) x,?_⟩
      rw [Fin.prod_univ_succ,←mul_prod_erase S _ hp,←hx]
      simp
    · exact ⟨fun _ => 0,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

private theorem balance_weight {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ) ^ n.factorization p) = 2 := by
  have hpos := hn.2
  have hs := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have hN : (∏ p ∈ n.primeFactors, (p : ℚ)^n.factorization p) = n := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hpos.ne').symm
  have hSigma : (∏ p ∈ n.primeFactors, (1 + (p : ℚ)^n.factorization p)) = 2*n := by
    exact_mod_cast hs
  calc ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℚ)^n.factorization p)
      = ∏ p ∈ n.primeFactors, ((1 + (p : ℚ)^n.factorization p) / (p : ℚ)^n.factorization p) := by
          apply Finset.prod_congr rfl
          intro p hp
          have hq : (0 : ℚ) < p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
          rw [add_div, div_self (pow_pos hq _).ne', add_comm]
    _ = 2 := by
          rw [Finset.prod_div_distrib, hSigma, hN]
          have : (0 : ℚ) < n := by exact_mod_cast hpos
          field_simp

private theorem ray_component_limit (l : Ultrafilter ℕ) (x : ℕ → ℕ) : ∃ w : ℚ,
    (∀ᶠ i in l, w ≤ 1+1/(x i:ℚ)) ∧ Tendsto (fun i => 1+1/(x i:ℚ)) l (𝓝 w) := by
  classical
  by_cases small : ∃ a : ℕ, ∀ᶠ i in l, x i=a
  · obtain ⟨a,ha⟩ := small
    have he : (fun i => 1+1/(x i:ℚ)) =ᶠ[l] (fun _ => 1+1/(a:ℚ)) := ha.mono (fun i h => by simp [h])
    exact ⟨_,he.mono (fun _ h => h.ge),tendsto_const_nhds.congr' he.symm⟩
  · have top : Tendsto x l atTop := by
      apply tendsto_atTop.mpr
      intro K
      have ev : ∀ᶠ i in l, ∀ j ∈ range K, x i ≠ j :=
        (Filter.eventually_all_finset _).mpr (fun j _ => l.eventually_not.mpr (fun h => small ⟨j,h⟩))
      exact ev.mono fun i hi => by by_contra! lt; exact hi _ (mem_range.mpr lt) rfl
    refine ⟨1,Eventually.of_forall (fun i => le_add_of_nonneg_right (by positivity)),?_⟩
    simpa using (tendsto_const_nhds (x := (1:ℚ))).add (tendsto_one_div_atTop_nhds_zero_nat.comp top)

private theorem states_of_balanced_tuples (B : ℕ) (f m : ℕ → ℕ) (inc : StrictMono f)
    (pos : ∀ i, 0 < f i) (edge : ∀ i, f (i+1)+1=m i*f i)
    (all : ∀ J : ℕ, ∃ k ≥ J, ∃ x : Fin B → ℕ,
      (∏ j, (1+1/(x j:ℚ))) * (∏ i ∈ range (k+1), (1+1/(f i:ℚ))) = 2) :
    ∃ (D : ℤ) (t : ℕ → ℤ), (∀ i, 0 < t i ∧ t i ≤ D) ∧
      ∀ i, (m i:ℤ)*t i = D+t (i+1) := by
  classical
  choose k grows x eq using all
  let M (i : ℕ) := ∏ j ∈ range i, m j
  have step (i : ℕ) : 2 ≤ m i := by
    have h := edge i
    have rise := inc (Nat.lt_succ_self i)
    by_contra! small
    have le := Nat.mul_le_mul_right (f i) (show m i ≤ 1 by omega)
    rw [one_mul] at le
    have v : f (i+1)+1 ≤ f i := h.le.trans le
    exact (not_lt_of_ge v) ((show f i < f (i+1) from rise).trans (Nat.lt_succ_self _))
  have mp (i : ℕ) : 0 < M i := prod_pos fun j _ => lt_of_lt_of_le (by decide : 0 < 2) (step j)
  have ms (i : ℕ) : M (i+1)=M i*m i := prod_range_succ ..
  have ft (i : ℕ) : (0:ℚ)<f i := by exact_mod_cast pos i
  have E (i : ℕ) : (f (i+1):ℚ)+1=(m i:ℚ)*f i := by exact_mod_cast edge i
  have tel (j : ℕ) : (∏ i ∈ range (j+1), (1+1/(f i:ℚ))) * f j = (f 0+1:ℚ)*M j := by
    induction j with
    | zero => simp [M]; field_simp [(ft 0).ne']
    | succ j ih =>
      rw [prod_range_succ,ms,Nat.cast_mul]
      have h : (1+1/(f (j+1):ℚ))*f (j+1)=(m j:ℚ)*f j := by
        rw [←E]; field_simp [(ft _).ne']
      rw [mul_assoc,h]
      linear_combination (m j:ℚ)*ih
  let l := hyperfilter ℕ
  let w (j : ℕ) : ℚ := ∏ b, (1+1/(x j b:ℚ))
  choose c _ conv using fun b : Fin B => ray_component_limit l (fun j => x j b)
  let A : ℚ := (f 0+1:ℚ)*(∏ b, c b)/2
  let a (j : ℕ) : ℚ := (f (k j):ℚ)/(M (k j))
  have ae (j : ℕ) : a j=(f 0+1:ℚ)*w j/2 := by
    have nm : (M (k j):ℚ) ≠ 0 := by exact_mod_cast (mp _).ne'
    apply (div_eq_iff nm).mpr
    have h := tel (k j)
    have ee : w j * (∏ i ∈ range (k j+1), (1+1/(f i:ℚ)))=2 := eq j
    linear_combination w j/2*h - (f (k j):ℚ)/2*ee
  have limw : Tendsto w l (𝓝 (∏ b, c b)) := tendsto_finsetProd _ (fun b _ => conv b)
  have lima : Tendsto a l (𝓝 A) := ((tendsto_const_nhds.mul limw).div_const 2).congr (fun j => (ae j).symm)
  let y (i : ℕ) (v : ℚ) := (f i:ℚ) - M i*v
  have carry (i : ℕ) (v : ℚ) : (m i:ℚ)*y i v=1+y (i+1) v := by
    dsimp [y]; rw [ms,Nat.cast_mul]; linear_combination -(E i)
  have finite (i j : ℕ) (hj : i ≤ k j) : 0 ≤ y i (a j) ∧ y i (a j) ≤ 1 := by
    induction hj using Nat.decreasingInduction with
    | self =>
      have z : y (k j) (a j)=0 := by
        dsimp [y,a]
        field_simp [(show (M (k j):ℚ) ≠ 0 by exact_mod_cast (mp _).ne')]
        ring
      simp [z]
    | of_succ i h ih =>
      have e := carry i (a j)
      have two : (2:ℚ) ≤ m i := by exact_mod_cast step i
      refine ⟨?_,?_⟩
      · by_contra! neg
        have := mul_neg_of_pos_of_neg (show (0:ℚ) < m i by linarith) neg
        linarith [ih.1]
      · by_contra! high
        have := mul_lt_mul_of_pos_left high (show (0:ℚ) < m i by linarith)
        linarith [ih.2]
  have bounds (i : ℕ) : 0 ≤ y i A ∧ y i A ≤ 1 := by
    have late : ∀ᶠ j in l, i ≤ j := Nat.hyperfilter_le_atTop (eventually_ge_atTop i)
    have ev : ∀ᶠ j in l, i ≤ k j := late.mono (fun j hj => hj.trans (grows j))
    have lim : Tendsto (fun j => y i (a j)) l (𝓝 (y i A)) := tendsto_const_nhds.sub (tendsto_const_nhds.mul lima)
    exact ⟨ge_of_tendsto lim (ev.mono fun j h => (finite i j h).1),
      le_of_tendsto lim (ev.mono fun j h => (finite i j h).2)⟩
  have den : (0:ℚ) < A.den := by exact_mod_cast A.den_pos
  have scaled (i : ℕ) : (A.den:ℚ)*y i A =
      (((A.den:ℤ)*(f i:ℤ) - (M i:ℤ)*A.num : ℤ):ℚ) := by
    have rat : (A.num:ℚ)=A*(A.den:ℚ) := (div_eq_iff den.ne').mp A.num_div_den
    push_cast
    dsimp [y]
    rw [rat]
    ring
  let t (i : ℕ) : ℤ := (A.den:ℤ)*(f i:ℤ) - (M i:ℤ)*A.num
  have scale (i : ℕ) : (A.den:ℚ)*y i A = (t i:ℚ) := scaled i
  refine ⟨(A.den:ℤ),t,?_,?_⟩
  · intro i
    have positive : 0 < y i A := by
      have e := carry i A
      by_contra! neg
      have prod := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (m i) (α:=ℚ)) neg
      linarith only [e,prod,(bounds (i+1)).1]
    have below := mul_pos den positive
    have above := mul_le_mul_of_nonneg_left (bounds i).2 den.le
    rw [scale] at below above
    rw [mul_one] at above
    exact ⟨by exact_mod_cast below,by exact_mod_cast above⟩
  · intro i
    have next : (m i:ℚ)*(t i:ℚ) = (A.den:ℚ)+(t (i+1):ℚ) := by
      rw [←scale,←scale]
      linear_combination (A.den:ℚ)*carry i A
    exact_mod_cast next

theorem ray_integer_states_or_many_exterior (B : ℕ) (f m : ℕ → ℕ) (inc : StrictMono f)
    (prime : ∀ i, (f i).Prime) (edge : ∀ i, f (i+1)+1=m i*f i) :
    (∃ (D : ℤ) (t : ℕ → ℤ), (∀ i, 0 < t i ∧ t i ≤ D) ∧
      ∀ i, (m i:ℤ)*t i = D+t (i+1)) ∨
    (∃ K : ℕ, ∀ k ≥ K, ∀ n, Erdos1052.IsUnitaryPerfect n →
      (∀ i ≤ k, f i ∈ n.primeFactors ∧ n.factorization (f i)=1) →
      B < (n.primeFactors \ (Finset.range (k+1)).image f).card) := by
  classical
  by_cases can : ∀ J : ℕ, ∃ k ≥ J, ∃ x : Fin B → ℕ,
    (∏ j, (1+1/(x j:ℚ))) * (∏ i ∈ range (k+1), (1+1/(f i:ℚ))) = 2
  · exact Or.inl (states_of_balanced_tuples B f m inc (fun i => (prime i).pos) edge can)
  push Not at can
  obtain ⟨K,cap⟩ := can
  apply Or.inr
  refine ⟨K,?_⟩
  intro k hk n hn mem
  by_contra! rest
  let I := (Finset.range (k+1)).image f
  let g (p : ℕ) := p^n.factorization p
  let w (p : ℕ) := 1+1/(g p:ℚ)
  have sub : I ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
    exact (mem i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  have inj : Set.InjOn f (↑(Finset.range (k+1)) : Set ℕ) := inc.injective.injOn
  obtain ⟨x,hx⟩ := exterior_tuple (n.primeFactors \ I) g B rest
  have prodI : I.prod w = ∏ j∈Finset.range (k+1),(1+1/(f j:ℚ)) := by
    rw [show I=(Finset.range (k+1)).image f from rfl, Finset.prod_image inj]
    apply Finset.prod_congr rfl
    intro j hj
    simp [g,(mem j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))).2]
  have bal : (∏ j, (1+1/(x j:ℚ)))*(∏ j∈Finset.range (k+1),(1+1/(f j:ℚ)))=2 := by
    rw [hx,←prodI]
    change (n.primeFactors \ I).prod w * I.prod w=2
    rw [Finset.prod_sdiff sub]
    simpa [w,g] using balance_weight hn
  exact cap k hk x bal

/-- Both a separated alphabet and an alphabet of only two arbitrary values
force the exterior support to grow along any aperiodic prime ray. -/
theorem ray_few_choices_many_exterior (B : ℕ) (f m : ℕ → ℕ) (inc : StrictMono f)
    (prime : ∀ i, (f i).Prime) (edge : ∀ i, f (i+1)+1=m i*f i)
    (aperiodic : ∀ N d : ℕ, 0 < d → ∃ j ≥ N, m (j+d) ≠ m j)
    (N : ℕ) (alphabet :
      (∃ a b : ℕ, ∀ i ≥ N, m i=a ∨ m i=b) ∨
      (∀ i ≥ N, ∀ j ≥ N, m i < m j → 2*m i ≤ m j)) :
    ∃ K : ℕ, ∀ k ≥ K, ∀ n, Erdos1052.IsUnitaryPerfect n →
      (∀ i ≤ k, f i ∈ n.primeFactors ∧ n.factorization (f i)=1) →
      B < (n.primeFactors \ (Finset.range (k+1)).image f).card := by
  rcases ray_integer_states_or_many_exterior B f m inc prime edge with ⟨D,t,range,carry⟩ | large
  · have per : ∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
      rcases alphabet with ⟨a,b,letters⟩ | sep
      · exact ray_period_of_two_multipliers range carry letters
      · exact ray_period_of_separated_states range carry sep
    obtain ⟨K,d,_,pos,same⟩ := per
    obtain ⟨j,hj,diff⟩ := aperiodic K d pos
    exact (diff (same j hj)).elim
  · exact large

end Erdos1052.ForcedCore

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2

open Erdos1052.ForcedCore

def H1 : Prop := ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ) , StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1=m j*f j) →
    (∀ j, m j ≤ M) → (∀ N d : ℕ, 0 < d → ∃ j ≥ N, m (j+d) ≠ m j) →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ k : ℕ,
      let C := (1+3^d)*(∏ i ∈ Finset.range k, m i)
      let F := C.primeFactors.erase 2
      (({3,q} : Finset ℕ) ∪ F).card ≤ B+W ∧
      (({3,q} : Finset ℕ) ∪ (F.filter fun r => r^2 ∣ C)).card ≤ B) →
    (∃ (D : ℤ) (t : ℕ → ℤ), (∀ i, 0 < t i ∧ t i ≤ D) ∧
      ∀ i, (m i:ℤ)*t i = D+t (i+1)) →
    (∀ N a b : ℕ, ∃ i ≥ N, m i ≠ a ∧ m i ≠ b) →
    (∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, m i < m j ∧ m j < 2*m i) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
      A < n.factorization 2 → ∃ j ≤ k, f j ∉ P

def H2 : Prop := ∀ (q B W : ℕ) (f m : ℕ → ℕ) (M : ℕ) , StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1=m j*f j) →
    (∀ j, m j ≤ M) → (∀ N d : ℕ, 0 < d → ∃ j ≥ N, m (j+d) ≠ m j) →
    (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ), ∀ k : ℕ,
      let C := (1+3^d)*(∏ i ∈ Finset.range k, m i)
      let F := C.primeFactors.erase 2
      (({3,q} : Finset ℕ) ∪ F).card ≤ B+W ∧
      (({3,q} : Finset ℕ) ∪ (F.filter fun r => r^2 ∣ C)).card ≤ B) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
      A < n.factorization 2 → A < (n.primeFactors \ (Finset.range (k+1)).image f).card →
      ∃ j ≤ k, f j ∉ P

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.H1 := by
  classical
  intro finite exterior q B W f m M inc prime edge bound aperiodic
  let levels : Finset ℕ := {6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39}
  rcases ray_ternary_joint_budget (q:=q) (B:=B) (W:=W) inc edge levels with excluded | fit
  · obtain ⟨k,miss⟩ := excluded
    refine ⟨k,0,?_⟩
    intro n S P perfect h3 hq _ seed count width _
    exact miss n perfect h3 hq seed count width
  by_cases state : ∃ (D : ℤ) (t : ℕ → ℤ), (∀ i, 0 < t i ∧ t i ≤ D) ∧
      ∀ i, (m i:ℤ)*t i = D+t (i+1)
  · obtain ⟨D,t,range,carry⟩ := state
    have noPeriod (N : ℕ) : ¬∃ K d : ℕ, N ≤ K ∧ 0 < d ∧ ∀ j ≥ K, m (j+d) = m j := by
      rintro ⟨K,d,_,hd,period⟩
      obtain ⟨j,hj,neq⟩ := aperiodic K d hd
      exact neq (period j hj)
    apply finite q B W f m M inc prime edge bound aperiodic fit ⟨D,t,range,carry⟩
    · intro N a b
      by_contra! two
      apply noPeriod N
      apply ray_period_of_two_multipliers range carry (a:=a) (b:=b)
      intro i hi
      by_cases h : m i = a
      · exact Or.inl h
      · exact Or.inr (two i hi h)
    · intro N
      by_contra! separated
      exact noPeriod N (ray_period_of_separated_states range carry separated)
  · obtain ⟨k,A,miss⟩ := exterior q B W f m M inc prime edge bound aperiodic fit
    obtain ⟨K,many⟩ := (ray_integer_states_or_many_exterior A f m inc prime edge).resolve_left state
    let L := max k K
    refine ⟨L,A,?_⟩
    intro n S P perfect h3 hq diff seed count width big
    by_contra! full
    have extra := many L (le_max_right ..) n perfect (fun i hi =>
      ⟨(Finset.mem_filter.mp (full i hi)).1,(Finset.mem_filter.mp (full i hi)).2.2⟩)
    have inside : (Finset.range (k+1)).image f ⊆ (Finset.range (L+1)).image f :=
      Finset.image_subset_image (Finset.range_mono (Nat.succ_le_succ (le_max_left k K)))
    have outside : n.primeFactors \ (Finset.range (L+1)).image f ⊆ n.primeFactors \ (Finset.range (k+1)).image f := by
      intro p hp
      obtain ⟨hn,hp⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_sdiff.mpr ⟨hn,fun h => hp (inside h)⟩
    obtain ⟨j,hj,no⟩ := miss n perfect h3 hq diff seed count width big
      (extra.trans_le (Finset.card_le_card outside))
    exact no (full j (hj.trans (le_max_left ..)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H1_R2
