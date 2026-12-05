import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1
import Mathlib

/-!
Let the ordinary primes be the odd prime divisors having exponent one, and put
T = B+W. Delete every edge entering a branching vertex or a vertex whose shift
is divisible by a repeated odd prime of exponent at most T. Nonempty forests
have at most w-1 excess children in total, and each low-exponent prime costs at
most T edges. Every remaining multiplier is even and has odd support among
the repeated primes of exponent greater than T.

H1 counts multipliers whose prime divisors are exactly 2 and the distinguished
prime r. H2 counts simultaneous hits of r and one fixed, distinct high-exponent
prime. If their bounds are A and C, a run has at most A+(B-1)*C hits. A count
of marked edges transfers this bound across all cut-free intervals regardless
of their lengths. The converse is also proved.
-/
-- Credit: @romius
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1_H2_R2
open Finset
open scoped Classical

/-- Between two cuts the marks need only have bounded cardinality; the length of a run is unrestricted. -/
theorem cut_estimate (hit cut : ℕ → Prop) [DecidablePred hit] [DecidablePred cut] (k D : ℕ)
    (run : ∀ s t : ℕ, s ≤ t → t ≤ k → (∀ i, s ≤ i → i < t → ¬cut i) →
      Nat.count hit t ≤ Nat.count hit s+D) :
    Nat.count hit k ≤ Nat.count cut k*(D+1)+D := by
  classical
  have last (t : ℕ) (ht : t ≤ k) : ∃ s ≤ t,
      (∀ i, s ≤ i → i < t → ¬cut i) ∧ Nat.count hit s ≤ Nat.count cut t * (D+1) := by
    induction t with
    | zero => exact ⟨0,le_rfl,by omega,by simp⟩
    | succ t ih =>
      obtain ⟨s,hs,unbroken,boundBefore⟩ := ih (by omega)
      by_cases c : cut t
      · refine ⟨t+1,le_rfl,by omega,?_⟩
        have mid := run s t hs (by omega) unbroken
        rw [Nat.count_succ cut,if_pos c,Nat.add_mul,one_mul,Nat.count_succ hit]
        split <;> omega
      · refine ⟨s,by omega,?_,by simpa [Nat.count_succ,c] using boundBefore⟩
        intro i lo hi
        by_cases eq : i=t
        · simpa [eq] using c
        · exact unbroken i lo (by omega)
  obtain ⟨s,hs,none,boundBefore⟩ := last k le_rfl
  exact (run s k hs le_rfl none).trans (Nat.add_le_add_right boundBefore D)

/-- For a nonempty ordinary-prime forest, the total number of children beyond the
first at each supplier leaves at least one terminal prime unspent. -/
theorem forest_surplus (P : Finset ℕ) (nonempty : P.Nonempty)
    (unique : ∀ c ∈ P, ∀ p ∈ P, ∀ q ∈ P, c ∣ p+1 → c ∣ q+1 → p=q)
    (smaller : ∀ c ∈ P, ∀ p ∈ P, c ∣ p+1 → c<p) :
    (∑ p ∈ P, ((P.filter (fun c => c ∣ p+1)).card-1)) + 1 ≤
      (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card := by
  classical
  let C := fun p : ℕ => P.filter (fun c => c ∣ p+1)
  have dis : (P : Set ℕ).PairwiseDisjoint C := by
    intro p hp q hq ne
    apply Finset.disjoint_left.mpr
    intro c cp cq
    exact ne (unique c (mem_filter.mp cp).1 p hp q hq (mem_filter.mp cp).2 (mem_filter.mp cq).2)
  have total : (∑ p ∈ P, (C p).card) ≤ P.card-1 := by
    rw [←card_biUnion dis,←card_erase_of_mem (P.max'_mem nonempty)]
    apply card_le_card
    intro c hc
    obtain ⟨p,hp,cp⟩ := mem_biUnion.mp hc
    obtain ⟨cP,cd⟩ := mem_filter.mp cp
    exact mem_erase.mpr ⟨(lt_of_lt_of_le (smaller c cP p hp cd) (P.le_max' p hp)).ne,cP⟩
  have deg : (∑ p ∈ P, ((C p).card-1)) + (P.filter (fun p => 0 < (C p).card)).card =
      ∑ p ∈ P, (C p).card := by
    rw [Finset.card_filter,←sum_add_distrib]
    apply sum_congr rfl
    intro p _
    split_ifs <;> omega
  have partition := card_filter_add_card_filter_not (s := P) (fun p => 0 < (C p).card)
  have empt (p : ℕ) : ¬0 < (C p).card ↔ ∀ c ∈ P, ¬c ∣ p+1 := by
    constructor
    · intro h c hc cd
      exact h (card_pos.mpr ⟨c,mem_filter.mpr ⟨hc,cd⟩⟩)
    · intro h pos
      obtain ⟨c,hc⟩ := card_pos.mp pos
      exact h c (mem_filter.mp hc).1 (mem_filter.mp hc).2
  simp only [empt] at partition
  have positive := card_pos.mpr nonempty
  change (∑ p ∈ P, ((C p).card-1))+1 ≤ _
  omega

theorem branch_le_surplus (P : Finset ℕ) :
    (P.filter (fun p => 2 ≤ (P.filter (fun c => c ∣ p+1)).card)).card ≤
      ∑ p ∈ P, ((P.filter (fun c => c ∣ p+1)).card-1) := by
  classical
  rw [Finset.card_filter]
  apply sum_le_sum
  intro p _
  split_ifs <;> omega

theorem ordinary_info {n p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) (hp : p ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) :
    p.Prime ∧ p ∈ n.primeFactors ∧ p ≠ 2 ∧ p ∉ S ∧ n.factorization p=1 := by
  obtain ⟨rem,ns⟩ := mem_filter.mp hp
  obtain ⟨ne,mem⟩ := mem_erase.mp rem
  have prime := Nat.prime_of_mem_primeFactors mem
  have pos := prime.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors mem)
  have no : ¬2 ≤ n.factorization p := fun le => ns ((hS p).mpr
    ⟨prime,ne,(prime.pow_dvd_iff_le_factorization hn.2.ne').mpr le⟩)
  exact ⟨prime,mem,ne,ns,by omega⟩

theorem smaller_child {n c p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) (hc : c∈((n.primeFactors.erase 2).filter (fun p => p ∉ S)))
    (hp : p∈((n.primeFactors.erase 2).filter (fun p => p ∉ S))) (hd : c ∣ p+1) : c<p := by
  have cc := ordinary_info hn hS hc
  have pp := ordinary_info hn hS hp
  have dbl := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le
    cc.1 cc.2.2.1 pp.1 pp.2.2.1 hd
  have := cc.1.two_le
  omega

/-- After removing branching edges and edges meeting a low-exponent core prime, the whole
multiplier is supported on two and the high-exponent core primes. -/
theorem smooth_edge {n c p T : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) (hc : c∈((n.primeFactors.erase 2).filter (fun p => p ∉ S)))
    (hp : p∈((n.primeFactors.erase 2).filter (fun p => p ∉ S))) (hd : c ∣ p+1)
    (single : ((((n.primeFactors.erase 2).filter (fun p => p ∉ S))).filter (fun z => z ∣ p+1)).card < 2)
    (noLow : ∀ z ∈ S, n.factorization z ≤ T → ¬z ∣ p+1) :
    ∃ m : ℕ, p+1=c*m ∧ 2 ∣ m ∧ m.primeFactors ⊆ insert 2 ((S.filter (fun z => T < n.factorization z))) := by
  classical
  have cc := ordinary_info hn hS hc
  have pp := ordinary_info hn hS hp
  have component := dvd_prod_of_mem (fun z => 1+z^n.factorization z) pp.2.1
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn,pp.2.2.2.2,pow_one,add_comm 1] at component
  obtain ⟨m,eq⟩ := hd
  have evenShift : 2 ∣ p+1 := by
    obtain ⟨u,hu⟩ := pp.1.odd_of_ne_two pp.2.2.1
    exact ⟨u+1,by omega⟩
  rw [eq] at evenShift
  have evenM := (Nat.prime_two.dvd_mul.mp evenShift).resolve_left (fun d =>
    cc.2.2.1 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two cc.1).mp d).symm)
  refine ⟨m,eq,evenM,?_⟩
  intro z zm
  by_cases z2 : z=2
  · simp [z2]
  have zp := Nat.prime_of_mem_primeFactors zm
  have zd := Nat.dvd_of_mem_primeFactors zm
  have shift : z ∣ p+1 := eq ▸ zd.mul_left c
  have zn : z ∣ n := (zp.dvd_mul.mp (shift.trans component)).resolve_left (fun d =>
    z2 ((Nat.prime_dvd_prime_iff_eq zp Nat.prime_two).mp d))
  have zS : z∈S := by
    by_contra outside
    have zP : z ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)) := mem_filter.mpr ⟨mem_erase.mpr
      ⟨z2,Nat.mem_primeFactors.mpr ⟨zp,zn,hn.2.ne'⟩⟩,outside⟩
    have zc := card_le_one.mp (by omega : ((((n.primeFactors.erase 2).filter (fun p => p ∉ S))).filter (fun z => z ∣ p+1)).card ≤ 1)
      z (mem_filter.mpr ⟨zP,shift⟩) c (mem_filter.mpr ⟨hc,⟨m,eq⟩⟩)
    subst z
    have square : c^2 ∣ 2*n := by
      rw [pow_two]
      exact (eq ▸ (Nat.mul_dvd_mul_left c zd) : c*c ∣ p+1).trans component
    have cp := (Nat.coprime_primes cc.1 Nat.prime_two).mpr cc.2.2.1
    exact outside ((hS c).mpr ⟨cc.1,cc.2.2.1,(cp.pow_left 2).dvd_of_dvd_mul_left square⟩)
  exact mem_insert_of_mem (mem_filter.mpr ⟨zS,by by_contra! le; exact noLow z zS le shift⟩)

theorem tally_or (a b : ℕ → Prop) [DecidablePred a] [DecidablePred b] (k : ℕ) :
    Nat.count (fun i => a i ∨ b i) k ≤ Nat.count a k+Nat.count b k := by
  classical
  rw [Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,Nat.count_eq_card_filter_range,filter_or]
  exact card_union_le ..

theorem tally_cover (S : Finset ℕ) (mark : ℕ → ℕ → Prop)
    [∀ s, DecidablePred (mark s)] (k : ℕ) :
    Nat.count (fun i => ∃ s ∈ S, mark s i) k ≤ ∑ s ∈ S, Nat.count (mark s) k := by
  classical
  rw [Nat.count_eq_card_filter_range]
  let indices := fun s => (range k).filter (mark s)
  refine (card_le_card (t := S.biUnion indices) ?_).trans (card_biUnion_le.trans ?_)
  rotate_left
  · exact sum_le_sum (fun s _ => (Nat.count_eq_card_filter_range (mark s) k).ge)
  intro i hi
  obtain ⟨ir,s,hs,mi⟩ := mem_filter.mp hi
  exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨ir,mi⟩⟩

theorem three_depth {n : ℕ} (ht : (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d)) : (n.factorization 3).factorization 2 ≤ 5 := by
  obtain ⟨d,member,rem⟩ := ht
  by_contra! large
  have nz : n.factorization 3 ≠ 0 := by
    intro e
    simp [e] at large
  have divisor : 64 ∣ n.factorization 3 :=
    (Nat.prime_two.pow_dvd_iff_le_factorization nz).mpr (show 6 ≤ _ by omega)
  simp only [mem_insert,mem_singleton] at member
  rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem rough_down {A D e : ℕ} (le : A ≤ D) :
    (D < e.factorization 2 ∨ ∃ l ∈ e.primeFactors, l≠2 ∧ D<l) →
    (A < e.factorization 2 ∨ ∃ l ∈ e.primeFactors, l≠2 ∧ A<l) := by
  rintro (d | ⟨l,hl,ne,lt⟩)
  · exact Or.inl (le.trans_lt d)
  · exact Or.inr ⟨l,hl,ne,le.trans_lt lt⟩

/-- Count multipliers whose only odd prime factor is the distinguished prime. -/
def H1 : Prop := ∀ q B W : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
  let P := ((n.primeFactors.erase 2).filter (fun p => p ∉ S))
  let H := (S.filter (fun z => B+W < n.factorization z))
  (Erdos1052.IsUnitaryPerfect n ∧ (∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) ∧
    3 ∈ S ∧ q ∈ S ∧ q≠3 ∧ (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) ∧ S.card ≤ B ∧
    (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card ≤ W) →
  ∀ (f m : ℕ → ℕ) (k : ℕ), ((∀ i ≤ k, f i ∈ P) ∧ ∀ i < k,
    f (i+1)+1=f i*m i ∧ 2 ∣ m i ∧ (m i).primeFactors ⊆ insert 2 H) →
  ∀ r ∈ H, r≠3 → (A < (n.factorization 2).factorization 2 ∨ ∃ l ∈ (n.factorization 2).primeFactors, l≠2 ∧ A<l) →
    A < (n.factorization r).factorization 2 →
    ((range k).filter (fun i => ∃ a b : ℕ, 0<a ∧ 0<b ∧ m i=2^a*r^b)).card ≤ A

/-- Count multipliers divisible by both members of a fixed pair of high-exponent primes. -/
def H2 : Prop := ∀ q B W : ℕ, ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
  let P := ((n.primeFactors.erase 2).filter (fun p => p ∉ S))
  let H := (S.filter (fun z => B+W < n.factorization z))
  (Erdos1052.IsUnitaryPerfect n ∧ (∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) ∧
    3 ∈ S ∧ q ∈ S ∧ q≠3 ∧ (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) ∧ S.card ≤ B ∧
    (P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)).card ≤ W) →
  ∀ (f m : ℕ → ℕ) (k : ℕ), ((∀ i ≤ k, f i ∈ P) ∧ ∀ i < k,
    f (i+1)+1=f i*m i ∧ 2 ∣ m i ∧ (m i).primeFactors ⊆ insert 2 H) →
  ∀ r ∈ H, r≠3 → (A < (n.factorization 2).factorization 2 ∨ ∃ l ∈ (n.factorization 2).primeFactors, l≠2 ∧ A<l) →
    A < (n.factorization r).factorization 2 →
    ∀ z ∈ H, z≠r → ((range k).filter (fun i => r*z ∣ m i)).card ≤ A

theorem sum_budget {T : Finset ℕ} {B C : ℕ} (f : ℕ → ℕ)
    (size : T.card ≤ B) (bound : ∀ t ∈ T, f t ≤ C) : ∑ t ∈ T, f t ≤ B*C := by
  have h := sum_le_card_nsmul T f C bound
  rw [nsmul_eq_mul] at h
  exact h.trans (Nat.mul_le_mul_right C size)

theorem split_multiplier {M r : ℕ} {H : Finset ℕ} (nz : M≠0) (rp : r.Prime) (r2 : r≠2)
    (primes : ∀ z ∈ H, z.Prime) (evenM : 2 ∣ M) (rd : r ∣ M)
    (support : M.primeFactors ⊆ insert 2 H) :
    (∃ a b : ℕ, 0<a ∧ 0<b ∧ M=2^a*r^b) ∨ ∃ z ∈ H.erase r, r*z ∣ M := by
  classical
  by_cases extra : ∃ z ∈ H.erase r, z ∣ M
  · obtain ⟨z,hz,zd⟩ := extra
    have pair := (Nat.coprime_primes rp (primes z (mem_of_mem_erase hz))).mpr (ne_of_mem_erase hz).symm
    exact Or.inr ⟨z,hz,pair.mul_dvd_of_dvd_of_dvd rd zd⟩
  · have eq : M.primeFactors = {2,r} := by
      ext z
      constructor
      · intro hz
        rcases mem_insert.mp (support hz) with h | h
        · simp [h]
        · by_cases zr : z=r
          · simp [zr]
          · exact (extra ⟨z,mem_erase.mpr ⟨zr,h⟩,Nat.dvd_of_mem_primeFactors hz⟩).elim
      · intro hz
        rcases mem_insert.mp hz with rfl | hr
        · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two,evenM,nz⟩
        · rw [mem_singleton.mp hr]
          exact Nat.mem_primeFactors.mpr ⟨rp,rd,nz⟩
    have prod : (∏ z ∈ M.primeFactors, z^M.factorization z) = M := Nat.prod_factorization_pow_eq_self nz
    rw [eq,prod_insert (by simpa using r2.symm),prod_singleton] at prod
    exact Or.inl ⟨_,_,Nat.prime_two.factorization_pos_of_dvd nz evenM,rp.factorization_pos_of_dvd nz rd,prod.symm⟩

theorem smooth_run_bound {n B W k r A C : ℕ} {S : Finset ℕ} {f m : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (size : S.card ≤ B) (hr : r ∈ S.filter (fun z => B+W < n.factorization z))
    (chain : ((∀ i ≤ k, f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) ∧ ∀ i < k,
    f (i+1)+1=f i*m i ∧ 2 ∣ m i ∧ (m i).primeFactors ⊆ insert 2 (S.filter (fun z => B+W < n.factorization z))))
    (pure : Nat.count (fun i => ∃ a b : ℕ, 0<a ∧ 0<b ∧ m i=2^a*r^b) k ≤ A)
    (joint : ∀ z ∈ (S.filter (fun z => B+W < n.factorization z)), z≠r → Nat.count (fun i => r*z ∣ m i) k ≤ C) :
    Nat.count (fun i => r ∣ f (i+1)+1) k ≤ A+(B-1)*C := by
  classical
  let H := (S.filter (fun z => B+W < n.factorization z))
  let other := H.erase r
  let one := fun i => ∃ a b : ℕ, 0<a ∧ 0<b ∧ m i=2^a*r^b
  let two := fun i => ∃ z ∈ other, r*z ∣ m i
  have hsubset : H ⊆ S := filter_subset _ _
  have rS := hsubset hr
  obtain ⟨rp,r2,_⟩ := (hS r).mp rS
  have covered : Nat.count (fun i => r ∣ f (i+1)+1) k ≤ Nat.count (fun i => one i ∨ two i) k := by
    apply Nat.count_mono_left
    intro i ik hit
    have fi := ordinary_info hn hS (chain.1 i (by omega))
    obtain ⟨eq,em,sup⟩ := chain.2 i ik
    have nm : m i ≠ 0 := by intro zero; simp [zero] at eq
    rw [eq] at hit
    have rd := (rp.dvd_mul.mp hit).resolve_left (fun d =>
      fi.2.2.2.1 (((Nat.prime_dvd_prime_iff_eq rp fi.1).mp d) ▸ rS))
    exact split_multiplier nm rp r2 (fun z hz => ((hS z).mp (hsubset hz)).1) em rd sup
  have ob : other.card ≤ B-1 := by
    have le : H.card ≤ B := (card_le_card hsubset).trans size
    change (H.erase r).card ≤ B-1
    rw [card_erase_of_mem (show r ∈ H from hr)]
    exact Nat.sub_le_sub_right le 1
  have together : Nat.count two k ≤ (B-1)*C :=
    (tally_cover other (fun z i => r*z ∣ m i) k).trans (sum_budget _ ob (fun z hz =>
      joint z (mem_of_mem_erase hz) (ne_of_mem_erase hz)))
  exact (covered.trans (tally_or one two k)).trans (Nat.add_le_add pure together)

theorem chain_cut_budget {n B W k r : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (size : S.card ≤ B) (rh : r ∈ (S.filter (fun z => B+W < n.factorization z)))
    (leaves : ((((n.primeFactors.erase 2).filter (fun p => p ∉ S))).filter (fun p => ∀ c ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ¬c ∣ p+1)).card ≤ W)
    (member : ∀ i ≤ k, f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) (edge : ∀ i < k, f i ∣ f (i+1)+1) :
    Nat.count (fun i => (2 ≤ (((n.primeFactors.erase 2).filter (fun p => p ∉ S)).filter (fun c => c ∣ f (i+1)+1)).card ∨
      ∃ z ∈ S.filter (fun z => n.factorization z ≤ B+W), z ∣ f (i+1)+1)) k + 1 ≤ W+(B-1)*(B+W) := by
  classical
  let P := ((n.primeFactors.erase 2).filter (fun p => p ∉ S))
  let low := S.filter (fun z => n.factorization z ≤ B+W)
  let branch := fun p => 2 ≤ (P.filter (fun c => c ∣ p+1)).card
  have inc : StrictMonoOn f (Set.Iic k) := by
    apply strictMonoOn_Iic_of_lt_succ
    intro i hi
    change f i < f (i+1)
    exact smaller_child hn hS (member i (by omega)) (member (i+1) (by omega)) (edge i hi)
  have indices (test : ℕ → Prop) [DecidablePred test] :
      Nat.count (fun i => test (f (i+1))) k ≤ (P.filter test).card := by
    rw [Nat.count_eq_card_filter_range]
    apply card_le_card_of_injOn (fun i => f (i+1))
    · intro i hi
      obtain ⟨ir,hv⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨member _ (by have := mem_range.mp ir; omega),hv⟩
    · intro i hi j hj equal
      exact Nat.add_right_cancel (m:=1) (inc.injOn
        (show i+1≤k by have := mem_range.mp (mem_filter.mp hi).1; omega)
        (show j+1≤k by have := mem_range.mp (mem_filter.mp hj).1; omega) equal)
  have branchBudget : Nat.count (fun i => branch (f (i+1))) k + 1 ≤ W := by
    have exactBound := forest_surplus P ⟨f 0,member 0 (Nat.zero_le _)⟩
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3.simple_unique hn hS)
      (fun _ hc _ hp cd => smaller_child hn hS hc hp cd)
    exact ((Nat.add_le_add_right ((indices branch).trans (branch_le_surplus P)) 1).trans exactBound).trans leaves
  obtain ⟨rs,large⟩ := mem_filter.mp rh
  have lowSub : low ⊆ S.erase r := by
    intro z hz
    obtain ⟨zs,small⟩ := mem_filter.mp hz
    exact mem_erase.mpr ⟨fun e => (Nat.not_le_of_gt large) (e ▸ small),zs⟩
  have lowSize : low.card ≤ B-1 := by
    have le := card_le_card lowSub
    rw [card_erase_of_mem rs] at le
    omega
  have lowBudget : Nat.count (fun i => ∃ z ∈ low, z ∣ f (i+1)+1) k ≤ (B-1)*(B+W) := by
    apply (tally_cover low (fun z i => z ∣ f (i+1)+1) k).trans
    apply sum_budget _ lowSize
    intro z hz
    obtain ⟨zs,small⟩ := mem_filter.mp hz
    have zi := (hS z).mp zs
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1.simple_charge
      hn zi.1 zi.2.1 P (fun p hp => ⟨(ordinary_info hn hS hp).2.1,(ordinary_info hn hS hp).2.2.2.2⟩)
    exact (indices (fun p => z ∣ p+1)).trans (h.trans small)
  have unionBound := tally_or (fun i => branch (f (i+1))) (fun i => ∃ z ∈ low, z ∣ f (i+1)+1) k
  change Nat.count (fun i => branch (f (i+1)) ∨ ∃ z ∈ low, z ∣ f (i+1)+1) k + 1 ≤ _
  omega

theorem uncut_run {n T s t k : ℕ} {S : Finset ℕ} {f : ℕ → ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (hS : ∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n)
    (member : ∀ i ≤ k, f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) (edge : ∀ i < k, f i ∣ f (i+1)+1)
    (st : s ≤ t) (tk : t ≤ k) (good : ∀ i, s ≤ i → i < t → ¬(2 ≤ (((n.primeFactors.erase 2).filter (fun p => p ∉ S)).filter (fun c => c ∣ f (i+1)+1)).card ∨
      ∃ z ∈ S.filter (fun z => n.factorization z ≤ T), z ∣ f (i+1)+1)) :
    ∃ m : ℕ → ℕ, ((∀ i ≤ t-s, f (s+i) ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) ∧ ∀ i < t-s,
      f (s+(i+1))+1 = f (s+i)*m i ∧ 2 ∣ m i ∧ (m i).primeFactors ⊆ insert 2 (S.filter (fun z => T < n.factorization z))) := by
  classical
  have cofactor (i : ℕ) (hi : i<t-s) : ∃ m : ℕ, f (s+(i+1))+1=f (s+i)*m ∧
      2 ∣ m ∧ m.primeFactors ⊆ insert 2 ((S.filter (fun z => T < n.factorization z))) := by
    have step := edge (s+i) (by omega)
    have uncut := good (s+i) (by omega) (by omega)
    have single : ((((n.primeFactors.erase 2).filter (fun p => p ∉ S))).filter (fun c => c ∣ f (s+i+1)+1)).card < 2 :=
      Nat.lt_of_not_ge (fun branch => uncut (Or.inl branch))
    have noLow (z : ℕ) (zs : z ∈ S) (small : n.factorization z ≤ T) (zd : z ∣ f (s+i+1)+1) : False :=
      uncut (Or.inr ⟨z,mem_filter.mpr ⟨zs,small⟩,zd⟩)
    simpa only [Nat.add_assoc] using
      smooth_edge hn hS (member (s+i) (by omega)) (member (s+i+1) (by omega)) step single noLow
  choose! m eq em support using cofactor
  exact ⟨m,(fun i hi => member (s+i) (by omega)),fun i hi => ⟨eq i hi,em i hi,support i hi⟩⟩

/-- The two smooth-chain obligations also follow from the original bound. -/
theorem necessary (parent : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1.H2) : H1 ∧ H2 := by
  classical
  have allHits (q B W : ℕ) : ∃ A : ℕ, ∀ (n : ℕ) (S : Finset ℕ), (Erdos1052.IsUnitaryPerfect n ∧ (∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) ∧
    3 ∈ S ∧ q ∈ S ∧ q≠3 ∧ (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) ∧ S.card ≤ B ∧
    (((n.primeFactors.erase 2).filter (fun p => p ∉ S)).filter (fun p => ∀ c ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S)), ¬c ∣ p+1)).card ≤ W) →
      ∀ (f m : ℕ → ℕ) (k : ℕ), ((∀ i ≤ k, f i ∈ ((n.primeFactors.erase 2).filter (fun p => p ∉ S))) ∧ ∀ i < k,
    f (i+1)+1=f i*m i ∧ 2 ∣ m i ∧ (m i).primeFactors ⊆ insert 2 (S.filter (fun z => B+W < n.factorization z))) → ∀ r ∈ (S.filter (fun z => B+W < n.factorization z)),
      (A < (n.factorization 2).factorization 2 ∨ ∃ l ∈ (n.factorization 2).primeFactors, l≠2 ∧ A<l) → A < (n.factorization r).factorization 2 →
        Nat.count (fun i => r ∣ m i) k ≤ A := by
    obtain ⟨A,ha⟩ := parent q B W
    refine ⟨A,?_⟩
    intro n S ctx f m k chain r rh binary deep
    obtain ⟨hn,hS,three,hq,q3,tableN,size,leaves⟩ := ctx
    obtain ⟨rs,large⟩ := mem_filter.mp rh
    have bound := ha n hn S hS three hq q3 tableN size leaves f k chain.1
      (fun i hi => ⟨m i,(chain.2 i hi).1⟩) r rs large binary deep
    apply (Nat.count_mono_left (q:=fun i => r ∣ f (i+1)+1) ?_).trans ((Nat.count_eq_card_filter_range _ k).le.trans bound)
    intro i hi rd
    rw [(chain.2 i hi).1]
    exact rd.mul_left _
  constructor
  · intro q B W
    obtain ⟨A,ha⟩ := allHits q B W
    refine ⟨A,?_⟩
    intro n S P0 H0 ctx f m k chain r rh _ bin deep
    rw [← Nat.count_eq_card_filter_range]
    apply (Nat.count_mono_left ?_).trans (ha n S ctx f m k chain r rh bin deep)
    rintro i _ ⟨a,b,_,hb,eq⟩
    rw [eq]
    exact (dvd_pow_self r (by omega : b≠0)).mul_left _
  · intro q B W
    obtain ⟨A,ha⟩ := allHits q B W
    refine ⟨A,?_⟩
    intro n S P0 H0 ctx f m k chain r rh _ bin deep z _ _
    rw [← Nat.count_eq_card_filter_range]
    apply (Nat.count_mono_left ?_).trans (ha n S ctx f m k chain r rh bin deep)
    intro i _ dz
    exact (dvd_mul_right r z).trans dz

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1.H2 := by
  classical
  intro single pair q B W
  obtain ⟨A,hA⟩ := single q B W
  obtain ⟨C,hC⟩ := pair q B W
  let D := A+(B-1)*C
  let K := W+(B-1)*(B+W)
  let J := max (max 5 (max A C)) (K*(D+1))
  have aJ : A ≤ J := (le_max_left A C).trans ((le_max_right 5 _).trans (le_max_left _ _))
  have cJ : C ≤ J := (le_max_right A C).trans ((le_max_right 5 _).trans (le_max_left _ _))
  have five : 5 ≤ J := (le_max_left 5 _).trans (le_max_left _ _)
  refine ⟨J,?_⟩
  intro n hn S hS h3 hq q3 tableN size P0 leaves f k member edge r rs large binary deep
  have ctx : (Erdos1052.IsUnitaryPerfect n ∧ (∀ z, z∈S ↔ z.Prime ∧ z≠2 ∧ z^2 ∣ n) ∧
    3 ∈ S ∧ q ∈ S ∧ q≠3 ∧ (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2*d) = d) ∧ S.card ≤ B ∧
    (P0.filter (fun p => ∀ c ∈ P0, ¬c ∣ p+1)).card ≤ W) := ⟨hn,hS,h3,hq,q3,tableN,size,leaves⟩
  have rh : r ∈ (S.filter (fun z => B+W < n.factorization z)) := mem_filter.mpr ⟨rs,large⟩
  have r3 : r≠3 := by
    rintro rfl
    have e := three_depth tableN
    omega
  let hit := fun i => r ∣ f (i+1)+1
  let cut := fun i => (2 ≤ (((n.primeFactors.erase 2).filter (fun p => p ∉ S)).filter (fun c => c ∣ f (i+1)+1)).card ∨
      ∃ z ∈ S.filter (fun z => n.factorization z ≤ B+W), z ∣ f (i+1)+1)
  have run (s t : ℕ) (st : s ≤ t) (tk : t ≤ k) (clear : ∀ i, s ≤ i → i < t → ¬cut i) :
      Nat.count hit t ≤ Nat.count hit s+D := by
    obtain ⟨m,chain⟩ := uncut_run hn hS member edge st tk clear
    let g := fun i => f (s+i)
    have one := hA n S ctx g m (t-s) chain r rh r3 (rough_down aJ binary) (aJ.trans_lt deep)
    have joint := hC n S ctx g m (t-s) chain r rh r3 (rough_down cJ binary) (cJ.trans_lt deep)
    have block := smooth_run_bound hn hS size rh chain
      ((Nat.count_eq_card_filter_range _ _).le.trans one)
      (fun z hz ne => (Nat.count_eq_card_filter_range _ _).le.trans (joint z hz ne))
    have shift := Nat.count_add hit s (t-s)
    rw [show s+(t-s)=t by omega] at shift
    rw [shift]
    apply Nat.add_le_add_left
    simpa only [hit,D,Nat.add_assoc] using block
  have total := cut_estimate hit cut k D run
  have budget : Nat.count cut k+1 ≤ K := chain_cut_budget hn hS size rh leaves member edge
  have last : Nat.count cut k*(D+1)+D ≤ (Nat.count cut k+1)*(D+1) := by
    rw [Nat.add_mul,one_mul]
    omega
  have result : Nat.count hit k ≤ J := total.trans (last.trans ((Nat.mul_le_mul_right (D+1) budget).trans (le_max_right _ _)))
  exact (Nat.count_eq_card_filter_range hit k).symm.le.trans result

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R1_H2_R1_H2_R2
