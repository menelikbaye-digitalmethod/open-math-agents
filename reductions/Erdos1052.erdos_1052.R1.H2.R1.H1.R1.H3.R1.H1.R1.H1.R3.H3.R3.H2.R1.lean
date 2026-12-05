import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3
import Mathlib

/-! Finite prime support along a simple-prime ray and localization of the escaping valuation. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H2_R1
open Finset Filter

def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀
    (f m : ℕ → ℕ) (inc : StrictMono f) (edge : ∀ i, f (i+1)+1=m i*f i)
    (k : ℕ),
    let P := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p=1)
    let S := n.primeFactors.filter (fun p => p≠2 ∧ n.factorization p≠1)
    let L := P.filter (fun p => ∀ c ∈ P, ¬c ∣ p+1)
    let U := (range k).biUnion (fun i => (m i).primeFactors)
    (∀ i ≤ k, f i ∈ P) → U.card ≤ S.card+L.card ∧ ∀ i < k, f i ∉ U

def H2 : Prop :=
  ∀ (B : ℕ) (f m : ℕ → ℕ), StrictMono f →
    (∀ i, (f i).Prime) → (∀ i, f (i+1)+1=m i*f i) →
    (∀ A, ∃ i, A < m i) →
    ∃ K : ℕ, ∀ k ≥ K, ∀ n, Erdos1052.IsUnitaryPerfect n →
      (∀ i ≤ k, f i ∈ n.primeFactors ∧ n.factorization (f i)=1) →
      B < (n.primeFactors \ (Finset.range (k+1)).image f).card

def H3 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) , StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1=m j*f j) →
    ∀ R : Finset ℕ, R.card ≤ B+W → (∀ i, (m i).primeFactors ⊆ R) → (∀ i, f i ∉ R) →
    (∀ T : ℕ, ∃ i, T < m i) → (∃ M : ℕ, ∀ i, ordCompl[2] (m i) ≤ M) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
      A < n.factorization 2 → A < (n.primeFactors \ (range (k+1)).image f).card → ∃ j ≤ k, f j ∉ P

def H4 : Prop :=
  ∀ (q B W : ℕ) (f m : ℕ → ℕ) , StrictMono f → (∀ j, (f j).Prime) →
    (∀ j, f (j+1)+1=m j*f j) →
    ∀ R : Finset ℕ, R.card ≤ B+W → (∀ i, (m i).primeFactors ⊆ R) → (∀ i, f i ∉ R) →
    ∀ r ∈ R, r.Prime → r ≠ 2 → (∀ a N : ℕ, ∃ i ≥ N, a < (m i).factorization r) →
    ∃ k A : ℕ, ∀ n : ℕ,
      let S := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z≠1)
      let P := n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
      Erdos1052.IsUnitaryPerfect n → 3 ∈ S → q ∈ S → q ≠ 3 →
      (∃ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37, 38, 39} : Finset ℕ),
      n.factorization 3 % (2 * d) = d) → S.card ≤ B →
      (P.filter (fun z => ∀ c ∈ P, ¬c ∣ z+1)).card ≤ W →
      A < n.factorization 2 → A < n.factorization r → A < (n.primeFactors \ (range (k+1)).image f).card → ∃ j ≤ k, f j ∉ P

theorem core_limit (u : Ultrafilter ℕ) (S : ℕ → Finset ℕ) (B : ℕ)
    (cap : ∀ i, (S i).card ≤ B) :
    ∃ R : Finset ℕ, R.card ≤ B ∧ ∀ r, r ∈ R ↔ ∀ᶠ i in u, r ∈ S i := by
  classical
  let A := {r : ℕ | ∀ᶠ i in u, r ∈ S i}
  have small (F : Finset ℕ) (hF : (↑F:Set ℕ) ⊆ A) : F.card ≤ B := by
    have all : ∀ᶠ i in u, F ⊆ S i := (Filter.eventually_all_finset F).mpr (fun r hr => hF hr)
    obtain ⟨i,hi⟩ := all.exists
    exact (card_le_card hi).trans (cap i)
  have finite : A.Finite := by
    by_contra infinite
    obtain ⟨F,hF,sz⟩ := Set.Infinite.exists_subset_card_eq (show A.Infinite from infinite) (B+1)
    have := small F hF
    omega
  exact ⟨finite.toFinset,small _ (by simp),fun _ => finite.mem_toFinset⟩

theorem unbounded_valuation (m : ℕ → ℕ) (R E : Finset ℕ)
    (smooth : ∀ i, i ∉ E → (m i).primeFactors ⊆ R)
    (unbounded : ∀ T : ℕ, ∃ i, T < m i) :
    ∃ r ∈ R, ∀ a N : ℕ, ∃ i ≥ N, a < (m i).factorization r := by
  classical
  by_contra! bounded
  have cap (r : ℕ) (hr : r ∈ R) : ∃ A, ∀ i, (m i).factorization r ≤ A := by
    obtain ⟨a,N,h⟩ := bounded r hr
    let b := (range N).sup (fun i => (m i).factorization r)
    refine ⟨max a b,fun i => ?_⟩
    by_cases hi : N ≤ i
    · exact (h i hi).trans (le_max_left ..)
    · exact (le_sup (f := fun i => (m i).factorization r) (mem_range.mpr (by omega))).trans (le_max_right ..)
  choose! A hA using cap
  let Z := ∏ r∈R,(r+1)^A r
  obtain ⟨i,hi⟩ := unbounded (max Z (E.sup m))
  have hE : i ∉ E := fun h => (not_lt_of_ge ((le_sup (f:=m) h).trans (le_max_right ..))) hi
  have pos : m i ≠ 0 := by omega
  have eq : m i = ∏ r∈R,r^(m i).factorization r := by
    calc m i = ∏ r∈(m i).primeFactors,r^(m i).factorization r := Nat.prod_primeFactors_pow_factorization pos
         _ = _ := prod_subset (smooth i hE) (fun r _ hr => by
              have hz : (m i).factorization r=0 := by
                by_contra neg
                exact hr ((Nat.support_factorization _) ▸ (Finsupp.mem_support_iff.mpr neg))
              simp [hz])
  have small : m i ≤ Z := by
    rw [eq]
    apply prod_le_prod'
    intro r hr
    exact (Nat.pow_le_pow_left (Nat.le_succ r) _).trans
      (Nat.pow_le_pow_right (by omega) (hA r hr i))
  exact (not_lt_of_ge (small.trans (le_max_left ..))) hi


theorem odd_multiplier_forces {r : ℕ} (pr : r.Prime) (odd : r ≠ 2)
    (f m : ℕ → ℕ) (edge : ∀ i, f (i+1)+1=m i*f i)
    (large : ∀ a N : ℕ, ∃ i ≥ N, a < (m i).factorization r) (a : ℕ) :
    ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ j ≤ k, f j ∈ n.primeFactors ∧ n.factorization (f j)=1) →
      a < n.factorization r := by
  obtain ⟨i,_,hi⟩ := large a 0
  refine ⟨i+1,fun n up pre => ?_⟩
  obtain ⟨pf,sim⟩ := pre (i+1) le_rfl
  have sh := dvd_prod_of_mem (fun p => 1+p^n.factorization p) pf
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul up,sim,pow_one,add_comm 1,edge i] at sh
  have d : r^(a+1) ∣ m i := by
    apply (pr.pow_dvd_iff_le_factorization _).mpr hi
    intro eq
    simp [eq] at hi
  have cop := pr.coprime_iff_not_dvd.mpr (fun h => odd ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp h))
  have dn : r^(a+1) ∣ n := (cop.pow_left _).dvd_of_dvd_mul_left ((d.mul_right (f i)).trans sh)
  exact (pr.pow_dvd_iff_le_factorization up.2.ne').mp dn


theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3.H2 := by
  classical
  intro finite exterior dyadic odd q B W f m inc prime edge unbounded
  let P := fun n : ℕ => n.primeFactors.filter (fun z => z≠2 ∧ n.factorization z=1)
  let U := fun k : ℕ => (range k).biUnion (fun i => (m i).primeFactors)
  have mon : Monotone U := by
    intro a b hab r hr
    obtain ⟨i,hi,hm⟩ := mem_biUnion.mp hr
    exact mem_biUnion.mpr ⟨i,range_mono hab hi,hm⟩
  dsimp only
  by_contra! contra
  have cap (k : ℕ) : (U k).card ≤ B+W ∧ ∀ i < k, f i ∉ U k := by
    obtain ⟨n,up,_,_,_,_,core,width,_,pre⟩ := contra k 0
    have res := finite n up f m inc edge k pre
    exact ⟨res.1.trans (by omega),res.2⟩
  obtain ⟨R,count,lim⟩ := core_limit (hyperfilter ℕ) U (B+W) (fun k => (cap k).1)
  have supp (i : ℕ) : (m i).primeFactors ⊆ R := by
    intro r hr
    apply (lim r).mpr
    have late : ∀ᶠ k in hyperfilter ℕ, i+1 ≤ k := Nat.hyperfilter_le_atTop (eventually_ge_atTop (i+1))
    filter_upwards [late] with k hk
    exact mem_biUnion.mpr ⟨i,mem_range.mpr hk,hr⟩
  have off (i : ℕ) : f i ∉ R := by
    intro mem
    have late : ∀ᶠ k in hyperfilter ℕ, i+1 ≤ k := Nat.hyperfilter_le_atTop (eventually_ge_atTop (i+1))
    obtain ⟨k,hk,hm⟩ := (late.and ((lim _).mp mem)).exists
    exact (cap k).2 i hk hm
  have outside (k A : ℕ) : ∃ J ≥ k, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      (∀ i ≤ J, f i ∈ P n) → A < (n.primeFactors \ (range (k+1)).image f).card := by
    obtain ⟨K,hK⟩ := exterior A f m inc prime edge unbounded
    let J := max k K
    refine ⟨J,le_max_left ..,?_⟩
    intro n up pre
    have wide := hK J (le_max_right ..) n up (fun i hi => by
      obtain ⟨pf,_,simple⟩ := mem_filter.mp (pre i hi)
      exact ⟨pf,simple⟩)
    exact wide.trans_le (card_le_card (Finset.sdiff_subset_sdiff_right n.primeFactors
      (image_subset_image (range_mono (Nat.succ_le_succ (le_max_left k K))))))
  by_cases bounded : ∃ M : ℕ, ∀ i, ordCompl[2] (m i) ≤ M
  · obtain ⟨k,A,h⟩ := dyadic q B W f m inc prime edge R count supp off unbounded bounded
    obtain ⟨J,hJ,out⟩ := outside k A
    obtain ⟨n,up,three,qq,ne,tab,core,width,two,pre⟩ := contra J A
    obtain ⟨i,hi,miss⟩ := h n up three qq ne tab core width two (out n up pre)
    exact miss (pre i (hi.trans hJ))
  · push Not at bounded
    let d := fun i : ℕ => ordCompl[2] (m i)
    have nz (i : ℕ) : m i ≠ 0 := by
      intro e
      have h := edge i
      simp [e] at h
    have ds (i : ℕ) : (d i).primeFactors ⊆ R.erase 2 := by
      intro r hr
      have pd := Nat.dvd_of_mem_primeFactors hr
      have nod := Nat.not_dvd_ordCompl Nat.prime_two (nz i)
      refine mem_erase.mpr ⟨by rintro rfl; exact nod pd,supp i ?_⟩
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,pd.trans (Nat.ordCompl_dvd _ _),nz i⟩
    obtain ⟨r,hr,large⟩ := unbounded_valuation d (R.erase 2) ∅ (fun i _ => ds i) bounded
    obtain ⟨nr,inR⟩ := mem_erase.mp hr
    have grow (a N : ℕ) : ∃ i ≥ N, a < (m i).factorization r := by
      obtain ⟨i,hi,hh⟩ := large a N
      simpa only [d,Nat.factorization_ordCompl,Finsupp.erase_ne nr] using (show ∃ i ≥ N, a < (d i).factorization r from ⟨i,hi,hh⟩)
    obtain ⟨i,_,positive⟩ := grow 0 0
    have rp := Nat.prime_of_mem_primeFactors (show r ∈ (m i).primeFactors from
      (Nat.support_factorization _) ▸ (Finsupp.mem_support_iff.mpr positive.ne'))
    obtain ⟨k,A,h⟩ := odd q B W f m inc prime edge R count supp off r inR rp nr grow
    obtain ⟨j,force⟩ := odd_multiplier_forces rp nr f m edge grow A
    obtain ⟨J,hJ,out⟩ := outside k A
    obtain ⟨n,up,three,qq,ne,tab,core,width,two,pre⟩ := contra (max J j) A
    have exp := force n up (fun t ht => by
      obtain ⟨h,_,e⟩ := mem_filter.mp (pre t (ht.trans (le_max_right ..)))
      exact ⟨h,e⟩)
    have ext := out n up (fun i hi => pre i (hi.trans (le_max_left ..)))
    obtain ⟨t,ht,miss⟩ := h n up three qq ne tab core width two exp ext
    exact miss (pre t ((ht.trans hJ).trans (le_max_left ..)))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R3_H3_R3_H2_R1
