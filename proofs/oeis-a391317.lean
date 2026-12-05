import OMAStatements.S_oeis_a391317
import Mathlib

/-!
# Abundance of the least proper-divisor witness

For every target N ≥ 43 the largest multiple of 6 below N already has a
subset of its proper divisors summing to N. The least witness must therefore
be abundant. To apply this to every index, use the classical Benkoski–Erdős
large-prime multiple construction to exhibit infinitely many weird numbers.
-/

namespace WeirdDivisorWitness
open OMA.S_oeis_a391317

def checked (n : ℕ) : Prop :=
  n < ∑ d ∈ n.properDivisors, d ∧ ∀ s ∈ n.properDivisors.powerset, ∑ d ∈ s, d ≠ n
instance (n : ℕ) : Decidable (checked n) := by unfold checked; infer_instance
lemma checked_iff (n : ℕ) : checked n ↔ Weird n := by
  simp [checked,Weird,Abundant,Finset.mem_powerset]
set_option maxRecDepth 10000 in
lemma weird70 : Weird 70 := (checked_iff _).mp (by decide)
set_option maxRecDepth 10000 in
lemma lower {n : ℕ} (h : Weird n) : 43 ≤ n := by
  have test : ∀ i : Fin 43, ¬ checked i.val := by decide
  by_contra! hh
  exact test ⟨n,hh⟩ ((checked_iff _).mpr h)

lemma lift_weird {p : ℕ} (hp : Nat.Prime p) (hbig : 144 < p) : Weird (70*p) := by
  classical
  have hp0 := hp.pos
  have h70 := weird70
  have hmul (d : ℕ) (hd : d ∈ Nat.properDivisors 70) : d*p ∈ (70*p).properDivisors := by
    rcases Nat.mem_properDivisors.mp hd with ⟨h,k⟩
    exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right h p, Nat.mul_lt_mul_of_pos_right k hp0⟩
  have inj : Function.Injective (fun d : ℕ => d*p) := fun _ _ h => Nat.eq_of_mul_eq_mul_right hp0 h
  constructor
  · let ds := (Nat.properDivisors 70).image (fun d => d*p)
    have hsub : ds ⊆ (70*p).properDivisors := by
      intro x hx
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hx
      exact hmul _ hd
    have hsum : ∑ x ∈ ds, x = (∑ d ∈ Nat.properDivisors 70, d)*p := by
      unfold ds
      rw [Finset.sum_image (fun _ _ _ _ h => inj h),Finset.sum_mul]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right h70.1 hp0)
      (hsum ▸ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)))
  · rintro ⟨s,hs,he⟩
    let low := s.filter (fun d => ¬p ∣ d)
    let high := s.filter (fun d => p ∣ d)
    have hsplit : (∑ d ∈ high,d) + (∑ d ∈ low,d) = 70*p := by
      rw [←he]; exact Finset.sum_filter_add_sum_filter_not s (fun d => p ∣ d) id
    have hsubl : low ⊆ (70:ℕ).divisors := by
      intro d hd
      obtain ⟨hm,hnd⟩ := Finset.mem_filter.mp hd
      have hdiv := (Nat.mem_properDivisors.mp (hs hm)).1
      exact Nat.mem_divisors.mpr ⟨((hp.coprime_iff_not_dvd.mpr hnd).symm.dvd_of_dvd_mul_right hdiv),by decide⟩
    have lbound : ∑ d ∈ low,d ≤ 144 := by
      have ht : ∑ d ∈ (70:ℕ).divisors,d = 144 := by decide
      rw [←ht]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsubl (fun _ _ _ => Nat.zero_le _)
    have hdhi : p ∣ ∑ d ∈ high,d := Finset.dvd_sum fun d hd => (Finset.mem_filter.mp hd).2
    have hdlo : p ∣ ∑ d ∈ low,d := (Nat.dvd_add_right hdhi).mp (hsplit ▸ dvd_mul_left p 70)
    have zero : ∑ d ∈ low,d = 0 := by
      by_contra hn
      have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdlo
      omega
    have alldiv (d : ℕ) (hd : d ∈ s) : p ∣ d := by
      by_contra hn
      have hm : d ∈ low := Finset.mem_filter.mpr ⟨hd,hn⟩
      have hz := Finset.single_le_sum (s := low) (f := id) (fun i _ => Nat.zero_le i) hm
      have hpos := Nat.pos_of_mem_properDivisors (hs hd)
      change d ≤ ∑ i ∈ low,i at hz
      omega
    let small := s.image (fun d => d/p)
    have hrecover (d : ℕ) (hd : d ∈ s) : d/p*p = d := Nat.div_mul_cancel (alldiv d hd)
    have sub : small ⊆ Nat.properDivisors 70 := by
      intro u hu
      obtain ⟨d,hd,rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨h1,h2⟩ := Nat.mem_properDivisors.mp (hs hd)
      rw [← hrecover d hd] at h1 h2
      exact Nat.mem_properDivisors.mpr ⟨Nat.dvd_of_mul_dvd_mul_right hp0 h1,(Nat.mul_lt_mul_right hp0).mp h2⟩
    have hinj : Set.InjOn (fun d : ℕ => d/p) (s : Set ℕ) := by
      intro x hx y hy h
      change x/p = y/p at h
      rw [←hrecover x hx,←hrecover y hy,h]
    apply h70.2
    refine ⟨small,sub,inj ?_⟩
    change (∑ d ∈ small,d)*p = 70*p
    unfold small
    rw [Finset.sum_mul,Finset.sum_image (fun x hx y hy h => hinj hx hy h)]
    exact (Finset.sum_congr rfl (fun d hd => hrecover d hd)).trans he

lemma infinitely_many : (Set.ofPred Weird).Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨p,hbp,hp⟩ := Nat.exists_infinite_primes (b+145)
  exact ⟨70*p,lift_weird hp (by omega),by omega⟩
end WeirdDivisorWitness

namespace WeirdDivisorWitness
open OMA.S_oeis_a391317
lemma smaller_witness (N : ℕ) (hN : 43 ≤ N) :
    ∃ M : ℕ, 0 < M ∧ M < N ∧ ∃ s ⊆ M.properDivisors, ∑ d ∈ s,d = N := by
  classical
  let t := (N-1)/6
  have ht : 7 ≤ t := by dsimp [t]; omega
  have gap : N-6*t < 7 := by dsimp [t]; omega
  have tab : ∀ r : Fin 7, ∃ s ∈ ({1,2,3,6} : Finset ℕ).powerset, ∑ d ∈ s,d = r.val := by decide
  obtain ⟨s,hs,hsum⟩ := tab ⟨N-6*t,gap⟩
  have hsmall := Finset.mem_powerset.mp hs
  let big : Finset ℕ := {t,2*t,3*t}
  have hthree : ∑ d ∈ big,d = 6*t := by
    unfold big
    rw [Finset.sum_insert,Finset.sum_insert,Finset.sum_singleton] <;> (try simp) <;> omega
  have dis : Disjoint big s := by
    rw [Finset.disjoint_left]
    intro x hx hxs
    have h1 := hsmall hxs
    simp only [Finset.mem_insert,Finset.mem_singleton] at h1
    simp only [big,Finset.mem_insert,Finset.mem_singleton] at hx
    omega
  refine ⟨6*t,by omega,by dsimp [t]; omega,big ∪ s,?_,?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · simp only [big,Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact Nat.mem_properDivisors.mpr ⟨dvd_mul_left _ _,by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right (by decide : 2 ∣ 6) t,by omega⟩
      · exact Nat.mem_properDivisors.mpr ⟨Nat.mul_dvd_mul_right (by decide : 3 ∣ 6) t,by omega⟩
    · have h1 := hsmall hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at h1
      have hd : x ∣ 6 := by rcases h1 with rfl|rfl|rfl|rfl <;> decide
      exact Nat.mem_properDivisors.mpr ⟨dvd_mul_of_dvd_left hd _,by omega⟩
  · rw [Finset.sum_union dis,hthree,hsum]
    dsimp [t]; omega

end WeirdDivisorWitness

open WeirdDivisorWitness OMA.S_oeis_a391317 in
theorem OMA.solution : type_of% @OMA.S_oeis_a391317.main := by
  intro n _
  have hw : Weird (weird n) := Nat.nth_mem_of_infinite infinitely_many _
  obtain ⟨M,hM,hlt,s,hsub,hsum⟩ := smaller_witness _ (lower hw)
  let S := {m : ℕ | 0 < m ∧ ∃ t ⊆ m.properDivisors, ∑ d ∈ t,d = weird n}
  have hm : M ∈ S := ⟨hM,s,hsub,hsum⟩
  have ha : a n ∈ S := Nat.sInf_mem ⟨M,hm⟩
  have hle : a n ≤ M := Nat.sInf_le hm
  obtain ⟨_,t,ht,htsum⟩ := ha
  have hbound : weird n ≤ ∑ d ∈ (a n).properDivisors,d :=
    htsum ▸ Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => Nat.zero_le _)
  exact (hle.trans_lt hlt).trans_le hbound
