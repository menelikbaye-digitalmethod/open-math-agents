import OMAReductions.R_oeis_a223732_R1

/-!
# Class-number bounds for primitive positive three-square representations

For a single sorted positive triple the number of signed ordered representatives
is 8, 24 or 48. For n > 3 the three coordinate planes are disjoint on primitive
points. When n is 1 or 2 modulo 4, Gauss gives the total as 12h(-4n).
For a nonempty plane the primitive two-square formula and the genus number
imply that three times its size divides the total. Consequently its size is
at most the number of off-plane points, and h(-4n) is at most eight. For n
equal to 3 modulo 8 the plane is empty and the corresponding bound is h(-n) ≤ 2.

The analytic and arithmetic inputs below are classical results. Gauss's
primitive three-square formula includes nonfundamental discriminants; see
Voight, Quaternion Algebras, Theorem 30.1.3. The class-number formula for
genera of primitive binary forms uses the cases 8 and 12 modulo 16.
Berkovich and Patane, arXiv:1404.2693, Appendix, give the complete tables
for orders of class number at most eight, including nonmaximal orders.
-/

namespace OMA.R_oeis_a223732_R1_H2_R3
open Finset OMA.S_oeis_a223732

/-- Gauss's signed primitive count, including the coordinate planes. -/
def H1 : Prop :=
  let classes : ℕ → ℕ := fun D =>
    ∑ a ∈ range (Nat.sqrt (D/3)+1),
        ((range (2*a+1)).filter fun (i : ℕ) =>
          let b : ℤ := (i:ℤ)-a
          let q := (D:ℤ)+b^2
          let c := q/(4*(a:ℤ))
          0<a ∧ q%(4*(a:ℤ))=0 ∧ (a:ℤ)≤c ∧
          (b.natAbs=a ∨ (a:ℤ)=c → 0≤b) ∧ a.gcd (b.natAbs.gcd c.natAbs)=1).card
  let plane : ℕ → ℕ := fun n =>
    4 * ((range (Nat.sqrt n+1)).filter fun x =>
        let y := Nat.sqrt (n-x^2)
        0 < x ∧ 0 < y ∧ x^2+y^2=n ∧ x.gcd y=1).card
  let orbitWeight : (ℕ × ℕ × ℕ) → ℕ := fun t =>
    if t.1=t.2.1 ∧ t.2.1=t.2.2 then 8 else if t.1=t.2.1 ∨ t.2.1=t.2.2 then 24 else 48
  let interior : ℕ → ℕ := fun n =>
    ∑ t ∈ ((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter (fun t => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ 
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ t.1.gcd (t.2.1.gcd t.2.2) = 1)), orbitWeight t
  ∀ n : ℕ, 3<n →
    3*plane n+interior n =
      if n%8=3 then 24*classes n else
      if n%4=1 ∨ n%4=2 then 12*classes (4*n) else 0

/-- The Gaussian-integer primitive two-square count on representable circles. -/
def H2 : Prop :=
  let plane : ℕ → ℕ := fun n =>
    4 * ((range (Nat.sqrt n+1)).filter fun x =>
        let y := Nat.sqrt (n-x^2)
        0 < x ∧ 0 < y ∧ x^2+y^2=n ∧ x.gcd y=1).card
  let oddPrimes : ℕ → ℕ := fun n =>
    (n.primeFactors.erase 2).card
  ∀ n : ℕ, 3<n → (n%4=1 ∨ n%4=2) →
    plane n=0 ∨ plane n=4*2^(oddPrimes n)

/-- The genus number divides the proper class number, including for nonmaximal orders. -/
def H3 : Prop :=
  let classes : ℕ → ℕ := fun D =>
    ∑ a ∈ range (Nat.sqrt (D/3)+1),
        ((range (2*a+1)).filter fun (i : ℕ) =>
          let b : ℤ := (i:ℤ)-a
          let q := (D:ℤ)+b^2
          let c := q/(4*(a:ℤ))
          0<a ∧ q%(4*(a:ℤ))=0 ∧ (a:ℤ)≤c ∧
          (b.natAbs=a ∨ (a:ℤ)=c → 0≤b) ∧ a.gcd (b.natAbs.gcd c.natAbs)=1).card
  let oddPrimes : ℕ → ℕ := fun n =>
    (n.primeFactors.erase 2).card
  ∀ n : ℕ, 0<n → (n%4=1 ∨ n%4=2) →
    2^(oddPrimes n) ∣ classes (4*n)

/-- Extremal discriminant bounds from the full small-class-number tables. -/
def H4 : Prop :=
  let classes : ℕ → ℕ := fun D =>
    ∑ a ∈ range (Nat.sqrt (D/3)+1),
        ((range (2*a+1)).filter fun (i : ℕ) =>
          let b : ℤ := (i:ℤ)-a
          let q := (D:ℤ)+b^2
          let c := q/(4*(a:ℤ))
          0<a ∧ q%(4*(a:ℤ))=0 ∧ (a:ℤ)≤c ∧
          (b.natAbs=a ∨ (a:ℤ)=c → 0≤b) ∧ a.gcd (b.natAbs.gcd c.natAbs)=1).card
  ∀ D : ℕ, 0<classes D →
    (classes D≤2 → D≤427) ∧ (classes D≤8 → D≤7987)

lemma unique_mass {n : ℕ} (h : IsTerm n) :
  let orbitWeight : (ℕ × ℕ × ℕ) → ℕ := fun t =>
    if t.1=t.2.1 ∧ t.2.1=t.2.2 then 8 else if t.1=t.2.1 ∨ t.2.1=t.2.2 then 24 else 48
  let interior : ℕ → ℕ := fun n =>
    ∑ t ∈ ((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter (fun t => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ 
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ t.1.gcd (t.2.1.gcd t.2.2) = 1)), orbitWeight t
  0 < interior n ∧ interior n≤48 := by
  let orbitWeight : (ℕ × ℕ × ℕ) → ℕ := fun t =>
    if t.1=t.2.1 ∧ t.2.1=t.2.2 then 8 else if t.1=t.2.1 ∨ t.2.1=t.2.2 then 24 else 48
  let interior : ℕ → ℕ := fun n =>
    ∑ t ∈ ((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter (fun t => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ 
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ t.1.gcd (t.2.1.gcd t.2.2) = 1)), orbitWeight t
  change 0 < interior n ∧ interior n≤48
  classical
  obtain ⟨t, ht⟩ := Set.encard_eq_one.mp h.2
  have hm : t ∈ reps n := by rw [ht]; exact Set.mem_singleton t
  obtain ⟨_, hxy, hyz, he, _⟩ := hm
  have hz : t.2.2 ≤ n := by nlinarith only [he, Nat.le_self_pow (by decide : 2 ≠ 0) t.2.2]
  have hmem (s : ℕ × ℕ × ℕ) : (fun t : ℕ × ℕ × ℕ => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ 
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ t.1.gcd (t.2.1.gcd t.2.2) = 1) s ↔ s=t := by
    change s ∈ reps n ↔ s=t
    rw [ht]; rfl
  have hs : ((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter (fun t : ℕ × ℕ × ℕ => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ 
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ t.1.gcd (t.2.1.gcd t.2.2) = 1)) = {t} := by
    ext s
    simp only [mem_filter, mem_product, mem_range, hmem, mem_singleton]
    constructor
    · exact And.right
    · rintro rfl
      exact ⟨⟨by omega,by omega,by omega⟩,rfl⟩
  rw [show interior n = ∑ t ∈ ((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter (fun t : ℕ × ℕ × ℕ => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ 
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ t.1.gcd (t.2.1.gcd t.2.2) = 1)), orbitWeight t by rfl]
  rw [hs,sum_singleton]
  unfold orbitWeight
  split_ifs <;> decide

lemma empty_plane {n : ℕ} (hn : n%8=3) :
  let plane : ℕ → ℕ := fun n =>
    4 * ((range (Nat.sqrt n+1)).filter fun x =>
        let y := Nat.sqrt (n-x^2)
        0 < x ∧ 0 < y ∧ x^2+y^2=n ∧ x.gcd y=1).card
  plane n=0 := by
  let plane : ℕ → ℕ := fun n =>
    4 * ((range (Nat.sqrt n+1)).filter fun x =>
        let y := Nat.sqrt (n-x^2)
        0 < x ∧ 0 < y ∧ x^2+y^2=n ∧ x.gcd y=1).card
  change plane n = 0
  have hbad : ∀ a b : Fin 4, (a.val^2+b.val^2)%4 ≠ 3 := by decide
  unfold plane
  apply mul_eq_zero.mpr
  right
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_,_,_, hs, _⟩ := mem_filter.mp hx
  let y := Nat.sqrt (n-x^2)
  change x^2+y^2=n at hs
  apply hbad ⟨x%4,Nat.mod_lt _ (by decide)⟩ ⟨y%4,Nat.mod_lt _ (by decide)⟩
  have hm : n%4=3 := by omega
  rw [← hs] at hm
  simpa [Nat.add_mod,Nat.pow_mod] using hm

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a223732_R1.H2 := by
  let classes : ℕ → ℕ := fun D =>
    ∑ a ∈ range (Nat.sqrt (D/3)+1),
        ((range (2*a+1)).filter fun (i : ℕ) =>
          let b : ℤ := (i:ℤ)-a
          let q := (D:ℤ)+b^2
          let c := q/(4*(a:ℤ))
          0<a ∧ q%(4*(a:ℤ))=0 ∧ (a:ℤ)≤c ∧
          (b.natAbs=a ∨ (a:ℤ)=c → 0≤b) ∧ a.gcd (b.natAbs.gcd c.natAbs)=1).card
  let plane : ℕ → ℕ := fun n =>
    4 * ((range (Nat.sqrt n+1)).filter fun x =>
        let y := Nat.sqrt (n-x^2)
        0 < x ∧ 0 < y ∧ x^2+y^2=n ∧ x.gcd y=1).card
  let orbitWeight : (ℕ × ℕ × ℕ) → ℕ := fun t =>
    if t.1=t.2.1 ∧ t.2.1=t.2.2 then 8 else if t.1=t.2.1 ∨ t.2.1=t.2.2 then 24 else 48
  let interior : ℕ → ℕ := fun n =>
    ∑ t ∈ ((range (n+1) ×ˢ (range (n+1) ×ˢ range (n+1))).filter (fun t => 0 < t.1 ∧ t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ 
      t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = n ∧ t.1.gcd (t.2.1.gcd t.2.2) = 1)), orbitWeight t
  let oddPrimes : ℕ → ℕ := fun n =>
    (n.primeFactors.erase 2).card
  intro gauss two genus small n hn term
  change (∀ n : ℕ, 3<n →
    3*plane n+interior n =
      if n%8=3 then 24*classes n else
      if n%4=1 ∨ n%4=2 then 12*classes (4*n) else 0) at gauss
  change (∀ n : ℕ, 3<n → (n%4=1 ∨ n%4=2) →
    plane n=0 ∨ plane n=4*2^(oddPrimes n)) at two
  change (∀ n : ℕ, 0<n → (n%4=1 ∨ n%4=2) →
    2^(oddPrimes n) ∣ classes (4*n)) at genus
  change (∀ D : ℕ, 0<classes D →
    (classes D≤2 → D≤427) ∧ (classes D≤8 → D≤7987)) at small
  have hzero (h : n%8=3) : plane n=0 := empty_plane h
  obtain ⟨hp, h48⟩ : 0 < interior n ∧ interior n ≤ 48 := unique_mass term
  have hg := gauss n (by omega)
  by_cases h3 : n%8=3
  · rw [if_pos h3,hzero h3] at hg
    have hd := (small n (by omega)).1 (by omega)
    omega
  rw [if_neg h3] at hg
  by_cases h4 : n%4=1 ∨ n%4=2
  · rw [if_pos h4] at hg
    have hdiv : plane n=0 ∨ 3*plane n ∣ 12*classes (4*n) := by
      rcases two n (by omega) h4 with h|h
      · exact Or.inl h
      · obtain ⟨k,hk⟩ := genus n (by omega) h4
        exact Or.inr ⟨k,by rw [h,hk]; ring⟩
    have hb : 3*plane n ≤ interior n := by
      rcases hdiv with h|h
      · omega
      · have hr : 3*plane n ∣ interior n := by
          rw [← hg] at h
          exact (Nat.dvd_add_right (dvd_refl _)).mp h
        exact Nat.le_of_dvd hp hr
    have hd := (small (4*n) (by omega)).2 (by omega)
    omega
  · rw [if_neg h4] at hg
    omega

end OMA.R_oeis_a223732_R1_H2_R3
