import OMAReductions.R_Erdos711_erdos_711_parts_i_R1

-- Credit: @wesleyfei1

/-! Distinct pairs in a Hall neighborhood can share only a bounded number
of large prime divisors, since those primes also divide the difference.
The resulting incidence count proves the small-family Hall inequalities. -/

namespace PrimeHall
open Finset

/-- Ordered-pair incidences give Hall's inequality for a sufficiently small family. -/
theorem small_hall {ι α : Type*} [DecidableEq α] (T : Finset ι) (A : ι → Finset α)
    (c M : ℕ) (hM : 0 < M)
    (hc : ∀ i ∈ T, c ≤ (A i).card)
    (hov : ∀ x : α × α, x ∈ (T.biUnion A).offDiag →
      (T.filter (fun i => x ∈ (A i).offDiag)).card ≤ M)
    (hsize : M * T.card ≤ c * (c-1)) :
    T.card ≤ (T.biUnion A).card := by
  classical
  let U := T.biUnion A
  have hsub (i : ι) (hi : i ∈ T) : (A i).offDiag ⊆ U.offDiag :=
    Finset.offDiag_mono (Finset.subset_biUnion_of_mem A hi)
  have hl (i : ι) (hi : i ∈ T) : c*(c-1) ≤ (A i).offDiag.card := by
    rw [Finset.offDiag_card, ← Nat.mul_sub_one]
    exact Nat.mul_le_mul (hc i hi) (Nat.sub_le_sub_right (hc i hi) 1)
  have hcount :
      T.card * (c*(c-1)) ≤ U.offDiag.card * M := calc
    _ = ∑ i ∈ T, c*(c-1) := by simp
    _ ≤ ∑ i ∈ T, (A i).offDiag.card := Finset.sum_le_sum hl
    _ = ∑ i ∈ T, ∑ x ∈ U.offDiag, if x ∈ (A i).offDiag then 1 else 0 := by
      exact Finset.sum_congr rfl (fun i hi => Finset.card_eq_sum_ite (hsub i hi))
    _ = ∑ x ∈ U.offDiag, ∑ i ∈ T, if x ∈ (A i).offDiag then 1 else 0 :=
      Finset.sum_comm
    _ ≤ ∑ x ∈ U.offDiag, M := by
      apply Finset.sum_le_sum
      intro x hx
      simpa [Finset.sum_boole] using hov x hx
    _ = _ := by simp
  by_contra! h
  change U.card < T.card at h
  have hsq : U.offDiag.card < T.card*T.card :=
    (by simp : U.offDiag.card ≤ U.card*U.card).trans_lt (Nat.mul_self_lt_mul_self h)
  have hs := Nat.mul_lt_mul_of_pos_right hsq hM
  have hm := Nat.mul_le_mul_left T.card hsize
  rw [show T.card*T.card*M = T.card*(M*T.card) by ring] at hs
  exact (not_lt_of_ge hcount) (hs.trans_le hm)

/-- A bound on the number of families containing each point gives Hall's inequality. -/
theorem hall_of_point_capacity {ι α : Type*} [DecidableEq α] (T : Finset ι) (A : ι → Finset α)
    (c : ℕ) (hc : 0 < c) (hsupply : ∀ i ∈ T, c ≤ (A i).card)
    (hdegree : ∀ x ∈ T.biUnion A, (T.filter (fun i => x ∈ A i)).card ≤ c) :
    T.card ≤ (T.biUnion A).card := by
  classical
  let U := T.biUnion A
  have hc' : T.card*c ≤ U.card*c := calc
    _ = ∑ i ∈ T, c := by simp
    _ ≤ ∑ i ∈ T, (A i).card := Finset.sum_le_sum hsupply
    _ = ∑ i ∈ T, ∑ x ∈ U, if x ∈ A i then 1 else 0 := by
      exact Finset.sum_congr rfl
        (fun i hi => Finset.card_eq_sum_ite (Finset.subset_biUnion_of_mem A hi))
    _ = ∑ x ∈ U, ∑ i ∈ T, if x ∈ A i then 1 else 0 := Finset.sum_comm
    _ ≤ ∑ x ∈ U, c := by
      apply Finset.sum_le_sum
      intro x hx
      simpa [Finset.sum_boole] using hdegree x hx
    _ = _ := by simp
  exact Nat.le_of_mul_le_mul_right hc' hc

/-- Distinct primes above the cutoff dividing one integer have bounded cardinality. -/
theorem large_prime_divisor_count {ι : Type*} (S : Finset ι) (p : ι → ℕ)
    (hp_inj : Function.Injective p) (y d L : ℕ) (hy : 0 < y)
    (hd0 : 0 < d) (hd : d ≤ L)
    (hdata : ∀ i ∈ S, (p i).Prime ∧ y < p i ∧ p i ∣ d) :
    S.card ≤ Nat.log (y+1) L := by
  classical
  let D := S.image p
  have hprime (q : ℕ) (hq : q ∈ D) : q.Prime ∧ y+1 ≤ q ∧ q ∣ d := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact hdata i hi
  have hprod : (∏ q ∈ D, q) ∣ d :=
    Finset.prod_primes_dvd _ (fun q hq => Nat.prime_iff.mp (hprime q hq).1) (fun q hq => (hprime q hq).2.2)
  have hpow := (Finset.pow_card_le_prod D id (y+1) (fun q hq => (hprime q hq).2.1)).trans
    ((Nat.le_of_dvd hd0 hprod).trans hd)
  by_contra! h
  rw [← Finset.card_image_of_injective S hp_inj] at h
  have hlt := Nat.lt_pow_succ_log_self (show 1<y+1 by omega) L
  exact (not_le_of_gt hlt) ((Nat.pow_le_pow_right (by omega : 0<y+1) h).trans hpow)

/-- In a window, two distinct integers can share only a logarithmically bounded number
of prime divisors greater than the given cutoff. -/
theorem shared_prime_count {ι : Type*} (T : Finset ι) (p : ι → ℕ)
    (hp_inj : Function.Injective p) (A : ι → Finset ℕ)
    (y m L : ℕ) (hy : 0 < y)
    (hp : ∀ i ∈ T, (p i).Prime ∧ y < p i)
    (hmem : ∀ i ∈ T, ∀ x ∈ A i, m < x ∧ x ≤ m+L ∧ p i ∣ x)
    {x : ℕ × ℕ} (hx : x ∈ (T.biUnion A).offDiag) :
    (T.filter (fun i => x ∈ (A i).offDiag)).card ≤ Nat.log (y+1) L := by
  classical
  let S := T.filter (fun i => x ∈ (A i).offDiag)
  let d := x.1.dist x.2
  obtain ⟨h1,h2,hne⟩ := Finset.mem_offDiag.mp hx
  have hd0 : 0 < d := by unfold d Nat.dist; omega
  have hxy (z : ℕ) (hz : z ∈ T.biUnion A) : m < z ∧ z ≤ m+L := by
    obtain ⟨i,hi,hzi⟩ := Finset.mem_biUnion.mp hz
    exact ⟨(hmem i hi z hzi).1,(hmem i hi z hzi).2.1⟩
  have hd : d ≤ L := by
    have ha := hxy x.1 h1
    have hb := hxy x.2 h2
    unfold d Nat.dist
    omega
  apply large_prime_divisor_count S p hp_inj y d L hy hd0 hd
  intro i hi
  obtain ⟨ht,ha⟩ := Finset.mem_filter.mp hi
  obtain ⟨hf,hs,_⟩ := Finset.mem_offDiag.mp ha
  have ha := (hmem i ht x.1 hf).2.2
  have hb := (hmem i ht x.2 hs).2.2
  refine ⟨(hp i ht).1,(hp i ht).2,?_⟩
  unfold d Nat.dist
  exact dvd_add (Nat.dvd_sub ha hb) (Nat.dvd_sub hb ha)

end PrimeHall

namespace OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1

open Filter Finset

/-- Uniform supply of rough multiples for each individual prime. -/
def H1 : Prop := by
  classical
  exact ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    let y := ⌊(n : ℝ) ^ (η / 4)⌋₊
    let B := ⌈(n : ℝ) ^ η⌉₊
    let c := ⌊(n : ℝ) ^ η / (1 + Real.log n)^2⌋₊
    0 < y ∧ 0 < c ∧ ∀ X : ℕ, X ≤ n → ∀ m a : ℕ, a ≤ X → y < a → a.Prime →
      c ≤ ((Finset.Ioc m (m + B * X)).filter
        (fun v => a ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p)).card

/-- The remaining Hall inequalities at large starts and for large families. -/
def H2 : Prop := by
  classical
  exact ∀ η : ℝ, 0 < η → ∀ᶠ n : ℕ in atTop,
    let y := ⌊(n : ℝ) ^ (η / 4)⌋₊
    let B := ⌈(n : ℝ) ^ η⌉₊
    let c := ⌊(n : ℝ) ^ η / (1 + Real.log n)^2⌋₊
    ∀ X : ℕ, X ≤ n → ∀ m : ℕ,
      c < Nat.log (y+1) (m+B*X) → ∀ T : Finset {a : ℕ // a ≤ X ∧ y < a ∧ a.Prime},
        c * (c-1) < (Nat.log (y+1) (B*X)+1) * T.card →
        T.card ≤ (T.biUnion (fun a =>
          (Finset.Ioc m (m + B * X)).filter
            (fun v => a.val ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p))).card

theorem main : H1 → H2 → OMA.R_Erdos711_erdos_711_parts_i_R1.H1 := by
  classical
  intro supply large η hη
  filter_upwards [supply η hη, large η hη] with n hs hl
  dsimp only at hs hl ⊢
  intro X hX m
  let y := ⌊(n : ℝ) ^ (η / 4)⌋₊
  let B := ⌈(n : ℝ) ^ η⌉₊
  let c := ⌊(n : ℝ) ^ η / (1 + Real.log n)^2⌋₊
  let ι := {a : ℕ // a ≤ X ∧ y < a ∧ a.Prime}
  let toFin (a : ι) : Fin (X+1) := ⟨a.val, Nat.lt_succ_of_le a.property.1⟩
  have hi : Function.Injective toFin := fun _ _ h => Subtype.ext (congrArg Fin.val h)
  letI : Finite ι := Finite.of_injective toFin hi
  let A (a : ι) : Finset ℕ := (Finset.Ioc m (m+B*X)).filter
    (fun v => a.val ∣ v ∧ ∀ p : ℕ, p.Prime → p ∣ v → y < p)
  have hmem (a : ι) (v : ℕ) (hv : v ∈ A a) :
      m < v ∧ v ≤ m+B*X ∧ a.val ∣ v ∧ (∀ p : ℕ, p.Prime → p ∣ v → y < p) := by
    obtain ⟨hi, hd, hr⟩ := Finset.mem_filter.mp hv
    exact ⟨(Finset.mem_Ioc.mp hi).1,(Finset.mem_Ioc.mp hi).2,hd,hr⟩
  have hsupply (a : ι) : c ≤ (A a).card :=
    hs.2.2 X hX m a.val a.property.1 a.property.2.1 a.property.2.2
  have hHall (T : Finset ι) : T.card ≤ (T.biUnion A).card := by
    by_cases hstart : Nat.log (y+1) (m+B*X) ≤ c
    · apply PrimeHall.hall_of_point_capacity T A c hs.2.1 (fun a _ => hsupply a)
      intro x hx
      obtain ⟨a, _, ha⟩ := Finset.mem_biUnion.mp hx
      have h := hmem a x ha
      exact (PrimeHall.large_prime_divisor_count (T.filter (fun a => x ∈ A a)) Subtype.val
        Subtype.val_injective y x (m+B*X) hs.1 (Nat.zero_le m |>.trans_lt h.1) h.2.1
        (fun b hb => ⟨b.property.2.2, b.property.2.1, (hmem b x (Finset.mem_filter.mp hb).2).2.2.1⟩)).trans hstart
    let M := Nat.log (y+1) (B*X)+1
    by_cases hsmall : M * T.card ≤ c*(c-1)
    · refine PrimeHall.small_hall T A c M (Nat.succ_pos _) ?_ ?_ hsmall
      · intro a _
        exact hsupply a
      · intro x hx
        have h :=
          PrimeHall.shared_prime_count T Subtype.val Subtype.val_injective A y m (B*X)
            hs.1 (fun a _ => ⟨a.property.2.2,a.property.2.1⟩)
            (fun a _ v hv => ⟨(hmem a v hv).1,(hmem a v hv).2.1,(hmem a v hv).2.2.1⟩) hx
        exact h.trans (Nat.le_succ _)
    · exact hl X hX m (lt_of_not_ge hstart) T (lt_of_not_ge hsmall)
  obtain ⟨f,hfi,hf⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' A).mp hHall
  exact ⟨f,hfi,fun a => hmem a (f a) (hf a)⟩

end OMA.R_Erdos711_erdos_711_parts_i_R1_H1_R1
