import OMAReductions.R_oeis_a000041_R1

/-!
# Dyadic intervals of partition weights with no smaller partition-weight divisor

The finite witnesses in H1 can vary with their sum. A primitive weight in H2
can extend every one of those witnesses using only their upper weight bound.
Two such extensions per dyadic interval suffice to double the coverage.
-/

namespace OMA.R_oeis_a000041_R1_H2_R2

open Finset

/-- A finite starting interval, with all summands below the first dyadic band. -/
def H1 : Prop :=
  ∀ n : ℕ, 60 ≤ n → n ≤ 2 * 2^128 + 60 →
    ∃ s : Finset ℕ, (∀ v ∈ s, v < 2^128 ∧ ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2) ∧
      (∀ v ∈ s, ∀ w ∈ s, v ≠ w → ¬ v ∣ w) ∧ ∑ v ∈ s, v = n

/-- Pure divisibility and local density of weights, independent of subset sums. -/
def H2 : Prop :=
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  let primitive := fun v : ℕ => weight v ∧ ∀ u, weight u → u < v → ¬ u ∣ v
  ∀ e : ℕ, 128 ≤ e → ∃ x y : ℕ, 2^e ≤ x ∧ x < y ∧ y < 2^(e+1) ∧ primitive x ∧ primitive y

private theorem extend {weight : ℕ → Prop} {cap top v next : ℕ}
    (pos : ∀ u, weight u → 0 < u)
    (hold : ∀ n, 60 ≤ n → n ≤ top → ∃ s : Finset ℕ,
      (∀ u ∈ s, u < cap ∧ weight u) ∧ (∀ u ∈ s, ∀ w ∈ s, u ≠ w → ¬ u ∣ w) ∧ ∑ u ∈ s, u = n)
    (hc : cap ≤ v) (hn : v < next) (fit : v + 59 ≤ top)
    (hv : weight v) (hp : ∀ u, weight u → u < v → ¬ u ∣ v) :
    ∀ n, 60 ≤ n → n ≤ top + v → ∃ s : Finset ℕ,
      (∀ u ∈ s, u < next ∧ weight u) ∧ (∀ u ∈ s, ∀ w ∈ s, u ≠ w → ¬ u ∣ w) ∧ ∑ u ∈ s, u = n := by
  intro n hlo hhi
  by_cases old : n ≤ top
  · obtain ⟨s, hs, ha, hsum⟩ := hold n hlo old
    exact ⟨s, fun u hu => ⟨by have := (hs u hu).1; omega, (hs u hu).2⟩, ha, hsum⟩
  · obtain ⟨s, hs, ha, hsum⟩ := hold (n-v) (by omega) (by omega)
    have lt : ∀ u ∈ s, u < v := fun u hu => lt_of_lt_of_le (hs u hu).1 hc
    have fresh : v ∉ s := fun h => (lt_irrefl v) (lt v h)
    refine ⟨insert v s, ?_, ?_, ?_⟩
    · intro u hu
      rcases mem_insert.mp hu with rfl | hu
      · exact ⟨hn, hv⟩
      · exact ⟨(lt u hu).trans hn, (hs u hu).2⟩
    · intro u hu w hw hne
      rcases mem_insert.mp hu with huv | hus
      · subst u
        obtain hwv | hws := mem_insert.mp hw
        · exact (hne hwv.symm).elim
        · exact fun h => (Nat.not_le_of_gt (lt w hws)) (Nat.le_of_dvd (pos w (hs w hws).2) h)
      · obtain hwv | hws := mem_insert.mp hw
        · rw [hwv]
          exact hp u (hs u hus).2 (lt u hus)
        · exact ha u hus w hws hne
    · rw [sum_insert fresh, hsum]
      omega

theorem main : H1 → H2 → OMA.R_oeis_a000041_R1.H2 := by
  intro hbase hband
  let weight := fun v : ℕ => ∃ k : ℕ, 0 < k ∧ v = OMA.S_oeis_a000041.a k + 2
  have pos (v : ℕ) (hv : weight v) : 0 < v := by
    obtain ⟨k, _, rfl⟩ := hv
    omega
  let cover := fun (cap top : ℕ) => ∀ n, 60 ≤ n → n ≤ top → ∃ s : Finset ℕ,
    (∀ u ∈ s, u < cap ∧ weight u) ∧ (∀ u ∈ s, ∀ w ∈ s, u ≠ w → ¬ u ∣ w) ∧ ∑ u ∈ s, u = n
  have allBands (e : ℕ) (he : 128 ≤ e) : cover (2^e) (2 * 2^e + 60) := by
    induction e, he using Nat.le_induction with
    | base => exact hbase
    | succ e he ih =>
      obtain ⟨x, y, hx, hxy, hy, hpx, hpy⟩ := hband e he
      have hpow : 2^(e+1) = 2^e * (2:ℕ) := pow_succ _ _
      have first := extend pos ih hx hxy (by omega) hpx.1 hpx.2
      have second := extend pos first (le_refl y) hy (by omega) hpy.1 hpy.2
      intro n hl hu
      exact second n hl (by omega)
  intro n hn
  have hbig : n ≤ 2^n := Nat.le_of_lt (Nat.lt_two_pow_self)
  obtain ⟨s, hs, ha, hsum⟩ := allBands n (by omega) n (by omega) (by omega)
  let e := s.equivFin.symm
  refine ⟨s.card, fun i => (e i).val, fun i => (hs _ (e i).property).2, ?_, ?_⟩
  · intro i j hij
    exact ha _ (e i).property _ (e j).property (fun h => hij (e.injective (Subtype.ext h)))
  · calc
      ∑ i, (e i).val = ∑ j : s, j.val := Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = ∑ v ∈ s, v := Finset.sum_coe_sort s id
      _ = n := hsum

end OMA.R_oeis_a000041_R1_H2_R2
