import OMAStatements.S_mo_448684
import Mathlib

namespace OMA.H448684

theorem gap (C : ℕ) : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ 3 ≤ p ∧ p + C < q ∧
    ∀ r : ℕ, r.Prime → p < r → q ≤ r := by
  have hM : 2 ≤ (C + 2).factorial := by
    calc 2 = Nat.factorial 2 := rfl
      _ ≤ (C + 2).factorial := Nat.factorial_le (by omega)
  have hex : ∃ q, (C + 2).factorial + 2 ≤ q ∧ q.Prime :=
    Nat.exists_infinite_primes ((C + 2).factorial + 2)
  have hq := Nat.find_spec hex
  have h3 : 3 ≤ (C + 2).factorial + 1 := by omega
  have hp : (Nat.findGreatest (fun k => k.Prime) ((C + 2).factorial + 1)).Prime :=
    Nat.findGreatest_spec (P := fun k => k.Prime) h3 Nat.prime_three
  have hple : Nat.findGreatest (fun k => k.Prime) ((C + 2).factorial + 1) ≤ (C + 2).factorial + 1 :=
    Nat.findGreatest_le _
  have hp3 : 3 ≤ Nat.findGreatest (fun k => k.Prime) ((C + 2).factorial + 1) :=
    Nat.le_findGreatest (P := fun k => k.Prime) h3 Nat.prime_three
  refine ⟨Nat.findGreatest (fun k => k.Prime) ((C + 2).factorial + 1), Nat.find hex, hp, hq.2,
    hp3, ?_, ?_⟩
  · by_contra hcon
    have hk2 : 2 ≤ Nat.find hex - (C + 2).factorial := by omega
    have hkle : Nat.find hex - (C + 2).factorial ≤ C + 2 := by omega
    have hdvd1 : (Nat.find hex - (C + 2).factorial) ∣ (C + 2).factorial :=
      Nat.dvd_factorial (by omega) hkle
    have hdvd : (Nat.find hex - (C + 2).factorial) ∣ Nat.find hex := by
      have h2 : Nat.find hex = (C + 2).factorial + (Nat.find hex - (C + 2).factorial) := by omega
      rw [h2]
      exact Dvd.dvd.add (by rwa [← h2]) (by rw [← h2])
    rcases (Nat.dvd_prime hq.2).1 hdvd with h | h <;> omega
  · intro r hr hlt
    by_contra hcon
    have hrlt : r < Nat.find hex := by omega
    by_cases hle : r ≤ (C + 2).factorial + 1
    · have := Nat.le_findGreatest (P := fun k => k.Prime) hle hr
      omega
    · exact Nat.find_min hex hrlt ⟨by omega, hr⟩

end OMA.H448684

theorem OMA.solution : type_of% @OMA.S_mo_448684.main := by
  intro C
  obtain ⟨p, q, hp, hq, hp3, hgap, hbetween⟩ := OMA.H448684.gap C
  have hpo : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with h | h <;> omega
  have hqo : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h | h <;> omega
  refine ⟨(p + q) / 2, ⟨p, q, hp, hq, by omega⟩, ?_⟩
  intro a b ha hb hab
  have hsum : a + b = p + q := by omega
  rw [lt_abs]
  by_cases hap : a ≤ p
  · right
    omega
  · have h1 : q ≤ a := hbetween a ha (by omega)
    left
    omega
