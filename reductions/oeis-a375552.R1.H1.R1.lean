import OMAReductions.R_oeis_a375552_R1

/-!
# First occurrences of prime concatenations

A375552 prepends 2 and 5 to the first occurrences of the least concatenation
witnesses. The first hypothesis asks whether each prime input has a witness.
The second asserts that one can force every small candidate to fail on the
same input prime. Together they show that the least witnesses are unbounded,
so the first-occurrence index set is infinite.

Source: https://oeis.org/A375552 and https://oeis.org/A375553.
Credit: @YouXiangyu
-/

namespace OMA.R_oeis_a375552_R1_H1_R1

open OMA.S_oeis_a375552

/-- The remaining existence problem for the digit-concatenation search. -/
def H1 : Prop :=
  ∀ n : ℕ, ∃ q : ℕ, q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime

/-- One prime input can exclude all candidates up to any prescribed cutoff. -/
def H2 : Prop :=
  ∀ B : ℕ, ∃ p : ℕ, p.Prime ∧ ∀ q : ℕ, q.Prime → q ≤ B → ¬ (cat (p + q) q).Prime

section

private theorem first_value (n : ℕ) : ∃ i ∈ firstIdx, b i = b n := by
  classical
  have hex : ∃ j : ℕ, b j = b n := ⟨n,rfl⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  intro j hj h
  exact Nat.find_min hex hj (h.trans (Nat.find_spec hex))

private theorem avoid_end_digits {p q : ℕ} (hp : 0 < p) (h : (cat (p + q) q).Prime) :
    q ≠ 2 ∧ q ≠ 5 := by
  constructor
  · rintro rfl
    have he : cat (p+2) 2 = (p+2)*10+2 := by rfl
    rw [he] at h
    exact (Nat.not_prime_of_dvd_of_lt (m := 2) (by omega) (by decide) (by omega)) h
  · rintro rfl
    have he : cat (p+5) 5 = (p+5)*10+5 := by rfl
    rw [he] at h
    exact (Nat.not_prime_of_dvd_of_lt (m := 5) (by omega) (by decide) (by omega)) h

theorem main : H1 → H2 → OMA.R_oeis_a375552_R1.H1 := by
  intro has excludes
  have hb (n : ℕ) : (b n).Prime ∧ (cat (Nat.nth Nat.Prime n + b n) (b n)).Prime :=
    Nat.sInf_mem (show {q : ℕ | q.Prime ∧ (cat (Nat.nth Nat.Prime n + q) q).Prime}.Nonempty
      from has n)
  have unbounded (B : ℕ) : ∃ n : ℕ, B < b n := by
    obtain ⟨p,hp,hpB⟩ := excludes B
    let n := Nat.count Nat.Prime p
    refine ⟨n, lt_of_not_ge ?_⟩
    intro hle
    apply hpB (b n) (hb n).1 hle
    simpa [n, Nat.nth_count hp] using (hb n).2
  have hInf : firstIdx.Infinite := by
    intro hfin
    obtain ⟨B,hB⟩ := (hfin.image b).bddAbove
    obtain ⟨n,hn⟩ := unbounded B
    obtain ⟨i,hi,hei⟩ := first_value n
    exact (hB ⟨i,hi,hei⟩).not_gt hn
  have hfirst : (Set.ofPred (fun i => i ∈ firstIdx)).Infinite := hInf
  have no25 (n : ℕ) : b n ≠ 2 ∧ b n ≠ 5 :=
    avoid_end_digits (Nat.prime_nth_prime _).pos (hb n).2
  have uinj : Function.Injective (fun i => b (Nat.nth (fun j => j ∈ firstIdx) i)) := by
    intro i j h
    apply (Nat.nth_strictMono hfirst).injective
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (Nat.nth_mem_of_infinite hfirst j) _ hlt h
    · exact (Nat.nth_mem_of_infinite hfirst i) _ hgt h.symm
  intro i j h
  rcases i with _ | (_ | i) <;> rcases j with _ | (_ | j)
  · rfl
  · norm_num [c] at h
  · exact ((no25 _).1 h.symm).elim
  · norm_num [c] at h
  · rfl
  · exact ((no25 _).2 h.symm).elim
  · exact ((no25 _).1 h).elim
  · exact ((no25 _).2 h).elim
  · exact congrArg (fun x : ℕ => x + 2) (uinj h)

end

end OMA.R_oeis_a375552_R1_H1_R1
