import OMAReductions.R_oeis_a329565_R1
import Mathlib

/-! Dirichlet's theorem gives an increasing sequence whose prime sums occur
exactly between consecutive terms. -/

namespace A329565

/-- Choose a reduced residue class that agrees with each positive offset up to
`k` modulo some prime divisor of the modulus. -/
private theorem exists_residue (k : ℕ) :
    ∃ m r : ℕ, 0 < m ∧ r.Coprime m ∧
      ∀ d : ℕ, 0 < d → d ≤ k → ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ r ≡ d [MOD q] := by
  induction k with
  | zero =>
    exact ⟨1, 1, by decide, by decide, fun d hd hdk => by omega⟩
  | succ k ih =>
    obtain ⟨m, r, hm, hr, hres⟩ := ih
    obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max m (k + 1) + 1)
    have hmq : m < q := by omega
    have hkq : k + 1 < q := by omega
    have hcop : ∀ t : ℕ, 0 < t → t < q → t.Coprime q := by
      intro t ht htq
      exact (hprime.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd ht h).not_gt htq).symm
    let z := Nat.chineseRemainder (hcop m hm hmq) r (k + 1)
    have hz₁ : z.val ≡ r [MOD m] := z.property.1
    have hz₂ : z.val ≡ k + 1 [MOD q] := z.property.2
    have hzm : z.val.Coprime m := hz₁.gcd_eq.trans hr
    have hzq : z.val.Coprime q := hz₂.gcd_eq.trans (hcop (k + 1) (by omega) hkq)
    refine ⟨m * q, z.val, Nat.mul_pos hm hprime.pos, hzm.mul_right hzq, ?_⟩
    intro d hd hdk
    rcases eq_or_lt_of_le hdk with rfl | hdk
    · exact ⟨q, hprime, dvd_mul_left q m, hz₂⟩
    · obtain ⟨p, hp, hpm, hpmod⟩ := hres d hd (Nat.lt_succ_iff.mp hdk)
      exact ⟨p, hp, hpm.trans (dvd_mul_right m q), (hz₁.of_dvd hpm).trans hpmod⟩

/-- Given the latest term `b`, choose a larger term whose sum with `b` is prime
and whose sums with all smaller naturals are composite. -/
private theorem exists_next (b : ℕ) :
    ∃ c : ℕ, b < c ∧ (b + c).Prime ∧ ∀ x < b, ¬ (x + c).Prime := by
  obtain ⟨m, r, hm, hr, hres⟩ := exists_residue b
  obtain ⟨p, hp, hprime, hpmod⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (m + b + b) hm.ne' hr
  refine ⟨p - b, by omega, ?_, ?_⟩
  · rwa [show b + (p - b) = p by omega]
  · intro x hx hsum
    obtain ⟨q, hq, hqm, hqmod⟩ := hres (b - x) (by omega) (by omega)
    have hdiv : q ∣ p - (b - x) := (hqmod.symm.trans (hpmod.of_dvd hqm).symm).dvd'
    have hdiv' : q ∣ x + (p - b) := by
      rwa [show x + (p - b) = p - (b - x) by omega]
    have hlt : q < x + (p - b) := (Nat.le_of_dvd hm hqm).trans_lt (by omega)
    exact hlt.ne (Nat.dvd_prime_two_le hsum hq.two_le |>.mp hdiv')

private noncomputable def seq : ℕ → ℕ
  | 0 => 0
  | n + 1 => (exists_next (seq n)).choose

private theorem seq_step (n : ℕ) :
    seq n < seq (n + 1) ∧ (seq n + seq (n + 1)).Prime ∧
      ∀ x < seq n, ¬ (x + seq (n + 1)).Prime :=
  (exists_next (seq n)).choose_spec

private theorem seq_strictMono : StrictMono seq :=
  strictMono_nat_of_lt_succ fun n => (seq_step n).1

private theorem seq_prime_iff {i j : ℕ} (hij : i < j) :
    (seq i + seq j).Prime ↔ i + 1 = j := by
  cases j with
  | zero => omega
  | succ j =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hij
    · exact ⟨fun _ => rfl, fun _ => (seq_step i).2.1⟩
    · exact ⟨fun h => ((seq_step j).2.2 _ (seq_strictMono hij) h).elim, by omega⟩

end A329565

theorem OMA.solution : OMA.R_oeis_a329565_R1.H1 := by
  refine ⟨A329565.seq, A329565.seq_strictMono.injective, ?_⟩
  intro n
  calc
    _ = ((Finset.univ : Finset (Fin 6 × Fin 6)).filter
          (fun q => (q.1 : ℕ) + 1 = (q.2 : ℕ))).card := by
      congr 1
      apply Finset.filter_congr
      intro q _
      change (q.1 : ℕ) < (q.2 : ℕ) ∧
        (A329565.seq (n + (q.1 : ℕ)) + A329565.seq (n + (q.2 : ℕ))).Prime ↔ _
      constructor
      · rintro ⟨hlt, hp⟩
        have he := (A329565.seq_prime_iff (by omega)).mp hp
        omega
      · intro he
        have hlt : (q.1 : ℕ) < (q.2 : ℕ) := by omega
        exact ⟨hlt, (A329565.seq_prime_iff (by omega)).mpr (by omega)⟩
    _ = 5 := by decide
