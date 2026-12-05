import OMAStatements.S_oeis_a152522

namespace OMA.R_oeis_a152522_R1

open OMA.S_oeis_a152522

/-- Binary Goldbach, including the even input four. -/
private def binaryGoldbach : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

private theorem nth_prime_strict : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOf_prime

private theorem nth_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOf_prime i

private theorem candidate_nonempty (k : ℕ) : {m : ℕ | CutoffCandidate k m}.Nonempty := by
  let T := (Nat.nth Nat.Prime k).factorial
  refine ⟨4*T, ⟨⟨2*T, by ring⟩, ?_⟩⟩
  intro i hi
  let p := Nat.nth Nat.Prime i
  have hp : p.Prime := nth_prime i
  have hd : p ∣ T := Nat.dvd_factorial hp.pos (nth_prime_strict hi).le
  have hT : 0 < T := Nat.factorial_pos _
  have hpT : p ≤ T := Nat.le_of_dvd hT hd
  have hpDiv : p ∣ 4*T-p := Nat.dvd_sub (dvd_mul_of_dvd_right hd 4) (dvd_refl p)
  refine ⟨by omega, fun h => ?_⟩
  have h' := (Nat.dvd_prime h).mp hpDiv
  have hpos := hp.two_le
  omega

private theorem least_candidate (k : ℕ) : ∃ m : ℕ, IsLeast {x | CutoffCandidate k x} m := by
  classical
  have ex : ∃ m, CutoffCandidate k m := candidate_nonempty k
  exact ⟨Nat.find ex, Nat.find_spec ex, fun _ h => Nat.find_min' ex h⟩

private theorem index_of_prime_lt {p k : ℕ} (hp : p.Prime) (h : p < Nat.nth Nat.Prime k) :
    ∃ i < k, Nat.nth Nat.Prime i = p := by
  obtain ⟨i, hi⟩ := Nat.subset_range_nth (p := Nat.Prime) hp
  have hip : Nat.nth Nat.Prime i < Nat.nth Nat.Prime k := hi.symm ▸ h
  exact ⟨i, nth_prime_strict.lt_iff_lt.mp hip, hi⟩

private theorem cutoff_bound_of_goldbach (hG : binaryGoldbach) (k : ℕ) (hk : 0 < k)
    {m : ℕ} (hm : CutoffCandidate k m) : Nat.nth Nat.Prime k + 3 ≤ m := by
  have hfour : 4 ≤ m := by
    have htwo := (hm.2 0 hk).1
    rw [Nat.nth_prime_zero_eq_two] at htwo
    omega
  obtain ⟨p, q, hp, hq, hpq⟩ := hG m hfour hm.1
  have excludes (a b : ℕ) (ha : a.Prime) (hb : b.Prime) (hab : a + b = m) :
      Nat.nth Nat.Prime k ≤ a := by
    by_contra! h
    obtain ⟨i, hi, hia⟩ := index_of_prime_lt ha h
    exact (hm.2 i hi).2 (by rw [hia, ← hab, Nat.add_sub_cancel_left]; exact hb)
  have hpl := excludes p q hp hq hpq
  have hql := excludes q p hq hp (by omega)
  have hpk := nth_prime_strict hk
  rw [Nat.nth_prime_zero_eq_two] at hpk
  omega

/-- The cutoff lower bound in the merged statement is equivalent to binary Goldbach.
This is the zero-based, truncated-subtraction formulation of Phong and Dongdong's result. -/
theorem cutoff_iff_goldbach :
    (∀ k : ℕ, 0 < k → ∃ m : ℕ,
      IsLeast {x | CutoffCandidate k x} m ∧ Nat.nth Nat.Prime k + 3 ≤ m) ↔ binaryGoldbach := by
  constructor
  · intro h n hn hEven
    classical
    by_contra hcounter
    have hex : ∃ k, n - 1 ≤ Nat.nth Nat.Prime k := by
      refine ⟨n, (Nat.sub_le _ _).trans (Nat.le_nth ?_)⟩
      exact fun hfinite => (Nat.infinite_setOf_prime hfinite).elim
    let k := Nat.find hex
    have hstop : n - 1 ≤ Nat.nth Nat.Prime k := Nat.find_spec hex
    have hk : 0 < k := by
      by_contra! h
      have he : k = 0 := by omega
      rw [he, Nat.nth_prime_zero_eq_two] at hstop
      omega
    have hnc : CutoffCandidate k n := by
      refine ⟨hEven, fun i hi => ?_⟩
      have hib : Nat.nth Nat.Prime i < n - 1 := lt_of_not_ge (Nat.find_min hex hi)
      refine ⟨by omega, fun hp => ?_⟩
      exact hcounter ⟨Nat.nth Nat.Prime i, n - Nat.nth Nat.Prime i, nth_prime i, hp, by omega⟩
    obtain ⟨m, hm, hlarge⟩ := h k hk
    have hmn := hm.2 hnc
    omega
  · intro hG k hk
    obtain ⟨m, hm⟩ := least_candidate k
    exact ⟨m, hm, cutoff_bound_of_goldbach hG k hk hm.1⟩

def H1 : Prop := binaryGoldbach

/-- The Granville, te Riele and van de Lune bound in existence form. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n ≥ N, Even n →
    ∃ p ∈ GoldbachSummands n,
      (p : ℝ) ≤ C * (Real.log (n : ℝ)) ^ 2 * Real.log (Real.log (n : ℝ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a152522.main := by
  intro h₁ h₂
  refine ⟨cutoff_iff_goldbach.mpr h₁, ?_⟩
  obtain ⟨C, hC, N, h⟩ := h₂
  refine ⟨C, hC, N, fun n hn he => ?_⟩
  obtain ⟨p, hp, hbound⟩ := h n hn he
  classical
  have ex : ∃ q, q ∈ GoldbachSummands n := ⟨p, hp⟩
  have hmin : Nat.find ex ≤ p := Nat.find_min' ex hp
  exact ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ hq => Nat.find_min' ex hq⟩,
    (show (Nat.find ex : ℝ) ≤ p by exact_mod_cast hmin).trans hbound⟩

end OMA.R_oeis_a152522_R1
