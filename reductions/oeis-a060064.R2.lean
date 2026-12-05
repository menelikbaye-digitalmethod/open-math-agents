import OMAStatements.S_oeis_a060064
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Set.Finite.Range
import Mathlib.Order.Lattice.Nat

/-!
# Prime-gap records and the greedy composite blocks of A060064

Credit: @qxy2003. Robert Israel posed the original conjecture in OEIS A060064.
The shift-by-one minimality observation was recorded on the problem desk by
@huddster2000 (note 493832). Here it yields arbitrarily many prime predecessors.
At the first failure, the last two blocks occupy one prime gap. Every earlier
gap is strictly smaller: the greedy procedure would otherwise have placed two
blocks there and failed sooner.

H1 compares the greedy construction with any explicit ordered packing. H2 is
a statement solely about primes and finite intervals. It asks for enough
composite blocks before each record gap to prevent that gap from causing a
first failure. A proof for all record gaps is still missing.

Source: https://oeis.org/A060064
-/

namespace OMA.R_oeis_a060064_R2

open OMA.S_oeis_a060064

private theorem admissible_nonempty (bound len : ℕ) :
    {s : ℕ | bound < s ∧ ∀ i < len, ¬ (s + i).Prime}.Nonempty := by
  let m := bound + len + 3
  have hlarge := Nat.self_le_factorial m
  have hbound : bound < m.factorial + 2 := by dsimp [m] at *; omega
  refine ⟨m.factorial + 2, hbound, ?_⟩
  intro i hi
  have d : i + 2 ∣ m.factorial := Nat.dvd_factorial (by omega) (by dsimp [m]; omega)
  have d' : i + 2 ∣ m.factorial + 2 + i := by
    rw [show m.factorial + 2 + i = m.factorial + (i + 2) by omega]
    exact Nat.dvd_add d (Nat.dvd_refl _)
  apply Nat.not_prime_of_dvd_of_lt d' (by omega)
  have := Nat.factorial_pos m
  omega

private theorem step_spec (n : ℕ) :
    a (n + 1) + n < a (n + 2) ∧ ∀ i < n + 2, ¬ (a (n + 2) + i).Prime := by
  exact Nat.sInf_mem (admissible_nonempty (a (n+1) + n) (n+2))

private theorem block_nonprime (n i : ℕ) (hi : i < n + 1) :
    ¬ (a (n + 1) + i).Prime := by
  cases n with
  | zero =>
    have : i = 0 := by omega
    subst i
    change ¬ Nat.Prime 4
    decide
  | succ n => exact (step_spec n).2 i hi

private theorem adjacent_of_failure (n : ℕ) (failure : ¬ (a (n + 2) - 1).Prime) :
    a (n + 2) = a (n + 1) + (n + 1) := by
  obtain ⟨hgrowth, hblock⟩ := step_spec n
  by_contra hne
  have hb : a (n+1) + n < a (n+2) - 1 := by omega
  have hprev : a (n+2) - 1 ∈ {s : ℕ | a (n+1) + n < s ∧
      ∀ i < n+2, ¬ (s+i).Prime} := by
    refine ⟨hb, ?_⟩
    intro i hi
    cases i with
    | zero => simpa using failure
    | succ j =>
      rw [show a (n+2) - 1 + (j+1) = a (n+2) + j by omega]
      exact hblock j (by omega)
  have hle : a (n+2) ≤ a (n+2) - 1 := Nat.sInf_le hprev
  omega

private theorem index_le_start (n : ℕ) : n ≤ a (n+1) := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    change n+1 ≤ a (n+2)
    have h := (step_spec n).1
    omega

/-- Above every threshold there is an index whose selected block follows a prime. -/
theorem arbitrarily_large_prime_predecessor (N : ℕ) :
    ∃ n : ℕ, N < n ∧ (a n - 1).Prime := by
  by_contra! h
  obtain ⟨p, hstart, hp⟩ := Nat.exists_infinite_primes (a (N+1))
  have hle (k : ℕ) : a (N+k+1) ≤ p := by
    induction k with
    | zero => simpa using hstart
    | succ k ih =>
      let n := N+k
      have h0 : a (n+1) ≤ p := ih
      have h1 : a (n+1) + (n+1) ≤ p := by
        by_contra! h1
        have hx := block_nonprime n (p - a (n+1)) (by omega)
        exact hx (by rwa [Nat.add_sub_of_le h0])
      have hf := adjacent_of_failure n (h (n+2) (by dsimp [n]; omega))
      change a (n+2) ≤ p
      omega
  have hhigh := hle (p+1)
  have hg := index_le_start (N+(p+1))
  omega

/-- Infinitely many positive indices start a block immediately after a prime. -/
theorem infinite_prime_predecessors :
    {n : ℕ | 1 ≤ n ∧ (a n - 1).Prime}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨n, hN, hprime⟩ := arbitrarily_large_prime_predecessor N
  exact ⟨n, ⟨by omega, hprime⟩, hN⟩



/-- A long earlier prime gap forces two consecutive selected blocks inside it. -/
theorem earlier_gap_forces_failure {n u v : ℕ} (hn : 0 < n)
    (hu : u.Prime) (hfree : ∀ z : ℕ, u < z → z < v → ¬ z.Prime)
    (hgap : u + 2 * n + 2 ≤ v) (hbefore : v < a n) :
    ∃ j : ℕ, 0 < j ∧ j < n ∧ a j = u + 1 ∧
      a (j+1) = a j + j ∧ ¬ (a (j+1) - 1).Prime := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    have hu3 : 3 ≤ u := by
      have hu2 := hu.two_le
      by_contra! h
      exact hfree 3 (by omega) (by omega) (by decide)
    have hex : ∃ i : ℕ, u < a (i+1) := ⟨n, by omega⟩
    let j := Nat.find hex
    have hjlo : u < a (j+1) := Nat.find_spec hex
    have hjle : j ≤ n := Nat.find_min' hex (show u < a (n+1) by omega)
    have hjmin (i : ℕ) (hi : i < j) : a (i+1) ≤ u :=
      Nat.le_of_not_gt (Nat.find_min hex hi)
    have hstart : a (j+1) = u+1 := by
      cases hj : j with
      | zero =>
        rw [hj] at hjlo
        change u < 4 at hjlo
        change 4 = u+1
        omega
      | succ d =>
        have hprev : a (d+1) ≤ u := hjmin d (by omega)
        have hend : a (d+1)+d < u := by
          by_contra! h
          have hb := block_nonprime d (u-a (d+1)) (by omega)
          exact hb (by simpa only [Nat.add_sub_of_le hprev] using hu)
        have hcan : u+1 ∈ {s : ℕ | a (d+1)+d < s ∧
            ∀ i < d+2, ¬(s+i).Prime} := by
          refine ⟨by omega, ?_⟩
          intro i hi
          exact hfree _ (by omega) (by omega)
        have hupper : a (d+2) ≤ u+1 := Nat.sInf_le hcan
        rw [hj] at hjlo
        change u < a (d+2) at hjlo
        change a (d+2) = u+1
        exact Nat.le_antisymm hupper (by omega)
    have hjlt : j < n := by
      by_contra! h
      have he : j = n := by omega
      rw [he] at hstart
      omega
    have hcan : a (j+1)+(j+1) ∈ {s : ℕ | a (j+1)+j < s ∧
        ∀ i < j+2, ¬(s+i).Prime} := by
      refine ⟨by omega, ?_⟩
      intro i hi
      exact hfree _ (by omega) (by omega)
    have hupper : a (j+2) ≤ a (j+1)+(j+1) := Nat.sInf_le hcan
    have hlower := (step_spec j).1
    have hadj : a (j+2) = a (j+1)+(j+1) := by omega
    have hnew : ¬ (a (j+2) - 1).Prime := by
      rw [hadj, hstart]
      exact hfree _ (by omega) (by omega)
    exact ⟨j+1, by omega, by omega, hstart, hadj, hnew⟩

/-- The first failure starts in a strictly record prime gap. Every earlier
consecutive prime gap has length strictly less than the explicit threshold. -/
theorem first_failure_strict_record {n : ℕ} (hn : 0 < n)
    (hprior : ∀ j : ℕ, 0 < j → j ≤ n → (a j-1).Prime)
    (hfail : ¬ (a (n+1)-1).Prime) :
    ∃ p q : ℕ, p = a n-1 ∧ p.Prime ∧ q.Prime ∧ p < q ∧
      (∀ z : ℕ, p < z → z < q → ¬ z.Prime) ∧ p+2*n+2 ≤ q ∧
      ∀ u v : ℕ, u.Prime → v.Prime → u < v → v ≤ p →
        (∀ z : ℕ, u < z → z < v → ¬ z.Prime) → v-u < 2*n+2 := by
  classical
  cases n with
  | zero => omega
  | succ n =>
    let p := a (n+1)-1
    have hp : p.Prime := hprior (n+1) (by omega) le_rfl
    have hs : 0 < a (n+1) := by
      cases n with
      | zero => decide
      | succ d => exact Nat.zero_lt_of_lt (step_spec d).1
    have hps : p+1 = a (n+1) := by dsimp [p]; omega
    have hadj := adjacent_of_failure n hfail
    have hex := Nat.exists_infinite_primes (p+1)
    let q := Nat.find hex
    have hq : p+1 ≤ q ∧ q.Prime := Nat.find_spec hex
    have hfree (z : ℕ) (hlo : p < z) (hhi : z < q) : ¬ z.Prime := by
      intro hz
      have hi : q ≤ z := Nat.find_min' hex ⟨by omega, hz⟩
      omega
    have hbound : p+2*(n+1)+2 ≤ q := by
      by_contra! h
      by_cases hc : q < a (n+2)
      · have h0 : a (n+1) ≤ q := by omega
        have hb := block_nonprime n (q-a (n+1)) (by omega)
        exact hb (by simpa only [Nat.add_sub_of_le h0] using hq.2)
      · have h0 : a (n+2) ≤ q := by omega
        have hb := (step_spec n).2 (q-a (n+2)) (by omega)
        exact hb (by simpa only [Nat.add_sub_of_le h0] using hq.2)
    refine ⟨p,q,rfl,hp,hq.2,by omega,hfree,hbound,?_⟩
    intro u v hu _hv huv hv hgap
    by_contra! h
    obtain ⟨j,hj,hjn,_hstart,_hadj,hfailure⟩ :=
      earlier_gap_forces_failure (n := n+1) (u := u) (v := v)
        (by omega) hu hgap (by omega) (by omega)
    exact hfailure (hprior (j+1) (by omega) (by omega))

/-- The greedily selected start is no later than the start in any legal packing. -/
def H1 : Prop :=
  ∀ (b : ℕ → ℕ) (n : ℕ), 0 < n → 4 ≤ b 1 →
    (∀ i, 0 < i → i < n → b i + i ≤ b (i+1)) →
    (∀ i, 0 < i → i ≤ n → ∀ j < i, ¬ (b i + j).Prime) →
    a n ≤ b n

/-- Before each strict record prime gap of size at least 2n+2, the prefix
admits disjoint nonprime blocks of lengths 1 through n in order. -/
def H2 : Prop :=
  ∀ (n p q : ℕ), 0 < n → p.Prime → q.Prime → p < q →
    (∀ z, p < z → z < q → ¬ z.Prime) →
    (∀ u v : ℕ, u.Prime → v.Prime → u < v → v ≤ p →
      (∀ z, u < z → z < v → ¬ z.Prime) → v-u < q-p) →
    2*n + 2 ≤ q-p →
    ∃ b : ℕ → ℕ, 4 ≤ b 1 ∧
      (∀ i, 0 < i → i < n → b i + i ≤ b (i+1)) ∧
      (∀ i, 0 < i → i ≤ n → ∀ j < i, ¬ (b i + j).Prime) ∧
      b n + n ≤ p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a060064.main := by
  intro hgreedy hrecords k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases k with
    | zero => omega
    | succ n =>
      by_cases hn : n = 0
      · subst n
        change Nat.Prime 3
        decide
      · by_contra hbad
        have hnpos : 0 < n := by omega
        have hprior : ∀ j : ℕ, 0 < j → j ≤ n → (a j - 1).Prime := by
          intro j hj hjn
          exact ih j (by omega) (by omega)
        obtain ⟨p, q, hp0, hp, hq, hpq, hfree, hlarge, hprev⟩ :=
          first_failure_strict_record hnpos hprior hbad
        have hrecord : ∀ u v : ℕ, u.Prime → v.Prime → u < v → v ≤ p →
            (∀ z, u < z → z < v → ¬ z.Prime) → v-u < q-p := by
          intro u v hu hv huv hvp hgap
          have := hprev u v hu hv huv hvp hgap
          omega
        obtain ⟨b, hb, horder, hcomposite, hend⟩ :=
          hrecords n p q hnpos hp hq hpq hfree hrecord (by omega)
        have hstart := hgreedy b n hnpos hb horder hcomposite
        omega

end OMA.R_oeis_a060064_R2
