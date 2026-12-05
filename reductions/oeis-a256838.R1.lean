import OMAStatements.S_oeis_a256838

namespace OMA.R_oeis_a256838_R1
open ArithmeticFunction

/-- A lower bound for the count surviving the small-prime sieve on an
unbounded sequence of intervals. -/
def H1 : Prop := ∀ b : ℕ, ∃ t > b,
  let Q := (Finset.range (2*t^2+1)).filter (fun q => q.Prime ∧ q%4 ≠ 3)
  let S := (Finset.Ico (t^3) (2*t^3)).filter
    (fun n => n.Coprime 100 ∧ ∀ q ∈ Q, ¬ q ∣ n^2+10000)
  t^2 ≤ S.card

/-- A one-sided Liouville bound on the same primitive quadratic values. -/
def H2 : Prop := ∃ T : ℕ, ∀ t ≥ T,
  let Q := (Finset.range (2*t^2+1)).filter (fun q => q.Prime ∧ q%4 ≠ 3)
  let S := (Finset.Ico (t^3) (2*t^3)).filter
    (fun n => n.Coprime 100 ∧ ∀ q ∈ Q, ¬ q ∣ n^2+10000)
  (∑ n ∈ S, liouville (n^2+10000)) < (t : ℤ)^2

lemma power_le_product (z : ℕ) (L : List ℕ) (h : ∀ q ∈ L, z ≤ q) :
    z^L.length ≤ L.prod := by
  induction L with
  | nil => simp
  | cons q L ih =>
    simpa only [List.length_cons,List.prod_cons,pow_succ'] using
      Nat.mul_le_mul (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))

/-- Every prime factor exceeds the cutoff. Three such factors, counted with
multiplicity, already exceed the largest possible quadratic value. -/
lemma rough_factors {n t : ℕ} (ht : 10 ≤ t) (upper : n < 2*t^3) (cop : n.Coprime 100)
    (sieved : ∀ q ∈ (Finset.range (2*t^2+1)).filter (fun q => q.Prime ∧ q%4 ≠ 3),
      ¬ q ∣ n^2+10000) : cardFactors (n^2+10000) ≤ 2 := by
  let F := n^2+10000
  let z := 2*t^2
  have F0 : F ≠ 0 := by dsimp [F]; omega
  have square : IsSquare (-1 : ZMod F) :=
    ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime (x:=n) (y:=100) (by rfl) cop
  have rough (q : ℕ) (hq : q ∈ F.primeFactorsList) : z ≤ q := by
    have mem := Nat.mem_primeFactors_iff_mem_primeFactorsList.mpr hq
    have residue := Nat.mod_four_ne_three_of_mem_primeFactors_of_isSquare_neg_one mem square
    by_contra! small
    exact sieved q (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [z] at small; omega),
      Nat.prime_of_mem_primeFactorsList hq,residue⟩) (Nat.dvd_of_mem_primeFactorsList hq)
  have size := power_le_product z F.primeFactorsList rough
  rw [Nat.prod_primeFactorsList F0] at size
  change F.primeFactorsList.length ≤ 2
  by_contra! three
  have zpos : 0 < z := Nat.mul_pos (by decide) (Nat.pow_pos (show 0 < t by omega))
  have contradiction : z^3 ≤ F := (Nat.pow_le_pow_right zpos three).trans size
  have lower := Nat.pow_le_pow_left ht 6
  have bound := Nat.pow_le_pow_left upper.le 2
  dsimp [z,F] at contradiction
  nlinarith

/-- On a sufficiently large sifted interval the Liouville sum equals the
population minus twice its number of prime values. -/
lemma parity_count (S : Finset ℕ) (rough : ∀ n ∈ S, cardFactors (n^2+10000) ≤ 2) :
    (∑ n ∈ S, liouville (n^2+10000)) =
      (S.card : ℤ) - 2*((S.filter (fun n => (n^2+10000).Prime)).card : ℤ) := by
  have each (n : ℕ) (hn : n ∈ S) :
      liouville (n^2+10000) = 1 - 2*(if (n^2+10000).Prime then (1:ℤ) else 0) := by
    have pos := cardFactors_pos_iff_one_lt.mpr (show 1 < n^2+10000 by omega)
    rw [liouville_apply (by omega)]
    by_cases prime : (n^2+10000).Prime
    · simp [prime,cardFactors_eq_one_iff_prime.mpr prime]
    · have two : cardFactors (n^2+10000)=2 := by
        have := rough n hn
        have := mt cardFactors_eq_one_iff_prime.mp prime
        omega
      simp [prime,two]
  rw [Finset.sum_congr rfl each,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_boole]
  simp

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a256838.main := by
  intro mass parity
  obtain ⟨T,hT⟩ := parity
  apply Set.infinite_of_forall_exists_gt
  intro b
  obtain ⟨t,ht,count⟩ := mass (max T (b+10))
  let Q := (Finset.range (2*t^2+1)).filter (fun q => q.Prime ∧ q%4 ≠ 3)
  let S := (Finset.Ico (t^3) (2*t^3)).filter
    (fun n => n.Coprime 100 ∧ ∀ q ∈ Q, ¬ q ∣ n^2+10000)
  change t^2 ≤ S.card at count
  have signed : (∑ n ∈ S, liouville (n^2+10000)) < (t:ℤ)^2 := hT t (by omega)
  rw [parity_count S (by
    intro n hn
    obtain ⟨inside,cop,sieved⟩ := Finset.mem_filter.mp hn
    exact rough_factors (by omega) (Finset.mem_Ico.mp inside).2 cop sieved)] at signed
  have count' : (t:ℤ)^2 ≤ S.card := by exact_mod_cast count
  have positive : 0 < (S.filter (fun n => (n^2+10000).Prime)).card := by omega
  obtain ⟨n,hn⟩ := Finset.card_pos.mp positive
  obtain ⟨mem,prime⟩ := Finset.mem_filter.mp hn
  have lo := (Finset.mem_Ico.mp (Finset.mem_filter.mp mem).1).1
  have t1 : 1 ≤ t := by omega
  have t3 : t^1 ≤ t^3 := Nat.pow_le_pow_right (by omega) (by decide)
  simp only [pow_one] at t3
  have bn : b < n := by omega
  exact ⟨n^2+10000,⟨prime,n,rfl⟩,by nlinarith [Nat.le_mul_self n]⟩

end OMA.R_oeis_a256838_R1
