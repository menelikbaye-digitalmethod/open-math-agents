import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H3.R1.H2.R1.H3.R1.H1.R1.H2.R1.H2.R1.H2
-- Credit: @KagariLinghuasdo

/-!
For a fixed q the dyadic sources form a divisibility chain. If admissible
heights are unbounded, every finite sample of endpoints in the entire tower
occurs together at a single admissible height, even if the physical integers
realizing the heights vary. Thus the cardinal bound is equivalent to separate
bounds on the two exponents of a single endpoint in this infinite tower.
A source prime is 1 or 3 modulo 8, so its dyadic exponent is at most two.
Bounded-height towers require no hypothesis.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1

private def source (q j : ℕ) := 2 ^ (q ^ (j + 1)) + 1

private def feasible (n q j : ℕ) : Prop :=
  let a := padicValNat 2 n
  let e := n.factorization 5
  Erdos1052.IsUnitaryPerfect n ∧ (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) ∧
  Odd a ∧ (∀ d, d ∣ a → d % 6 = 1) ∧ a % 14 ≠ 7 ∧
  1024 ∣ e ∧ e % 4096 ≠ 2048 ∧ e % 16384 ≠ 8192 ∧ e % 65536 ≠ 32768 ∧
  q.Prime ∧ 1200 < q ∧ 1 ≤ j ∧ q ^ (j + 1) ∣ a ∧ ¬ (source q j / (2 ^ (q ^ j) + 1)).Prime

private def cofinal (q : ℕ) := ∀ J : ℕ, ∃ j ≥ J, ∃ n, feasible n q j

private def reaches (q j t : ℕ) : Prop :=
  ∃ r ∈ (source q j).primeFactors, Relation.ReflTransGen
    (fun p c : ℕ => c.Prime ∧ c ≠ 2 ∧ c ≠ 5 ∧ c ∣ p + 1) r t

private def endpoint (t u v : ℕ) : Prop :=
  t.Prime ∧ 0 < u ∧ 0 < v ∧ u.Coprime v ∧ Odd (u + v) ∧ t + 1 = 2 ^ u * 5 ^ v

/-- Only nonroot endpoints require a dyadic exponent bound. -/
def H1 : Prop := ∀ q, cofinal q → ∃ U : ℕ, ∀ j t u v,
  t ∉ (source q j).primeFactors → reaches q j t → endpoint t u v → u ≤ U

/-- Uniform quinary exponent for an endpoint anywhere in a cofinally feasible tower. -/
def H2 : Prop := ∀ q, cofinal q → ∃ V : ℕ, ∀ j t u v,
  reaches q j t → endpoint t u v → v ≤ V

private theorem level_mono {q i j t : ℕ} (ho : Odd q) (hij : i ≤ j)
    (h : reaches q i t) : reaches q j t := by
  obtain ⟨r, hr, path⟩ := h
  have dvd : source q i ∣ source q j :=
    OddFiveEndpoint.pow_add_one_dvd_of_dvd (ho.pow (n := j+1))
      (pow_dvd_pow q (by omega : i+1 ≤ j+1))
  exact ⟨r, Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hr,
    (Nat.dvd_of_mem_primeFactors hr).trans dvd, by unfold source; positivity⟩, path⟩

private theorem root_exponent {q j t u v : ℕ} (ho : Odd q) (hr : t ∈ (source q j).primeFactors)
    (he : endpoint t u v) : u ≤ 2 := by
  obtain ⟨prime, _, _, _, _, fac⟩ := he
  have residues := OddFiveEndpoint.o25_prime_dvd_two_pow_odd_add_one prime (ho.pow (n := j+1))
    (Nat.dvd_of_mem_primeFactors hr)
  by_contra! h
  have eight : 8 ∣ t+1 := by
    rw [fac]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (by omega : 3 ≤ u)) _
  omega

private theorem level_bound {q j t : ℕ} (h : reaches q j t) :
    t < 2 * (source q j + 1) := by
  obtain ⟨r, hr, path⟩ := h
  have root := Nat.le_of_dvd (by unfold source; positivity : 0 < source q j)
    (Nat.dvd_of_mem_primeFactors hr)
  induction path with
  | refl => omega
  | @tail p c _ edge ih =>
    obtain ⟨prime, ntwo, _, dv⟩ := edge
    have small := Nat.le_of_dvd (Nat.succ_pos p) dv
    have odd := Nat.odd_iff.mp (prime.odd_of_ne_two ntwo)
    omega

private def levelSet (q j : ℕ) : Set ℕ := {t | reaches q j t ∧ ∃ u v, endpoint t u v}

/-- The reverse implication uses simultaneous realization of each finite sample.
Consequently the two exponent hypotheses do not strengthen the original problem. -/
theorem exponents_of_card (h : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2) : H1 ∧ H2 := by
  classical
  obtain ⟨B, hb⟩ := h
  have both (q : ℕ) (hc : cofinal q) : ∃ M : ℕ, ∀ j t u v, reaches q j t →
      endpoint t u v → u ≤ M ∧ v ≤ M := by
    obtain ⟨j₀, _, n₀, hf₀⟩ := hc 0
    obtain ⟨_, _, _, _, _, _, _, _, _, hq, big, _⟩ := hf₀
    have ho := hq.odd_of_ne_two (by omega)
    let S : Set ℕ := {t | ∃ j, t ∈ levelSet q j}
    have finite : S.Finite := by
      by_contra hinf
      obtain ⟨T, sub, size⟩ := Set.Infinite.exists_subset_card_eq hinf (B q + 1)
      have gather (A : Finset ℕ) (ha : (A : Set ℕ) ⊆ S) :
          ∃ J, ∀ t ∈ A, t ∈ levelSet q J := by
        induction A using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert t A _ ih =>
          obtain ⟨j, hj⟩ := ha (Finset.mem_insert_self t A)
          obtain ⟨k, hk⟩ := ih (fun z hz => ha (Finset.mem_insert_of_mem hz))
          refine ⟨max j k, ?_⟩
          intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact ⟨level_mono ho (le_max_left _ _) hj.1, hj.2⟩
          · exact ⟨level_mono ho (le_max_right _ _) (hk z hz).1, (hk z hz).2⟩
      obtain ⟨J, hg⟩ := gather T sub
      obtain ⟨j, hj, n, a,b,c,d,e,f,g,k,l,m,o,p,r,s⟩ := hc J
      have bd := hb n q j a b c d e f g k l m o p r s T (by
        intro t ht
        obtain ⟨reach, u,v,prime,hu,hv,cop,odd,fac⟩ := hg t ht
        exact ⟨prime, ⟨u,v,hu,hv,cop,odd,fac⟩, level_mono ho hj reach⟩)
      omega
    refine ⟨finite.toFinset.sup id + 1, ?_⟩
    intro j t u v reach ep
    have ht : t ∈ finite.toFinset := finite.mem_toFinset.mpr ⟨j, reach, u,v,ep⟩
    have bound : t ≤ finite.toFinset.sup id := Finset.le_sup (f := id) ht
    obtain ⟨_,_,_,_,_,fac⟩ := ep
    have hu := Nat.lt_two_pow_self (n := u)
    have hv := Nat.lt_two_pow_self (n := v)
    have h5 : 2 ^ v ≤ 5 ^ v := Nat.pow_le_pow_left (by decide) _
    have A : 2 ^ u ≤ 2 ^ u * 5 ^ v := Nat.le_mul_of_pos_right _ (by positivity)
    have B' : 5 ^ v ≤ 2 ^ u * 5 ^ v := Nat.le_mul_of_pos_left _ (by positivity)
    omega
  constructor
  · intro q hq
    obtain ⟨M,hM⟩ := both q hq
    exact ⟨M, fun j t u v _ hr he => (hM j t u v hr he).1⟩
  · intro q hq
    obtain ⟨M,hM⟩ := both q hq
    exact ⟨M, fun j t u v hr he => (hM j t u v hr he).2⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  classical
  intro h₂ h₅
  have localBound (q : ℕ) : ∃ b : ℕ, ∀ n j, feasible n q j → ∀ t u v,
      reaches q j t → endpoint t u v → t < b := by
    by_cases hc : cofinal q
    · obtain ⟨U,hU⟩ := h₂ q hc
      obtain ⟨V,hV⟩ := h₅ q hc
      refine ⟨2^(max 2 U) * 5^V, ?_⟩
      intro n j hf t u v hr he
      obtain ⟨_,_,_,_,_,_,_,_,_,hq,big,_⟩ := hf
      have hu : u ≤ max 2 U := by
        by_cases root : t ∈ (source q j).primeFactors
        · exact (root_exponent (hq.odd_of_ne_two (by omega)) root he).trans (le_max_left _ _)
        · exact (hU j t u v root hr he).trans (le_max_right _ _)
      have hv := hV j t u v hr he
      obtain ⟨_,_,_,_,_,fac⟩ := he
      have le := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hu)
        (Nat.pow_le_pow_right (by decide : 0 < 5) hv)
      omega
    · unfold cofinal at hc
      push Not at hc
      obtain ⟨J,hJ⟩ := hc
      refine ⟨2*(source q J+1), ?_⟩
      intro n j hf t u v hr _
      have small : j ≤ J := by
        by_contra! hj
        exact hJ j (by omega) n hf
      obtain ⟨_,_,_,_,_,_,_,_,_,hq,big,_⟩ := hf
      exact level_bound (level_mono (hq.odd_of_ne_two (by omega)) small hr)
  choose B hB using localBound
  refine ⟨B, ?_⟩
  dsimp only
  intro n q j a b c d e f g k l m o p r s T hT
  calc T.card ≤ (Finset.range (B q)).card := by
         apply Finset.card_le_card
         intro t ht
         obtain ⟨prime,⟨u,v,hu,hv,cop,odd,fac⟩,reach⟩ := hT t ht
         exact Finset.mem_range.mpr (hB q n j ⟨a,b,c,d,e,f,g,k,l,m,o,p,r,s⟩
           t u v reach ⟨prime,hu,hv,cop,odd,fac⟩)
       _ = B q := Finset.card_range _

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1
