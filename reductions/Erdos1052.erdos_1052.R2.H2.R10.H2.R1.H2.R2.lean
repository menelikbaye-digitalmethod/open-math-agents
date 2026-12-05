import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1

/-! Sieving the odd-part chain by three and five leaves two possible persistent residues. -/
namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2

/-- Bound consecutive support primes congruent to 1 modulo fifteen. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ q : ℕ, ∃ j ≤ L, ¬ (d^[j] q ∈ S ∧ d^[j] q % 15 = 1)

/-- Bound consecutive support primes congruent to 13 modulo fifteen. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ L : ℕ,
    ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      let d := fun q : ℕ => ordCompl[2] (1+q)
      ∀ q : ℕ, ∃ j ≤ L, ¬ (d^[j] q ∈ S ∧ d^[j] q % 15 = 13)

lemma binary_residue (k : ℕ) :
    2^k % 15 = 1 ∨ 2^k % 15 = 2 ∨ 2^k % 15 = 4 ∨ 2^k % 15 = 8 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h|h|h|h <;> rw [h] <;> decide

lemma shift_residue (q : ℕ) :
    ∃ t ∈ ({1,2,4,8} : Finset ℕ),
      (1+q)%15 = (t * (ordCompl[2] (1+q) % 15)) % 15 := by
  let k := (1+q).factorization 2
  refine ⟨2^k % 15, ?_, ?_⟩
  · simpa using binary_residue k
  · rw [← Nat.mul_mod]
    exact congrArg (fun x : ℕ => x%15) (Nat.ordProj_mul_ordCompl_eq_self (1+q) 2).symm

lemma colors {x y : ℕ} (hx3 : ¬3 ∣ x) (hx5 : ¬5 ∣ x)
    (hy3 : ¬3 ∣ y) (hy5 : ¬5 ∣ y)
    (edge : ∃ t ∈ ({1,2,4,8} : Finset ℕ), (1+x)%15 = (t*(y%15))%15) :
    x%15 = 1 ∨ x%15 = 7 ∨ x%15 = 13 := by
  have table : ∀ u v : Fin 15, u.val % 3 ≠ 0 → u.val % 5 ≠ 0 →
      v.val % 3 ≠ 0 → v.val % 5 ≠ 0 →
      ((1+u.val)%15 = v.val%15 ∨ (1+u.val)%15 = (2*v.val)%15 ∨
        (1+u.val)%15 = (4*v.val)%15 ∨ (1+u.val)%15 = (8*v.val)%15) →
      u.val = 1 ∨ u.val = 7 ∨ u.val = 13 := by decide
  apply table ⟨x%15, Nat.mod_lt _ (by decide)⟩ ⟨y%15, Nat.mod_lt _ (by decide)⟩
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15)] using
      (mt Nat.dvd_of_mod_eq_zero hx3)
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)] using
      (mt Nat.dvd_of_mod_eq_zero hx5)
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 15)] using
      (mt Nat.dvd_of_mod_eq_zero hy3)
  · simpa only [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 15)] using
      (mt Nat.dvd_of_mod_eq_zero hy5)
  · obtain ⟨t,ht,eq⟩ := edge
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl <;> simp only [Nat.add_mod_mod, Nat.mod_mod, one_mul] at * <;> tauto

lemma forced_edge {x y : ℕ}
    (hx : x%15 = 1 ∨ x%15 = 7)
    (hy : y%15 = 1 ∨ y%15 = 7 ∨ y%15 = 13)
    (edge : ∃ t ∈ ({1,2,4,8} : Finset ℕ), (1+x)%15 = (t*(y%15))%15) :
    y%15 = 1 := by
  obtain ⟨t, ht, eq⟩ := edge
  simp only [Finset.mem_insert, Finset.mem_singleton] at ht
  rcases ht with rfl|rfl|rfl|rfl <;> omega

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1.H2 := by
  classical
  intro h1 h13 c hc hp he
  obtain ⟨A, hA⟩ := h1 c hc hp he
  obtain ⟨B, hB⟩ := h13 c hc hp he
  refine ⟨{3,5}, A+B+2, ?_, ?_⟩
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl|rfl <;> decide
  intro a S b u ha hs hsub hprime bal
  intro d T q _
  by_contra! stay
  let x (i : ℕ) := d^[i] q
  have step (i : ℕ) : x (i+1) = d (x i) := Function.iterate_succ_apply' ..
  have add (i j : ℕ) : d^[j] (x i) = x (i+j) := by
    simpa only [x, Nat.add_comm i j] using (Function.iterate_add_apply d j i q).symm
  have mem (i : ℕ) (hi : i ≤ A+B+2) : x i ∈ T := stay i hi
  have clean (i : ℕ) (hi : i ≤ A+B+2) :
      ¬3 ∣ x (i+1) ∧ ¬5 ∣ x (i+1) := by
    have h := (Finset.mem_filter.mp (mem i hi)).2
    rw [step]
    exact ⟨h 3 (by decide), h 5 (by decide)⟩
  have color (i : ℕ) (hi : i+1 ≤ A+B+2) :
      x (i+1)%15 = 1 ∨ x (i+1)%15 = 7 ∨ x (i+1)%15 = 13 := by
    have u := clean i (by omega)
    have v := clean (i+1) hi
    exact colors u.1 u.2 v.1 v.2 (by rw [step (i+1)]; exact shift_residue _)
  have force (i : ℕ) (hi : i+1 ≤ A+B+2) (h : x i%15 = 1 ∨ x i%15 = 7) :
      x (i+1)%15 = 1 :=
    forced_edge h (color i hi) (by rw [step]; exact shift_residue _)
  obtain ⟨i, hi, miss⟩ := hB a S ha hs hsub hprime bal (x 1)
  change ¬ (d^[i] (x 1) ∈ S ∧ d^[i] (x 1)%15 = 13) at miss
  rw [add, Nat.add_comm 1 i] at miss
  have other : x (i+1)%15 ≠ 13 := fun h =>
    miss ⟨(Finset.mem_filter.mp (mem _ (by omega))).1, h⟩
  have start : x (i+2)%15 = 1 :=
    force (i+1) (by omega) (by have h := color i (by omega); tauto)
  have run (j : ℕ) (hj : j ≤ A) : x (i+2+j)%15 = 1 := by
    induction j with
    | zero => exact start
    | succ j ih => exact force (i+2+j) (by omega) (Or.inl (ih (by omega)))
  obtain ⟨j,hj,exit⟩ := hA a S ha hs hsub hprime bal (x (i+2))
  change ¬ (d^[j] (x (i+2)) ∈ S ∧ d^[j] (x (i+2))%15 = 1) at exit
  rw [add] at exit
  exact exit ⟨(Finset.mem_filter.mp (mem _ (by omega))).1, run j hj⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R1_H2_R2
