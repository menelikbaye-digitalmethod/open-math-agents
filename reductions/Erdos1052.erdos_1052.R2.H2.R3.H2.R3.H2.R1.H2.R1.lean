import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1



/-- An arithmetic progression with nonzero step visits zero in its first p positions. -/
lemma hit {p : ℕ} [Fact p.Prime] (g : ℕ → ℕ) (d : ZMod p) (hd : d ≠ 0)
    (step : ∀ i < p, (g (i+1) : ZMod p) = (g i : ZMod p) + d) :
    ∃ i < p, p ∣ g i := by
  let a : ZMod p := -(g 0 : ZMod p) / d
  have orb (i : ℕ) (hi : i ≤ p) : (g i : ZMod p) = (g 0 : ZMod p) + i*d := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [step i (by omega), ih (by omega), Nat.cast_add_one]
      ring
  have pos := (Fact.out : Nat.Prime p).pos
  have hl := ZMod.val_lt a
  refine ⟨a.val, hl, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  rw [orb a.val hl.le, ZMod.natCast_zmod_val]
  dsimp [a]
  rw [div_mul_cancel₀ _ hd, add_neg_cancel]

lemma avoids {p x : ℕ} (hp : 1 < p) (hx : x.Prime) (hlt : p < x) : ¬p ∣ x := by
  intro dv
  rcases (Nat.dvd_prime hx).mp dv with h | h <;> omega

lemma const_run {p M : ℕ} [Fact p.Prime] (g : ℕ → ℕ)
    (one : (M : ZMod p) = 1)
    (nodes : ∀ i < p, (g i).Prime ∧ p < g i)
    (edges : ∀ i < p, 1 + g i = M * g (i+1)) : False := by
  have step (i) (hi : i < p) : (g (i+1) : ZMod p) = (g i : ZMod p) + 1 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (edges i hi)
    push_cast at h
    simpa [one,add_comm] using h.symm
  obtain ⟨i,hi,h⟩ := hit g 1 one_ne_zero step
  exact avoids (Fact.out : Nat.Prime p).one_lt (nodes i hi).1 (nodes i hi).2 h

lemma alt_run {A B : ℕ} (g : ℕ → ℕ)
    (unit : ((A*B : ℕ) : ZMod 7) = 1)
    (off : (1 + (A : ZMod 7)) ≠ 0)
    (nodes : ∀ i < 14, (g i).Prime ∧ 7 < g i)
    (even : ∀ j < 7, 1 + g (2*j) = A * g (2*j+1))
    (odd : ∀ j < 7, 1 + g (2*j+1) = B * g (2*j+2)) : False := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have step (i) (hi : i < 7) :
      (g (2*(i+1)) : ZMod 7) = (g (2*i) : ZMod 7) + (1 + A) := by
    have eq : 1+g (2*i)+A = (A*B)*g (2*i+2) := by
      rw [even i hi, Nat.mul_assoc, ←odd i hi, Nat.mul_add, Nat.mul_one, Nat.add_comm]
    have h := congrArg (fun n : ℕ => (n : ZMod 7)) eq
    change ((1 + g (2*i) + A : ℕ) : ZMod 7) = ((A*B)*g (2*i+2) : ℕ) at h
    rw [Nat.cast_mul, unit, one_mul] at h
    rw [show 2*(i+1)=2*i+2 by omega, ←h]
    push_cast
    ring
  obtain ⟨j,hj,h⟩ := hit (fun j => g (2*j)) _ off step
  exact avoids (by decide : 1 < 7) (nodes (2*j) (by omega)).1 (nodes _ (by omega)).2 h

/-- A two-letter chain has equal consecutive multipliers among its first fourteen edges. -/
lemma equal_neighbours (g M : ℕ → ℕ)
    (nodes : ∀ i < 14, (g i).Prime ∧ 7 < g i)
    (edge : ∀ i < 14, 1 + g i = M i*g (i+1))
    (low : ∀ i < 14, M i = 128 ∨ M i = 2048) :
    ∃ i < 13, M i = M (i+1) := by
  by_contra! hn
  have repeat_two (i : ℕ) (hi : i+2 < 14) : M (i+2) = M i := by
    have h₁ := hn i (by omega)
    have h₂ := hn (i+1) (by omega)
    change M (i+1) ≠ M (i+2) at h₂
    rcases low i (by omega) with h|h <;>
      rcases low (i+1) (by omega) with h'|h' <;>
      rcases low (i+2) hi with h''|h'' <;> omega
  have pair (j : ℕ) (hj : j < 7) : M (2*j) = M 0 ∧ M (2*j+1) = M 1 := by
    induction j with
    | zero => exact ⟨rfl,rfl⟩
    | succ j ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      exact ⟨(repeat_two (2*j) (by omega)).trans a, (repeat_two (2*j+1) (by omega)).trans b⟩
  have first := low 0 (by decide)
  have second := low 1 (by decide)
  have ne := hn 0 (by decide)
  apply alt_run (A := M 0) (B := M 1) g _ _ nodes
  · intro j hj
    rw [←(pair j hj).1]
    exact edge (2*j) (by omega)
  · intro j hj
    rw [←(pair j hj).2]
    exact edge (2*j+1) (by omega)
  · rcases first with h|h <;> rcases second with h'|h' <;>
      first | exact (ne (h.trans h'.symm)).elim | rw [h,h']; decide
  · rcases first with h|h <;> rw [h] <;> decide

/-- Either 142 low edges exit a constant run, or one of the three modular obstructions applies. -/
lemma exit_run (g M : ℕ → ℕ)
    (nodes : ∀ i < 142, (g i).Prime ∧ 127 < g i)
    (edge : ∀ i < 142, 1 + g i = M i*g (i+1))
    (low : ∀ i < 142, M i = 128 ∨ M i = 2048) :
    ∃ j, j+2 < 142 ∧ M j = M (j+1) ∧ M (j+1) ≠ M (j+2) := by
  obtain ⟨i,hi,start⟩ := equal_neighbours g M
    (fun j hj => ⟨(nodes j (by omega)).1, by have := (nodes j (by omega)).2; omega⟩)
    (fun j hj => edge j (by omega)) (fun j hj => low j (by omega))
  by_contra! h
  have tail (k : ℕ) (hk : i+k+1 < 142) :
      M (i+k) = M i ∧ M (i+k+1) = M i := by
    induction k with
    | zero => exact ⟨rfl,start.symm⟩
    | succ k ih =>
      obtain ⟨a,b⟩ := ih (by omega)
      exact ⟨b,(h (i+k) (by omega) (a.trans b.symm)).symm.trans b⟩
  rcases low i (by omega) with h128|h2048
  · let : Fact (Nat.Prime 127) := ⟨by decide⟩
    apply const_run (p := 127) (M := 128) (fun j => g (i+j)) (by decide)
    · intro j hj
      exact nodes (i+j) (by omega)
    · intro j hj
      rw [←h128, ←(tail j (by omega)).1]
      exact edge (i+j) (by omega)
  · let : Fact (Nat.Prime 23) := ⟨by decide⟩
    apply const_run (p := 23) (M := 2048) (fun j => g (i+j)) (by decide)
    · intro j hj
      have hh := nodes (i+j) (by omega)
      exact ⟨hh.1,by omega⟩
    · intro j hj
      rw [←h2048, ←(tail j (by omega)).1]
      exact edge (i+j) (by omega)



lemma clean_block {A K : ℕ} (bad : ℕ → Prop) [DecidablePred bad] (apos : 0 < A)
    (budget : ((Finset.range (A*(K+1))).filter bad).card ≤ K) :
    ∃ s, s+A ≤ A*(K+1) ∧ ∀ i < A, ¬ bad (s+i) := by
  by_contra! hn
  have fail (b : Fin (K+1)) : ∃ i < A, bad (A*b.val+i) := by
    apply hn
    rw [← Nat.mul_succ]
    exact Nat.mul_le_mul_left A (by omega)
  choose j bound hit using fail
  let T := (Finset.range (A*(K+1))).filter bad
  let slot (b : Fin (K+1)) : T :=
    ⟨A*b.val+j b,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Nat.mul_le_mul_left A (show b.val+1 ≤ K+1 by omega)
      rw [Nat.mul_succ] at this
      have := bound b
      omega),hit b⟩⟩
  have idx (b : Fin (K+1)) : (slot b).val / A = b.val := by
    dsimp only [slot]
    rw [Nat.mul_add_div apos, Nat.div_eq_of_lt (bound b), Nat.add_zero]
  have inj : Function.Injective slot := by
    intro b c eq
    apply Fin.ext
    rw [←idx b, ←idx c, eq]
  have hcard := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fin,Fintype.card_coe] at hcard
  change K+1 ≤ ((Finset.range (A*(K+1))).filter bad).card at hcard
  omega


/-- Bound unusually large jumps along a single stationary chain. -/
def H1 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ f : ℕ → ℕ, (∀ i ≤ L, f i ∈ S) →
      (∀ i < L, 32 ∣ 1+f i ∧ ordCompl[2] (1+f i) = f (i+1)) →
      (∀ i < L, f i % 480 = 223 ∧ f (i+1)%480 = 223 ∧ (1+f i).factorization 2 % 4 = 3) →
      ((Finset.range L).filter (fun i => 32768 ∣ 1+f i)).card ≤ K

/-- Bound only departures from repeated low jumps along a chain with multipliers 128 and 2048. -/
def H2 : Prop := ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      ∀ L : ℕ, ∀ g M : ℕ → ℕ, (∀ i ≤ L, g i ∈ S) →
      (∀ i < L, g i % 480 = 223 ∧ 1+g i = M i*g (i+1) ∧ (M i = 128 ∨ M i = 2048)) →
      ((Finset.range L).filter (fun i =>
        i+2 < L ∧ M i = M (i+1) ∧ M (i+1) ≠ M (i+2))).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1.H2 := by
  intro large mixed c hc powerful
  obtain ⟨K, big_bound⟩ := large c hc powerful
  obtain ⟨T, turn_bound⟩ := mixed c hc powerful
  let A := 142*(T+1)
  have a_pos : 0 < A := by dsimp [A]; omega
  refine ⟨A*(K+1), ?_⟩
  intro a S b u ha size sub primes bal f mem edges stationary
  obtain ⟨s, hs, quiet⟩ := clean_block _ a_pos
    (big_bound a S ha size sub primes bal _ f mem edges stationary)
  let g (i : ℕ) := f (s+i)
  let M (i : ℕ) := 2^((1+g i).factorization 2)
  have nodes (i : ℕ) (hi : i ≤ A) : g i ∈ S := mem (s+i) (by omega)
  have low (i : ℕ) (hi : i < A) : g i % 480 = 223 ∧
      1+g i = M i*g (i+1) ∧ (M i = 128 ∨ M i = 2048) := by
    have hl : s+i < A*(K+1) := by omega
    obtain ⟨h32, ho⟩ := edges (s+i) hl
    obtain ⟨hr,_,hv⟩ := stationary (s+i) hl
    have small := quiet i hi
    have vn : (1+g i).factorization 2 < 15 := by
      by_contra! hh
      exact small ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+g i ≠ 0)).mpr hh)
    have five : 5 ≤ (1+g i).factorization 2 :=
      (Nat.prime_two.pow_dvd_iff_le_factorization (by omega : 1+g i ≠ 0)).mp h32
    change (1+g i).factorization 2 % 4 = 3 at hv
    have mul : 1+g i = M i*g (i+1) := by
      change 1+f (s+i) = 2^((1+f (s+i)).factorization 2)*f (s+i+1)
      rw [←ho]
      exact (Nat.ordProj_mul_ordCompl_eq_self _ _).symm
    refine ⟨hr,mul,?_⟩
    rcases (by omega : (1+g i).factorization 2 = 7 ∨ (1+g i).factorization 2 = 11) with h|h
    · left; simp [M,h]
    · right; simp [M,h]
  have few := turn_bound a S ha size sub primes bal A g M nodes low
  obtain ⟨t, ht, no_turn⟩ := clean_block _ (by decide : 0 < 142) few
  change t+142 ≤ A at ht
  obtain ⟨j,hj,equal,change'⟩ := exit_run (fun j => g (t+j)) (fun j => M (t+j)) (by
    intro j hj
    have hj' : t+j < A := by omega
    have res := (low _ hj').1
    have bnd := Nat.mod_le (g (t+j)) 480
    exact ⟨(primes _ (nodes _ hj'.le)).1, by omega⟩) (by
    intro j hj
    exact (low (t+j) (by omega)).2.1) (by
    intro j hj
    exact (low (t+j) (by omega)).2.2)
  exact no_turn j (by omega) ⟨by omega, equal, change'⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H2_R1_H2_R1
