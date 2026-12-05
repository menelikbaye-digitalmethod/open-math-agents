import FormalConjectures.OEIS.«34693»
import Mathlib

/-! Count the prime powers congruent to one below the square of the modulus.
If none is prime, different powers have different prime bases. The bases of
squares and cubes satisfy extra congruences, and every other base is small. -/

namespace OMA.R_OeisA34693_exists_k_R2

/-- A lower bound on prime powers in a single reduced residue class. -/
def H1 : Prop := ∀ n : ℕ, 840 < n →
  n.sqrt < ((Finset.Ico 1 n).filter fun k => IsPrimePow (n*k+1)).card

/-- A bound on potential bases of proper powers for the remaining composite moduli. -/
def H2 : Prop := ∀ n : ℕ, 840 < n → ¬ n.Prime →
  ((Finset.Ico 2 n).filter (fun p => p.Prime ∧
    (p^4 < n^2 ∨ p^2 ≡ 1 [MOD n] ∨ (p^3 < n^2 ∧ p^3 ≡ 1 [MOD n])))).card ≤ n.sqrt

theorem single_power_base_below_square {n p e f : ℕ} (hn : 1 < n) (hp : 1 < p)
    (he : 0 < e) (hef : e < f) (heq : p^e ≡ 1 [MOD n]) (hfq : p^f ≡ 1 [MOD n]) :
    n^2 < p^f := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hef.le
  have hd : 0 < d := by omega
  have hpd : p^d ≡ 1 [MOD n] := by
    simpa [pow_add] using (((heq.mul_right (p^d)).symm).trans (pow_add p e d ▸ hfq))
  have hlow (i : ℕ) (hi : 0 < i) (h : p^i ≡ 1 [MOD n]) : n < p^i := by
    have hp1 := Nat.one_lt_pow (by omega : i ≠ 0) hp
    by_contra! hs
    by_cases hlt : p^i < n
    · have := Nat.mod_eq_of_lt hlt
      change p^i % n = 1 % n at h
      rw [this, Nat.mod_eq_of_lt hn] at h
      omega
    · have hx : p^i = n := by omega
      change p^i % n = 1 % n at h
      simp [hx, Nat.mod_eq_of_lt hn] at h
  simpa [pow_two, pow_add] using Nat.mul_lt_mul'' (hlow e he heq) (hlow d hd hpd)

theorem prime_power_candidates_le_bases (n : ℕ) (hn : 1 < n)
    (hmiss : ∀ k < n, ¬ (n*k+1).Prime) :
    ((Finset.Ico 1 n).filter (fun k => IsPrimePow (n*k+1))).card ≤
      ((Finset.Ico 2 n).filter (fun p => p.Prime ∧
        (p^4 < n^2 ∨ p^2 ≡ 1 [MOD n] ∨ (p^3 < n^2 ∧ p^3 ≡ 1 [MOD n])))).card := by
  let C := (Finset.Ico 1 n).filter (fun k => IsPrimePow (n*k+1))
  let p := fun k => (n*k+1).minFac
  have data {k : ℕ} (hk : k ∈ C) :
      ∃ e : ℕ, 2 ≤ e ∧ (p k).Prime ∧ (p k)^e = n*k+1 ∧
        (p k)^e < n^2 ∧ (p k)^e ≡ 1 [MOD n] := by
    obtain ⟨hk, hpp⟩ := Finset.mem_filter.mp hk
    obtain ⟨_, hkn⟩ := Finset.mem_Ico.mp hk
    obtain ⟨q, e, hq, he, heq⟩ := (isPrimePow_nat_iff _).mp hpp
    have hp : p k = q := by simp [p, ← heq, hq.pow_minFac he.ne']
    have he₂ : 2 ≤ e := by
      by_contra! he'
      obtain rfl : e = 1 := by omega
      exact hmiss k hkn (by simpa [← heq] using hq)
    refine ⟨e, he₂, hp ▸ hq, ?_, ?_, ?_⟩
    · simpa [hp] using heq
    · rw [hp, heq]
      have hm := Nat.mul_le_mul_left n (show k+1 ≤ n by omega)
      nlinarith
    · rw [hp, heq]
      simp [Nat.ModEq]
  apply Finset.card_le_card_of_injOn p
  · intro k hk
    obtain ⟨e, he, hp, _, hlt, hmod⟩ := data hk
    have hsq := (Nat.pow_le_pow_right hp.one_lt.le he).trans_lt hlt
    have hpn : p k < n := by
      by_contra! h
      exact (Nat.pow_le_pow_left h 2).not_gt hsq
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hp.two_le, hpn⟩, hp, ?_⟩
    by_cases hfour : 4 ≤ e
    · exact Or.inl ((Nat.pow_le_pow_right hp.one_lt.le hfour).trans_lt hlt)
    · interval_cases e <;> simp_all
  · intro k hk j hj hkj
    obtain ⟨e, he, hp, heq, hlt, hmod⟩ := data hk
    obtain ⟨f, hf, _, hfq, hlt', hmod'⟩ := data hj
    rw [← hkj] at hfq hlt' hmod'
    have hef : e = f := by
      rcases lt_trichotomy e f with h | h | h
      · exact False.elim ((single_power_base_below_square hn hp.one_lt (by omega) h hmod hmod').not_gt hlt')
      · exact h
      · exact False.elim ((single_power_base_below_square hn hp.one_lt (by omega) h hmod' hmod).not_gt hlt)
    subst f
    exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < n) (by omega)

/-! Root counting for the prime-power obstructions at a prime modulus. -/

private lemma prime_modulus_root_bound {n : ℕ} (hn : n.Prime) (e : ℕ) (he : 0 < e) :
    ((Finset.range n).filter (fun p => p ^ e ≡ 1 [MOD n])).card ≤ e := by
  classical
  have : Fact n.Prime := ⟨hn⟩
  let T := Polynomial.nthRootsFinset e (1 : ZMod n)
  have h : ((Finset.range n).filter (fun p => p ^ e ≡ 1 [MOD n])).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun p : ℕ => (p : ZMod n))
    · intro p hp
      apply (Polynomial.mem_nthRootsFinset he _).mpr
      simpa using (ZMod.natCast_eq_natCast_iff (p^e) 1 n).mpr (Finset.mem_filter.mp hp).2
    · intro p hp q hq h
      have hp' := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
      have hq' := Finset.mem_range.mp (Finset.mem_filter.mp hq).1
      simpa [ZMod.val_natCast_of_lt hp', ZMod.val_natCast_of_lt hq'] using congrArg ZMod.val h
  apply h.trans
  dsimp [T]
  rw [Polynomial.nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)

theorem prime_power_base_bound_prime_modulus (n : ℕ) (hn : n.Prime) (h81 : 81 ≤ n) :
    ((Finset.Ico 2 n).filter (fun p => p.Prime ∧
        (p^4 < n^2 ∨ p^2 ≡ 1 [MOD n] ∨ (p^3 < n^2 ∧ p^3 ≡ 1 [MOD n])))).card ≤ n.sqrt := by
  let A := (Finset.Icc 2 9).filter Nat.Prime
  let U := A ∪ Finset.Icc 10 n.sqrt
  let R := fun e : ℕ => (Finset.range n).filter (fun p => p ^ e ≡ 1 [MOD n])
  have hs : 9 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega)
  have hA : A.card = 4 := by decide
  have hu : U.card ≤ 4 + (n.sqrt + 1 - 10) := by
    simpa [U, hA, Nat.card_Icc] using Finset.card_union_le A (Finset.Icc 10 n.sqrt)
  have hb := Finset.card_union_le (U ∪ R 2) (R 3)
  have hm := Finset.card_union_le U (R 2)
  have h2 : (R 2).card ≤ 2 := prime_modulus_root_bound hn 2 (by decide)
  have h3 : (R 3).card ≤ 3 := prime_modulus_root_bound hn 3 (by decide)
  refine (Finset.card_le_card (t := (U ∪ R 2) ∪ R 3) ?_).trans (by omega)
  intro p hp
  obtain ⟨hpI, hp', hp4 | hp2 | ⟨_, hp3⟩⟩ := Finset.mem_filter.mp hp
  · have hps : p ≤ n.sqrt := by
      apply Nat.le_sqrt'.mpr
      by_contra! hf
      have hmm := Nat.mul_self_lt_mul_self hf
      nlinarith
    apply Finset.mem_union_left
    apply Finset.mem_union_left
    by_cases hp9 : p ≤ 9
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Ico.mp hpI).1, hp9⟩, hp'⟩)
    · exact Finset.mem_union_right _ (Finset.mem_Icc.mpr ⟨by omega,hps⟩)
  · apply Finset.mem_union_left
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hpI).2, hp2⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hpI).2, hp3⟩)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma small_prime_progression {n : ℕ} (hn : 1 < n) (hn' : n ≤ 840) :
    ∃ k < n, (n*k+1).Prime := by
  let noDiv (p d fuel : ℕ) : Bool :=
    Nat.rec (motive := fun _ ↦ ℕ → Bool) (fun _ ↦ false)
      (fun _ prev d ↦ if p < d*d then true else (p % d != 0) && prev (d+1)) fuel d
  have noDiv_spec (p : ℕ) : ∀ fuel d, noDiv p d fuel = true →
      ∀ e, d ≤ e → e*e ≤ p → ¬ e ∣ p := by
    intro fuel
    induction fuel with
    | zero => intro d h; simp [noDiv] at h
    | succ f ih =>
      intro d h e hde hep hdvd
      change (if p < d*d then true else (p % d != 0) && noDiv p (d+1) f) = true at h
      split_ifs at h with hlt
      · have := Nat.mul_le_mul hde hde
        omega
      · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
        rcases hde.eq_or_lt with rfl | hlt'
        · exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
        · exact ih (d+1) h.2 e (by omega) hep hdvd
  let good (n k : ℕ) := decide (k < n ∧ 2 ≤ n*k+1) && noDiv (n*k+1) 2 180
  have good_spec (n k : ℕ) (h : good n k = true) : k < n ∧ (n*k+1).Prime := by
    simp only [good, Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨h.1.1, ?_⟩
    by_contra nprime
    let p := n*k+1
    have hp : p ≠ 1 := by dsimp [p]; omega
    exact noDiv_spec p 180 2 h.2 p.minFac (Nat.minFac_prime hp).two_le
      (by simpa only [sq] using Nat.minFac_sq_le_self (by omega) nprime) (Nat.minFac_dvd p)
  have cert : (List.range 839).all (fun j ↦ (List.range 33).any (good (j+2))) = true := by
    dsimp only [good, noDiv]
    decide +kernel
  have h := List.all_eq_true.mp cert (n-2) (List.mem_range.mpr (by omega))
  obtain ⟨k, _, hk⟩ := List.any_eq_true.mp h
  rw [show n-2+2=n by omega] at hk
  exact ⟨k, good_spec n k hk⟩

theorem main : H1 → H2 → type_of% @OeisA34693.exists_k := by
  intro hlo hhi n hn
  by_cases hsmall : n ≤ 840
  · exact small_prime_progression hn hsmall
  · by_contra! hmiss
    have hlarge : 840 < n := by omega
    have hcount := prime_power_candidates_le_bases n hn hmiss
    by_cases hp : n.Prime
    · exact (hlo n hlarge).not_ge (hcount.trans (prime_power_base_bound_prime_modulus n hp (by omega)))
    · exact (hlo n hlarge).not_ge (hcount.trans (hhi n hlarge hp))

end OMA.R_OeisA34693_exists_k_R2
