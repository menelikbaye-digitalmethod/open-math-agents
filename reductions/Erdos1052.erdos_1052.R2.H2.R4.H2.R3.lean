import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4

/-!
Replace an odd prime p by the prime factors of p+1, with multiplicity.
W 2 counts terminal twos, and W r counts occurrences of the odd prime r
throughout the expansion. Every child of an odd prime is strictly smaller
than its parent, since p+1 is even and composite.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3
def H1 : Prop :=
  ∃ W : ℕ → ℕ → ℕ,
    (∀ r, W r 1 = 0) ∧
    (∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b) ∧
    (∀ r, W r 2 = if r = 2 then 1 else 0) ∧
    (∀ r p, Nat.Prime p → 3 ≤ p →
      W r p = (if p = r then 1 else 0) + W r (1+p)) ∧
    (∀ n, n ≤ 2 ^ W 2 n)

/- The arithmetical obstruction involves only tree counts. A passing odd
index has bounded excess in its terminal exponent and at most one additional
visit to each odd prime compared with the fixed forest for c. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ r, W r 1 = 0) →
    (∀ r a b, 0 < a → 0 < b → W r (a*b) = W r a + W r b) →
    (∀ r, W r 2 = if r = 2 then 1 else 0) →
    (∀ r p, Nat.Prime p → 3 ≤ p →
      W r p = (if p = r then 1 else 0) + W r (1+p)) →
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∀ k : ℕ, {d : ℕ | Odd d ∧
      let x := (2^((2^k)*d) + 1) / (2^(2^k : ℕ) + 1)
      2 ^ W 2 x ≤ 2 * 2 ^ W 2 c * x ∧
      ∀ r, Nat.Prime r → 3 ≤ r → W r x ≤ 1 + W r c}.Finite

lemma weight_map (w : ℕ → ℕ) (h1 : w 1 = 0)
    (hm : ∀ a b, 0 < a → 0 < b → w (a*b) = w a + w b) :
    ∃ f : ℕ →* ℕ, ∀ n, f n = if n = 0 then 0 else 2 ^ w n := by
  refine ⟨⟨⟨fun n => if n = 0 then 0 else 2 ^ w n, by simp [h1]⟩, ?_⟩, fun _ => rfl⟩
  intro a b
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  simp [ha, hb, hm a b (Nat.pos_of_ne_zero ha) (Nat.pos_of_ne_zero hb), pow_add]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4.H2 := by
  rintro ⟨W, hone, hmul, htwo, hprime, hdom⟩ hfin c hc hpower k
  apply (hfin W hone hmul htwo hprime c hc hpower k).subset
  intro d hd
  obtain ⟨hodd, hf, hg⟩ := hd
  let x := (2^((2^k)*d) + 1) / (2^(2^k : ℕ) + 1)
  have hx : 0 < x := by
    apply Nat.div_pos _ (by positivity)
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide)
      (Nat.le_mul_of_pos_right _ hodd.pos)) 1
  have maps (r : ℕ) := weight_map (W r) (hone r) (hmul r)
  obtain ⟨f, he⟩ := maps 2
  have fstep (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) : f p ≤ f (1+p) := by
    simp [he, hp.ne_zero, hprime 2 p hp hp3, show p ≠ 2 by omega]
  have hmajor (n : ℕ) : n ≤ f n := by
    by_cases hn : n = 0
    · simp [hn]
    · simpa [he, hn] using hdom n
  refine ⟨hodd, ?_, ?_⟩
  · have h : f x ≤ 2 * f c * x := hf f (by simp [he, htwo]) hmajor fstep
    simpa [he, hx.ne', hc.pos.ne'] using h
  · intro r _ hr
    obtain ⟨g, eg⟩ := maps r
    have gstep (p : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) :
        g p ≤ (if p = r then 2 else 1) * g (1+p) := by
      rw [eg p, if_neg hp.ne_zero, hprime r p hp hp3, eg (1+p),
        if_neg (by omega : 1+p ≠ 0), pow_add]
      split <;> simp_all only [pow_one, pow_zero, le_refl]
    have h : g x ≤ 2 * g c := hg r g (by simp [eg, htwo, show r ≠ 2 by omega])
      (fun n hn => by simp [eg, hn.ne']) gstep
    have hpow : (2 : ℕ) ^ W r x ≤ 2 ^ (1 + W r c) := by
      simpa [eg, hx.ne', hc.pos.ne', pow_add] using h
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H2_R3
