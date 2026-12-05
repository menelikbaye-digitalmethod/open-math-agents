import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2

/-! A cyclic progression-free mask retains only triples of step divisible by its modulus.
Averaging its translates gives a bound in terms of the cyclic Roth number. -/

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R4 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2
-- Credit: @Pixelstorm44

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R4

open Finset

/-- Averaging over all translations of a cyclic mask counts each element
once per residue in the mask. This applies both to vertices and to triples. -/
private theorem sum_translate {α : Type*} (X : Finset α) {q : ℕ} [NeZero q]
    (S : Finset (ZMod q)) (f : α → ZMod q) :
    (∑ t : ZMod q, (X.filter fun x => f x + t ∈ S).card) = X.card * S.card := by
  classical
  have h (x : α) : (∑ t : ZMod q, if f x + t ∈ S then 1 else 0 : ℕ) = S.card := by
    calc
      _ = ∑ t : ZMod q, if t ∈ S then 1 else 0 :=
        Equiv.sum_comp (Equiv.addLeft (f x)) (fun t => if t ∈ S then (1:ℕ) else 0)
      _ = _ := by simp
  calc
    _ = ∑ t : ZMod q, ∑ x ∈ X, if f x + t ∈ S then (1:ℕ) else 0 := by
      apply Finset.sum_congr rfl
      intro t _
      exact (Finset.sum_boole (R := ℕ) _ _).symm
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [h]
      simp

/-- A cyclic progression-free mask converts a bound on triples of step
divisible by q into a subset satisfying the unweighted cubic budget. -/
def H1 : Prop := ∀ (N K q : ℕ) (hq : NeZero q), letI := hq
  ∀ (A : Finset ℕ) (S : Finset (ZMod q)), A.Nonempty → S.Nonempty →
    ThreeAPFree (S : Set (ZMod q)) →
    q^2 * (A.card + (((A ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A).filter fun p => q ∣ p.2).card) ≤ K*S.card^2 →
    ∃ B ⊆ A, B.Nonempty ∧ A.card^3*(B.card + ((B ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ B ∧ p.1+2*p.2 ∈ B).card) ≤ K*B.card^3

theorem cyclic_extraction : H1 := by
  intro N K q hq A S hA hS hfree hcost
  let triples (N : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A
  let multiples (N q : ℕ) (A : Finset ℕ) :=
    (triples N A).filter fun p => q ∣ p.2
  let C (t : ZMod q) := A.filter fun (x : ℕ) => (x : ZMod q) + t ∈ S
  have hc : ∑ t, (C t).card = A.card*S.card :=
    sum_translate A S (fun x => (x : ZMod q))
  have he (t : ZMod q) : triples N (C t) =
      (multiples N q A).filter (fun p => (p.1 : ZMod q) + t ∈ S) := by
    ext ⟨a,d⟩
    simp only [triples, multiples, C, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨⟨⟨ha,h₀⟩,hd⟩,⟨hb,h₁⟩,hz,h₂⟩
      have heq := hfree h₀ h₁ h₂ (by push_cast; ring)
      have hz' : (d : ZMod q) = 0 := by
        push_cast at heq
        linear_combination -heq
      exact ⟨⟨⟨⟨ha,hd⟩,hb,hz⟩,(ZMod.natCast_eq_zero_iff d q).mp hz'⟩,h₀⟩
    · rintro ⟨⟨⟨⟨ha,hd⟩,hb,hz⟩,hq'⟩,h₀⟩
      have hzero := (ZMod.natCast_eq_zero_iff d q).mpr hq'
      exact ⟨⟨⟨ha,h₀⟩,hd⟩,⟨hb,by simpa [hzero] using h₀⟩,hz,by simpa [hzero] using h₀⟩
  have ht : (∑ t, (triples N (C t)).card) = (multiples N q A).card*S.card := by
    simp_rw [he]
    exact sum_translate _ S _
  have hp : ∃ t, 0 < (C t).card := by
    by_contra! hn
    simp only [Nat.le_zero] at hn
    simp [hn] at hc
    rcases hc with h | h <;> simp_all [Finset.nonempty_iff_ne_empty]
  obtain ⟨t,htpos,htcost⟩ := LacunaryStep142.choose_class (fun t => (C t).card)
    (fun t => (C t).card + (triples N (C t)).card) (A.card^3) K hp (by
      rw [Finset.sum_add_distrib, ht, hc, ZMod.card]
      calc
        _ = (A.card^3*S.card)*(q^2*(A.card+(multiples N q A).card)) := by ring
        _ ≤ (A.card^3*S.card)*(K*S.card^2) := Nat.mul_le_mul_left _ hcost
        _ = _ := by ring)
  exact ⟨C t, Finset.filter_subset _ _, Finset.card_pos.mp htpos, htcost⟩

/-- Remaining inputs have large divisible-step counts at every modulus. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    (∀ n : ℕ, L*N*(addRothNumber (univ : Finset (ZMod (n+1))))^2 <
      (n+1)^2*(A.card+(((A ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A).filter fun p => (n+1) ∣ p.2).card)) →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k r : ℕ, 0 < m ∧ m ≤ 12^k ∧
      ∃ d : Fin r → ℕ → ℕ, (∀ u i, 3^i ≤ d u i ∧ d u i < 3^(i+1)) ∧
        A.card^3 * 9^k * 16^r * (B.card + ((B ×ˢ Icc 1 N).filter
          (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2 ∧
            ∀ u, p.2 ≠ d u (Nat.log 3 p.2))).card) ≤ L*N*B.card^3

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2.H2 := by
  rintro h ⟨L,hL⟩
  refine ⟨L, ?_⟩
  intro N A hN hA hf hi ht hs
  let triples (N : ℕ) (A : Finset ℕ) :=
    (A ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A
  let multiples (N q : ℕ) (A : Finset ℕ) :=
    (triples N A).filter fun p => q ∣ p.2
  by_cases hall : ∀ n : ℕ, L*N*(addRothNumber (univ : Finset (ZMod (n+1))))^2 <
      (n+1)^2*(A.card+(multiples N (n+1) A).card)
  · exact hL N A hN hA hf hi ht hs hall
  push Not at hall
  obtain ⟨n,hn⟩ := hall
  obtain ⟨S,_,hcard,hfree⟩ := addRothNumber_spec (univ : Finset (ZMod (n+1)))
  rw [← hcard] at hn
  have hne : A.Nonempty := by
    by_contra! ha
    simp [ha] at ht
  have hsne : S.Nonempty := by
    by_contra! hz
    have hpos : 0 < (n+1)^2*(A.card+(multiples N (n+1) A).card) :=
      Nat.mul_pos (by positivity) (by have := hne.card_pos; omega)
    rw [hz, Finset.card_empty, zero_pow (by decide), Nat.mul_zero] at hn
    exact (Nat.not_lt_of_ge hn) hpos
  obtain ⟨B,hBA,hB,hbound⟩ := h N (L*N) (n+1) inferInstance A S hne hsne hfree hn
  refine ⟨B,hBA,hB,1,0,0,by decide,by decide,Fin.elim0,fun u => Fin.elim0 u,?_⟩
  simpa [triples] using hbound

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R4
