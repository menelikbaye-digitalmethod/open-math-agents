import OMAStatements.S_oeis_a176268

namespace OMA.R_oeis_a176268_R1
open OMA.S_oeis_a176268

/-- A lower count for simultaneous prime powers in the admissible affine tuple.
At scale t cubed it suffices to beat a constant times t squared. -/
def H1 : Prop := ∀ L : ℕ,
    (∀ q : ℕ, q.Prime → ∃ x : ℕ, ∀ i < L, ¬ q ∣ 2^i*(x+13)-13) →
    ∀ T : ℕ, ∃ t ≥ T, ∃ S : Finset ℕ, L*t^2 < S.card ∧
      ∀ x ∈ S, x ≤ t^3 ∧ ∀ i < L, ∃ p k : ℕ,
        p.Prime ∧ 0 < k ∧ 2^i*(x+13)-13 = p^k

/-- Sparsity of higher prime powers up to a fixed multiple of t cubed. -/
def H2 : Prop := ∀ C : ℕ, ∃ T : ℕ, ∀ t ≥ T, ∀ A : Finset ℕ,
    (∀ y ∈ A, y ≤ C*t^3 ∧ ∃ p k : ℕ, p.Prime ∧ 2 ≤ k ∧ y = p^k) →
    A.card ≤ t^2

lemma shift (x i : ℕ) : f^[i] x + 13 = 2^i*(x+13) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', pow_succ]
    change 2*(f^[i] x)+13+13 = _
    nlinarith

lemma affine (x i : ℕ) : f^[i] x = 2^i*(x+13)-13 := by
  have := shift x i
  omega

lemma admissible (q : ℕ) (hq : q.Prime) : ∃ x : ℕ, ∀ i : ℕ, ¬ q ∣ f^[i] x := by
  by_cases he : q = 13
  · subst q
    refine ⟨1, fun i hd => ?_⟩
    have h := Nat.dvd_add hd (dvd_refl 13)
    rw [shift] at h
    rcases hq.dvd_mul.mp h with h | h
    · have := hq.dvd_of_dvd_pow h
      omega
    · norm_num at h
  · refine ⟨13*(q-1), fun i hd => ?_⟩
    have hq0 := hq.pos
    have e : 13*(q-1)+13 = q*13 := by omega
    have h : q ∣ f^[i] (13*(q-1)) + 13 := by
      rw [shift, e]
      exact dvd_mul_of_dvd_right (dvd_mul_right q 13) _
    have h13 : q ∣ 13 := (Nat.dvd_add_iff_right hd).mpr h
    rcases (show Nat.Prime 13 by decide).eq_one_or_self_of_dvd q h13 with h | h
    · exact hq.ne_one h
    · exact he h

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a176268.main := by
  classical
  intro lower sparse L
  obtain ⟨T, hT⟩ := sparse (2^L*14)
  obtain ⟨t,ht,S,hcard,hS⟩ := lower L (by
    intro q hq
    obtain ⟨x,hx⟩ := admissible q hq
    exact ⟨x,fun i _ => by simpa [← affine] using hx i⟩) (max 1 T)
  have ht1 : 1 ≤ t^3 := Nat.one_le_pow _ _ (by omega)
  let bad (i : ℕ) := S.filter (fun x => ¬ (f^[i] x).Prime)
  have bound (i : ℕ) (hi : i < L) : (bad i).card ≤ t^2 := by
    let g := f^[i]
    have inj : Function.Injective g := by
      intro x y h
      have eq : 2^i*(x+13) = 2^i*(y+13) := by
        rw [← shift, ← shift, show f^[i] x = f^[i] y from h]
      have := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2^i) eq
      omega
    rw [← Finset.card_image_of_injective (bad i) inj]
    apply hT t (by omega)
    intro y hy
    obtain ⟨x,hbad,rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hs,hnp⟩ := Finset.mem_filter.mp hbad
    obtain ⟨hx,hpow⟩ := hS x hs
    obtain ⟨p,k,hp,hk,e⟩ := hpow i hi
    have e' : g x = p^k := (affine x i).trans e
    constructor
    · have hh := shift x i
      have le := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) hi.le)
        (show x+13 ≤ 14*t^3 by omega)
      change f^[i] x ≤ _
      nlinarith
    · refine ⟨p,k,hp,?_,e'⟩
      by_contra! hk'
      have : k=1 := by omega
      subst k
      simp only [pow_one] at e'
      exact hnp (show (g x).Prime by rw [e']; exact hp)
  have small : ((Finset.range L).biUnion bad).card ≤ L*t^2 := by
    simpa using Finset.card_biUnion_le_card_mul (Finset.range L) bad (t^2)
      (fun i hi => bound i (Finset.mem_range.mp hi))
  obtain ⟨x,hx,hgood⟩ := Finset.exists_mem_notMem_of_card_lt_card (small.trans_lt hcard)
  refine ⟨x,fun i hi => ?_⟩
  by_contra hn
  exact hgood (Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, Finset.mem_filter.mpr ⟨hx,hn⟩⟩)

end OMA.R_oeis_a176268_R1
