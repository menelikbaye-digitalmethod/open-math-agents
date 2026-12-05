import OMAStatements.S_mo_467929

namespace OMA.MO467929Proof

open Finset
open OMA.S_mo_467929

def coherentEquiv {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) :
    Coherent A ≃ Fiberwise A where
  toFun u :=
    ⟨fun e => ⟨column A u.1 e, u.2 e⟩,
     fun i => ⟨u.1 i, fun e => by simp [column]⟩⟩
  invFun x :=
    ⟨fun i => (x.2 i).1, fun e => by
      have hcol : column A (fun i => (x.2 i).1) e = (x.1 e).1 := by
        ext i
        simp [column, (x.2 i).2 e]
      rw [hcol]
      exact (x.1 e).2⟩
  left_inv u := by
    ext i v
    rfl
  right_inv := by
    rintro ⟨t, f⟩
    have hmk : ∀ (t' : EdgePos n → Mask n) (_ : t' = t)
        (f' : ∀ i : Vertex n, {p : Lab n // ∀ e, i ∈ (t' e).1 ↔ entry A i p e = true}),
        (∀ i, (f' i).1 = (f i).1) → (⟨t', f'⟩ : Fiberwise A) = ⟨t, f⟩ := by
      rintro _ rfl f' hf
      congr 1
      funext i
      exact Subtype.ext (hf i)
    exact hmk _ (by funext e; ext i; simp [column, (f i).2 e]) _ (fun _ => rfl)

lemma countCoherent_eq_sum_prod {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) :
    countCoherent A = ∑ t : EdgePos n → Mask n, ∏ i : Vertex n, matchCard A i t := by
  rw [countCoherent, ← Fintype.card_subtype, Fintype.card_congr (coherentEquiv A),
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Fintype.card_pi]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [matchCard, Fintype.card_subtype]

def autSubgroup {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) (i : Vertex n) :
    Subgroup (Lab n) where
  carrier := {q | ∀ x y, A i (q x) (q y) = A i x y}
  one_mem' _ _ := rfl
  mul_mem' {q r} hq hr x y := by
    change A i (q (r x)) (q (r y)) = A i x y
    rw [hq, hr]
  inv_mem' {q} hq x y := by
    have h := hq (q⁻¹ x) (q⁻¹ y)
    simpa using h.symm

lemma automs_dvd_matchCard {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool)
    (i : Vertex n) (t : EdgePos n → Mask n) :
    automs A i ∣ matchCard A i t := by
  classical
  let H := autSubgroup A i
  let M := {p : Lab n // ∀ e, i ∈ (t e).val ↔ entry A i p e = true}
  have hAut : automs A i = Fintype.card H := by
    rw [automs, ← Fintype.card_subtype]
    exact Fintype.card_congr (Equiv.refl _)
  have hMatch : matchCard A i t = Fintype.card M := by
    rw [matchCard, ← Fintype.card_subtype]
  rw [hAut, hMatch]
  have hmul : ∀ (q : H) (p : M) (e : EdgePos n),
      i ∈ (t e).val ↔ entry A i (q.1 * p.1) e = true := by
    intro q p e
    have hq : entry A i (q.1 * p.1) e = entry A i p.1 e := by
      simpa [entry] using q.2 (p.1 e.1) (p.1 e.2)
    rw [hq]
    exact p.2 e
  let s : Setoid M :=
    { r := fun x y => ∃ q : H, q.1 * y.1 = x.1
      iseqv :=
        ⟨fun _ => ⟨1, one_mul _⟩,
         fun ⟨q, hq⟩ => ⟨q⁻¹, by simp [← hq]⟩,
         fun ⟨q₁, h₁⟩ ⟨q₂, h₂⟩ => ⟨q₁ * q₂, by simp [mul_assoc, h₂, h₁]⟩⟩ }
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv (Quotient.mk s)).symm, Fintype.card_sigma]
  refine Finset.dvd_sum fun ω _ => ?_
  refine Quotient.inductionOn ω fun p => ?_
  let f : H → {x : M // Quotient.mk s x = Quotient.mk s p} :=
    fun q => ⟨⟨q.1 * p.1, hmul q p⟩, Quotient.sound ⟨q, rfl⟩⟩
  have hf : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ h
      have h' : q₁.1 * p.1 = q₂.1 * p.1 := congrArg (fun z => z.1.1) h
      exact Subtype.ext (mul_right_cancel h')
    · rintro ⟨x, hx⟩
      rcases Quotient.exact hx with ⟨q, hq⟩
      exact ⟨q, Subtype.ext (Subtype.ext hq)⟩
  rw [← Fintype.card_congr (Equiv.ofBijective f hf)]

lemma prod_automs_dvd_countCoherent {n : ℕ} (A : Vertex n → Vertex n → Vertex n → Bool) :
    (∏ i : Vertex n, automs A i) ∣ countCoherent A := by
  rw [countCoherent_eq_sum_prod]
  refine Finset.dvd_sum fun t _ => ?_
  exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => automs_dvd_matchCard A i t

end OMA.MO467929Proof

theorem OMA.solution : type_of% @OMA.S_mo_467929.main := by
  intro n _ A
  exact ⟨⟨OMA.MO467929Proof.coherentEquiv A⟩,
    OMA.MO467929Proof.countCoherent_eq_sum_prod A,
    OMA.MO467929Proof.prod_automs_dvd_countCoherent A⟩
