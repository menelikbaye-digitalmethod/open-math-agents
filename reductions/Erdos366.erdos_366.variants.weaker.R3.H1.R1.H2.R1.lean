import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! For coprime cube bases the two coefficients are canonical Bézout
coefficients. The remaining search tests a single pair of residues per pair
of bases. The converse below proves that this search covers every cubefull
pair in the parent step. -/

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1
open UniqueFactorizationMonoid

/-- The normalized positive coefficients solve the Thue equation for all coprime bases. -/
def H1 : Prop := ∀ x y : ℕ, 1 < x → 1 < y → Nat.Coprime x y →
    let b := (((y^3 : ℕ) : ZMod (x^3))⁻¹).val
    let a := b*y^3 / x^3
    0 < a ∧ 0 < b ∧ a*x^3+1=b*y^3

/-- Search for two cube bases whose computed coefficients divide the squares
of the two respective radicals. -/
def H2 : Prop := ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ Nat.Coprime x y ∧
    let b := (((y^3 : ℕ) : ZMod (x^3))⁻¹).val
    let a := b*y^3 / x^3
    a ∣ (∏ p ∈ x.primeFactors, p)^2 ∧ b ∣ (∏ p ∈ y.primeFactors, p)^2

theorem radical_square_iff {a x : ℕ} (ha : a ≠ 0) (hx : x ≠ 0) :
    a ∣ (∏ p ∈ x.primeFactors, p)^2 ↔
      ∀ p ∈ a.primeFactors, p ∣ x ∧ ¬p^3 ∣ a := by
  rw [← Nat.radical_eq_prod_primeFactors, ← Nat.factorization_le_iff_dvd ha (pow_ne_zero 2 radical_ne_zero)]
  simp only [Finsupp.le_def, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  constructor
  · intro h p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := (hpr.dvd_iff_one_le_factorization ha).mp (Nat.dvd_of_mem_primeFactors hp)
    have le1 := (squarefree_radical (a:=x)).natFactorization_le_one p
    have hle := h p
    have hr : p ∣ radical x := (hpr.dvd_iff_one_le_factorization radical_ne_zero).mpr (by omega)
    refine ⟨hr.trans radical_dvd_self, fun hc => ?_⟩
    have := (hpr.pow_dvd_iff_le_factorization ha).mp hc
    omega
  · intro h p
    by_cases hp : p ∈ a.primeFactors
    · obtain ⟨hd,hc⟩ := h p hp
      have pr := Nat.prime_of_mem_primeFactors hp
      have hr : p ∈ (radical x).primeFactors := (Nat.primeFactors_radical x) ▸ pr.mem_primeFactors hd hx
      have he := Nat.factorization_eq_one_of_squarefree (squarefree_radical (a:=x)) pr
        (Nat.dvd_of_mem_primeFactors hr)
      have := mt (pr.pow_dvd_iff_le_factorization ha).mpr hc
      omega
    · have hz : a.factorization p=0 := by simpa [← Nat.support_factorization] using hp
      simp [hz]

theorem coprime_factors {a b c d : ℕ} (e : a*c+1=b*d) : Nat.Coprime a b := by
  have hab : Nat.Coprime (a*c) (b*d) := e ▸ Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  exact (hab.coprime_dvd_left (dvd_mul_right a c)).coprime_dvd_right (dvd_mul_right b d)

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2 := by
  intro h₁ h₂
  obtain ⟨x, y, hx, hy, hxy, hs⟩ := h₂
  let b := (((y^3 : ℕ) : ZMod (x^3))⁻¹).val
  let a := b*y^3 / x^3
  obtain ⟨ha, hb, he⟩ : 0<a ∧ 0<b ∧ a*x^3+1=b*y^3 := h₁ x y hx hy hxy
  obtain ⟨ax, by'⟩ : a ∣ (∏ p ∈ x.primeFactors, p)^2 ∧
    b ∣ (∏ p ∈ y.primeFactors, p)^2 := hs
  exact ⟨a,b,x,y,ha,hb,by omega,by omega,coprime_factors he,
    (radical_square_iff ha.ne' (by omega)).mp ax,
    (radical_square_iff hb.ne' (by omega)).mp by',he⟩

theorem normalize {a b x y : ℕ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) (hy : 0 < y)
    (ax : ∀ p ∈ a.primeFactors, p ∣ x ∧ ¬p^3 ∣ a)
    (by' : ∀ p ∈ b.primeFactors, p ∣ y ∧ ¬p^3 ∣ b)
    (eqn : a*x^3+1=b*y^3) :
    let b₀ := (((y^3 : ℕ) : ZMod (x^3))⁻¹).val
    let a₀ := b₀*y^3 / x^3
    1 < x ∧ 1 < y ∧ x.Coprime y ∧ a₀=a ∧ b₀=b := by
  let b₀ := (((y^3 : ℕ) : ZMod (x^3))⁻¹).val
  have bound (c z : ℕ) (hc : 0<c) (hz : 0<z)
      (supp : ∀ p∈c.primeFactors, p∣z ∧ ¬p^3∣c) : c ≤ z^2 := by
    have h := (radical_square_iff hc.ne' hz.ne').mpr supp
    rw [← Nat.radical_eq_prod_primeFactors] at h
    exact Nat.le_of_dvd (pow_pos hz 2) (h.trans (pow_dvd_pow_of_dvd radical_dvd_self 2))
  have hax := bound a x ha hx ax
  have hby := bound b y hb hy by'
  have hy' : 1<y := by
    by_contra! h
    have he : y=1 := by omega
    rw [he] at hby eqn; simp at hby eqn
    have := mul_pos ha (pow_pos hx 3)
    omega
  have hx' : 1<x := by
    by_contra! h
    have he : x=1 := by omega
    rw [he] at hax eqn; simp at hax eqn
    have hy3 : 2 < y^3 := lt_of_lt_of_le (by decide : 2 < 2^3) (Nat.pow_le_pow_left hy' 3)
    have := Nat.le_mul_of_pos_left (y^3) hb
    omega
  have hc : x.Coprime y := coprime_factors (c:=a*x^2) (d:=b*y^2)
    (by linear_combination (norm := ring) eqn)
  have hxc : 1 < x^3 := one_lt_pow₀ hx' (by decide)
  have blt : b < x^3 := by
    rcases le_total x y with hxy | hyx
    · have hsq : y^2 < y^3 := Nat.pow_lt_pow_right hy' (by decide)
      have al : a < y^3 := hax.trans_lt ((Nat.pow_le_pow_left hxy 2).trans_lt hsq)
      by_contra! hb'
      have hi := Nat.mul_le_mul al hb'
      nlinarith only [hi, eqn, hxc]
    · exact hby.trans_lt ((Nat.pow_le_pow_left hyx 2).trans_lt (Nat.pow_lt_pow_right hx' (by decide)))
  have hcst : (((y^3 : ℕ) : ZMod (x^3))*(b : ZMod (x^3)))=1 := by
    have e := congrArg (fun k : ℕ => (k : ZMod (x^3))) eqn
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, ZMod.natCast_self, mul_zero,
      zero_add] at e
    exact (mul_comm _ _).trans e.symm
  have eb : b₀ = b := (congrArg ZMod.val (ZMod.inv_eq_of_mul_eq_one _ _ _ hcst)).trans
    (ZMod.val_natCast_of_lt blt)
  refine ⟨hx',hy',hc,?_,eb⟩
  change b₀*y^3/x^3=a
  rw [eb, ← eqn, Nat.add_comm]
  simp [Nat.add_mul_div_right, Nat.div_eq_of_lt hxc, pow_pos hx]

/-- Every witness in the parent occurs in this two-variable search. -/
theorem of_parent (h : OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1.H2) : H2 := by
  obtain ⟨a,b,x,y,ha,hb,hx,hy,_,ax,by',he⟩ := h
  obtain ⟨hx',hy',hc,ea,eb⟩ := normalize ha hb hx hy ax by' he
  refine ⟨x,y,hx',hy',hc,?_,?_⟩
  · rw [ea]
    exact (radical_square_iff ha.ne' hx.ne').mpr ax
  · rw [eb]
    exact (radical_square_iff hb.ne' hy.ne').mpr by'

end OMA.R_Erdos366_erdos_366_variants_weaker_R3_H1_R1_H2_R1
