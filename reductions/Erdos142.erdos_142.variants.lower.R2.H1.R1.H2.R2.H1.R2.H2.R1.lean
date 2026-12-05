-- Credit: @Rexarrior
import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2

/-!
# Cyclic thinning of arithmetic progressions

A radix palette with three colors per digit and radix twelve also controls
triples modulo any m up to the corresponding power of twelve. One extra bit
records the half of the residue interval and removes wraparound. Consequently
the only exceptions that need counting have common difference divisible by m.
The two statements separate finite palette construction from an open estimate
for the distribution of common differences on subsets.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ k : ℕ, ∃ c : ℕ → Fin (3^k), ∀ a t : ℕ,
    c a = c (a+t) → c (a+t) = c (a+2*t) → 12^k ∣ t

def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
      A.card^3 * 9^k * (B.card + ((B ×ˢ Icc 1 N).filter
        (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2)).card) ≤ L*N*B.card^3

theorem lift_radix_palette {m q : ℕ} (hm : 0 < m) (digit : ℕ → Fin q)
    (hstep : ∀ a t : ℕ, digit a = digit (a + t) →
      digit (a + t) = digit (a + 2 * t) → m ∣ t) :
    ∀ k : ℕ, ∃ c : ℕ → Fin (q ^ k), ∀ a t : ℕ,
      c a = c (a + t) → c (a + t) = c (a + 2 * t) → m ^ k ∣ t := by
  intro k
  induction k with
  | zero =>
    refine ⟨fun _ => ⟨0, by simp⟩, ?_⟩
    intro a t _ _
    simp
  | succ k ih =>
    obtain ⟨tail, htail⟩ := ih
    let c : ℕ → Fin (q ^ (k + 1)) := fun x =>
      ⟨(digit x).val + q * (tail (x / m)).val, by
        rw [pow_succ, Nat.mul_comm (q ^ k) q]
        calc
          _ < q * (tail (x / m)).val + q := by have := (digit x).isLt; omega
          _ = q * ((tail (x / m)).val + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left q (tail (x / m)).isLt⟩
    refine ⟨c, ?_⟩
    have hq : 0 < q := (Nat.zero_le _).trans_lt (digit 0).isLt
    have split {x y : ℕ} (heq : c x = c y) :
        digit x = digit y ∧ tail (x / m) = tail (y / m) := by
      have hv : (digit x).val + q * (tail (x / m)).val =
          (digit y).val + q * (tail (y / m)).val := congrArg Fin.val heq
      have hmod := congrArg (· % q) hv
      have hxy : (digit x).val = (digit y).val := by
        simpa [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (digit x).isLt,
          Nat.mod_eq_of_lt (digit y).isLt] using hmod
      rw [hxy] at hv
      exact ⟨Fin.ext hxy, Fin.ext (Nat.mul_left_cancel hq (Nat.add_left_cancel hv))⟩
    intro a t h₁ h₂
    obtain ⟨hd₁, hc₁⟩ := split h₁
    obtain ⟨hd₂, hc₂⟩ := split h₂
    obtain ⟨u, rfl⟩ := hstep a t hd₁ hd₂
    have hmid : (a + m * u) / m = a / m + u := Nat.add_mul_div_left _ _ hm
    have hend : (a + 2 * (m * u)) / m = a / m + 2 * u := by
      rw [show 2 * (m * u) = m * (2 * u) by ring, Nat.add_mul_div_left _ _ hm]
    have hu := htail (a / m) u (by simpa only [hmid] using hc₁)
      (by simpa only [hmid, hend] using hc₂)
    simpa [pow_succ, Nat.mul_comm (m ^ k) m] using Nat.mul_dvd_mul_left m hu

/-- The cyclic palette on twelve residues uses three colors. Iterating the
palette keeps only progressions whose step is divisible by the full modulus. -/
theorem radixPalette :
    ∀ k : ℕ, ∃ c : ℕ → Fin (3 ^ k), ∀ a t : ℕ,
      c a = c (a + t) → c (a + t) = c (a + 2 * t) → 12 ^ k ∣ t := by
  let palette : Fin 12 → Fin 3 := ![0, 0, 1, 0, 0, 1, 1, 2, 2, 1, 2, 2]
  have hcyclic : ∀ a t : Fin 12, palette a = palette (a + t) →
      palette (a + t) = palette (a + t + t) → t = 0 := by
    dsimp only [palette]
    decide
  let residue (x : ℕ) : Fin 12 := ⟨x % 12, Nat.mod_lt _ (by decide)⟩
  have hadd (x y : ℕ) : residue (x + y) = residue x + residue y :=
    Fin.ext (Nat.add_mod x y 12)
  apply lift_radix_palette (by decide) (fun x => palette (residue x))
  intro a t h₁ h₂
  change palette (residue a) = palette (residue (a + t)) at h₁
  change palette (residue (a + t)) = palette (residue (a + 2 * t)) at h₂
  rw [hadd] at h₁
  rw [show a + 2 * t = a + t + t by omega, hadd (a + t) t, hadd a t] at h₂
  exact Nat.dvd_iff_mod_eq_zero.mpr (congrArg Fin.val (hcyclic _ _ h₁ h₂))


lemma equal_of_midpoint {k x y z : ℕ} {c : ℕ → Fin (3^k)}
    (hc : ∀ a t, c a = c (a+t) → c (a+t) = c (a+2*t) → 12^k ∣ t)
    (hx : x < 12^k) (hz : z < 12^k) (hm : x+z = y+y)
    (hxy : c x = c y) (hyz : c y = c z) : x = y := by
  by_cases h : x ≤ y
  · have h₁ : x + (y-x) = y := by omega
    have h₂ : x + 2*(y-x) = z := by omega
    have hd := hc x (y-x) (by rwa [h₁]) (by rwa [h₁,h₂])
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega
  · have h₁ : z + (y-z) = y := by omega
    have h₂ : z + 2*(y-z) = x := by omega
    have hd := hc z (y-z) (by simpa [h₁] using hyz.symm) (by simpa [h₁,h₂] using hxy.symm)
    have := Nat.eq_zero_of_dvd_of_lt hd (by omega)
    omega

lemma cyclic_palette (h : H1) (k m : ℕ) (hm : 0 < m) (hb : m ≤ 12^k) :
    ∃ c : ℕ → Fin (2 * 3^k), ∀ a t, c a = c (a+t) →
      c (a+t) = c (a+2*t) → m ∣ t := by
  obtain ⟨c,hc⟩ := h k
  let bit (x : ℕ) : Fin 2 := if 2*x < m then 0 else 1
  refine ⟨fun a => finProdFinEquiv (bit (a%m), c (a%m)), ?_⟩
  intro a t e₁ e₂
  have e := finProdFinEquiv.injective e₁
  have f := finProdFinEquiv.injective e₂
  let x := a%m
  let y := (a+t)%m
  let z := (a+2*t)%m
  have ex : bit x = bit y := congrArg Prod.fst e
  have ey : bit y = bit z := congrArg Prod.fst f
  have hx : x < m := Nat.mod_lt _ hm
  have hy : y < m := Nat.mod_lt _ hm
  have hz : z < m := Nat.mod_lt _ hm
  have H : x + z ≡ y + y [MOD m] := calc
    x+z ≡ a+(a+2*t) [MOD m] := (Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)
    _ = (a+t)+(a+t) := by omega
    _ ≡ y+y [MOD m] := ((Nat.mod_modEq _ _).add (Nat.mod_modEq _ _)).symm
  have hmid := H.eq_of_abs_lt (by
    rw [abs_lt]
    by_cases h : 2*x < m <;> by_cases j : 2*y < m <;> by_cases l : 2*z < m <;>
      simp [bit,h,j,l] at ex ey <;> omega)
  have he : x = y := equal_of_midpoint hc (hx.trans_le hb) (hz.trans_le hb) hmid
    (congrArg Prod.snd e) (congrArg Prod.snd f)
  exact Nat.left_modEq_add_iff.mp he

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H2 := by
  rintro h₁ ⟨L,h₂⟩
  refine ⟨4*L, ?_⟩
  intro N A hN hA hf hi ht hs
  obtain ⟨B,hBA,hB,m,k,hm,hk,hbud⟩ := h₂ N A hN hA hf hi ht hs
  obtain ⟨c,hc⟩ := cyclic_palette h₁ k m hm hk
  let E := (B ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈B ∧ p.1+2*p.2∈B ∧ m ∣ p.2)
  refine ⟨B,hBA,hB,2*3^k,c,E,?_,?_⟩
  · intro a t ht ha hb hd hxy hyz
    have hle := (mem_Icc.mp (hA (hBA hd))).2
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,mem_Icc.mpr ⟨ht,by omega⟩⟩,hb,hd,hc a t hxy hyz⟩
  · change A.card^3 * 9^k * (B.card+E.card) ≤ _ at hbud
    have hp : (3^k : ℕ)^2 = 9^k := by rw [pow_two, ← mul_pow]; rfl
    rw [mul_pow,hp]
    nlinarith only [Nat.mul_le_mul_left 4 hbud]

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1
