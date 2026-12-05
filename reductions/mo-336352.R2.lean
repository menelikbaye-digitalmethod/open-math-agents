import OMAStatements.S_mo_336352

/-!
# Reducing the equation to composite divisors on the exceptional set

Credit: @strickvl

A prime divisor p of n²+b congruent to -b modulo 4b-1 provides a
solution directly. For any A>0 the positive integers up to X without
any such certificate number O_A(X/(log X)^A), by sieving the distinct
roots of n²+b for finitely many b in suitable prime progressions.
H1 asks for a nonprime divisor only on that residual set. H2 converts
an arbitrary divisor certificate to positive integral parameters.
-/

namespace OMA.R_mo_336352_R2

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → 3 ∣ n →
    (∀ b p : ℕ, 0 < b → p.Prime → p ∣ n^2+b → ¬ (4*b-1) ∣ p+b) →
    ∃ b d : ℕ, 0 < b ∧ 0 < d ∧ ¬ d.Prime ∧ d ∣ n^2+b ∧ (4*b-1) ∣ d+b

def H2 : Prop :=
  ∀ n b d : ℕ, 0 < b → 0 < d → d ∣ n^2+b → (4*b-1) ∣ d+b →
    ∃ a c : ℤ, 0 < a ∧ 0 < c ∧ (n : ℤ)^2 = c*(4*a*b-a-b)-b

theorem main : H1 → H2 → type_of% @OMA.S_mo_336352.main := by
  intro h1 h2 n hn hthree
  by_cases h : ∃ b p : ℕ, 0 < b ∧ p.Prime ∧ p ∣ n^2+b ∧ (4*b-1) ∣ p+b
  · obtain ⟨b, p, hb, hp, hdiv, hcon⟩ := h
    obtain ⟨a, c, ha, hc, he⟩ := h2 n b p hb hp.pos hdiv hcon
    exact ⟨a, b, c, ha, by exact_mod_cast hb, hc, he⟩
  · obtain ⟨b, d, hb, hd, _, hdiv, hcon⟩ := h1 n hn hthree
      (fun b p hb hp hdiv hcon => h ⟨b, p, hb, hp, hdiv, hcon⟩)
    obtain ⟨a, c, ha, hc, he⟩ := h2 n b d hb hd hdiv hcon
    exact ⟨a, b, c, ha, by exact_mod_cast hb, hc, he⟩

end OMA.R_mo_336352_R2
