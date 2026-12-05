import OMAReductions.R_Erdos20_erdos_20_R1_H2_R2

-- Credit: @Oceanswave

/-!
# Method-of-Types / Constant-Composition Reduction for Diagonal Word Sunflowers

`Erdos20.erdos_20.R1.H2.R2.H1` asks, for every `r ≥ 3`, for a base `D ≥ 1` such that for
arbitrarily large `N`, every `r`-sunflower-free family `V ⊆ (Fin N → Fin N)` satisfies
`V.card ≤ D ^ N`.

Following the method-of-types step of Ellenberg–Gijswijt and Naslund–Sawin, we partition `V`
by the letter-frequency histogram `a ↦ #{j : Fin N | v j = a}`. By Stars-and-Bars, there are
at most `2 ^ (2 * N) = 4 ^ N` weak compositions of `N` into `N` parts, so by Pigeonhole some
constant-composition slice carries at least a `4 ^ (-N)` fraction of `V`:
* `H1`: **Method of Types / Constant-Composition Pigeonhole Theorem**: every family
  `V : Finset (Fin N → Fin N)` has a letter-frequency profile `μ : Fin N → ℕ` with
  `∑ a, μ a = N` whose constant-composition slice satisfies `V.card ≤ 4 ^ N * V_μ.card`.
* `H2`: **Constant-Composition Diagonal Word Sunflower Bound**: exponential bound `V.card ≤ D ^ N`
  restricted to `r`-sunflower-free families all of whose words share a fixed letter histogram `μ`.
-/

namespace OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1

/-- Method of types / constant-composition pigeonhole theorem: every finite family
`V ⊆ (Fin N → Fin N)` contains a constant-histogram slice of size at least `V.card / 4 ^ N`. -/
def H1 : Prop :=
  ∀ (N : ℕ) (V : Finset (Fin N → Fin N)),
    ∃ μ : Fin N → ℕ,
      (∑ a : Fin N, μ a = N) ∧
      V.card ≤ 4 ^ N *
        (V.filter (fun v => ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a)).card

/-- Diagonal word `r`-sunflower bound restricted to constant-composition families (all words
in `V` share the same letter-frequency histogram `μ`). -/
def H2 : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∃ D : ℕ, 1 ≤ D ∧ ∀ L : ℕ, ∃ N : ℕ, L ≤ N ∧
    ∀ μ : Fin N → ℕ, (∑ a : Fin N, μ a = N) →
      ∀ V : Finset (Fin N → Fin N),
        (∀ v ∈ V, ∀ a : Fin N,
          (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a) →
        (∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V) →
          (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
          ∀ a b, w a = w b) → V.card ≤ D ^ N

theorem main : H1 → H2 → OMA.R_Erdos20_erdos_20_R1_H2_R2.H1 := by
  intro h1 h2 r hr
  obtain ⟨D, hD, hbound⟩ := h2 r hr
  refine ⟨4 * D, by omega, fun L => ?_⟩
  obtain ⟨N, hLN, hN⟩ := hbound L
  refine ⟨N, hLN, fun V hV => ?_⟩
  obtain ⟨μ, hμ, hpig⟩ := h1 N V
  let V' : Finset (Fin N → Fin N) :=
    V.filter (fun v => ∀ a : Fin N,
      (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a)
  have hV'_hist : ∀ v ∈ V', ∀ a : Fin N,
      (Finset.univ.filter (fun j : Fin N => v j = a)).card = μ a :=
    fun v hv => (Finset.mem_filter.mp hv).2
  have hV'_sf : ∀ w : Fin r → Fin N → Fin N, (∀ i, w i ∈ V') →
      (∀ j, (∀ a b, w a j = w b j) ∨ Function.Injective (fun i => w i j)) →
      ∀ a b, w a = w b :=
    fun w hw => hV w (fun i => (Finset.mem_filter.mp (hw i)).1)
  have hV'_card : V'.card ≤ D ^ N := hN μ hμ V' hV'_hist hV'_sf
  calc V.card
      ≤ 4 ^ N * V'.card := hpig
    _ ≤ 4 ^ N * D ^ N := Nat.mul_le_mul_left (4 ^ N) hV'_card
    _ = (4 * D) ^ N := (mul_pow 4 D N).symm

end OMA.R_Erdos20_erdos_20_R1_H2_R2_H1_R1
